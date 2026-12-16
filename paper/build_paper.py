#!/usr/bin/env python3
"""Deterministic temp-dir LaTeX builder and strict gate runner for Companion Release 26.

All pdflatex/bibtex runs execute inside fresh operating-system temporary directories
(``tempfile.TemporaryDirectory``), which are deleted on exit. In ``--check-only`` mode
the repository tree remains strictly read-only (no writes, deletions, or ``--log-copy``
exports are permitted), and byte parity against ``paper/paper.pdf`` is verified
unconditionally even when ``--skip-lint`` or ``--no-gates`` is supplied.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError("python -O (__debug__ == False) is not permitted for build_paper.py")

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
DEFAULT_PDF = PAPER_DIR / "paper.pdf"
NUM_SCRIPT = PAPER_DIR / "verify_paper_numbers.py"
SOURCE_DATE_EPOCH = "1797379200"

SKIP_NAMES = ("paper.pdf", "__pycache__", "build_paper.py", "verify_paper_numbers.py", "number_manifest.json")
STALE_PATTERNS = (
    "paper.aux",
    "paper.bbl",
    "paper.blg",
    "paper.log",
    "paper.out",
    "paper.toc",
    ".paper.pdf.tmp",
)
CACHE_DIR_NAMES = ("__pycache__", ".ruff_cache", ".pytest_cache")


def _assert_clean_tree(root: Path) -> None:
    """Strictly read-only check that no stale build or cache files exist under root."""
    for name in STALE_PATTERNS:
        p = root / name
        if p.exists():
            raise RuntimeError(f"Stale build artifact present in {root}: {name}")
    for d in root.rglob("*"):
        if d.is_dir() and d.name in CACHE_DIR_NAMES:
            raise RuntimeError(f"Cache directory present in {root}: {d.relative_to(root)}")


def _clean_stale(root: Path) -> None:
    for name in STALE_PATTERNS:
        p = root / name
        if p.exists():
            p.unlink()
    for cache_name in CACHE_DIR_NAMES:
        for d in root.rglob(cache_name):
            if d.is_dir():
                shutil.rmtree(d)


def _compile_once_dir(src_dir: Path, work_dir: Path) -> tuple[Path, str, str]:
    for item in src_dir.iterdir():
        if item.name in SKIP_NAMES:
            continue
        dst = work_dir / item.name
        if item.is_dir():
            shutil.copytree(item, dst)
        elif item.suffix in (".tex", ".bib", ".sty", ".cls", ".bst"):
            shutil.copy2(item, dst)

    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH
    env["FORCE_SOURCE_DATE"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    def run_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            cmd,
            cwd=work_dir,
            env=env,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )

    r1 = run_cmd(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"])
    if r1.returncode != 0:
        raise RuntimeError(f"pdflatex pass 1 failed:\n{r1.stdout[-3000:]}\n{r1.stderr}")

    rb = run_cmd(["bibtex", "paper"])
    if rb.returncode != 0:
        raise RuntimeError(f"bibtex failed:\n{rb.stdout}\n{rb.stderr}")

    prev_aux = b""
    converged = False
    for pass_idx in range(6):
        rp = run_cmd(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"])
        if rp.returncode != 0:
            raise RuntimeError(f"pdflatex pass {pass_idx + 2} failed:\n{rp.stdout[-3000:]}\n{rp.stderr}")
        cur_aux = (work_dir / "paper.aux").read_bytes() if (work_dir / "paper.aux").exists() else b""
        if cur_aux == prev_aux and pass_idx >= 1:
            converged = True
            break
        prev_aux = cur_aux
    if not converged:
        raise RuntimeError("pdflatex did not converge (.aux still changing after 6 passes)")

    log_txt = (work_dir / "paper.log").read_text(encoding="utf-8", errors="replace")
    blg_path = work_dir / "paper.blg"
    blg_txt = blg_path.read_text(encoding="utf-8", errors="replace") if blg_path.exists() else ""
    return work_dir / "paper.pdf", log_txt, blg_txt


def _check_logs(log_txt: str, blg_txt: str) -> None:
    overfull = re.findall(r"Overfull \\[hv]box.*", log_txt)
    if overfull:
        raise RuntimeError("Overfull boxes detected:\n" + "\n".join(overfull))
    undef = re.findall(
        r"(?i)(?:Reference|Citation).*undefined|There were undefined references|There were multiply-defined labels",
        log_txt,
    )
    if undef:
        raise RuntimeError("Undefined/multiply-defined refs found:\n" + "\n".join(undef))
    rerun = re.findall(r"(?i)rerun to get .* right|labels may have changed", log_txt)
    if rerun:
        raise RuntimeError("LaTeX rerun warning persisted:\n" + "\n".join(rerun))
    bib_warn = [ln for ln in blg_txt.splitlines() if "Warning--" in ln or "error message" in ln.lower()]
    if bib_warn:
        raise RuntimeError("BibTeX warnings/errors found:\n" + "\n".join(bib_warn))
    generic_warn = re.findall(
        r"(?m)^(?:LaTeX|LaTeX Font|Class [^:\n]+|Package [^:\n]+)\s+Warning:.*|^Missing character:.*",
        log_txt,
    )
    if generic_warn:
        raise RuntimeError("LaTeX/package warnings or missing characters found:\n" + "\n".join(generic_warn))


def _check_fonts(pdf_path: Path) -> None:
    r = subprocess.run(["pdffonts", str(pdf_path)], capture_output=True, encoding="utf-8", errors="replace", check=False)
    if r.returncode != 0:
        raise RuntimeError(f"pdffonts failed: {r.stderr}")
    lines = [ln for ln in r.stdout.splitlines()[2:] if ln.strip()]
    if not lines:
        raise RuntimeError("pdffonts reported no font entries")
    for ln in lines:
        if "Type 3" in ln:
            raise RuntimeError(f"Type 3 bitmap font detected: {ln}")
        cols = ln.split()
        if len(cols) < 6 or cols[-5] not in ("yes", "no"):
            raise RuntimeError(f"Could not parse pdffonts row: {ln}")
        if cols[-5] != "yes":
            raise RuntimeError(f"Non-embedded font in PDF: {ln}")


def _check_hygiene(root: Path) -> None:
    for p in root.rglob("*"):
        if p.is_file() and p.suffix in (".tex", ".bib", ".py", ".json", ".md"):
            if b"\r" in p.read_bytes():
                raise RuntimeError(f"CR byte detected in {p.relative_to(root)}")


def _assert_outside_repo(path: Path, label: str) -> Path:
    """Validate that path (resolved and via os.path.samefile on existing ancestors) lies strictly outside REPO_ROOT."""
    repo_resolved = REPO_ROOT.resolve()
    expanded = path.expanduser()
    resolved = expanded.resolve()
    if resolved == repo_resolved or repo_resolved in resolved.parents:
        raise ValueError(f"{label} must lie strictly outside repository root {repo_resolved}: {resolved}")
    cur = expanded
    seen: set[Path] = set()
    while cur not in seen:
        seen.add(cur)
        if cur.exists() and os.path.samefile(cur, REPO_ROOT):
            raise ValueError(f"{label} must lie strictly outside repository root {repo_resolved}: {path}")
        cur = cur.parent
    return resolved


def _iter_repo_files() -> list[Path]:
    out: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(REPO_ROOT):
        dirnames[:] = [d for d in dirnames if d != ".git"]
        dp = Path(dirpath)
        for fn in filenames:
            out.append(dp / fn)
    return out


def _assert_not_samefile_as_repo(target: Path, label: str) -> None:
    """Reject existing target paths sharing OS file identity (e.g. hard links) with any repository file."""
    if not target.exists():
        return
    if os.path.samefile(target, REPO_ROOT):
        raise ValueError(f"{label} shares file identity with repository root: {target}")
    for repo_file in _iter_repo_files():
        if repo_file.exists() and os.path.samefile(target, repo_file):
            raise ValueError(f"{label} shares file identity with repository file {repo_file}: {target}")


def _select_external_temp_base() -> Path:
    """Return the active OS temporary base directory after confirming it lies strictly outside REPO_ROOT."""
    return _assert_outside_repo(Path(tempfile.gettempdir()), "temporary build base directory")


def _validate_log_copy_dir(log_copy_dir: Path) -> Path:
    dst_dir = _assert_outside_repo(log_copy_dir, "--log-copy destination")
    if dst_dir.exists() and not dst_dir.is_dir():
        raise ValueError(f"--log-copy destination exists and is not a directory: {dst_dir}")
    for name in ("paper.log", "paper.blg"):
        _assert_not_samefile_as_repo(dst_dir / name, f"--log-copy target {name}")
    return dst_dir


def _export_logs(work_dir: Path, log_copy_dir: Path) -> None:
    dst_dir = _validate_log_copy_dir(log_copy_dir)
    dst_dir.mkdir(parents=True, exist_ok=True)
    for name in ("paper.log", "paper.blg"):
        src = work_dir / name
        if src.is_file():
            dst = dst_dir / name
            if dst.exists():
                if os.path.samefile(dst, src):
                    raise ValueError(f"--log-copy target {name} shares file identity with build source: {dst}")
                _assert_not_samefile_as_repo(dst, f"--log-copy target {name}")
            shutil.copy2(src, dst)


def build(
    run_gates: bool = True,
    skip_lint: bool = False,
    lint_script: str | None = None,
    require_linter: bool = False,
    log_copy: str | None = None,
    check_only: bool = False,
) -> None:
    if check_only and log_copy is not None:
        raise ValueError("--log-copy cannot be used with --check-only (repository-read-only mode).")
    if skip_lint and require_linter:
        raise ValueError("--skip-lint cannot be combined with --require-linter.")
    if log_copy is not None:
        _validate_log_copy_dir(Path(log_copy))

    temp_base = _select_external_temp_base()

    if check_only:
        _assert_clean_tree(PAPER_DIR)
    else:
        _clean_stale(PAPER_DIR)
    _check_hygiene(PAPER_DIR)

    if run_gates:
        rn = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(NUM_SCRIPT), "--mutation-test"],
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        print(rn.stdout.strip())
        if rn.returncode != 0:
            raise RuntimeError(f"Number gate failed:\n{rn.stdout}\n{rn.stderr}")

    with (
        tempfile.TemporaryDirectory(dir=str(temp_base)) as d1,
        tempfile.TemporaryDirectory(dir=str(temp_base)) as d2,
    ):
        p1 = _assert_outside_repo(Path(d1), "temporary build directory")
        p2 = _assert_outside_repo(Path(d2), "temporary build directory")
        pdf1, log1, blg1 = _compile_once_dir(PAPER_DIR, p1)
        if log_copy is not None:
            _export_logs(p1, Path(log_copy))
        _check_logs(log1, blg1)
        _check_fonts(pdf1)
        sha1 = hashlib.sha256(pdf1.read_bytes()).hexdigest()

        pdf2, log2, blg2 = _compile_once_dir(PAPER_DIR, p2)
        _check_logs(log2, blg2)
        sha2 = hashlib.sha256(pdf2.read_bytes()).hexdigest()
        if sha1 != sha2:
            raise RuntimeError(f"Non-deterministic PDF build: {sha1} != {sha2}")

        if run_gates and skip_lint:
            print("Note: skipping external prose linter (--skip-lint); number, log, and font gates remain active.")
        elif run_gates:
            resolved_lint = lint_script or os.environ.get("PAPER_LINT_SCRIPT") or None
            if resolved_lint is None:
                if require_linter:
                    raise FileNotFoundError(
                        "External prose linter required (--require-linter) but neither --lint-script nor PAPER_LINT_SCRIPT was set."
                    )
                print("Note: external prose linter not configured (pass --lint-script or set PAPER_LINT_SCRIPT); skipping prose lint.")
            else:
                linter_path = Path(resolved_lint).expanduser().resolve()
                if not linter_path.is_file():
                    raise FileNotFoundError(f"Configured prose linter not found: {linter_path}")
                rl = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        "-X",
                        "utf8",
                        str(linter_path),
                        str(PAPER_DIR),
                        "--strict",
                        "--log",
                        str(Path(d1) / "paper.log"),
                        "--blg",
                        str(Path(d1) / "paper.blg"),
                        "--pdf",
                        str(pdf1),
                    ],
                    capture_output=True,
                    encoding="utf-8",
                    errors="replace",
                    check=False,
                )
                print(rl.stdout.strip())
                if rl.stderr.strip():
                    print(rl.stderr.strip())
                if rl.returncode != 0:
                    raise RuntimeError(f"External prose linter failed (exit {rl.returncode})")

        if check_only:
            if not DEFAULT_PDF.is_file():
                raise FileNotFoundError(f"--check-only failed: {DEFAULT_PDF} does not exist")
            _check_fonts(DEFAULT_PDF)
            existing_sha = hashlib.sha256(DEFAULT_PDF.read_bytes()).hexdigest()
            if existing_sha != sha1:
                raise RuntimeError(
                    f"--check-only parity mismatch: shipped paper.pdf ({existing_sha}) != rebuilt ({sha1})"
                )
            _assert_clean_tree(PAPER_DIR)
            print(f"Verified {DEFAULT_PDF} matches deterministic build (SHA-256={sha1})")
            return

        if not run_gates:
            _clean_stale(PAPER_DIR)
            print(f"Checked build cleanly without gates (SHA-256={sha1}); paper.pdf left unchanged.")
            return

        staged = PAPER_DIR / ".paper.pdf.tmp"
        shutil.copy2(pdf1, staged)
        os.replace(staged, DEFAULT_PDF)
        _clean_stale(PAPER_DIR)
        print(f"Published {DEFAULT_PDF} (deterministic SHA-256={sha1})")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(
        description="Build the Companion Release 26 PDF in isolated temp dirs with full gates."
    )
    ap.add_argument(
        "--no-gates",
        action="store_true",
        dest="no_gates",
        help="Skip number and prose-lint gates (dry-run only; does not publish paper.pdf).",
    )
    ap.add_argument(
        "--skip-lint",
        action="store_true",
        dest="skip_lint",
        help="Skip only the optional external prose linter; behaves identically to an unset --lint-script.",
    )
    ap.add_argument(
        "--lint-script",
        default=None,
        help="Optional path to an external prose linter script (overrides PAPER_LINT_SCRIPT).",
    )
    ap.add_argument(
        "--require-linter",
        action="store_true",
        help="Fail if no external prose linter is configured via --lint-script or PAPER_LINT_SCRIPT.",
    )
    ap.add_argument(
        "--log-copy",
        default=None,
        help="Optional directory outside the repository root where paper.log and paper.blg are copied (disallowed under --check-only).",
    )
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Repository-read-only parity check against paper.pdf (compiles in OS temp dirs; unconditional byte comparison).",
    )
    args = ap.parse_args()
    build(
        run_gates=not args.no_gates,
        skip_lint=args.skip_lint,
        lint_script=args.lint_script,
        require_linter=args.require_linter,
        log_copy=args.log_copy,
        check_only=args.check_only,
    )
