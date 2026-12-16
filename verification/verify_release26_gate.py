#!/usr/bin/env python3
"""Independent release gate for Companion Release 26 (carrier-cbs-crossroads, v1.0.0).

Pure Python stdlib only, with ZERO imports from ``src/``.
Refuses ``python -O`` and writes no bytecode or cache directories.

Verifies:
1. ``data/data_manifest_sha256.json`` covering ``data/l5_crossroads_v2_verification.json``
   and ``src/verify_l5_crossroads_v2.py`` (exact file list, sizes, SHA-256, LF-only).
2. Clean-host replay of ``src/verify_l5_crossroads_v2.py --out <TEMP>/...`` from an
   isolated temporary working directory, confirming 100% byte-for-byte and strict-JSON
   equality against ``data/l5_crossroads_v2_verification.json``, zero timing/timestamp
   fields, zero host paths inside the emitted JSON, no modification of ``data/``, and
   removal of temporary output afterwards.
3. Independent arithmetic and headline exact-count assertions across Crossroads A, B,
   and C (199,808 C1 guard evaluations, 31,419 C2 connecting-cocycle checks [29,004
   exhaustive + 2,415 structured-sample], 406 C4 width vectors, 137,277 C4 integer
   coboundary pairs, and all companion counts).
4. Root metadata (``.gitattributes``, ``.gitignore``, ``.zenodo.json``, ``CITATION.cff``,
   ``LICENSE``, ``LICENSE-text``, ``README.md``), including cross-file canonical DOI
   and concept-DOI binding across ``.zenodo.json``, ``CITATION.cff``, ``README.md``,
   and ``paper/references.bib``, plus exact polarity and headline-count bindings and
   superseded-DOI screening across metadata and ``paper/``.
5. Zero-exemption repository-wide hygiene scan using generic public guards (plus an
   optional external ``--denylist-file``): generic vendor/model tokens (plain-substring
   for unambiguous names, word-boundary for short English-adjacent words, all built from
   split literals), generic Windows/POSIX host-path patterns, LF-only (0 CR bytes), zero
   cache directories or stray binaries/TeX auxiliaries (including ``.log`` and ``.out``),
   full Wall-2 Section 1 check on ``src/``, pure-stdlib + ``-O`` AST checks across
   ``src/``, ``verification/``, and ``paper/*.py``, and fail-closed ``pdftotext`` +
   ``pdfinfo`` + SHA-256 scan of ``paper/paper.pdf`` (mandatory with ``--require-pdf``).
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Sequence

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for Release 26 verification"
    )

ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = ROOT / "src"
DATA_DIR = ROOT / "data"
VERIF_DIR = ROOT / "verification"
PAPER_DIR = ROOT / "paper"

SRC_SCRIPT = SRC_DIR / "verify_l5_crossroads_v2.py"
EXT_SCRIPT = SRC_DIR / "verify_l5_extensions.py"
FROZEN_JSON = DATA_DIR / "l5_crossroads_v2_verification.json"
EXT_FROZEN_JSON = DATA_DIR / "l5_extensions_verification.json"
MANIFEST_JSON = DATA_DIR / "data_manifest_sha256.json"
PAPER_PDF = PAPER_DIR / "paper.pdf"
PAPER_BIB = PAPER_DIR / "references.bib"

EXPECTED_FROZEN_BASELINE_BYTES = 6504
EXPECTED_FROZEN_BASELINE_SHA256 = (
    "ae88312467738a9552ac527e029d90915658fb9596c587b119829aa99b7b56ec"
)

# Non-circular pinned digest of paper/paper.pdf (kept outside data_manifest_sha256.json
# so Table 11 does not reference a manifest that hashes the compiled PDF).
EXPECTED_PAPER_PDF_SHA256 = (
    "8859ce3530cc4e40db6dc2bf3c31241a535bd0cdc7fe017d4b53e1226a39c283"
)

SUPERSEDED_R21_V100_ID = "2522" + "1840"

EXPECTED_ROOT_FILES: tuple[str, ...] = (
    ".gitattributes",
    ".gitignore",
    ".zenodo.json",
    "CITATION.cff",
    "LICENSE",
    "LICENSE-text",
    "README.md",
)
EXPECTED_SRC_FILES: tuple[str, ...] = (
    "verify_l5_crossroads_v2.py",
    "verify_l5_extensions.py",
)
EXPECTED_DATA_FILES: tuple[str, ...] = (
    "data_manifest_sha256.json",
    "l5_crossroads_v2_verification.json",
    "l5_extensions_verification.json",
)
EXPECTED_MANIFEST_FILES: tuple[str, ...] = (
    "data/l5_crossroads_v2_verification.json",
    "data/l5_extensions_verification.json",
    "src/verify_l5_crossroads_v2.py",
    "src/verify_l5_extensions.py",
)

FORBIDDEN_CACHE_DIRS = frozenset(
    {"__pycache__", ".pytest_cache", ".ruff_cache", "target", ".lake"}
)
BINARY_SKIP_EXTS = frozenset(
    {".pdf", ".png", ".jpg", ".jpeg", ".gif", ".gz", ".zip", ".olean", ".ilean", ".trace"}
)
FORBIDDEN_ARTIFACT_EXTS = frozenset(
    {
        ".pyc",
        ".pyo",
        ".exe",
        ".pdb",
        ".obj",
        ".dll",
        ".so",
        ".dylib",
        ".aux",
        ".bbl",
        ".blg",
        ".fdb_latexmk",
        ".fls",
        ".log",
        ".out",
        ".toc",
    }
)
FORBIDDEN_ARTIFACT_SUFFIXES = (".synctex.gz",)

FORBIDDEN_TIMING_KEYS = frozenset(
    {
        "elapsed",
        "elapsed_sec",
        "elapsed_ms",
        "duration",
        "duration_sec",
        "runtime",
        "timestamp",
        "time",
        "utc",
        "verified_utc",
        "generated_at",
        "created_at",
        "hostname",
        "host",
        "cwd",
    }
)

# Generic, non-private public guards (split-literal so this file never embeds restricted strings).
WALL2_CROSS_TOKENS: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("carr", "ier"),
        ("dual-", "rail"),
        ("edr", "oh"),
        ("we", "yl"),
        ("clif", "ford"),
        ("reed-", "muller"),
        ("reed--", "muller"),
        ("heisen", "berg"),
    )
)

# Generic drive-letter absolute path pattern (allows LaTeX thin-space `i:\,` by requiring
# a filename character immediately after the slash/backslash; skips URI schemes like `https://`).
FORBIDDEN_DRIVE_PATH_RE = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\](?=[A-Za-z0-9._~$-])")

GENERIC_HOST_TOKENS_BSLASH: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("d:", "\\etc"),
        ("c:", "\\users"),
        (".gem", "ini"),
    )
)
GENERIC_HOST_TOKENS_POSIX: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("/us", "ers/"),
        ("/ho", "me/"),
    )
)

# Plain case-insensitive substring matching for unambiguous vendor/model tokens.
FORBIDDEN_VENDOR_SUBSTRS: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("open", "ai"),
        ("anthro", "pic"),
        ("clau", "de"),
        ("chat", "g" + "pt"),
        ("cod", "ex"),
        ("gem", "ini"),
        ("deep", "mind"),
        ("deep", "seek"),
        ("cop", "ilot"),
        ("anti", "gravity"),
        ("qw", "en"),
        ("g", "pt"),
    )
)

# Word-boundary matching for short English-adjacent model names.
FORBIDDEN_VENDOR_WORD_RE = re.compile(
    r"(?<![A-Za-z])(?:"
    + "|".join(
        a + b
        for a, b in (
            ("op", "us"),
            ("son", "net"),
            ("hai", "ku"),
            ("as", "tra"),
            ("ba", "rd"),
            ("gr", "ok"),
            ("ll", "m"),
            ("lla", "ma"),
            ("mis", "tral"),
        )
    )
    + r")(?![A-Za-z])",
    re.IGNORECASE,
)

EXPECTED_RELATED_IDENTIFIERS: frozenset[tuple[str, str, str, str]] = frozenset(
    {
        ("10.5281/zenodo.25184326", "continues", "publication-workingpaper", "doi"),
        ("10.5281/zenodo.21887403", "references", "software", "doi"),
        ("10.5281/zenodo.22069704", "references", "software", "doi"),
        ("10.5281/zenodo.24722511", "references", "software", "doi"),
        ("10.5281/zenodo.24722581", "references", "software", "doi"),
        ("10.5281/zenodo.25030085", "references", "software", "doi"),
        ("10.5281/zenodo.25030131", "references", "software", "doi"),
        ("10.5281/zenodo.25030209", "references", "software", "doi"),
        ("10.5281/zenodo.25179277", "references", "software", "doi"),
        ("10.5281/zenodo.25179276", "references", "software", "doi"),
        ("10.5281/zenodo.25284190", "references", "software", "doi"),
        ("10.5281/zenodo.25221839", "references", "software", "doi"),
        ("10.5281/zenodo.25226088", "references", "software", "doi"),
        ("10.5281/zenodo.25265366", "references", "software", "doi"),
        ("10.5281/zenodo.25265560", "references", "software", "doi"),
        ("10.5281/zenodo.23373846", "references", "publication-preprint", "doi"),
        ("10.5281/zenodo.25046132", "references", "publication-preprint", "doi"),
        ("10.5281/zenodo.25182279", "references", "publication-preprint", "doi"),
        ("10.5281/zenodo.25182657", "references", "publication-preprint", "doi"),
        ("10.5281/zenodo.25220714", "references", "publication-preprint", "doi"),
        ("10.5281/zenodo.25284779", "references", "publication-preprint", "doi"),
        ("10.5281/zenodo.25284778", "references", "publication-preprint", "doi"),
        ("10.5281/zenodo.25284657", "references", "software", "doi"),
        ("10.5281/zenodo.22070763", "references", "software", "doi"),
    }
)

# Canonical 20-work (24-DOI) table binding CITATION.cff, README.md, .zenodo.json, and references.bib.
# Tuple fields:
#   (bib_key, cff_title, readme_label, primary_doi, paired_concept_doi_or_None, bib_note_zenodo_dois)
CANONICAL_WORKS: tuple[tuple[str, str, str, str, str | None, tuple[str, ...]], ...] = (
    (
        "Yang2026Bridge",
        "Structural Bridges Between Four-Valued Lattice Circuits, Weighted Poset Odometers, and Exact Tree-Kernel Streaming",
        "**Joint Bridge Note (continued by this release):**",
        "10.5281/zenodo.25184326",
        None,
        ("10.5281/zenodo.25184325",),
    ),
    (
        "Yang2026R13",
        "Clone Counting on Flat Carriers: Corrections and the Per-Signature Theory",
        "`R-#13`",
        "10.5281/zenodo.21887403",
        None,
        (),
    ),
    (
        "Yang2026R14",
        "The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers",
        "`R-#14`",
        "10.5281/zenodo.22069704",
        None,
        (),
    ),
    (
        "Yang2026R15",
        "From the Twisted Carry Defect to the Weyl-Clifford Operator Atlas: Central-Extension Realization, F4 Graeco-Latin Interleaving, and Epistemic Dual-Rail Holography",
        "`R-#15`",
        "10.5281/zenodo.24722511",
        None,
        (),
    ),
    (
        "Yang2026R16",
        "Native Phase-Polynomial Execution, Optimal Deep Boundary Identification, and the Single-Hadamard Mixing Dichotomy on the Flat Weyl Operator Chart",
        "`R-#16`",
        "10.5281/zenodo.24722581",
        None,
        (),
    ),
    (
        "Yang2026R17",
        "Multi-Seam Weyl-Chart Minimax Complexity, Symplectic Bruhat Stratification, and Tied-Library Nonlocal Gauge Collapse",
        "`R-#17`",
        "10.5281/zenodo.25030085",
        None,
        (),
    ),
    (
        "Yang2026R18",
        "Epistemic Dual-Rail Holographic Space Programming for Degree-Growing Hierarchical Circuits: Mixed-Difference LCA Recovery and Noisy Physical Sample Complexity",
        "`R-#18`",
        "10.5281/zenodo.25030131",
        None,
        (),
    ),
    (
        "Yang2026R19",
        "Odd-Prime Heisenberg-Weyl Operator Atlases, Multi-Evidence s-Rail Holography, and Covering-Free Self-Addressing Demodulation",
        "`R-#19`",
        "10.5281/zenodo.25030209",
        None,
        (),
    ),
    (
        "Yang2026R20",
        "All-Strata Assembly on Odd Flat Carriers: Direct Constant-Free Normal Forms, Covering-Graph Counts, and the Diffuse Ratio",
        "`R-#20` `v1.0.0`",
        "10.5281/zenodo.25179277",
        "10.5281/zenodo.25179276",
        ("10.5281/zenodo.25179276",),
    ),
    (
        "Yang2026R21",
        "Non-Integrality of Odd Flat Carrier Cover Ratios: Exact Arity Closures, Quotient-Modulus Certificates, and Proth-Prime Shift Families (Release 21)",
        "`R-#21` `v1.0.1`",
        "10.5281/zenodo.25284190",
        "10.5281/zenodo.25221839",
        ("10.5281/zenodo.25221839",),
    ),
    (
        "Yang2026R22",
        "ycmath/gapb-adaptivity-price: Two-Gate Adaptivity Surcharge and Dual Resource Loci of Contradiction",
        "`R-#22`",
        "10.5281/zenodo.25226088",
        None,
        (),
    ),
    (
        "Yang2026R23",
        "Cubic Weyl-Chart Compilation and Collision Defect in Dual-Rail Operator Holography",
        "`R-#23`",
        "10.5281/zenodo.25265366",
        None,
        (),
    ),
    (
        "Yang2026R24",
        "Exact Clone Counting on Odd Flat Carriers and the Covering One-Hot Law",
        "`R-#24`",
        "10.5281/zenodo.25265560",
        None,
        (),
    ),
    (
        "Yang2026Macaulay",
        "A Macaulay-Type Lower Bound for Nested Multichains and Lecture Hall Polytopes",
        "Nested multichains",
        "10.5281/zenodo.23373846",
        None,
        ("10.5281/zenodo.23373845",),
    ),
    (
        "Yang2026Corrigendum",
        "Corrigendum to A Macaulay-Type Lower Bound for Nested Multichains and Lecture Hall Polytopes",
        "Corrigendum",
        "10.5281/zenodo.25046132",
        None,
        ("10.5281/zenodo.23373846",),
    ),
    (
        "Yang2026CBS4",
        "Tail-Dominated Trees, Threshold Growth, and Extremal Shadow Bounds",
        "`CBS-4`",
        "10.5281/zenodo.25182279",
        None,
        ("10.5281/zenodo.25182278",),
    ),
    (
        "Yang2026CBS5",
        "Artinian Hyperplane Restriction, Box Minimization, and Characteristic Thresholds",
        "`CBS-5`",
        "10.5281/zenodo.25182657",
        None,
        ("10.5281/zenodo.25182656",),
    ),
    (
        "Yang2026CBS7",
        "Sharp Excess Constants, Exact Linear Cutoffs, and Boundary Laws for Nested Multichain Systems",
        "`CBS-7`",
        "10.5281/zenodo.25220714",
        None,
        ("10.5281/zenodo.25220713",),
    ),
    (
        "Yang2026CBS8",
        "Slope Spectra, Higher-Dimensional Second-Order Excess, and Mixed-Word Laws for Nested Multichain Systems",
        "`CBS-8` `v1.0.0`",
        "10.5281/zenodo.25284779",
        "10.5281/zenodo.25284778",
        ("10.5281/zenodo.25284778",),
    ),
    (
        "Yang2026LeanV15",
        "ycmath/cbs-lean: v1.5.0 -- Exact slope/intercept structure theory and mixed-word equivalence",
        "`cbs-lean` `v1.5.0`",
        "10.5281/zenodo.25284657",
        "10.5281/zenodo.22070763",
        ("10.5281/zenodo.22070763",),
    ),
)

ZENODO_DOI_RE = re.compile(r"10\.5281/zenodo\.\d+")

EXPECTED_ZENODO_WALL1 = (
    "strictly distinguishing three 2-adic objects: "
    "(1) the CBS2 Kummer 2-adic valuation, "
    "(2) Haruna's external CSS-code Bockstein obstruction, distinguished from carrier "
    "connecting maps in Release 10, and "
    "(3) the carrier's internal split-positive 2-adic tower delta_m(e_m) = eta in Release 12"
)
EXPECTED_ZENODO_LEAN_DESC = (
    "None of the new crossroad theorems is machine-checked in Lean 4 yet "
    "(pending Lean 4 formalization)."
)
EXPECTED_ZENODO_LEAN_NOTES = (
    "none of the new crossroad theorems is machine-checked in Lean 4 yet "
    "(pending Lean 4 formalization)."
)
EXPECTED_ZENODO_COUNTS = (
    "199,808 C1 compressed-guard evaluations, 31,419 C2 connecting-cocycle checks "
    "(29,004 exhaustive + 2,415 structured-sample), 406 C4 width vectors, "
    "137,277 C4 integer coboundary pairs, 1,024 semimodule axiom checks, "
    "and 11,163 and 2,867 Galois adjunction checks in the baseline suite, plus "
    "348 C4+ width vectors (928,139 ordered pairs, 597,152 additive), "
    "889 exhaustive C2+ classes constructed (7,017 exhaustive + 283,002 structured-sample pair checks), "
    "205,735 C1(iv)+ optimal-guard R^n evaluations (61 exact set-cover checks), "
    "5/41/1,241 A3+ binary triples, and 417,199 B2 q = 3 subspaces (24,307 chain positions) "
    "in the companion extension suite."
)
EXPECTED_README_LEAN = "None of the new crossroad theorems is machine-checked in Lean 4 yet."
EXPECTED_README_WALL1 = (
    "Three 2-adic objects are kept strictly distinct: "
    "(1) the `CBS2` Kummer 2-adic valuation (`v_2 binom(k + L - 1, L)`), "
    "(2) Haruna's external CSS-code Bockstein obstruction (distinguished from carrier "
    "connecting maps in `R-#10`), and "
    "(3) the carrier's internal split-positive 2-adic tower (`delta_m(e_m) = eta` in `R-#12`)."
)


def _require(cond: bool, msg: str = "Verification check failed") -> None:
    """Enforce a mandatory invariant regardless of optimization flags."""
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strict_json_loads(path: Path) -> Any:
    """Parse JSON strictly, rejecting NaN/Infinity constants."""

    def _bad_const(val: str) -> Any:
        raise RuntimeError(f"Non-finite JSON constant {val!r} in {path.name}")

    return json.loads(path.read_text(encoding="utf-8"), parse_constant=_bad_const)


def load_denylist_file(path: Path) -> tuple[str, ...]:
    """Load newline-separated lowercase substrings from an optional external denylist file."""
    _require(path.is_file(), f"Denylist file does not exist: {path}")
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    tokens: list[str] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        tokens.append(stripped.lower())
    return tuple(tokens)


def _check_no_timing_keys(obj: Any, path_prefix: str = "") -> None:
    """Recursively reject non-deterministic timing/timestamp/host keys in emitted JSON."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            kl = str(k).lower()
            full = f"{path_prefix}.{k}" if path_prefix else str(k)
            _require(
                kl not in FORBIDDEN_TIMING_KEYS,
                f"Non-deterministic timing/host key {full!r} found in emitted JSON",
            )
            _check_no_timing_keys(v, full)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _check_no_timing_keys(item, f"{path_prefix}[{idx}]")


def scan_text_for_forbidden_tokens(
    label: str,
    text: str,
    *,
    extra_denylist: Sequence[str] = (),
) -> None:
    """Scan text for generic vendor/model tokens, generic host paths, and optional denylist."""
    low = text.lower()
    for tok in FORBIDDEN_VENDOR_SUBSTRS:
        if tok in low:
            raise RuntimeError(f"Disallowed vendor/model substring {tok!r} in {label}")
    m_word = FORBIDDEN_VENDOR_WORD_RE.search(text)
    if m_word is not None:
        raise RuntimeError(f"Disallowed vendor/model token {m_word.group(0)!r} in {label}")
    m_drv = FORBIDDEN_DRIVE_PATH_RE.search(text)
    if m_drv is not None:
        raise RuntimeError(f"Drive-letter host path {m_drv.group(0)!r} in {label}")
    low_bslash = low.replace("/", "\\")
    for tok in GENERIC_HOST_TOKENS_BSLASH:
        if tok in low_bslash:
            raise RuntimeError(f"Host-path token {tok!r} in {label}")
    low_posix = low.replace("\\", "/")
    for tok in GENERIC_HOST_TOKENS_POSIX:
        if tok in low_posix:
            raise RuntimeError(f"POSIX host-path token {tok!r} in {label}")
    for tok in extra_denylist:
        tl = tok.lower()
        if tl and (tl in low or tl in low_bslash or tl in low_posix):
            raise RuntimeError(f"External denylist token {tok!r} matched in {label}")


def check_wall2_section1(src_text: str, label: str = "src script") -> None:
    """Enforce full Wall-2 cross-domain exclusion inside Section 1 of a verification script."""
    _require(
        "# SECTION 1:" in src_text and "# SECTION 2:" in src_text,
        f"Missing Section 1/2 markers in {label}",
    )
    i1 = src_text.index("# SECTION 1:")
    i2 = src_text.index("# SECTION 2:")
    _require(i1 < i2, f"Inverted Section 1/2 markers in {label}")
    s1_low = src_text[i1:i2].lower()
    for tok in WALL2_CROSS_TOKENS:
        _require(
            tok not in s1_low,
            f"Wall-2 violation: cross-domain token {tok!r} inside Section 1 of {label}",
        )


def check_python_ast_hygiene(
    py_path: Path,
    *,
    allowed_local: set[str] | None = None,
    forbid_src_imports: bool = False,
    require_debug_guard: bool = False,
) -> None:
    """Verify pure-stdlib imports, optional zero-src isolation, and optional -O guard."""
    src_txt = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src_txt, filename=py_path.name)
    stdlib_names = set(getattr(sys, "stdlib_module_names", set()))
    allowed = stdlib_names | (allowed_local or set())
    forbidden_local = (
        {"src", "verify_l5_crossroads_v2", "verify_l5_extensions"} if forbid_src_imports else set()
    )

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                _require(
                    top not in forbidden_local,
                    f"Forbidden src import {alias.name!r} in {py_path.name}",
                )
                _require(top in allowed, f"Non-stdlib import {alias.name!r} in {py_path.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.level > 0:
                raise RuntimeError(f"Relative import not permitted in {py_path.name}")
            if node.module:
                top = node.module.split(".")[0]
                _require(
                    top not in forbidden_local,
                    f"Forbidden src import {node.module!r} in {py_path.name}",
                )
                _require(top in allowed, f"Non-stdlib import {node.module!r} in {py_path.name}")

    if require_debug_guard:
        has_guard = False
        for node in tree.body:
            if (
                isinstance(node, ast.If)
                and isinstance(node.test, ast.UnaryOp)
                and isinstance(node.test.op, ast.Not)
                and isinstance(node.test.operand, ast.Name)
                and node.test.operand.id == "__debug__"
                and any(isinstance(stmt, ast.Raise) for stmt in node.body)
            ):
                has_guard = True
                break
        _require(has_guard, f"Missing `if not __debug__: raise ...` guard in {py_path.name}")


# ---------------------------------------------------------------------------
# 1. Manifest & Directory Layout Verification
# ---------------------------------------------------------------------------


def verify_manifest() -> dict[str, Any]:
    """Verify data/data_manifest_sha256.json and exact src/data directory layouts."""
    _require(SRC_DIR.is_dir(), "Missing src/ directory")
    _require(DATA_DIR.is_dir(), "Missing data/ directory")
    actual_src = tuple(sorted(p.name for p in SRC_DIR.iterdir()))
    actual_data = tuple(sorted(p.name for p in DATA_DIR.iterdir()))
    _require(actual_src == EXPECTED_SRC_FILES, f"Unexpected src/ files: {actual_src}")
    _require(actual_data == EXPECTED_DATA_FILES, f"Unexpected data/ files: {actual_data}")

    raw_manifest = MANIFEST_JSON.read_bytes()
    _require(b"\r" not in raw_manifest, "CR byte(s) in data/data_manifest_sha256.json")
    manifest = strict_json_loads(MANIFEST_JSON)

    _require(manifest.get("schema_version") == "1.0", "Unexpected manifest schema_version")
    _require(manifest.get("release") == "carrier-cbs-crossroads", "Unexpected manifest release")
    _require(manifest.get("companion_release") == 26, "Unexpected manifest companion_release")
    _require(manifest.get("version") == "1.0.0", "Unexpected manifest version")
    _require(manifest.get("publication_date") == "2026-12-16", "Unexpected publication_date")
    author = manifest.get("author", {})
    _require(author.get("name") == "Won Chul Yang", "Unexpected manifest author name")
    _require(author.get("email") == "wcy0969@gmail.com", "Unexpected manifest author email")
    _require(author.get("orcid") == "0009-0004-6447-2688", "Unexpected manifest author ORCID")

    files = manifest.get("files")
    _require(isinstance(files, list), "Manifest 'files' must be a list")
    _require(manifest.get("file_count") == len(EXPECTED_MANIFEST_FILES), "Manifest file_count mismatch")
    listed = tuple(str(entry["file"]) for entry in files)
    _require(
        listed == EXPECTED_MANIFEST_FILES,
        f"Manifest files mismatch: {listed} != {EXPECTED_MANIFEST_FILES}",
    )

    pinned: dict[str, str] = {}
    total_bytes = 0
    for entry in files:
        rel = entry["file"]
        fp = ROOT / rel
        _require(fp.is_file(), f"Missing manifest file: {rel}")
        raw = fp.read_bytes()
        _require(b"\r" not in raw, f"CR byte(s) in {rel}")
        _require(entry.get("lf_only") is True, f"Manifest lf_only not True for {rel}")
        _require(len(raw) == entry["bytes"], f"Byte size mismatch for {rel}")
        digest = sha256_bytes(raw)
        _require(digest == entry["sha256"], f"SHA-256 mismatch for {rel}")
        pinned[rel] = digest
        total_bytes += len(raw)

    _require(total_bytes == manifest.get("total_bytes"), "Manifest total_bytes mismatch")
    base_raw = FROZEN_JSON.read_bytes()
    _require(
        len(base_raw) == EXPECTED_FROZEN_BASELINE_BYTES
        and sha256_bytes(base_raw) == EXPECTED_FROZEN_BASELINE_SHA256,
        "Frozen baseline data/l5_crossroads_v2_verification.json drifted from immutable digest",
    )
    return {
        "files_verified": len(files),
        "total_bytes": total_bytes,
        "manifest_bytes": len(raw_manifest),
        "manifest_sha256": sha256_bytes(raw_manifest),
        "pinned_bytes": {str(e["file"]): int(e["bytes"]) for e in files},
        "pinned_sha256": pinned,
    }


# ---------------------------------------------------------------------------
# 2. Live Clean-Host Replay Verification
# ---------------------------------------------------------------------------


def _replay_one_script(script_path: Path, frozen_path: Path, tmp_name: str, label: str) -> str:
    """Replay one verification script into a temp dir and confirm exact byte equality."""
    frozen_before = frozen_path.read_bytes()
    frozen_sha = sha256_bytes(frozen_before)
    frozen_obj = strict_json_loads(frozen_path)
    _check_no_timing_keys(frozen_obj)
    scan_text_for_forbidden_tokens(label, frozen_before.decode("utf-8"))

    with tempfile.TemporaryDirectory(prefix="r26_replay_") as tmp_str:
        tmp_dir = Path(tmp_str)
        tmp_out = tmp_dir / tmp_name
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(script_path), "--out", str(tmp_out)],
            cwd=str(tmp_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        _require(
            proc.returncode == 0,
            f"Replay of {script_path.name} failed (exit {proc.returncode}):\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        _require(tmp_out.is_file(), f"Replay of {script_path.name} did not produce output JSON file")
        replayed_bytes = tmp_out.read_bytes()
        _require(b"\r" not in replayed_bytes, f"CR byte(s) in replayed JSON from {script_path.name}")
        replayed_text = replayed_bytes.decode("utf-8")
        scan_text_for_forbidden_tokens(f"replayed {label}", replayed_text)
        replayed_obj = strict_json_loads(tmp_out)
        _check_no_timing_keys(replayed_obj)
        _require(replayed_obj == frozen_obj, f"Replayed JSON payload differs from {label}")
        _require(replayed_bytes == frozen_before, f"Replayed JSON bytes differ from {label}")

    _require(not tmp_out.exists(), f"Temporary replay output {tmp_name} was not deleted")
    frozen_after = frozen_path.read_bytes()
    _require(frozen_after == frozen_before, f"{label} was modified during replay")
    return frozen_sha


def verify_live_replay() -> dict[str, Any]:
    """Replay both baseline and extension verification scripts and check exact byte equality."""
    base_sha = _replay_one_script(
        SRC_SCRIPT,
        FROZEN_JSON,
        "l5_crossroads_v2_replay.json",
        "data/l5_crossroads_v2_verification.json",
    )
    _require(
        base_sha == EXPECTED_FROZEN_BASELINE_SHA256,
        f"Baseline frozen JSON digest mismatch: {base_sha} != {EXPECTED_FROZEN_BASELINE_SHA256}",
    )
    ext_sha = _replay_one_script(
        EXT_SCRIPT,
        EXT_FROZEN_JSON,
        "l5_extensions_replay.json",
        "data/l5_extensions_verification.json",
    )
    return {
        "replay_exit_code": 0,
        "byte_identical": True,
        "json_equal": True,
        "timing_keys": 0,
        "temp_cleaned": True,
        "frozen_json_sha256": base_sha,
        "extensions_byte_identical": True,
        "extensions_json_sha256": ext_sha,
    }


# ---------------------------------------------------------------------------
# 3. Independent Headline Counts & Arithmetic Cross-Checks
# ---------------------------------------------------------------------------


def _stirling2_ie(m: int, b: int) -> int:
    """Exact Stirling number S(m, b) via inclusion-exclusion (independent of src/)."""
    if m == 0 and b == 0:
        return 1
    if m <= 0 or b <= 0 or b > m:
        return 0
    total = 0
    for j in range(b + 1):
        term = math.comb(b, j) * (j**m)
        total += -term if (b - j) % 2 else term
    fact_b = math.factorial(b)
    _require(total % fact_b == 0, "Stirling divisibility invariant failed")
    return total // fact_b


def _r_km(k: int, m: int) -> int:
    return sum(_stirling2_ie(m, b) << (m - b) for b in range(1, min(k, m) + 1))


def _a_km(k: int, m: int) -> int:
    _require(0 <= m <= 8, f"Refusing big-int A(k, m) for m={m} >= 9")
    out = 1
    for b in range(1, min(k, m) + 1):
        out *= (2 * b + 1) ** (_stirling2_ie(m, b) << (m - b))
    return out


def _gaussian_binom_f2(n: int, k: int) -> int:
    """Exact Gaussian binomial coefficient [n choose k]_2."""
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (i + 1)) - 1
    _require(num % den == 0, "Gaussian binomial divisibility invariant failed")
    return num // den


def verify_extensions_headline_counts() -> dict[str, Any]:
    """Independently verify data/l5_extensions_verification.json counts and structure."""
    ext = strict_json_loads(EXT_FROZEN_JSON)
    _check_no_timing_keys(ext)
    _require(ext.get("version") == "extensions-v1", f"Unexpected extensions version: {ext.get('version')!r}")
    _require(
        set(ext.keys()) == {"version", "section_1_pure_cbs", "section_2_cross_domain"},
        f"Unexpected extensions top-level keys: {sorted(ext.keys())}",
    )

    s1 = ext["section_1_pure_cbs"]
    c4p = s1["C4_plus_variable_width"]
    extras = (
        (2, 3, 2, 3, 2),
        (2, 6, 12),
        (3, 1, 2, 4, 1, 5),
        (2, 4, 1, 3, 9),
        (1, 1, 2, 1, 1),
        (5,),
        (2, 5, 3),
        (6, 4, 2),
    )
    all_vecs = [v for ln in (1, 2, 3, 4) for v in itertools.product((1, 2, 3, 4), repeat=ln)] + list(extras)
    _require(len(all_vecs) == 348, "C4+ vector list size mismatch")
    bdiv = 0
    tot_pairs = 0
    tot_add = 0
    for vec in all_vecs:
        if all(vec[i + 1] == 1 or vec[i + 1] % vec[i] == 0 for i in range(len(vec) - 1)):
            bdiv += 1
        gsz = math.prod(vec)
        pairs = gsz * gsz
        tot_pairs += pairs
        p_num = 1
        p_den = 1
        for i in range(len(vec) - 1):
            if vec[i + 1] > 1:
                qi = vec[i] // math.gcd(vec[i], vec[i + 1])
                p_num *= qi + 1
                p_den *= 2 * qi
        _require((pairs * p_num) % p_den == 0, f"C4+ probability integrality failed at {vec}")
        tot_add += (pairs * p_num) // p_den
    _require(c4p["width_vectors_tested"] == 348 and c4p["len_le4_max4_count"] == 340, "C4+ counts mismatch")
    _require(c4p["extra_mixed_vectors"] == [list(v) for v in extras], "C4+ extra vectors mismatch")
    _require(c4p["block_divisible_count"] == bdiv == 144, "C4+ block_divisible_count mismatch")
    _require(c4p["non_block_divisible_count"] == 348 - bdiv == 204, "C4+ non_block_divisible_count mismatch")
    _require(c4p["total_ordered_pairs"] == tot_pairs == 928139, "C4+ total_ordered_pairs mismatch")
    _require(c4p["total_additive_pairs"] == tot_add == 597152, "C4+ total_additive_pairs mismatch")
    _require(c4p["two_block_2_6_12_1_3_9_elements_checked"] == 2 * 6 * 12 * 1 * 3 * 9 == 3888, "C4+ 2-block count mismatch")
    _require(c4p["two_block_2_6_12_1_3_9_max_h_K"] == 1, "C4+ 2-block max_h_K mismatch")
    _require(c4p["negative_K23_naive_cocycle_sides"] == [1, 0], "C4+ K=(2,3) negative witness mismatch")
    _require(c4p["negative_K232_delta_tuple"] == [4, 2, 0, 2], "C4+ K=(2,3,2) negative witness mismatch")
    _require(
        c4p["nondivisible_transition_checks"] == 166 and c4p["divisible_transition_checks"] == 30,
        "C4+ transition check counts mismatch",
    )

    b1p = s1["B1_i_plus_uniform_fibers"]
    _require(b1p["degree_range"] == [3, 25] and b1p["degrees_checked"] == 23, "B1(i)+ range mismatch")
    _require(b1p["fiber_sizes_pattern_verified"] is True, "B1(i)+ fiber pattern failed")
    _require(b1p["endpoint_identity_checks"] == 9 * 9 == 81, "B1(i)+ endpoint checks mismatch")

    s2 = ext["section_2_cross_domain"]
    c2p = s2["C2_plus_mixed_class_rank"]
    exp_c2p_by_pair = {
        f"p={p},N={n}": p ** (math.comb(n, 2) + n) for p, n in ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2))
    }
    _require(c2p["exhaustive_counts_by_pair"] == exp_c2p_by_pair, "C2+ counts by pair mismatch")
    _require(c2p["exhaustive_classes_constructed"] == sum(exp_c2p_by_pair.values()) == 889, "C2+ total classes mismatch")
    exp_exh_pairs = 3 * (3 * (3**2) + 27 * (9**2) + 5 * (5**2))
    _require(c2p["exhaustive_group_pair_checks"] == exp_exh_pairs == 7017, "C2+ exhaustive pair checks mismatch")
    _require(c2p["structured_sample_pair_checks"] == 283002, "C2+ sampled pair checks mismatch")
    _require(c2p["representative_34_53_classes"] == 13 and c2p["representative_34_53_pair_checks"] == 12135, "C2+ rep mismatch")
    _require(c2p["p3_N4_nondegenerate_skew_count"] == 468, "C2+ (3,4) nondeg skew mismatch")
    _require(c2p["p3_N4_nondegenerate_saving_classes"] == 468 * (3**4 - 1) == 37440, "C2+ (3,4) saving mismatch")
    _require(
        c2p["r0_N2_realizable_counts"]
        == {"p=3,m=1": [25, 27], "p=3,m=2": [9, 27], "p=3,m=3": [9, 27], "p=5,m=1": [121, 125], "p=5,m=2": [25, 125]},
        "C2+ r=0 counts mismatch",
    )
    _require(c2p["r0_N2_generator_lift_combos"] == 3 * (3**4) + 2 * (5**4) == 1493, "C2+ r=0 combos mismatch")
    _require(c2p["r1_p3_N2_general_combos"] == {"m=1": 12393, "m=2": 24057}, "C2+ r=1 combos mismatch")

    c1p = s2["C1_iv_plus_optimal_guard"]
    exp_kn = ((1, 2), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (3, 4))
    exp_orbs = sum(sum(math.comb(n, m) * _r_km(k, m) for m in range(1, n)) for k, n in exp_kn)
    exp_ev = sum(
        sum(math.comb(n, m) * _r_km(k, m) for m in range(1, n)) * ((2 * k + 1) ** n) for k, n in exp_kn
    )
    _require(c1p["kn_pairs_checked"] == 8, "C1(iv)+ kn_pairs_checked mismatch")
    _require(c1p["total_orbits"] == exp_orbs == 197, "C1(iv)+ total_orbits mismatch")
    _require(c1p["total_rn_evals"] == exp_ev == 205735, "C1(iv)+ total_rn_evals mismatch")
    _require(c1p["total_bot_evals"] == 197, "C1(iv)+ total_bot_evals mismatch")
    _require(c1p["set_cover_targets_checked"] == 61, "C1(iv)+ set_cover_targets_checked mismatch")

    a3p = s2["A3_plus_endomorphism_semiring"]
    exp_triples = {
        f"s={s}": sum(math.comb(s, r) * (((1 << s) - 1) ** r) * (1 + (1 << (s - r))) for r in range(s + 1))
        for s in (1, 2, 3)
    }
    _require(exp_triples == {"s=1": 5, "s=2": 41, "s=3": 1241}, "A3+ formula check failed")
    _require(a3p["binary_triple_counts"] == exp_triples, "A3+ binary_triple_counts mismatch")
    _require(a3p["pair_checks_by_s"] == {"s=1": 25, "s=2": 1681, "s=3": 9928}, "A3+ pair_checks mismatch")
    _require(a3p["assoc_dist_triple_checks"] == 5**3 + 14**3 + 8**3 == 3381, "A3+ assoc_dist mismatch")
    _require(a3p["positive_monomial_conjugation_verified"] is True, "A3+ conjugation failed")
    _require(a3p["m2_boolean_assignments_tested"] == 16 and a3p["m2_valid_boolean_characters"] == 0, "A3+ M2 mismatch")
    _require(a3p["bxm2_obstruction_cases_verified"] == 3, "A3+ B x M2 mismatch")
    _require(a3p["sn_admissible_dimensions_s1_to_6"] == {"n=2": [2, 4, 6], "n=3": [3, 6]}, "A3+ S_n mismatch")

    b2 = s2["B2_maximal_adjunction_subsystem"]
    sub = b2["subspace_enumeration"]
    for q in (1, 2, 3):
        n_dim = 1 << q
        tot_sub = sum(_gaussian_binom_f2(n_dim, k) for k in range(n_dim + 1))
        _require(
            sub[f"q={q}"] == {"total": tot_sub, "surviving_flag": q + 2, "rejected_off_flag": tot_sub - (q + 2)},
            f"B2 subspace count mismatch at q={q}",
        )
    exp_chain = sum(math.comb(q + d, d) + 1 for d in range(2, 9) for q in range(1, 8))
    _require(b2["band_height_D_range"] == [2, 8] and b2["band_height_q_range"] == [1, 7], "B2 range mismatch")
    _require(b2["chain_positions_checked"] == exp_chain == 24307, "B2 chain positions mismatch")

    return {
        "c4p_width_vectors": 348,
        "c4p_total_pairs": 928139,
        "c4p_additive_pairs": 597152,
        "b1p_degrees": 23,
        "c2p_exhaustive_classes": 889,
        "c2p_exhaustive_pair_checks": 7017,
        "c2p_sampled_pair_checks": 283002,
        "c1p_orbits": 197,
        "c1p_rn_evals": 205735,
        "c1p_set_cover_targets": 61,
        "a3p_s3_triples": 1241,
        "b2_q3_subspaces": 417199,
        "b2_chain_positions": 24307,
    }


def verify_headline_counts() -> dict[str, Any]:
    """Independently verify headline counts and exact identities against frozen JSON."""
    data = strict_json_loads(FROZEN_JSON)
    _require(data.get("version") == "v2", f"Unexpected JSON version: {data.get('version')!r}")
    _require(
        set(data.keys()) == {"version", "crossroad_A", "crossroad_B", "crossroad_C"},
        f"Unexpected top-level JSON keys: {sorted(data.keys())}",
    )

    # --- Crossroad A ---
    ca = data["crossroad_A"]
    _require(ca["A1_1_exact_fraction_including_root_and_rho0"].startswith("PASS"), "A1.1 failed")
    a12 = ca["A1_2_maslov_analytic_bound"]
    _require(a12["analytic_bound_checks"] == 3 * 13 == 39, "A1.2 check count mismatch")
    _require(a12["errors"] == {"10": 0.005126, "40": 0.0, "90": 0.0}, "A1.2 errors mismatch")
    a13 = ca["A1_3_observable_lca_criterion"]
    _require(a13["witTree3_signed_obstruction"] == [1, 0], "A1.3 witTree3 mismatch")
    _require(a13["negative_root_monotone_ok"] is True, "A1.3 negative_root failed")
    _require(a13["leaf_only_domain_qualification_verified"] is True, "A1.3 leaf_only failed")
    _require(ca["A1_4_product_semiring_R_ge0_sq"].startswith("PASS"), "A1.4 failed")

    a2 = ca["A2_prime_unconditional_and_streaming"]
    _require(a2["semimodule_axiom_checks_s1_to_4"] == 4 * 2 * 4 * 4 * (4 + 4) == 1024, "A2' count mismatch")
    _require(a2["alt_zero_independence_checks"] == 1024, "A2' alt_zero count mismatch")
    _require(a2["cancel_amp_nonzero_rows"] == {"2/5": 11, "1": 9}, "A2' CancelAmp rows mismatch")
    _require(a2["lambda0_balanced_conflict_K33_verified"] is True, "A2' K(3,3) failed")

    a3 = ca["A3_repaired_and_horner_lift"]
    _require(a3["raw_scaling_all_a_witnesses"] == 4, "A3 raw witnesses mismatch")
    _require(a3["non_faithful_R_ge0_x_Z_checks"] == 4 * 5 * (5 + 4) == 180, "A3 non-faithful mismatch")
    _require(a3["universal_A1_inequality_checks"] == 7 * 7 == 49, "A3 inequality checks mismatch")
    horner = a3["horner_subtree_exclusion"]
    _require(set(horner.keys()) == {"2", "3/2", "1", "2/5"}, "A3 Horner rho keys mismatch")
    for rho_key, msg in horner.items():
        _require(msg == "PASS (14/14 exact Fraction rows)", f"A3 Horner failed at rho={rho_key}")

    a4 = ca["A4_tree_separation_repaired"]
    _require(a4["T42_weak_ultrametric_strict_vs_equilateral"] == [24, 32], "A4 T42 triples mismatch")
    _require(24 + 32 == math.comb(8, 3), "A4 C(8,3) identity failed")
    _require(a4["T42_depth3_ext_outside_N3"] is True, "A4 T42 depth-3 failed")
    _require(a4["P3_3node_weights_equal_4x0"] == [[1, 2, 1], [2, 1, 1]], "A4 P3 weights mismatch")
    _require(a4["P3_in_TD3_G3_N3"] is True, "A4 P3 membership failed")
    _require(a4["B3_B4_in_G_minus_TD"] is True, "A4 B3/B4 failed")

    # --- Crossroad B ---
    cb = data["crossroad_B"]
    b0 = cb["B0_galois_and_unitriangular"]
    _require(b0["Phi_L_adjunction_checks"] == 3 * 61 * 61 == 11163, "B0 Phi-|L count mismatch")
    _require(b0["P_J_adjunction_checks"] == 2867, "B0 P-|J count mismatch")
    _require(b0["P_D_1Lipschitz_monotone_checks"] == 3 * 100 == 300, "B0 Lipschitz mismatch")
    _require(b0["RM_D_U_adjunction_q3_verified"] is True, "B0 RM adjunction failed")
    _require(b0["ext_g_lower_unitriangular_matrix_checks"] == 3 + 4 + 5 == 12, "B0 matrix count mismatch")
    _require(
        b0["ext_g_mod2_orders_gt2"] == {"D=3,g=1": 8, "D=4,g=1": 8, "D=5,g=1": 8},
        "B0 mod-2 orders mismatch",
    )
    _require(b0["RM_dim_boundary_exceptions_verified"] is True, "B0 RM boundary exceptions failed")

    b1 = cb["B1_scoped_pillars"]
    _require(b1["P3_1_to_10"] == [0, 1, 1, 1, 2, 3, 3, 4, 4, 4], "B1 P3 values mismatch")
    _require(
        b1["P3_nonuniform_fibers_B3_3"] == {"2": [5], "3": [6, 7], "4": [8, 9, 10]},
        "B1 P3 fibers mismatch",
    )
    _require(b1["r16_singular_GG_fiber_sizes"] == {"0": 6, "1": 2}, "B1 GG fibers mismatch")
    achievable = {0}
    for ell in range(1, 9):
        tri = ell * (ell + 1) // 2
        achievable |= {s + tri for s in achievable}
    expected_holes = sorted(c for c in range(87) if c not in achievable)
    _require(expected_holes == [2, 5, 8, 12, 23, 33], "Independent six-hole check failed")
    _require(b1["six_holes_D3"] == expected_holes, "B1 six holes mismatch")
    _require(b1["interval_induction_m8_to_30_verified"] is True, "B1 induction failed")
    _require(b1["F3_dips"] == {"8_vs_9": [15, 14], "18_vs_19": [36, 34]}, "B1 F3 dips mismatch")
    _require(
        b1["D8_D9_D10_counts"] == {"D8": [46, 46, 52], "D9": [56, 55, 61], "D10": [71, 70, 77]},
        "B1 D8/D9/D10 counts mismatch",
    )

    # --- Crossroad C ---
    cc = data["crossroad_C"]
    c1 = cc["C1_graded_and_compressed_guards"]
    exp_orbits_n4 = {
        f"k={k}": sum(math.comb(4, m) * _r_km(k, m) for m in range(1, 4))
        for k in (1, 2, 3)
    }
    _require(exp_orbits_n4 == {"k=1": 32, "k=2": 62, "k=3": 66}, "Independent n=4 orbit count failed")
    _require(c1["orbit_counts_n4"] == exp_orbits_n4, "C1 orbit counts mismatch")
    exp_c1_evals = sum(exp_orbits_n4[f"k={k}"] * ((2 * k + 1) ** 4) for k in (1, 2, 3))
    _require(exp_c1_evals == 199808, "Independent C1 eval count failed")
    _require(c1["compressed_guard_n4_k1_to_3_evals"] == 199808, "C1 eval count mismatch")
    _require(c1["max_signature_gates_saved_n4"] == 1, "C1 max signature gates saved mismatch")

    gpp = c1["graded_partition_polynomials"]
    expected_graded = {
        (3, 1): (1215, 6, 18),
        (3, 2): (103275, 9, 30),
        (4, 1): (214587904185, 22, 64),
        (4, 2): (1808800020906942844390869140625, 49, 184),
    }
    _require(
        set(gpp.keys()) == {f"n={n},k={k}" for n, k in expected_graded},
        "C1 graded polynomial keys mismatch",
    )
    for (n, k), (exp_fiber, exp_deg, exp_z1) in expected_graded.items():
        ek = _a_km(k, n - 1)
        if n == 3:
            d_inact, d_act = 1, 1
        else:
            a2k = _a_km(k, 2)
            d_inact = (2 * a2k - 1) ** 3
            d_act = a2k**3
        calc_fiber = (ek ** (n - 1)) * (ek * d_inact + 2 * n * d_act)
        calc_deg = sum(math.comb(n, s) * _r_km(k, s) for s in range(n // 2 + 1, n))
        if n % 2 == 0:
            calc_deg += (math.comb(n, n // 2) // 2) * _r_km(k, n // 2)
        calc_z1 = sum(
            math.comb(n, m)
            * sum(2 * b * (_stirling2_ie(m, b) << (m - b)) for b in range(1, min(k, m) + 1))
            for m in range(1, n)
        )
        _require(calc_fiber == exp_fiber, f"Independent fiber mismatch at ({n},{k})")
        _require(calc_deg == exp_deg, f"Independent deg mismatch at ({n},{k})")
        _require(calc_z1 == exp_z1, f"Independent z1 mismatch at ({n},{k})")
        entry = gpp[f"n={n},k={k}"]
        _require(entry["Z_at_1_eq_fiber"] == exp_fiber, f"C1 fiber mismatch at ({n},{k})")
        _require(entry["deg_eq_max_slots"] == exp_deg, f"C1 deg mismatch at ({n},{k})")
        _require(entry["z0"] == 1, f"C1 z0 mismatch at ({n},{k})")
        _require(entry["z1"] == exp_z1, f"C1 z1 mismatch at ({n},{k})")

    for k, exp_total, exp_act, exp_other, exp_nonstar in (
        (1, 4913, 729, 2136, 2048),
        (2, 704969, 91125, 273108, 340736),
    ):
        a2k = _a_km(k, 2)
        _require((2 * a2k - 1) ** 3 == exp_total, f"n=4 k={k} d_inact mismatch")
        _require(a2k**3 == exp_act, f"n=4 k={k} d_act mismatch")
        _require(math.comb(4, 3) * ((a2k - 1) ** 3) == exp_nonstar, f"n=4 k={k} d_nonstar mismatch")
        _require(exp_act + exp_other + exp_nonstar == exp_total, f"n=4 k={k} 3-way sum mismatch")

    _require(math.comb(4, 1) == 4 and _r_km(2, 2) * 4 == 12, "Independent EKR check failed")
    _require(c1["EKR_n5_s2_k2_blocks_vs_slots"] == [4, 12], "C1 EKR mismatch")

    # Wall 4A
    w4a = cc["Wall4A_coprimality_upgrade"]
    coprime_cnt = 0
    for n in range(3, 10):
        for k in range(1, 6):
            ek = _a_km(k, n - 1)
            mp = (ek + 2 * n) // math.gcd(ek, n)
            _require(mp % 2 == 1 and math.gcd(mp, n * ek) == 1, f"Wall 4A failed at ({n},{k})")
            coprime_cnt += 1
    _require(coprime_cnt == 35 and w4a["gcd_Mprime_nA_eq_1_pairs"] == 35, "Wall 4A count mismatch")
    _require(w4a["composite_base_b4_is_9_verified"] is True, "Wall 4A composite base 9 failed")

    # Crossroad C2
    c2 = cc["C2_repaired_and_sharpened"]
    _require(c2["unnormalized_pow_p_invariance_verified"] is True, "C2 pow_p invariance failed")
    _require(
        c2["p2_quadratic_polarization_and_rank1_lift_verified"] is True,
        "C2 p=2 polarization failed",
    )
    rq = c2["explicit_r_eq_q_realizations"]
    expected_c2_counts = {
        (1, 3): 243,
        (1, 5): 1875,
        (1, 7): 7203,
        (2, 3): 19683,
        (2, 5): 363,
        (2, 7): 507,
        (3, 3): 363,
        (3, 5): 507,
        (3, 7): 675,
    }
    _require(
        set(rq.keys()) == {f"q={q},p={p}" for q, p in expected_c2_counts},
        "C2 realization keys mismatch",
    )
    c2_exhaustive = 0
    c2_sampled = 0
    for (q, p), exp_cnt in expected_c2_counts.items():
        entry = rq[f"q={q},p={p}"]
        if p ** (2 * q) <= 81:
            _require(entry["mode"] == "exhaustive", f"C2 mode mismatch at q={q},p={p}")
            _require(exp_cnt == 3 * (p ** (4 * q)), f"C2 exhaustive count formula mismatch at q={q},p={p}")
            c2_exhaustive += exp_cnt
        else:
            _require(entry["mode"].startswith("structured_sample("), f"C2 sample mode mismatch at q={q},p={p}")
            c2_sampled += exp_cnt
        _require(entry["connecting_pair_checks_m1_to_3"] == exp_cnt, f"C2 check count mismatch at q={q},p={p}")
        _require(entry["comm_rank"] == 2 * q, f"C2 comm_rank mismatch at q={q},p={p}")
        _require(entry["rk_p_rho_G"] == q, f"C2 rk_p_rho_G mismatch at q={q},p={p}")
    c2_total = c2_exhaustive + c2_sampled
    _require(c2_exhaustive == 29004 and c2_sampled == 2415 and c2_total == 31419, "C2 split/total mismatch")

    # Crossroad C3
    _require(cc["C3_universal_completion_and_finite_group_triviality"] == "PASS", "C3 failed")

    # Crossroad C4
    c4 = cc["C4_cbs_d08_homomorphism_and_coboundary"]
    hom_cnt = 0
    nonhom_cnt = 0
    for length, max_k in ((2, 5), (3, 5), (4, 4)):
        for widths in itertools.product(range(1, max_k + 1), repeat=length):
            if all(widths[i] == 1 or widths[i] % widths[i - 1] == 0 for i in range(1, length)):
                hom_cnt += 1
            else:
                nonhom_cnt += 1
    _require(hom_cnt == 151 and nonhom_cnt == 255 and hom_cnt + nonhom_cnt == 406, "C4 criterion count failed")
    _require(c4["variable_width_vectors_tested"] == 406, "C4 vector count mismatch")
    _require(c4["homomorphic_count"] == 151, "C4 homomorphic_count mismatch")
    _require(c4["non_homomorphic_count"] == 255, "C4 non_homomorphic_count mismatch")

    exp_cob_by_p = {f"p={p}": sum(p ** (2 * h) for h in (1, 2, 3)) for p in (2, 3, 5, 7)}
    _require(
        exp_cob_by_p == {"p=2": 84, "p=3": 819, "p=5": 16275, "p=7": 120099},
        "Independent C4 coboundary by p failed",
    )
    _require(c4["exact_integer_coboundary_checks_by_p"] == exp_cob_by_p, "C4 coboundary map mismatch")
    _require(sum(exp_cob_by_p.values()) == 137277, "C4 coboundary sum failed")
    _require(c4["total_coboundary_checks"] == 137277, "C4 total coboundary mismatch")

    ext_summary = verify_extensions_headline_counts()
    return {
        "c1_guard_evals": 199808,
        "c1_orbit_count_n4": 160,
        "c2_connecting_checks": c2_total,
        "c2_exhaustive_checks": c2_exhaustive,
        "c2_sampled_checks": c2_sampled,
        "c4_width_vectors": 406,
        "c4_homomorphic": 151,
        "c4_non_homomorphic": 255,
        "c4_coboundary_pairs": 137277,
        "a2_semimodule_checks": 1024,
        "b0_phi_l_checks": 11163,
        "b0_p_j_checks": 2867,
        "wall4a_pairs": 35,
        **ext_summary,
    }


# ---------------------------------------------------------------------------
# 4. Cross-File Metadata, DOI & Polarity Validation (Pure Stdlib)
# ---------------------------------------------------------------------------


def validate_related_identifiers(
    label: str,
    records: list[dict[str, Any]],
    expected: frozenset[tuple[str, str, str, str]],
) -> int:
    """Validate exact (identifier, relation, resource_type, scheme) tuples without duplicates."""
    seen: list[tuple[str, str, str, str]] = []
    for item in records:
        _require(isinstance(item, dict), f"Non-dict entry in {label} related_identifiers")
        tup = (
            str(item["identifier"]),
            str(item["relation"]),
            str(item.get("resource_type", "")),
            str(item["scheme"]),
        )
        seen.append(tup)
    actual = frozenset(seen)
    _require(len(actual) == len(seen), f"Duplicate related_identifiers in {label}")
    _require(
        actual == expected,
        f"{label} related_identifiers mismatch: missing={sorted(expected - actual)}, "
        f"extra={sorted(actual - expected)}",
    )
    return len(actual)


def validate_citation_cff(cff_text: str) -> set[str]:
    """Parse CITATION.cff references in pure stdlib and bind every (title, doi, concept_doi)."""
    _require(SUPERSEDED_R21_V100_ID not in cff_text, "Superseded R-#21 v1.0.0 DOI in CITATION.cff")
    for tok in (
        "cff-version: 1.2.0",
        "type: software",
        'title: "Algebraic Bridges and Scoped Separations Between Odd-Carrier Operator Hierarchies and Coffee Bean Systems"',
        "family-names: Yang",
        "given-names: Won Chul",
        "0009-0004-6447-2688",
        "wcy0969@gmail.com",
        "version: 1.0.0",
        "date-released: 2026-12-16",
        'repository-code: "https://github.com/ycmath/carrier-cbs-crossroads"',
        "Apache-2.0",
        "CC-BY-4.0",
        "\nreferences:\n",
    ):
        _require(tok in cff_text, f"Missing {tok!r} in CITATION.cff")

    refs_body = "\n" + cff_text.split("\nreferences:\n", 1)[1]
    blocks = refs_body.split("\n  - type: ")[1:]
    _require(
        len(blocks) == len(CANONICAL_WORKS),
        f"Expected {len(CANONICAL_WORKS)} references in CITATION.cff, got {len(blocks)}",
    )

    parsed: list[tuple[str, str, tuple[str, ...]]] = []
    all_dois: list[str] = []
    for idx, raw_blk in enumerate(blocks):
        blk = "  - type: " + raw_blk
        m_title = re.search(r'^    title:\s*"(.+?)"\s*$', blk, re.MULTILINE)
        _require(m_title is not None, f"Missing quoted title in CITATION.cff reference #{idx + 1}")
        assert m_title is not None
        m_doi = re.search(r"^    doi:\s*(10\.5281/zenodo\.\d+)\s*$", blk, re.MULTILINE)
        _require(m_doi is not None, f"Missing doi in CITATION.cff reference #{idx + 1}")
        assert m_doi is not None
        id_vals = tuple(
            sorted(re.findall(r"^        value:\s*(10\.5281/zenodo\.\d+)\s*$", blk, re.MULTILINE))
        )
        block_dois = ZENODO_DOI_RE.findall(blk)
        _require(
            sorted(block_dois) == sorted([m_doi.group(1), *id_vals]),
            f"Unexpected or unparsed Zenodo DOI in CITATION.cff reference #{idx + 1}: {block_dois}",
        )
        parsed.append((m_title.group(1), m_doi.group(1), id_vals))
        all_dois.append(m_doi.group(1))
        all_dois.extend(id_vals)

    expected = frozenset(
        (title, primary, (concept,) if concept is not None else ())
        for _, title, _, primary, concept, _ in CANONICAL_WORKS
    )
    actual = frozenset(parsed)
    _require(len(actual) == len(parsed), "Duplicate reference entry in CITATION.cff")
    _require(
        actual == expected,
        f"CITATION.cff reference binding mismatch: missing={sorted(expected - actual)}, "
        f"extra={sorted(actual - expected)}",
    )
    doi_set = set(all_dois)
    _require(len(doi_set) == len(all_dois), "Duplicate Zenodo DOI across CITATION.cff references")
    return doi_set


def validate_readme_doi_bindings(readme_text: str) -> set[str]:
    """Bind every (label, doi, concept_doi) pair in README.md body and Verified Companion DOIs."""
    _require(SUPERSEDED_R21_V100_ID not in readme_text, "Superseded R-#21 v1.0.0 DOI in README.md")
    marker = "## Verified Companion DOIs"
    _require(marker in readme_text, "Missing Verified Companion DOIs section in README.md")
    top_body, doi_sec = readme_text.split(marker, 1)

    for _, _, label, primary, concept, _ in CANONICAL_WORKS:
        if concept is not None:
            pat = (
                f"{label} [`{primary}`](https://doi.org/{primary}) "
                f"(concept [`{concept}`](https://doi.org/{concept}))"
            )
        else:
            pat = f"{label} [`{primary}`](https://doi.org/{primary})"
        _require(pat in doi_sec, f"Missing/mismatched README DOI pairing: {pat!r}")

    sec_dois = set(ZENODO_DOI_RE.findall(doi_sec))
    expected_dois = {ident for ident, _, _, _ in EXPECTED_RELATED_IDENTIFIERS}
    _require(
        sec_dois == expected_dois,
        f"README Verified Companion DOIs set mismatch: missing={sorted(expected_dois - sec_dois)}, "
        f"extra={sorted(sec_dois - expected_dois)}",
    )

    # Bind inline pairings in the top body of README.md as well.
    inline_bindings = (
        "Joint Bridge Note ([`10.5281/zenodo.25184326`](https://doi.org/10.5281/zenodo.25184326))",
        "`R-#13` (`10.5281/zenodo.21887403`)",
        "`R-#14` (`10.5281/zenodo.22069704`)",
        "`R-#21 v1.0.1` (`10.5281/zenodo.25284190`, concept `10.5281/zenodo.25221839`)",
        "`R-#22` (`10.5281/zenodo.25226088`)",
        "`R-#23` (`10.5281/zenodo.25265366`)",
        "`R-#24` (`10.5281/zenodo.25265560`)",
        "`CBS-4` (`10.5281/zenodo.25182279`)",
        "`CBS-7` (`10.5281/zenodo.25220714`)",
        "`CBS-8` (`10.5281/zenodo.25284779`, concept `10.5281/zenodo.25284778`",
        "`cbs-lean v1.5.0` at `10.5281/zenodo.25284657`, concept `10.5281/zenodo.22070763`",
        "`CBS-5` (`10.5281/zenodo.25182657`)",
        "nested multichains preprint (`10.5281/zenodo.23373846`)",
        "corrigendum (`10.5281/zenodo.25046132`)",
        "Joint Bridge Note (`10.5281/zenodo.25184326`)",
        "Memory paper (`10.5281/zenodo.22071007`)",
    )
    for snippet in inline_bindings:
        _require(snippet in top_body, f"Missing/mismatched inline README DOI snippet: {snippet!r}")
    # Account for EVERY Zenodo DOI occurrence in top_body so swapped/extra inline DOIs fail closed.
    expected_top_counts: Counter[str] = Counter()
    for snippet in inline_bindings:
        expected_top_counts.update(ZENODO_DOI_RE.findall(snippet))
    actual_top_counts = Counter(ZENODO_DOI_RE.findall(top_body))
    _require(
        actual_top_counts == expected_top_counts,
        f"README inline DOI multiset mismatch: expected={dict(sorted(expected_top_counts.items()))}, "
        f"actual={dict(sorted(actual_top_counts.items()))}",
    )
    # Also ensure every DOI in Verified Companion DOIs occurs exclusively as its markdown link pair (2x each).
    expected_sec_counts = Counter({d: 2 for d in expected_dois})
    actual_sec_counts = Counter(ZENODO_DOI_RE.findall(doi_sec))
    _require(
        actual_sec_counts == expected_sec_counts,
        "README Verified Companion DOIs occurrence-count mismatch (stray or duplicated DOI)",
    )
    return sec_dois


def validate_zenodo_inline_doi_bindings(desc: str, notes: str) -> None:
    """Bind every inline Zenodo version/concept DOI inside .zenodo.json description and notes to its role."""
    desc_bindings = (
        "Joint Bridge Note (10.5281/zenodo.25184326)",
        "Release 21 v1.0.1, 10.5281/zenodo.25284190; concept 10.5281/zenodo.25221839",
        "CBS-8 at 10.5281/zenodo.25284779",
        "cbs-lean v1.5.0 at 10.5281/zenodo.25284657",
    )
    exp_desc: Counter[str] = Counter()
    for snippet in desc_bindings:
        _require(snippet in desc, f"Missing/mismatched inline .zenodo.json description DOI binding: {snippet!r}")
        exp_desc.update(ZENODO_DOI_RE.findall(snippet))
    act_desc = Counter(ZENODO_DOI_RE.findall(desc))
    _require(
        act_desc == exp_desc,
        f".zenodo.json description inline DOI multiset mismatch: "
        f"expected={dict(sorted(exp_desc.items()))}, actual={dict(sorted(act_desc.items()))}",
    )

    notes_bindings = ("Memory paper (10.5281/zenodo.22071007)",)
    exp_notes: Counter[str] = Counter()
    for snippet in notes_bindings:
        _require(snippet in notes, f"Missing/mismatched inline .zenodo.json notes DOI binding: {snippet!r}")
        exp_notes.update(ZENODO_DOI_RE.findall(snippet))
    act_notes = Counter(ZENODO_DOI_RE.findall(notes))
    _require(
        act_notes == exp_notes,
        f".zenodo.json notes inline DOI multiset mismatch: "
        f"expected={dict(sorted(exp_notes.items()))}, actual={dict(sorted(act_notes.items()))}",
    )


def validate_readme_markdown_tables(readme_text: str) -> None:
    """Reject unescaped vertical bars inside GFM tables in README.md (F11 guard)."""
    in_fence = False
    expected_pipes: int | None = None
    for lineno, line in enumerate(readme_text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            expected_pipes = None
            continue
        if in_fence:
            continue
        if stripped.startswith("|") and stripped.endswith("|"):
            pipes = len(re.findall(r"(?<!\\)(?:\\\\)*\|", stripped))
            if expected_pipes is None:
                expected_pipes = pipes
            else:
                _require(
                    pipes == expected_pipes,
                    f"README.md line {lineno}: GFM table pipe count {pipes} != header {expected_pipes}",
                )
        else:
            expected_pipes = None


def _parse_bibtex_entries(bib_text: str) -> dict[str, dict[str, str]]:
    """Minimal brace-balanced BibTeX parser returning {key: {field_lower: value}}."""
    entries: dict[str, dict[str, str]] = {}
    n = len(bib_text)
    i = 0
    while i < n:
        at = bib_text.find("@", i)
        if at < 0:
            break
        open_b = bib_text.find("{", at)
        if open_b < 0:
            break
        comma = bib_text.find(",", open_b)
        if comma < 0:
            break
        key = bib_text[open_b + 1 : comma].strip()
        depth = 1
        j = open_b + 1
        while j < n and depth > 0:
            if bib_text[j] == "{":
                depth += 1
            elif bib_text[j] == "}":
                depth -= 1
            j += 1
        _require(depth == 0, f"Unbalanced braces in BibTeX entry {key!r}")
        body = bib_text[comma + 1 : j - 1]
        fields: dict[str, str] = {}
        k = 0
        blen = len(body)
        while k < blen:
            m_f = re.match(r"\s*,?\s*([A-Za-z][A-Za-z0-9_-]*)\s*=\s*", body[k:])
            if m_f is None:
                break
            fname = m_f.group(1).lower()
            k += m_f.end()
            if k < blen and body[k] == "{":
                fd = 1
                start = k + 1
                k += 1
                while k < blen and fd > 0:
                    if body[k] == "{":
                        fd += 1
                    elif body[k] == "}":
                        fd -= 1
                    k += 1
                fields[fname] = body[start : k - 1].strip()
            elif k < blen and body[k] == '"':
                start = k + 1
                k += 1
                while k < blen and body[k] != '"':
                    k += 1
                fields[fname] = body[start:k].strip()
                k += 1
            else:
                start = k
                while k < blen and body[k] not in ",\n}":
                    k += 1
                fields[fname] = body[start:k].strip()
        _require(key not in entries, f"Duplicate BibTeX key {key!r}")
        entries[key] = fields
        i = j
    return entries


def validate_references_bib(bib_text: str) -> set[str]:
    """Bind every canonical work's primary DOI and note concept DOIs in paper/references.bib."""
    _require(SUPERSEDED_R21_V100_ID not in bib_text, "Superseded R-#21 v1.0.0 DOI in references.bib")
    entries = _parse_bibtex_entries(bib_text)
    found_canonical: set[str] = set()
    for bib_key, _, _, primary, paired_concept, exp_note_dois in CANONICAL_WORKS:
        _require(bib_key in entries, f"Missing BibTeX entry {bib_key!r} in paper/references.bib")
        ent = entries[bib_key]
        _require(
            ent.get("doi") == primary,
            f"BibTeX DOI mismatch for {bib_key}: {ent.get('doi')!r} != {primary!r}",
        )
        note_dois = tuple(ZENODO_DOI_RE.findall(ent.get("note", "")))
        _require(
            note_dois == exp_note_dois,
            f"BibTeX note DOI mismatch for {bib_key}: {note_dois!r} != {exp_note_dois!r}",
        )
        found_canonical.add(primary)
        if paired_concept is not None:
            _require(
                paired_concept in note_dois,
                f"Paired concept DOI {paired_concept} missing from {bib_key} note",
            )
            found_canonical.add(paired_concept)
    if "Yang2026Memory" in entries:
        mem = entries["Yang2026Memory"]
        _require(mem.get("doi") == "10.5281/zenodo.22075228", "Yang2026Memory version DOI mismatch")
        _require(
            tuple(ZENODO_DOI_RE.findall(mem.get("note", ""))) == ("10.5281/zenodo.22071007",),
            "Yang2026Memory concept DOI mismatch",
        )
    return found_canonical


def validate_polarity_and_counts(zenodo: dict[str, Any], zenodo_raw_text: str, readme_text: str) -> None:
    """Enforce exact Wall-1 polarity, negative Lean-4 claim ceiling, and headline count strings."""
    _require(SUPERSEDED_R21_V100_ID not in zenodo_raw_text, "Superseded R-#21 v1.0.0 DOI in .zenodo.json")

    desc = str(zenodo.get("description", ""))
    notes = str(zenodo.get("notes", ""))
    _require("<p>" not in desc.lower() and "</p>" not in desc.lower(), "Raw HTML <p> in .zenodo.json")
    _require(EXPECTED_ZENODO_WALL1 in desc, "Wall-1 3-way distinction missing in .zenodo.json description")
    _require(EXPECTED_ZENODO_LEAN_DESC in desc, "Negative Lean-4 sentence missing in .zenodo.json description")
    _require(EXPECTED_ZENODO_LEAN_NOTES in notes, "Negative Lean-4 sentence missing in .zenodo.json notes")
    _require(EXPECTED_ZENODO_COUNTS in desc, "Exact headline-counts clause missing in .zenodo.json description")
    validate_zenodo_inline_doi_bindings(desc, notes)
    _require("exact-python verified" not in desc.lower(), "Overstated 'exact-Python verified' in .zenodo.json")
    _require("exact-python verified" not in notes.lower(), "Overstated 'exact-Python verified' in .zenodo.json notes")
    _require("exact-python verified" not in readme_text.lower(), "Overstated 'exact-Python verified' in README.md")

    for label, txt in ((".zenodo.json description", desc), (".zenodo.json notes", notes), ("README.md", readme_text)):
        low = txt.lower()
        stripped = low.replace("none of the new crossroad theorems is machine-checked in lean 4 yet", "")
        _require(
            "machine-checked in lean 4" not in stripped,
            f"Unqualified or positive Lean-4 machine-checked claim in {label}",
        )

    for tok in (
        "Releases 14-21",
        "Release 24 Proposition 3.3",
        "ancestor-factored",
        "admits an action iff a unital semiring homomorphism to R_{>=0} exists",
        "for odd primes",
        "some non-zerosumfree semirings admit actions",
        "restrictions to R^n",
        "Theorem A3+",
        "Theorem B1(i)+",
        "Theorem B2 (B+)",
        "C1(iv)+",
        "C2+",
        "C4+",
        "Open Problem 6.3",
        "Open Problem 6.4",
        "IEEE 754 float",
        "tropical comparison",
        "0.005126, 0.0, 0.0",
        "rounded to 6 decimal places",
        "29,004 exhaustive + 2,415 structured-sample",
        "nontrivial tree",
        "nondegenerate connecting commutator",
        "pow_p(c) = 0",
        "Apache-2.0",
        "CC BY 4.0",
    ):
        _require(tok in desc, f"Missing {tok!r} in .zenodo.json description")

    for tok in (
        "IEEE 754 float",
        "tropical comparison",
        "rounded to 6 decimal places",
        "verify_l5_extensions.py",
        "byte-identical",
        "22071007",
    ):
        _require(tok in notes, f"Missing {tok!r} in .zenodo.json notes")

    _require(EXPECTED_README_LEAN in readme_text, "Negative Lean-4 sentence missing in README.md")
    _require(EXPECTED_README_WALL1 in readme_text, "Wall-1 3-way distinction missing in README.md")
    validate_readme_markdown_tables(readme_text)
    for tok in (
        "Releases 14–21",
        "R-#24 Proposition 3.3",
        "ancestor-factored",
        "admits an action iff a unital semiring homomorphism to `R_{>=0}` exists",
        "For odd primes:",
        "some non-zerosumfree semirings admit actions",
        "Theorem A3+",
        "Theorem B2 (`B+`)",
        "B1(i)+",
        "C1(iv)+",
        "C2+",
        "C4+",
        "Open Problems 6.3 and 6.4 are now solved",
        "IEEE 754 `float`",
        "tropical comparison",
        "0.005126, 0.0, 0.0",
        "rounded to 6 decimal places",
        "`29,004` exhaustive",
        "`2,415` structured-sample",
        "`31,419`",
        "`199,808`",
        "`406`",
        "`137,277`",
        "`1,024`",
        "`11,163`",
        "`2,867`",
        "`928,139`",
        "`597,152`",
        "`889`",
        "`205,735`",
        "`417,199`",
        "`24,307`",
        "pending Lean 4 formalization",
        ".gitattributes",
        "--denylist-file",
        "os.path.samefile",
        "Companion Release 25",
        "Apache-2.0",
        "CC BY 4.0",
    ):
        _require(tok in readme_text, f"Missing {tok!r} in README.md")


def verify_metadata(manifest_info: dict[str, Any] | None = None) -> dict[str, Any]:
    """Verify root metadata, licenses, cross-file DOI bindings, polarity, and README SHA locks."""
    for fn in EXPECTED_ROOT_FILES:
        fp = ROOT / fn
        _require(fp.is_file(), f"Missing root file: {fn}")
        _require(b"\r" not in fp.read_bytes(), f"CR byte(s) in {fn}")

    lic_apache = (ROOT / "LICENSE").read_text(encoding="utf-8")
    lic_cc = (ROOT / "LICENSE-text").read_text(encoding="utf-8")
    _require("Apache License" in lic_apache and "Version 2.0" in lic_apache, "Invalid LICENSE")
    _require(
        "Creative Commons" in lic_cc and "Attribution 4.0 International" in lic_cc,
        "Invalid LICENSE-text",
    )

    gitattr = (ROOT / ".gitattributes").read_text(encoding="utf-8")
    _require("eol=lf" in gitattr and "*.pdf binary" in gitattr, "Incomplete .gitattributes")

    zen_raw = (ROOT / ".zenodo.json").read_text(encoding="utf-8")
    zen = strict_json_loads(ROOT / ".zenodo.json")
    _require(zen.get("upload_type") == "software", "Expected upload_type 'software' in .zenodo.json")
    _require(zen.get("version") == "1.0.0", "Expected version '1.0.0' in .zenodo.json")
    _require(zen.get("publication_date") == "2026-12-16", "Expected publication_date '2026-12-16'")
    _require(zen.get("license") == "apache-2.0", "Expected license 'apache-2.0' in .zenodo.json")
    _require("Companion Release 26" in zen.get("title", ""), "Missing Companion Release 26 in title")
    creators = zen.get("creators", [])
    _require(len(creators) == 1, "Expected 1 creator in .zenodo.json")
    _require(creators[0].get("name") == "Yang, Won Chul", "Creator name mismatch in .zenodo.json")
    _require(creators[0].get("orcid") == "0009-0004-6447-2688", "Creator ORCID mismatch")
    _require(creators[0].get("affiliation") == "Independent Researcher", "Creator affiliation mismatch")

    rel_count = validate_related_identifiers(
        ".zenodo.json",
        zen.get("related_identifiers", []),
        EXPECTED_RELATED_IDENTIFIERS,
    )
    zen_dois = {ident for ident, _, _, _ in EXPECTED_RELATED_IDENTIFIERS}

    cff_text = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    cff_dois = validate_citation_cff(cff_text)
    _require(cff_dois == zen_dois, "CITATION.cff DOI set does not match .zenodo.json")

    readme_text = (ROOT / "README.md").read_text(encoding="utf-8")
    readme_dois = validate_readme_doi_bindings(readme_text)
    _require(readme_dois == zen_dois, "README.md DOI set does not match .zenodo.json")

    bib_verified = False
    if PAPER_BIB.is_file():
        bib_dois = validate_references_bib(PAPER_BIB.read_text(encoding="utf-8"))
        _require(bib_dois == zen_dois, "paper/references.bib canonical DOI set does not match .zenodo.json")
        bib_verified = True

    validate_polarity_and_counts(zen, zen_raw, readme_text)

    # Scan paper/*.tex for superseded R-#21 v1.0.0 DOI
    if PAPER_DIR.is_dir():
        for tex_p in sorted(PAPER_DIR.rglob("*.tex")):
            tex_txt = tex_p.read_bytes().decode("utf-8")
            _require(
                SUPERSEDED_R21_V100_ID not in tex_txt,
                f"Superseded R-#21 v1.0.0 DOI found in {tex_p.relative_to(ROOT).as_posix()}",
            )

    # Verify locked SHA-256 rows (file + byte size + digest on the same row) match README.md
    m_info = manifest_info if manifest_info is not None else verify_manifest()
    m_row = f"| `data/data_manifest_sha256.json` | `{m_info['manifest_bytes']:,}` | `{m_info['manifest_sha256']}` |"
    _require(m_row in readme_text, f"Manifest SHA-256 row missing/stale in README.md: {m_row}")
    for rel, digest in m_info["pinned_sha256"].items():
        sz = m_info["pinned_bytes"][rel]
        row = f"| `{rel}` | `{sz:,}` | `{digest}` |"
        _require(row in readme_text, f"SHA-256 row for {rel} missing/stale in README.md: {row}")

    return {
        "root_files_verified": len(EXPECTED_ROOT_FILES),
        "related_identifiers_verified": rel_count,
        "cff_references_verified": len(CANONICAL_WORKS),
        "cross_file_dois_verified": len(zen_dois),
        "references_bib_verified": bib_verified,
        "dual_license_verified": True,
        "polarity_verified": True,
        "readme_hashes_pinned": True,
    }


# ---------------------------------------------------------------------------
# 5. Zero-Exemption Repository Hygiene & PDF Scan (pdftotext + pdfinfo + SHA)
# ---------------------------------------------------------------------------


def scan_pdf_file(
    pdf_path: Path,
    *,
    expected_sha256: str | None = None,
    extra_denylist: Sequence[str] = (),
) -> dict[str, Any]:
    """Scan a PDF's text layer (pdftotext), metadata (pdfinfo), and optional pinned SHA-256."""
    _require(pdf_path.is_file(), f"Missing PDF file: {pdf_path}")
    pdf_raw = pdf_path.read_bytes()
    pdf_bytes = len(pdf_raw)
    _require(pdf_bytes > 0, f"PDF file is empty: {pdf_path.name}")
    pdf_sha256 = sha256_bytes(pdf_raw)
    if expected_sha256 is not None:
        _require(
            len(expected_sha256) == 64 and all(c in "0123456789abcdef" for c in expected_sha256),
            "Invalid expected_sha256 format (must be 64 lowercase hex chars)",
        )
        _require(
            pdf_sha256 == expected_sha256,
            f"PDF SHA-256 mismatch for {pdf_path.name}: {pdf_sha256} != {expected_sha256}",
        )

    pdftotext_bin = shutil.which("pdftotext")
    _require(pdftotext_bin is not None, "pdftotext is required to scan PDF text layer")
    assert pdftotext_bin is not None
    proc_txt = subprocess.run(
        [pdftotext_bin, str(pdf_path), "-"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc_txt.returncode == 0, f"pdftotext failed on {pdf_path.name} (exit {proc_txt.returncode})")
    pdf_txt = proc_txt.stdout
    pdf_text_chars = len(pdf_txt.strip())
    _require(pdf_text_chars > 0, f"Empty text layer extracted from {pdf_path.name}")
    scan_text_for_forbidden_tokens(
        f"{pdf_path.name} (pdftotext)", pdf_txt, extra_denylist=extra_denylist
    )
    _require(
        SUPERSEDED_R21_V100_ID not in pdf_txt,
        f"Superseded R-#21 v1.0.0 DOI found in {pdf_path.name} text layer",
    )

    pdfinfo_bin = shutil.which("pdfinfo")
    _require(pdfinfo_bin is not None, "pdfinfo is required to scan PDF metadata")
    assert pdfinfo_bin is not None
    proc_info = subprocess.run(
        [pdfinfo_bin, str(pdf_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc_info.returncode == 0, f"pdfinfo failed on {pdf_path.name} (exit {proc_info.returncode})")
    info_txt = proc_info.stdout
    _require(len(info_txt.strip()) > 0, f"Empty pdfinfo output for {pdf_path.name}")
    scan_text_for_forbidden_tokens(
        f"{pdf_path.name} (pdfinfo)", info_txt, extra_denylist=extra_denylist
    )

    return {
        "bytes": pdf_bytes,
        "sha256": pdf_sha256,
        "text_chars": pdf_text_chars,
        "pdfinfo_scanned": True,
        "sha256_matched": expected_sha256 is not None,
    }


def verify_hygiene(
    *,
    require_pdf: bool = False,
    extra_denylist: Sequence[str] = (),
) -> dict[str, Any]:
    """Run zero-exemption text/AST/cache/LF/Wall-2 scan and fail-closed PDF scan."""
    text_files_scanned = 0
    for dirpath, dirnames, filenames in os.walk(ROOT):
        for d in dirnames:
            _require(
                d not in FORBIDDEN_CACHE_DIRS,
                f"Forbidden cache/build directory: {Path(dirpath) / d}",
            )
        dirnames[:] = sorted(d for d in dirnames if d != ".git")
        dp = Path(dirpath)
        for fn in sorted(filenames):
            fp = dp / fn
            rel = fp.relative_to(ROOT).as_posix()
            fn_low = fn.lower()
            _require(
                fp.suffix.lower() not in FORBIDDEN_ARTIFACT_EXTS
                and not any(fn_low.endswith(suf) for suf in FORBIDDEN_ARTIFACT_SUFFIXES),
                f"Forbidden binary/bytecode/aux artifact: {rel}",
            )
            if fp.suffix.lower() in BINARY_SKIP_EXTS:
                continue
            raw = fp.read_bytes()
            _require(b"\r" not in raw, f"CR byte(s) found in {rel}")
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise RuntimeError(f"Non-UTF-8 file found in repository: {rel}") from exc
            scan_text_for_forbidden_tokens(rel, txt, extra_denylist=extra_denylist)
            text_files_scanned += 1

    # Full Wall-2 check on Section 1 of both verification scripts in src/
    check_wall2_section1(SRC_SCRIPT.read_bytes().decode("utf-8"), label="src/verify_l5_crossroads_v2.py")
    check_wall2_section1(EXT_SCRIPT.read_bytes().decode("utf-8"), label="src/verify_l5_extensions.py")

    # AST hygiene checks across src/, verification/, and paper/*.py (all require -O guard)
    check_python_ast_hygiene(SRC_SCRIPT, require_debug_guard=True)
    check_python_ast_hygiene(EXT_SCRIPT, require_debug_guard=True)
    for py_p in sorted(VERIF_DIR.glob("*.py")):
        local = {"verify_release26_gate"} if py_p.name == "test_release26_gate.py" else None
        check_python_ast_hygiene(
            py_p,
            allowed_local=local,
            forbid_src_imports=True,
            require_debug_guard=True,
        )
    paper_py_audited = 0
    if PAPER_DIR.is_dir():
        for py_p in sorted(PAPER_DIR.glob("*.py")):
            check_python_ast_hygiene(py_p, forbid_src_imports=True, require_debug_guard=True)
            paper_py_audited += 1

    # Fail-closed paper/paper.pdf scan (pdftotext + pdfinfo + pinned SHA-256 under --require-pdf)
    pdf_present = PAPER_PDF.is_file()
    pdf_scanned = False
    pdf_info_scanned = False
    pdf_sha_matched = False
    pdf_sha256: str | None = None
    pdf_bytes = 0
    pdf_text_chars = 0
    if require_pdf:
        _require(pdf_present, "Missing required paper/paper.pdf (--require-pdf)")
        _require(PAPER_BIB.is_file(), "Missing required paper/references.bib (--require-pdf)")
    if pdf_present:
        pdf_res = scan_pdf_file(
            PAPER_PDF,
            expected_sha256=EXPECTED_PAPER_PDF_SHA256 if require_pdf else None,
            extra_denylist=extra_denylist,
        )
        pdf_scanned = True
        pdf_info_scanned = pdf_res["pdfinfo_scanned"]
        pdf_sha_matched = pdf_res["sha256_matched"]
        pdf_sha256 = pdf_res["sha256"]
        pdf_bytes = pdf_res["bytes"]
        pdf_text_chars = pdf_res["text_chars"]

    return {
        "text_files_scanned": text_files_scanned,
        "exempted_files": 0,
        "extra_denylist_tokens": len(extra_denylist),
        "cr_bytes": 0,
        "cache_dirs": 0,
        "wall2_section1_clean": True,
        "wall2_scripts_checked": 2,
        "wall2_tokens_checked": len(WALL2_CROSS_TOKENS),
        "paper_py_audited": paper_py_audited,
        "vendor_clean": True,
        "host_paths_clean": True,
        "paper_pdf_present": pdf_present,
        "paper_pdf_text_scanned": pdf_scanned,
        "paper_pdf_info_scanned": pdf_info_scanned,
        "paper_pdf_sha256_matched": pdf_sha_matched,
        "paper_pdf_bytes": pdf_bytes,
        "paper_pdf_sha256": pdf_sha256,
        "paper_pdf_text_chars": pdf_text_chars,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent release gate for Companion Release 26 (carrier-cbs-crossroads)."
    )
    parser.add_argument(
        "--require-pdf",
        action="store_true",
        help="Fail closed if paper/paper.pdf is missing, unscannable, or fails SHA-256 check.",
    )
    parser.add_argument(
        "--skip-replay",
        action="store_true",
        help="Skip live subprocess replay of src/verify_l5_crossroads_v2.py (metadata/hygiene only).",
    )
    parser.add_argument(
        "--denylist-file",
        type=Path,
        default=None,
        help="Optional external file of newline-separated lowercase substrings to reject.",
    )
    args = parser.parse_args(argv)

    extra_denylist: tuple[str, ...] = ()
    if args.denylist_file is not None:
        extra_denylist = load_denylist_file(args.denylist_file)

    t0 = time.perf_counter()
    manifest_res = verify_manifest()
    replay_res = {"skipped": True} if args.skip_replay else verify_live_replay()
    counts_res = verify_headline_counts()
    meta_res = verify_metadata(manifest_res)
    hyg_res = verify_hygiene(require_pdf=args.require_pdf, extra_denylist=extra_denylist)

    summary = {
        "release": "carrier-cbs-crossroads",
        "companion_release": 26,
        "version": "1.0.0",
        "status": "PASS",
        "manifest": manifest_res,
        "replay": replay_res,
        "headline_counts": counts_res,
        "metadata": meta_res,
        "hygiene": hyg_res,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
