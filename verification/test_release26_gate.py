#!/usr/bin/env python3
"""Standalone pytest release gate for Companion Release 26 (carrier-cbs-crossroads, v1.0.0).

Pure stdlib only (no third-party imports, ZERO imports from ``src/``).
Run cleanly with zero cache directories:
    ruff check --no-cache .
    python -B -m pytest -p no:cacheprovider -v verification/test_release26_gate.py
"""

from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for Release 26 pytest gate"
    )

VERIF_DIR = Path(__file__).resolve().parent
if str(VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(VERIF_DIR))

import verify_release26_gate as vg  # noqa: E402


def _make_minimal_pdf(body_text: str, author: str = "") -> bytes:
    """Construct a valid minimal 1-page PDF 1.4 with an /Info /Author entry (pure stdlib)."""
    esc_body = body_text.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
    esc_author = author.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
    stream = f"BT /F1 12 Tf 72 720 Td ({esc_body}) Tj ET\n".encode("ascii")
    objs = [
        b"1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n",
        b"2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n",
        (
            b"3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
            b"/Resources << /Font << /F1 4 0 R >> >> /Contents 5 0 R >>\nendobj\n"
        ),
        b"4 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>\nendobj\n",
        f"5 0 obj\n<< /Length {len(stream)} >>\nstream\n".encode("ascii")
        + stream
        + b"endstream\nendobj\n",
        f"6 0 obj\n<< /Author ({esc_author}) >>\nendobj\n".encode("ascii"),
    ]
    out = bytearray(b"%PDF-1.4\n")
    offsets = [0]
    for obj in objs:
        offsets.append(len(out))
        out.extend(obj)
    xref_pos = len(out)
    out.extend(f"xref\n0 {len(objs) + 1}\n".encode("ascii"))
    out.extend(b"0000000000 65535 f \n")
    for off in offsets[1:]:
        out.extend(f"{off:010d} 00000 n \n".encode("ascii"))
    out.extend(
        f"trailer\n<< /Size {len(objs) + 1} /Root 1 0 R /Info 6 0 R >>\nstartxref\n{xref_pos}\n%%EOF\n".encode(
            "ascii"
        )
    )
    return bytes(out)


def _run_src_in_memory_mutant(replacements: list[tuple[str, str]], call_expr: str) -> subprocess.CompletedProcess[str]:
    """Execute an in-memory mutated copy of src script in a subprocess (zero src imports here)."""
    driver = (
        "import json, sys\n"
        "from pathlib import Path\n"
        "payload = json.loads(sys.argv[1])\n"
        "src_path = Path(payload['src'])\n"
        "txt = src_path.read_text(encoding='utf-8')\n"
        "for old, new in payload['reps']:\n"
        "    assert old in txt, f'missing target: {old}'\n"
        "    txt = txt.replace(old, new, 1)\n"
        "ns = {'__file__': str(src_path), '__name__': 'mut_mod'}\n"
        "exec(compile(txt, '<mut>', 'exec'), ns)\n"
        "eval(payload['call'], {'ns': ns})\n"
    )
    arg = json.dumps({"src": str(vg.SRC_SCRIPT), "reps": replacements, "call": call_expr})
    return subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "-c", driver, arg],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )


def test_verification_scripts_pure_stdlib_and_zero_src_imports() -> None:
    """Enforce zero imports from src/ and pure-stdlib hygiene across verification/ and paper/."""
    for fn in ("verify_release26_gate.py", "test_release26_gate.py"):
        py_path = VERIF_DIR / fn
        local = {"verify_release26_gate"} if fn == "test_release26_gate.py" else None
        vg.check_python_ast_hygiene(
            py_path,
            allowed_local=local,
            forbid_src_imports=True,
            require_debug_guard=True,
        )
        tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=fn)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                assert all(
                    a.name.split(".")[0] not in ("src", "verify_l5_crossroads_v2", "verify_l5_extensions")
                    for a in node.names
                )
            elif isinstance(node, ast.ImportFrom) and node.module:
                assert node.module.split(".")[0] not in ("src", "verify_l5_crossroads_v2", "verify_l5_extensions")
    for py_p in sorted(vg.PAPER_DIR.glob("*.py")):
        vg.check_python_ast_hygiene(py_p, forbid_src_imports=True, require_debug_guard=True)


def test_manifest_sha256_and_directory_layout() -> None:
    """Verify data_manifest_sha256.json and exact src/data directory layouts."""
    res = vg.verify_manifest()
    assert res["files_verified"] == 4
    assert set(res["pinned_sha256"].keys()) == {
        "data/l5_crossroads_v2_verification.json",
        "data/l5_extensions_verification.json",
        "src/verify_l5_crossroads_v2.py",
        "src/verify_l5_extensions.py",
    }
    assert res["pinned_sha256"]["data/l5_crossroads_v2_verification.json"] == vg.EXPECTED_FROZEN_BASELINE_SHA256


def test_live_replay_matches_frozen_json_byte_for_byte() -> None:
    """Replay both baseline and extension scripts into temp dirs and verify exact byte equality."""
    res = vg.verify_live_replay()
    assert res["replay_exit_code"] == 0
    assert res["byte_identical"] is True
    assert res["extensions_byte_identical"] is True
    assert res["json_equal"] is True
    assert res["timing_keys"] == 0
    assert res["temp_cleaned"] is True
    assert res["frozen_json_sha256"] == vg.EXPECTED_FROZEN_BASELINE_SHA256


def test_default_out_writes_to_temp_and_timing_out_is_separate() -> None:
    """Verify omitting --out writes to <TEMP> without touching data/, and --timing-out is separate."""
    frozen_before = vg.FROZEN_JSON.read_bytes()
    with tempfile.TemporaryDirectory(prefix="r26_default_tmp_") as tmp_str:
        tmp_dir = Path(tmp_str)
        timing_path = tmp_dir / "timing.json"
        env = dict(os.environ)
        env["TEMP"] = str(tmp_dir)
        env["TMP"] = str(tmp_dir)
        env["TMPDIR"] = str(tmp_dir)
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-X",
                "utf8",
                str(vg.SRC_SCRIPT),
                "--timing-out",
                str(timing_path),
            ],
            cwd=str(tmp_dir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert proc.returncode == 0, f"Default-out run failed: {proc.stderr}"
        default_out = tmp_dir / "l5_crossroads_v2_replay.json"
        assert default_out.is_file(), "Default output not written into TEMP"
        assert default_out.read_bytes() == frozen_before
        assert timing_path.is_file(), "--timing-out file not written"
        timing_obj = json.loads(timing_path.read_text(encoding="utf-8"))
        assert set(timing_obj.keys()) == {"elapsed_sec"}
        assert isinstance(timing_obj["elapsed_sec"], (int, float))
        assert timing_obj["elapsed_sec"] >= 0
    assert vg.FROZEN_JSON.read_bytes() == frozen_before


def test_cli_output_path_safety_rejections() -> None:
    """Verify --out == --timing-out, locked targets, and hard links (os.path.samefile) are rejected."""
    frozen_before = vg.FROZEN_JSON.read_bytes()
    ext_before = vg.EXT_FROZEN_JSON.read_bytes()
    locked_files = (
        vg.FROZEN_JSON,
        vg.EXT_FROZEN_JSON,
        vg.MANIFEST_JSON,
        vg.SRC_SCRIPT,
        vg.EXT_SCRIPT,
    )
    with tempfile.TemporaryDirectory(prefix="r26_cli_safe_") as tmp_str:
        tmp_dir = Path(tmp_str)
        same_p = tmp_dir / "same.json"
        cases = [["--out", str(same_p), "--timing-out", str(same_p)]]
        for lf in locked_files:
            cases.append(["--out", str(lf)])
            cases.append(["--timing-out", str(lf)])
        for script in (vg.SRC_SCRIPT, vg.EXT_SCRIPT):
            for cli_args in cases:
                proc = subprocess.run(
                    [sys.executable, "-B", "-X", "utf8", str(script), *cli_args],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                assert proc.returncode != 0, f"{script.name} unexpectedly allowed {cli_args}"
                assert not same_p.exists(), "Colliding output file was created"

        # Real hard link between --out and --timing-out in the same temp directory
        hl_a = tmp_dir / "hl_a.json"
        hl_b = tmp_dir / "hl_b.json"
        hl_a.write_text('{"sentinel": true}\n', encoding="utf-8", newline="\n")
        os.link(hl_a, hl_b)
        assert os.path.samefile(hl_a, hl_b)
        for script in (vg.SRC_SCRIPT, vg.EXT_SCRIPT):
            proc = subprocess.run(
                [sys.executable, "-B", "-X", "utf8", str(script), "--out", str(hl_a), "--timing-out", str(hl_b)],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            assert proc.returncode != 0, f"{script.name} allowed hard-linked --out/--timing-out"
            assert hl_a.read_text(encoding="utf-8") == '{"sentinel": true}\n'

        # Simulated hard link from a distinct temp path to locked frozen JSONs (works across volumes)
        driver = (
            "import json, os, sys\n"
            "from pathlib import Path\n"
            "cfg = json.loads(sys.argv[1])\n"
            "alias = Path(cfg['alias']).resolve()\n"
            "target = Path(cfg['target']).resolve()\n"
            "orig_samefile = os.path.samefile\n"
            "def fake_samefile(a, b):\n"
            "    ra, rb = Path(a).resolve(), Path(b).resolve()\n"
            "    if {os.path.normcase(str(ra)), os.path.normcase(str(rb))} == "
            "{os.path.normcase(str(alias)), os.path.normcase(str(target))}:\n"
            "        return True\n"
            "    return orig_samefile(a, b)\n"
            "os.path.samefile = fake_samefile\n"
            "src_p = Path(cfg['script'])\n"
            "ns = {'__file__': str(src_p), '__name__': 'hl_mod'}\n"
            "exec(compile(src_p.read_text(encoding='utf-8'), src_p.name, 'exec'), ns)\n"
            "ns['main'](cfg['argv'])\n"
        )
        for script in (vg.SRC_SCRIPT, vg.EXT_SCRIPT):
            for flag in ("--out", "--timing-out"):
                for locked in (vg.FROZEN_JSON, vg.EXT_FROZEN_JSON):
                    cfg = json.dumps(
                        {
                            "script": str(script),
                            "alias": str(hl_a),
                            "target": str(locked),
                            "argv": [flag, str(hl_a)],
                        }
                    )
                    proc = subprocess.run(
                        [sys.executable, "-B", "-X", "utf8", "-c", driver, cfg],
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                        check=False,
                    )
                    assert proc.returncode != 0, f"{script.name} allowed samefile alias for {locked.name} via {flag}"
                    assert hl_a.read_text(encoding="utf-8") == '{"sentinel": true}\n'
    assert vg.FROZEN_JSON.read_bytes() == frozen_before
    assert vg.EXT_FROZEN_JSON.read_bytes() == ext_before


def test_python_opt_flag_rejected() -> None:
    """Verify python -O is rejected by all src, verification, and paper Python scripts."""
    scripts = [
        vg.SRC_SCRIPT,
        vg.EXT_SCRIPT,
        VERIF_DIR / "verify_release26_gate.py",
        VERIF_DIR / "test_release26_gate.py",
        vg.PAPER_DIR / "build_paper.py",
        vg.PAPER_DIR / "verify_paper_numbers.py",
    ]
    for script in scripts:
        assert script.is_file(), f"Missing script {script.name}"
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-X", "utf8", str(script), "--help"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert proc.returncode != 0, f"python -O unexpectedly succeeded on {script.name}"


def test_src_mutations_a1_asymmetric_a3_horner_and_c2_rank_zeroing() -> None:
    """Verify in-memory mutations of A1 edge_r, A3 Horner scalar, and C2 c_pq/rho_act all fail."""
    mutants = (
        (
            "A1 edge_r -> edge_l",
            [
                (
                    "r_pow = mul_r(r_pow, edge_r(ancestors[p - 1], cur_anc))",
                    "r_pow = mul_r(r_pow, edge_l(ancestors[p - 1], cur_anc))",
                )
            ],
            "ns['verify_crossroad_a_v2']()",
        ),
        (
            "A3 Horner scalar rho*rho",
            [("payload = _scale(rho, payload)", "payload = _scale(rho * rho, payload)")],
            "ns['verify_crossroad_a_v2']()",
        ),
        (
            "C2 zero c_pq and rho_act",
            [
                ("return sum(g[q_val + i] * h[i] for i in range(q_val)) % p_val", "return 0"),
                ("dot_bv = sum(g[q_dim + i] * v_vec[i] for i in range(q_dim)) % p", "dot_bv = 0"),
            ],
            "ns['verify_crossroad_c_v2']()",
        ),
        (
            "B1 zero polys[1] breaks 3-library RM recovery",
            [
                (
                    "obs_shifts, obs_phases = _eval_word_obs(true_shifts, polys, probe_words)",
                    "obs_shifts, obs_phases = _eval_word_obs(true_shifts, [polys[0], [0]*n_pts, polys[2]], probe_words)",
                ),
            ],
            "ns['verify_crossroad_b_v2']()",
        ),
    )
    for label, reps, call_expr in mutants:
        proc = _run_src_in_memory_mutant(reps, call_expr)
        assert proc.returncode != 0, f"Mutant unexpectedly passed: {label}"
        assert "AssertionError" in proc.stderr, f"Unexpected failure mode for {label}: {proc.stderr}"


def test_independent_headline_counts_and_identities() -> None:
    """Verify all independent arithmetic cross-checks and exact headline counts."""
    res = vg.verify_headline_counts()
    assert res["c1_guard_evals"] == 199808
    assert res["c1_orbit_count_n4"] == 160
    assert res["c2_connecting_checks"] == 31419
    assert res["c2_exhaustive_checks"] == 29004
    assert res["c2_sampled_checks"] == 2415
    assert res["c4_width_vectors"] == 406
    assert res["c4_homomorphic"] == 151
    assert res["c4_non_homomorphic"] == 255
    assert res["c4_coboundary_pairs"] == 137277
    assert res["a2_semimodule_checks"] == 1024
    assert res["b0_phi_l_checks"] == 11163
    assert res["b0_p_j_checks"] == 2867
    assert res["wall4a_pairs"] == 35
    assert res["c4p_width_vectors"] == 348
    assert res["c4p_total_pairs"] == 928139
    assert res["c4p_additive_pairs"] == 597152
    assert res["b1p_degrees"] == 23
    assert res["c2p_exhaustive_classes"] == 889
    assert res["c2p_exhaustive_pair_checks"] == 7017
    assert res["c2p_sampled_pair_checks"] == 283002
    assert res["c1p_orbits"] == 197
    assert res["c1p_rn_evals"] == 205735
    assert res["c1p_set_cover_targets"] == 61
    assert res["a3p_s3_triples"] == 1241
    assert res["b2_q3_subspaces"] == 417199
    assert res["b2_chain_positions"] == 24307


def _assert_raises_runtime(fn, label: str) -> None:
    try:
        fn()
    except RuntimeError:
        return
    raise AssertionError(f"Mutation unexpectedly passed: {label}")


def test_metadata_cross_file_dois_and_negative_mutations() -> None:
    """Verify metadata, cross-file DOI bindings, polarity, and reject adversarial mutations."""
    res = vg.verify_metadata()
    assert res["root_files_verified"] == 7
    assert res["related_identifiers_verified"] == 24
    assert res["cff_references_verified"] == 20
    assert res["cross_file_dois_verified"] == 24
    assert res["references_bib_verified"] is True
    assert res["dual_license_verified"] is True
    assert res["polarity_verified"] is True
    assert res["readme_hashes_pinned"] is True

    zen_raw = (vg.ROOT / ".zenodo.json").read_text(encoding="utf-8")
    zen = vg.strict_json_loads(vg.ROOT / ".zenodo.json")
    base = [dict(item) for item in zen["related_identifiers"]]

    # .zenodo.json related_identifiers negative mutations
    swapped = [dict(item) for item in base]
    idx_cont = next(i for i, r in enumerate(swapped) if r["identifier"] == "10.5281/zenodo.25184326")
    idx_ref = next(i for i, r in enumerate(swapped) if r["identifier"] == "10.5281/zenodo.25284190")
    assert swapped[idx_cont]["relation"] == "continues"
    assert swapped[idx_ref]["relation"] == "references"
    swapped[idx_cont]["identifier"], swapped[idx_ref]["identifier"] = (
        swapped[idx_ref]["identifier"],
        swapped[idx_cont]["identifier"],
    )
    _assert_raises_runtime(
        lambda: vg.validate_related_identifiers("swapped", swapped, vg.EXPECTED_RELATED_IDENTIFIERS),
        "zenodo DOI-relation swap",
    )
    _assert_raises_runtime(
        lambda: vg.validate_related_identifiers(
            "dup", [dict(x) for x in base] + [dict(base[0])], vg.EXPECTED_RELATED_IDENTIFIERS
        ),
        "zenodo duplicate identifier",
    )
    bad_rt = [dict(item) for item in base]
    bad_rt[idx_ref]["resource_type"] = "publication-preprint"
    _assert_raises_runtime(
        lambda: vg.validate_related_identifiers("bad_rt", bad_rt, vg.EXPECTED_RELATED_IDENTIFIERS),
        "zenodo altered resource_type",
    )
    _assert_raises_runtime(
        lambda: vg.validate_related_identifiers(
            "dropped", [dict(x) for x in base[:-1]], vg.EXPECTED_RELATED_IDENTIFIERS
        ),
        "zenodo dropped identifier",
    )

    # CITATION.cff negative mutations
    cff = (vg.ROOT / "CITATION.cff").read_text(encoding="utf-8")
    _assert_raises_runtime(
        lambda: vg.validate_citation_cff(cff.replace("25030209", "25030208", 1)),
        "CITATION.cff tampered R-#19 DOI",
    )
    cff_swapped = cff.replace("25265366", "__TMP__").replace("25265560", "25265366").replace("__TMP__", "25265560")
    _assert_raises_runtime(
        lambda: vg.validate_citation_cff(cff_swapped),
        "CITATION.cff swapped R-#23/R-#24 DOIs",
    )
    _assert_raises_runtime(
        lambda: vg.validate_citation_cff(cff.replace("25221839", "25221838", 1)),
        "CITATION.cff tampered concept DOI",
    )

    # README.md negative DOI swap mutations
    readme = (vg.ROOT / "README.md").read_text(encoding="utf-8")
    rm_swapped = (
        readme.replace("25265366", "__TMP__")
        .replace("25265560", "25265366")
        .replace("__TMP__", "25265560")
    )
    _assert_raises_runtime(
        lambda: vg.validate_readme_doi_bindings(rm_swapped),
        "README.md swapped R-#23/R-#24 DOIs",
    )

    # paper/references.bib negative concept DOI mutation
    bib = vg.PAPER_BIB.read_text(encoding="utf-8")
    _assert_raises_runtime(
        lambda: vg.validate_references_bib(bib.replace("25221839", "25221838", 1)),
        "references.bib tampered concept DOI in note",
    )

    # Polarity, inline DOI-role swap, F03/F11, count, and superseded-DOI negative mutations
    zen_flip_w1 = dict(zen, description=zen["description"].replace("distinguishing", "equating", 1))
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen_flip_w1, zen_raw, readme),
        "zenodo Wall-1 polarity flip",
    )
    zen_drop_r12 = dict(zen, description=zen["description"].replace("delta_m(e_m) = eta", "beta_m", 1))
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen_drop_r12, zen_raw, readme),
        "zenodo Wall-1 missing R12 split-positive tower",
    )
    rm_flip_w1 = readme.replace("Three 2-adic objects are kept strictly distinct", "Three 2-adic objects coincide", 1)
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen, zen_raw, rm_flip_w1),
        "README Wall-1 polarity flip",
    )
    # Swapping inline version DOIs in .zenodo.json description and notes
    zen_swap_inline = dict(
        zen,
        description=zen["description"]
        .replace("25284190", "__TMP__")
        .replace("25184326", "25284190")
        .replace("__TMP__", "25184326"),
    )
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen_swap_inline, zen_raw, readme),
        "zenodo inline version DOI swap",
    )
    zen_swap_vc = dict(
        zen,
        description=zen["description"]
        .replace("25284190", "__TMP__")
        .replace("25221839", "25284190")
        .replace("__TMP__", "25221839"),
    )
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen_swap_vc, zen_raw, readme),
        "zenodo inline version/concept DOI swap",
    )
    zen_extra_doi = dict(zen, description=zen["description"] + " 10.5281/zenodo.25284190")
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen_extra_doi, zen_raw, readme),
        "zenodo stray duplicate inline DOI",
    )
    # Swapping or adding inline version DOI in README.md top body (F06)
    top_marker = "## Verified Companion DOIs"
    rm_top, rm_sec = readme.split(top_marker, 1)
    rm_top_swap = (
        rm_top.replace("25284779", "__TMP__").replace("25284657", "25284779").replace("__TMP__", "25284657")
        + top_marker
        + rm_sec
    )
    _assert_raises_runtime(
        lambda: vg.validate_readme_doi_bindings(rm_top_swap),
        "README inline top-body version DOI swap",
    )
    rm_top_extra = rm_top + "\n10.5281/zenodo.25284190\n" + top_marker + rm_sec
    _assert_raises_runtime(
        lambda: vg.validate_readme_doi_bindings(rm_top_extra),
        "README stray inline top-body DOI",
    )
    # F03 wording regression
    zen_drop_af = dict(zen, description=zen["description"].replace("ancestor-factored ", "", 1))
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen_drop_af, zen_raw, readme),
        "zenodo missing ancestor-factored qualification",
    )
    # F11 unescaped vertical bar inside README GFM table (including \\| after escaped backslash)
    rm_bad_pipe = readme.replace("Phi_{D-1} ⊣ L_D", "Phi_{D-1} -| L_D", 1)
    _assert_raises_runtime(
        lambda: vg.validate_readme_markdown_tables(rm_bad_pipe),
        "README unescaped pipe in GFM table",
    )
    rm_bad_bs_pipe = readme.replace("Phi_{D-1} ⊣ L_D", "Phi_{D-1} -\\\\| L_D", 1)
    _assert_raises_runtime(
        lambda: vg.validate_readme_markdown_tables(rm_bad_bs_pipe),
        "README unescaped pipe after escaped backslash in GFM table",
    )
    zen_bad_cnt = dict(zen, description=zen["description"].replace("1,024", "2,048", 1))
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen_bad_cnt, zen_raw, readme),
        "zenodo 1,024 -> 2,048 mutation",
    )
    rm_flip_lean = readme.replace(
        vg.EXPECTED_README_LEAN,
        "All new crossroad theorems are machine-checked in Lean 4.",
        1,
    )
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen, zen_raw, rm_flip_lean),
        "README Lean-4 polarity flip",
    )
    zen_sup_notes = zen_raw.replace("notes\": \"", "notes\": \"see " + vg.SUPERSEDED_R21_V100_ID + " ", 1)
    _assert_raises_runtime(
        lambda: vg.validate_polarity_and_counts(zen, zen_sup_notes, readme),
        "zenodo superseded DOI in notes",
    )


def test_hygiene_scanner_wall2_denylist_and_pdf_metadata() -> None:
    """Confirm generic scanner rejects vendor tokens, host paths, Wall 2, denylist, and PDF /Author."""
    samples = (
        "My" + "Clau" + "de" + "Model",
        "tested with " + "g" + "pt-6",
        "tested with " + "g" + "pt6",
        "release " + "Qw" + "en3",
        "model " + "op" + "us55",
        "model " + "as" + "tra63",
        "model " + "gem" + "ini",
        "path " + "D:" + "\\etc\\secret",
        "home " + "C:" + "/Us" + "ers/example",
        "file " + "C:" + "\\example.txt",
        "posix " + "/us" + "ers/alice/work",
        "posix " + "/ho" + "me/alice/work",
        "cfg " + ".gem" + "ini/config",
    )
    for sample in samples:
        _assert_raises_runtime(
            lambda s=sample: vg.scan_text_for_forbidden_tokens("injected", s),
            f"hygiene sample {sample!r}",
        )

    # Benign LaTeX thin space after colon and corpus must NOT be rejected.
    vg.scan_text_for_forbidden_tokens("benign", r"\sum_{j < i:\, a \preceq a_j} corpus https://example.org")

    # External --denylist-file test using synthetic tokens only.
    synth = "synthetic_blocked" + "_tok_99"
    with tempfile.TemporaryDirectory(prefix="r26_deny_") as tmp_str:
        deny_p = Path(tmp_str) / "deny.txt"
        deny_p.write_text(f"# comment\n\n{synth.upper()}\n", encoding="utf-8", newline="\n")
        loaded = vg.load_denylist_file(deny_p)
        assert loaded == (synth,)
        _assert_raises_runtime(
            lambda: vg.scan_text_for_forbidden_tokens(
                "denylist_hit", f"prefix {synth} suffix", extra_denylist=loaded
            ),
            "external denylist synthetic token",
        )
        # End-to-end CLI --denylist-file: absent synthetic token passes; matching token fails closed.
        absent_p = Path(tmp_str) / "deny_absent.txt"
        absent_p.write_text(f"r26_absent_sentinel_{os.getpid()}_xyz\n", encoding="utf-8", newline="\n")
        proc_ok = subprocess.run(
            [
                sys.executable,
                "-B",
                "-X",
                "utf8",
                str(VERIF_DIR / "verify_release26_gate.py"),
                "--skip-replay",
                "--denylist-file",
                str(absent_p),
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert proc_ok.returncode == 0, f"CLI --denylist-file failed on benign token: {proc_ok.stderr}"
        hit_p = Path(tmp_str) / "deny_hit.txt"
        hit_p.write_text("companion release 26\n", encoding="utf-8", newline="\n")
        proc_hit = subprocess.run(
            [
                sys.executable,
                "-B",
                "-X",
                "utf8",
                str(VERIF_DIR / "verify_release26_gate.py"),
                "--skip-replay",
                "--denylist-file",
                str(hit_p),
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert proc_hit.returncode != 0, "CLI --denylist-file unexpectedly allowed matching token"
        missing_p = Path(tmp_str) / "does_not_exist.txt"
        _assert_raises_runtime(
            lambda: vg.load_denylist_file(missing_p),
            "missing denylist file",
        )

    # Wall-2 Section 1 scan catches Heisenberg Weyl and all other cross-domain tokens on BOTH src scripts.
    for src_path in (vg.SRC_SCRIPT, vg.EXT_SCRIPT):
        src_txt = src_path.read_text(encoding="utf-8")
        vg.check_wall2_section1(src_txt, label=src_path.name)
        for injected_w2 in ("Heisenberg Weyl", "EDROH", "dual-rail", "Clifford", "Reed-Muller"):
            mut_src = src_txt.replace("# SECTION 1:", f"# SECTION 1:\n# {injected_w2}", 1)
            _assert_raises_runtime(
                lambda m=mut_src, nm=src_path.name: vg.check_wall2_section1(m, label=nm),
                f"Wall-2 Section 1 injection {injected_w2!r} in {src_path.name}",
            )

    # Synthetic valid PDF with vendor name in /Author MUST be rejected via real pdfinfo,
    # and a benign PDF with mismatched expected SHA-256 MUST be rejected.
    with tempfile.TemporaryDirectory(prefix="r26_pdf_mut_") as tmp_str:
        bad_pdf = Path(tmp_str) / "bad_author.pdf"
        bad_pdf.write_bytes(_make_minimal_pdf("Clean body text.", author="My" + "Clau" + "de" + "Author"))
        _assert_raises_runtime(
            lambda: vg.scan_pdf_file(bad_pdf),
            "PDF /Author vendor metadata",
        )
        ok_pdf = Path(tmp_str) / "clean.pdf"
        ok_pdf.write_bytes(_make_minimal_pdf("Clean body text.", author="Independent Author"))
        res_ok = vg.scan_pdf_file(ok_pdf)
        assert res_ok["pdfinfo_scanned"] is True
        _assert_raises_runtime(
            lambda: vg.scan_pdf_file(ok_pdf, expected_sha256="0" * 64),
            "PDF SHA-256 mismatch",
        )


def test_workspace_hygiene_and_fail_closed_pdf_scan() -> None:
    """Run zero-exemption repository hygiene scan with mandatory PDF text, pdfinfo, and SHA scan."""
    res = vg.verify_hygiene(require_pdf=True)
    assert res["text_files_scanned"] > 0
    assert res["exempted_files"] == 0
    assert res["cr_bytes"] == 0
    assert res["cache_dirs"] == 0
    assert res["wall2_section1_clean"] is True
    assert res["wall2_scripts_checked"] == 2
    assert res["wall2_tokens_checked"] == 8
    assert res["paper_py_audited"] == 2
    assert res["vendor_clean"] is True
    assert res["host_paths_clean"] is True
    assert res["paper_pdf_present"] is True
    assert res["paper_pdf_text_scanned"] is True
    assert res["paper_pdf_info_scanned"] is True
    assert res["paper_pdf_sha256_matched"] is True
