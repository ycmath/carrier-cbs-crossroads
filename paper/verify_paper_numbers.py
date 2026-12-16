#!/usr/bin/env python3
"""Positional number gate and in-memory mutation suite for Companion Release 26.

Every printed number, table cell, critical inequality, DOI (primary and note/concept),
evidence label, and artifact checksum is bound positionally and checked against an
independent pure-stdlib recomputation (zero imports from ``src/``) and against
``data/l5_crossroads_v2_verification.json`` whose SHA-256 is pinned in
``number_manifest.json``.
Mutations are applied strictly to in-memory copies.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
import json
import math
import re
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any, Callable

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError("python -O (__debug__ == False) is not permitted for verify_paper_numbers.py")

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
MANIFEST_PATH = PAPER_DIR / "number_manifest.json"
LEDGER_PATH = REPO_ROOT / "data" / "l5_crossroads_v2_verification.json"
EXT_LEDGER_PATH = REPO_ROOT / "data" / "l5_extensions_verification.json"
DATA_MANIFEST_PATH = REPO_ROOT / "data" / "data_manifest_sha256.json"
SRC_SCRIPT_PATH = REPO_ROOT / "src" / "verify_l5_crossroads_v2.py"
EXT_SCRIPT_PATH = REPO_ROOT / "src" / "verify_l5_extensions.py"
ZENODO_PATH = REPO_ROOT / ".zenodo.json"
CITATION_PATH = REPO_ROOT / "CITATION.cff"
BIB_PATH = PAPER_DIR / "references.bib"

TEX_FILES: tuple[str, ...] = (
    "paper.tex",
    "sections/00_title_abstract.tex",
    "sections/01_introduction.tex",
    "sections/02_domain_definitions_and_firewalls.tex",
    "sections/03_crossroad_a_tree_semirings.tex",
    "sections/04_crossroad_b_scoped_separation.tex",
    "sections/05_crossroad_c_odd_prime_and_cohomology.tex",
    "sections/06_open_problems_and_disclosure.tex",
    "sections/A_artifact_map.tex",
)
S00, S01, S02, S03, S04, S05, S06, SA = TEX_FILES[1:]

# Generic public hygiene guards (split literals so tokens never appear verbatim).
WALL2_FORBIDDEN: tuple[str, ...] = (
    "carr" + "ier",
    "dual-" + "rail",
    "ed" + "roh",
    "we" + "yl",
    "clif" + "ford",
    "reed-" + "muller",
    "reed--" + "muller",
    "heisen" + "berg",
)
HOST_PATH_TOKENS: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("d:", "\\etc"),
        ("c:", "\\users"),
        (".gem", "ini"),
        ("\\users", "\\"),
        ("\\home", "\\"),
    )
)
DRIVE_PATH_RE = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\]")
SUPERSEDED_R21_DOI = "2522" + "1840"

VENDOR_SUBSTRINGS: tuple[str, ...] = (
    "open" + "ai",
    "anthro" + "pic",
    "clau" + "de",
    "chat" + "g" + "pt",
    "cod" + "ex",
    "gem" + "ini",
    "deep" + "mind",
    "deep" + "seek",
    "cop" + "ilot",
    "anti" + "gravity",
    "qw" + "en",
    "g" + "pt",
)
VENDOR_WORD_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?:"
    + "|".join(
        [
            "op" + "us",
            "son" + "net",
            "hai" + "ku",
            "as" + "tra",
            "ba" + "rd",
            "gr" + "ok",
            "l" + "lm",
            "lla" + "ma",
            "mis" + "tral",
        ]
    )
    + r")(?![A-Za-z0-9_])",
    re.IGNORECASE,
)

# Shared work mapping across references.bib, CITATION.cff, and .zenodo.json:
# (bib_key, primary_doi, optional_concept_doi)
SHARED_WORK_DOIS: tuple[tuple[str, str, str | None], ...] = (
    ("Yang2026Bridge", "10.5281/zenodo.25184326", None),
    ("Yang2026R13", "10.5281/zenodo.21887403", None),
    ("Yang2026R14", "10.5281/zenodo.22069704", None),
    ("Yang2026R15", "10.5281/zenodo.24722511", None),
    ("Yang2026R16", "10.5281/zenodo.24722581", None),
    ("Yang2026R17", "10.5281/zenodo.25030085", None),
    ("Yang2026R18", "10.5281/zenodo.25030131", None),
    ("Yang2026R19", "10.5281/zenodo.25030209", None),
    ("Yang2026R20", "10.5281/zenodo.25179277", "10.5281/zenodo.25179276"),
    ("Yang2026R21", "10.5281/zenodo.25284190", "10.5281/zenodo.25221839"),
    ("Yang2026R22", "10.5281/zenodo.25226088", None),
    ("Yang2026R23", "10.5281/zenodo.25265366", None),
    ("Yang2026R24", "10.5281/zenodo.25265560", None),
    ("Yang2026Macaulay", "10.5281/zenodo.23373846", None),
    ("Yang2026Corrigendum", "10.5281/zenodo.25046132", None),
    ("Yang2026CBS4", "10.5281/zenodo.25182279", None),
    ("Yang2026CBS5", "10.5281/zenodo.25182657", None),
    ("Yang2026CBS7", "10.5281/zenodo.25220714", None),
    ("Yang2026CBS8", "10.5281/zenodo.25284779", "10.5281/zenodo.25284778"),
    ("Yang2026LeanV15", "10.5281/zenodo.25284657", "10.5281/zenodo.22070763"),
)


class GateError(ValueError):
    """Raised when a positional binding, arithmetic check, or hygiene rule fails."""


# --------------------------------------------------------------------------- byte-safe I/O
def check_hygiene_text(name: str, content: str, extra_denylist: tuple[str, ...] = ()) -> None:
    if "\r" in content:
        raise GateError(f"{name}: CR byte present")
    if DRIVE_PATH_RE.search(content):
        raise GateError(f"{name}: drive-letter path detected")
    low = content.lower().replace("/", "\\")
    for tok in HOST_PATH_TOKENS:
        if tok in low:
            raise GateError(f"{name}: host path token detected")
    if SUPERSEDED_R21_DOI in content:
        raise GateError(f"{name}: superseded R21 v1.0.0 DOI detected")
    for tok in VENDOR_SUBSTRINGS:
        if tok in low:
            raise GateError(f"{name}: forbidden model or vendor substring detected")
    if VENDOR_WORD_RE.search(content):
        raise GateError(f"{name}: forbidden model or vendor identifier detected")
    raw_low = content.lower()
    for tok in extra_denylist:
        if tok in raw_low:
            raise GateError(f"{name}: external denylist token detected")


def check_hygiene_bytes(name: str, raw: bytes, extra_denylist: tuple[str, ...] = ()) -> str:
    if b"\r" in raw:
        raise GateError(f"{name}: CR byte present in raw file")
    try:
        content = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise GateError(f"{name}: invalid UTF-8: {exc}") from exc
    check_hygiene_text(name, content, extra_denylist=extra_denylist)
    return content


def read_utf8_lf(path: Path) -> str:
    raw = path.read_bytes()
    if b"\r" in raw:
        raise GateError(f"{path.name}: CR byte present")
    return raw.decode("utf-8")


def load_denylist_file(path: Path) -> tuple[str, ...]:
    if not path.is_file():
        raise GateError(f"denylist file not found: {path}")
    tokens: list[str] = []
    for raw_line in path.read_bytes().decode("utf-8").splitlines():
        line = raw_line.strip().lower()
        if line and not line.startswith("#"):
            tokens.append(line)
    return tuple(tokens)


# --------------------------------------------------------------------------- independent arithmetic
def fmt_int(val: int) -> str:
    return f"{val:,}".replace(",", "{,}")


def parse_int(cell: str) -> int:
    s = cell.strip()
    m = re.fullmatch(r"\$(-?[0-9][0-9{,}]*)\$", s)
    if not m:
        raise GateError(f"expected a math integer cell, got {cell!r}")
    return int(m.group(1).replace("{,}", ""))


@lru_cache(None)
def stirling2(m: int, b: int) -> int:
    if m == 0 and b == 0:
        return 1
    if m == 0 or b == 0 or b > m:
        return 0
    return b * stirling2(m - 1, b) + stirling2(m - 1, b - 1)


def r_km(k: int, m: int) -> int:
    return sum(stirling2(m, b) * (1 << (m - b)) for b in range(1, min(k, m) + 1))


def a_km(k: int, m: int) -> int:
    out = 1
    for b in range(1, min(k, m) + 1):
        out *= (2 * b + 1) ** (stirling2(m, b) * (1 << (m - b)))
    return out


def poly_mul(p: list[int], q: list[int]) -> list[int]:
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def poly_pow(p: list[int], e: int) -> list[int]:
    res = [1]
    base = list(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def graded_z_poly(k: int, n: int) -> list[int]:
    full = (1 << n) - 1
    blocks = list(range(1, full))
    w_polys: dict[int, list[int]] = {}
    for bmask in blocks:
        m = n - bmask.bit_count()
        wp = [1]
        for b in range(1, min(k, m) + 1):
            wp = poly_mul(wp, poly_pow([1, 2 * b], stirling2(m, b) * (1 << (m - b))))
        wp[0] -= 1
        w_polys[bmask] = wp
    total = [0]
    for mask in range(1 << len(blocks)):
        chosen = [blocks[i] for i in range(len(blocks)) if (mask >> i) & 1]
        if any((chosen[i] | chosen[j]) == full for i in range(len(chosen)) for j in range(i + 1, len(chosen))):
            continue
        term = [1]
        for bmask in chosen:
            term = poly_mul(term, w_polys[bmask])
        if len(term) > len(total):
            total.extend([0] * (len(term) - len(total)))
        for idx, coeff in enumerate(term):
            total[idx] += coeff
    while len(total) > 1 and total[-1] == 0:
        total.pop()
    return total


def max_slots_formula(k: int, n: int) -> int:
    val = sum(math.comb(n, s) * r_km(k, s) for s in range(n // 2 + 1, n))
    if n % 2 == 0:
        val += (math.comb(n, n // 2) // 2) * r_km(k, n // 2)
    return val


def rising_binom(j: int, n: int) -> int:
    if j == 0:
        return 0 if n == 0 else 1
    if n <= 0:
        return 0
    return math.comb(n + j - 1, j)


def upper_shadow(d: int, x: int) -> int:
    rem = x
    j = d
    tot = 0
    while rem > 0 and j >= 1:
        a = j
        while math.comb(a + 1, j) <= rem:
            a += 1
        tot += math.comb(a + 1, j + 1)
        rem -= math.comb(a, j)
        j -= 1
    return tot


def phi_comp(d: int, x: int) -> int:
    if x == 0:
        return 0
    if d == 1:
        return x * (x + 1) // 2
    n = 1
    while rising_binom(d, n) < x:
        n += 1
    return rising_binom(d + 1, n) - upper_shadow(d - 1, rising_binom(d, n) - x)


def l_thresh(d: int, x: int) -> int:
    y = 0
    while y + 1 <= x and phi_comp(d - 1, y + 1) <= x:
        y += 1
    return y


def p_peel(d: int, x: int) -> int:
    return x - l_thresh(d, x)


def rm_dim(t: int, q: int) -> int:
    return sum(math.comb(q, ell) for ell in range(t + 1) if ell <= q)


def verify_horner_mini() -> None:
    """Independent exact-Fraction check of Theorem A3(iv) using only scalars in {1, rho}."""
    f_val = Fraction(3, 2)
    zero_s = (Fraction(0), Fraction(0))

    def s_add(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        if u == zero_s:
            return v
        if v == zero_s:
            return u
        return (u[0] + v[0] - f_val, u[1] + v[1] - f_val)

    def s_scale_raw(a: Fraction, u: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        if a == 0 or u == zero_s:
            return zero_s
        return (f_val + a * (u[0] - f_val), f_val + a * (u[1] - f_val))

    def tree_dist(a: tuple[int, ...], b: tuple[int, ...]) -> int:
        c = 0
        for x, y in zip(a, b):
            if x != y:
                break
            c += 1
        return len(a) + len(b) - 2 * c

    stream: list[tuple[tuple[int, ...], tuple[Fraction, Fraction]]] = [
        ((0, 1, 0), (f_val + Fraction(2), f_val + Fraction(1, 3))),
        ((0,), zero_s),
        ((0, 2), (f_val + Fraction(0), f_val + Fraction(5))),
        ((), (f_val + Fraction(1, 2), f_val + Fraction(0))),
        ((1,), (f_val + Fraction(3), f_val + Fraction(2))),
        ((0, 1, 0), (f_val + Fraction(1), f_val + Fraction(4))),
    ]
    for rho in (Fraction(2), Fraction(3, 5), Fraction(1)):
        used_scalars: set[Fraction] = set()

        def s_scale(a: Fraction, u: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
            used_scalars.add(a)
            return s_scale_raw(a, u)

        self_acc: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
        sub_acc: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
        children: dict[tuple[int, ...], set[tuple[int, ...]]] = {}
        for i, (node, payload) in enumerate(stream):
            chain = [node[:d] for d in range(len(node) + 1)]
            acc = zero_s
            for q, xq in enumerate(chain):
                if q < len(node):
                    eq = self_acc.get(xq, zero_s)
                    for ch in sorted(children.get(xq, ())):
                        if ch != chain[q + 1]:
                            eq = s_add(eq, s_scale(rho, sub_acc.get(ch, zero_s)))
                else:
                    eq = sub_acc.get(xq, zero_s)
                acc = eq if q == 0 else s_add(s_scale(rho, acc), eq)
            # Direct comparison
            direct = zero_s
            for j in range(i):
                nj, pj = stream[j]
                direct = s_add(direct, s_scale_raw(rho ** tree_dist(node, nj), pj))
            if acc != direct:
                raise GateError(f"Horner mini mismatch at rho={rho}, i={i}: {acc} != {direct}")
            # Bottom-up update carrying payload scaled by rho once per edge
            self_acc[node] = s_add(self_acc.get(node, zero_s), payload)
            cur = payload
            for q in range(len(node), -1, -1):
                xq = chain[q]
                sub_acc[xq] = s_add(sub_acc.get(xq, zero_s), cur)
                if q > 0:
                    children.setdefault(chain[q - 1], set()).add(xq)
                    cur = s_scale(rho, cur)
        if not used_scalars.issubset({Fraction(1), rho}):
            raise GateError(f"Horner mini used disallowed scalar(s): {used_scalars} at rho={rho}")


def count_vw_criterion() -> tuple[int, int, int]:
    total = 0
    hom = 0
    nonhom = 0
    for length, max_k in ((2, 5), (3, 5), (4, 4)):
        for kvec in itertools.product(range(1, max_k + 1), repeat=length):
            total += 1
            if all(kvec[i] == 1 or kvec[i] % kvec[i - 1] == 0 for i in range(1, length)):
                hom += 1
            else:
                nonhom += 1
    return total, hom, nonhom


def count_coboundary_by_p() -> dict[int, int]:
    return {p: sum(p ** (2 * h) for h in (1, 2, 3)) for p in (2, 3, 5, 7)}


def gaussian_binom_2(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= (1 << (n - i)) - 1
        den *= (1 << (i + 1)) - 1
    return num // den


def c4_vector_stats(kvec: tuple[int, ...]) -> tuple[int, int, int, int, bool]:
    """Return (additive_pairs, total_pairs, |L_K|, max_h_K, is_block_divisible) for width vector kvec."""
    h = len(kvec)
    is_bd = all(kvec[i] == 1 or kvec[i] % kvec[i - 1] == 0 for i in range(1, h))
    g_size = math.prod(kvec)
    total_pairs = g_size * g_size
    idx = 1
    prob = Fraction(1)
    for i in range(h - 1):
        if kvec[i + 1] > 1:
            qi = kvec[i] // math.gcd(kvec[i], kvec[i + 1])
            idx *= qi
            prob *= Fraction(qi + 1, 2 * qi)
    add_frac = total_pairs * prob
    if add_frac.denominator != 1:
        raise GateError(f"non-integer additive pair count for {kvec}: {add_frac}")
    ext = (*kvec, 1)
    s_sum = sum(
        Fraction(ext[i] - math.gcd(ext[i], ext[i + 1]), ext[i] * ext[i + 1])
        for i in range(h)
    )
    max_h = s_sum.numerator // s_sum.denominator
    return add_frac.numerator, total_pairs, g_size // idx, max_h, is_bd


def fnest_d3(limit: int) -> list[int]:
    best = [10**9] * (limit + 1)
    best[0] = 0
    for n in range(1, limit + 1):
        best[n] = min(best[n], n * (n + 1) // 2)

    def dfs(h1: int, h2: int, h3: int, h4: int) -> None:
        if h3 > limit:
            return
        if h4 < best[h3]:
            best[h3] = h4
        for g in (1, 2, 3):
            if g == 1:
                n1 = h1 + 1
                n2 = h2 + n1
                n3 = h3 + n2
            elif g == 2:
                n1 = h1
                n2 = h2 + n1
                n3 = h3 + n2
            else:
                n1, n2, n3 = h1, h2, h3 + h2
            n4 = h4 + n3
            if n3 <= limit and not all(n4 >= best[t] for t in range(n3, limit + 1)):
                dfs(n1, n2, n3, n4)

    dfs(1, 1, 1, 1)
    return best


def count_exact_band(d: int, n: int) -> int:
    @lru_cache(None)
    def dfs(rem: int, avail: tuple[int, ...], pend: tuple[int, ...], hsat: tuple[int, ...]) -> int:
        if rem == 0:
            return 1
        tot = 0
        for g in range(1, d + 1):
            gen: list[int] = []
            if g >= 2:
                gen.append(d - 1)
                for a in range(2, g):
                    gen.extend([d - a] * hsat[a - 2])
            units = list(pend) + gen
            if len(units) > len(avail):
                continue
            av = list(avail)
            pnext: list[int] = []
            ok = True
            for e in units:
                if not av or e < av[0]:
                    ok = False
                    break
                b = av.pop(0)
                if e > b:
                    pnext.extend(range(b + 1, e + 1))
            if not ok:
                continue
            hfull = [1, *hsat]
            for i in range(g, len(hfull)):
                hfull[i] = min(d, hfull[i] + hfull[i - 1])
            tot += dfs(rem - 1, tuple(av), tuple(sorted(pnext, reverse=True)), tuple(hfull[1:]))
        return tot

    return dfs(n - 1, tuple(range(d - 1, 0, -1)), (), (1,) * max(0, d - 2))


# --------------------------------------------------------------------------- TeX & BibTeX parsing
def extract_table(tex: str, label: str) -> tuple[list[str], list[list[str]]]:
    m = re.search(
        rf"\\label\{{{re.escape(label)}\}}.*?\\toprule\s*(.*?)\s*\\midrule\s*(.*?)\s*\\bottomrule",
        tex,
        re.DOTALL,
    )
    if not m:
        raise GateError(f"table '{label}' not found")
    header_raw = m.group(1).strip()
    if header_raw.endswith(r"\\"):
        header_raw = header_raw[:-2].strip()
    headers = [c.strip() for c in header_raw.split("&")]
    rows: list[list[str]] = []
    for raw_line in m.group(2).strip().splitlines():
        line = raw_line.strip()
        if not line or line == r"\midrule":
            continue
        if line.endswith(r"\\"):
            line = line[:-2].strip()
        rows.append([c.strip() for c in line.split("&")])
    return headers, rows


def parse_bib(bib_text: str) -> tuple[list[str], dict[str, str], dict[str, list[str]], dict[str, str]]:
    keys: list[str] = []
    dois: dict[str, str] = {}
    note_dois: dict[str, list[str]] = {}
    isbns: dict[str, str] = {}
    doi_pat = re.compile(r"10\.\d{4,9}/[^\s),};\"']+")
    entries = re.split(r"(?m)^(?=@\w+\s*\{)", bib_text)
    for ent in entries:
        km = re.match(r"@\w+\s*\{\s*([^,\s]+)\s*,", ent)
        if not km:
            continue
        key = km.group(1)
        keys.append(key)
        dm = re.search(r"\bdoi\s*=\s*\{([^}]+)\}", ent, re.IGNORECASE)
        if dm:
            dois[key] = dm.group(1).strip()
        im = re.search(r"\bisbn\s*=\s*\{([^}]+)\}", ent, re.IGNORECASE)
        if im:
            isbns[key] = im.group(1).strip()
        nm = re.search(r"\bnote\s*=\s*\{([^}]+)\}", ent, re.IGNORECASE)
        if nm:
            found = doi_pat.findall(nm.group(1))
            if found:
                note_dois[key] = found
    return keys, dois, note_dois, isbns


def parse_cff_ref_blocks(cff_text: str) -> list[tuple[str | None, list[str]]]:
    """Pure-stdlib extractor of (primary_doi, extra_identifier_dois) per CFF reference entry."""
    m = re.search(r"(?m)^references:\s*$", cff_text)
    if not m:
        raise GateError("CITATION.cff missing references section")
    body = cff_text[m.end() :]
    blocks = re.split(r"(?m)^(?=\s{2}-\s+type:)", body)
    out: list[tuple[str | None, list[str]]] = []
    for blk in blocks:
        if not re.match(r"\s{2}-\s+type:", blk):
            continue
        pm = re.search(r"(?m)^\s{4}doi:\s*(10\.\S+)", blk)
        primary = pm.group(1).strip().strip("\"'") if pm else None
        extras = [em.group(1).strip().strip("\"'") for em in re.finditer(r"(?m)^\s{8}value:\s*(10\.\S+)", blk)]
        out.append((primary, extras))
    return out


def strip_allowbreak(s: str) -> str:
    return s.replace(r"\allowbreak ", "").replace(r"\allowbreak", "")


def expected_theorem_check_rows(led: dict[str, Any], cache: dict[str, Any]) -> list[str]:
    """Build exact column-2 text for every row of tab:theorem-checks from ledger/cache."""
    ca = led["crossroad_A"]
    cb = led["crossroad_B"]
    cc = led["crossroad_C"]
    errs = ca["A1_2_maslov_analytic_bound"]["errors"]
    err_str = f"{errs['10']}, {errs['40']}, {errs['90']}"
    a1_cnt = ca["A1_2_maslov_analytic_bound"]["analytic_bound_checks"]
    a2_sem = fmt_int(ca["A2_prime_unconditional_and_streaming"]["semimodule_axiom_checks_s1_to_4"])
    a2_alt = fmt_int(ca["A2_prime_unconditional_and_streaming"]["alt_zero_independence_checks"])
    a2_nz_25 = ca["A2_prime_unconditional_and_streaming"]["cancel_amp_nonzero_rows"]["2/5"]
    a2_nz_1 = ca["A2_prime_unconditional_and_streaming"]["cancel_amp_nonzero_rows"]["1"]
    a3_raw = ca["A3_repaired_and_horner_lift"]["raw_scaling_all_a_witnesses"]
    a3_nf = ca["A3_repaired_and_horner_lift"]["non_faithful_R_ge0_x_Z_checks"]
    a3_ui = ca["A3_repaired_and_horner_lift"]["universal_A1_inequality_checks"]
    b0_pl = fmt_int(cb["B0_galois_and_unitriangular"]["Phi_L_adjunction_checks"])
    b0_pj = fmt_int(cb["B0_galois_and_unitriangular"]["P_J_adjunction_checks"])
    b0_lip = cb["B0_galois_and_unitriangular"]["P_D_1Lipschitz_monotone_checks"]
    b0_mat = cb["B0_galois_and_unitriangular"]["ext_g_lower_unitriangular_matrix_checks"]
    c1_ev = fmt_int(cc["C1_graded_and_compressed_guards"]["compressed_guard_n4_k1_to_3_evals"])
    w4a_p = cc["Wall4A_coprimality_upgrade"]["gcd_Mprime_nA_eq_1_pairs"]
    c2_tot = fmt_int(cache["c2_tot"])
    vw_tot, vw_hom, vw_non = cache["vw"]
    cob = cache["cob"]
    cob_tot = fmt_int(cache["cob_tot"])
    return [
        (
            r"Exact \texttt{Fraction} streaming on $14$ labels (incl.\ root $D_i = 0$) at "
            r"$\rho \in \{0, 1/3, 3/5, 1\}$; "
            f"${a1_cnt}$ IEEE~754 floating-point Maslov and tropical checks "
            rf"($\beta \in \{{10, 40, 90\}}$, max errors ${err_str}$, rounded to $6$ decimal places); "
            r"observable-LCA witnesses ($[1, 0]$ on \texttt{witTree3}, negative root, leaf-only); "
            r"all $6$ leaf pairs of \texttt{witTree4}"
        ),
        (
            f"${a2_sem}$ semimodule axiom checks and ${a2_alt}$ "
            r"$\odot_{\mathrm{alt}}$ independence checks ($s \in \{1, 2, 3, 4\}$); "
            f"${a2_nz_25}$ nonzero \\texttt{{CancelAmp}} rows at $\\rho = 2/5$ and "
            f"${a2_nz_1}$ at $\\rho = 1$; "
            r"balanced conflict $\sfK(3, 3)$ verified at $\lambda = 0$"
        ),
        (
            f"${a3_raw}$ raw-scaling witnesses; ${a3_nf}$ non-faithful "
            r"$\RR_{\ge 0} \times \ZZ$ checks; "
            f"${a3_ui}$ universal inequality checks; "
            r"$14/14$ exact \texttt{Fraction} Horner subtree-exclusion rows at each "
            r"$\rho \in \{2, 3/2, 1, 2/5\}$"
        ),
        (
            r"$T_{4, 2}$ triple counts $(24, 32)$; $T_{4, 2}^{(3)} \notin \classN_3$; "
            r"$P_3 \in \TD_3$ weight triples $(1, 2, 1)$ and $(2, 1, 1)$; "
            r"$B_3, B_4 \in \classG \setminus \TD$"
        ),
        (
            f"${b0_pl}$ checks of $\\Phid{{D - 1}} \\dashv L_D$; "
            f"${b0_pj}$ checks of $P_D \\dashv J_D$; "
            f"${b0_lip}$ monotonicity and $1$-Lipschitz checks; "
            r"$q = 3$ subspace adjunction $\mathcal{D} \dashv \mathcal{U}$; "
            f"${b0_mat}$ lower-unitriangular $\\ext_g$ matrix checks "
            r"(mod-$2$ order $8$ at $g = 1$, $D \in \{3, 4, 5\}$)"
        ),
        (
            r"$P_3(1..10)$ and fibers $\{5\}, \{6, 7\}, \{8, 9, 10\}$; "
            r"word $GG$ fiber sizes $\{0 : 6, 1 : 2\}$; "
            r"six holes $\{2, 5, 8, 12, 23, 33\}$; "
            r"interval induction $m = 8..30$; "
            r"$\Fnest{3}$ dips $(15, 14)$ and $(36, 34)$; "
            r"$D \in \{8, 9, 10\}$ band counts"
        ),
        (
            f"${c1_ev}$ exhaustive $R^4$ evaluations of the $m$-cycle guard $\\gamma_g^{{\\mathrm{{comp}}}}$ plus "
            r"$160$ $\bot^4$ checks across $32, 62, 66$ proper gap orbits at $n = 4$, "
            r"$k = 1, 2, 3$ (max $1$ signature detector saved at $n = 4$); "
            r"Table~\ref{tab:graded-Z}; EKR $(4, 12)$ at $(5, 2, 2)$"
        ),
        (
            f"${w4a_p}$ pairs ($n \\in \\{{3..9\\}}$, $k \\in \\{{1..5\\}}$) confirming "
            r"$\gcd(M'(n, k), n A(k, n - 1)) = 1$; composite base $9$ at $b = 4$ in $A(4, 4)$"
        ),
        (
            r"Unnormalized $\powp$ invariance; $p = 2$ polarization and rank-$1$ lift "
            rf"($m = 1, 2, 3$); ${c2_tot}$ connecting-cocycle checks for~\eqref{{eq:rq-lift}} "
            r"(Table~\ref{tab:c2-checks})"
        ),
        r"Exact factorization and $N$-divisibility checks ($N \in \{2, 3, 5, 12\}$)",
        (
            f"${vw_tot}$ width vectors of lengths $2, 3, 4$ "
            f"(${vw_hom}$ homomorphic, ${vw_non}$ non-homomorphic); "
            f"${cob_tot}$ exact integer coboundary pairs "
            f"($p = 2$: ${cob[2]}$, $p = 3$: ${cob[3]}$, "
            f"$p = 5$: ${fmt_int(cob[5])}$, $p = 7$: ${fmt_int(cob[7])}$)"
        ),
    ]


def expected_ext_check_rows(ext_led: dict[str, Any]) -> list[str]:
    """Build exact column-2 text for every row of tab:ext-checks from the extension ledger."""
    s1 = ext_led["section_1_pure_cbs"]
    s2 = ext_led["section_2_cross_domain"]
    a3 = s2["A3_plus_endomorphism_semiring"]
    b1 = s1["B1_i_plus_uniform_fibers"]
    b2 = s2["B2_maximal_adjunction_subsystem"]
    c1 = s2["C1_iv_plus_optimal_guard"]
    c2 = s2["C2_plus_mixed_class_rank"]
    c4 = s1["C4_plus_variable_width"]
    bt = a3["binary_triple_counts"]
    pc = a3["pair_checks_by_s"]
    b2s = b2["subspace_enumeration"]
    r0 = c2["r0_N2_realizable_counts"]
    r1 = c2["r1_p3_N2_general_combos"]
    return [
        (
            f"Binary-matrix triples for $s = 1, 2, 3$ (${bt['s=1']}, {bt['s=2']}, {fmt_int(bt['s=3'])}$); "
            f"pair checks ${pc['s=1']}, {fmt_int(pc['s=2'])}, {fmt_int(pc['s=3'])}$; "
            f"${fmt_int(a3['assoc_dist_triple_checks'])}$ associativity and distributivity triple checks; "
            r"positive-monomial \texttt{Fraction} conjugation; "
            f"${a3['m2_boolean_assignments_tested']}$ Boolean assignments on $2 \\times 2$ matrix units "
            f"(${a3['m2_valid_boolean_characters']}$ valid); "
            f"${a3['bxm2_obstruction_cases_verified']}$ $\\BB \\times M_2(\\RR_{{\\ge 0}})$ obstructions ($s = 1..3$); "
            r"$S_n$ admissible dims in $s = 1..6$ ($n = 2$: $\{2, 4, 6\}$, $n = 3$: $\{3, 6\}$)"
        ),
        (
            r"Exact fiber identities $P_D^{-1}(1) = \{2, \dots, D + 1\}$ and $P_D^{-1}(2) = \{D + 2\}$ "
            f"for $D = {b1['degree_range'][0]}..{b1['degree_range'][1]}$ (${b1['degrees_checked']}$ degrees); "
            f"${b1['endpoint_identity_checks']}$ endpoint identity checks ($d = 1..9$, $n = 0..8$)"
        ),
        (
            r"Exhaustive $\FF_2$-subspace enumerations at $q = 1, 2, 3$: "
            f"${b2s['q=1']['total']}$ (${b2s['q=1']['surviving_flag']}$ flag, ${b2s['q=1']['rejected_off_flag']}$ rejected), "
            f"${b2s['q=2']['total']}$ (${b2s['q=2']['surviving_flag']}$, ${b2s['q=2']['rejected_off_flag']}$), "
            f"and ${fmt_int(b2s['q=3']['total'])}$ (${b2s['q=3']['surviving_flag']}$, ${fmt_int(b2s['q=3']['rejected_off_flag'])}$); "
            f"band-height intertwining over ${fmt_int(b2['chain_positions_checked'])}$ chain positions "
            f"($D = {b2['band_height_D_range'][0]}..{b2['band_height_D_range'][1]}$, "
            f"$q = {b2['band_height_q_range'][0]}..{b2['band_height_q_range'][1]}$)"
        ),
        (
            f"${c1['kn_pairs_checked']}$ $(k, n)$ pairs "
            r"$(1, 2), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (3, 4)$; "
            f"${c1['total_orbits']}$ proper gap orbits; "
            f"${fmt_int(c1['total_rn_evals'])}$ exhaustive $R^n$ evaluations plus "
            f"${c1['total_bot_evals']}$ $\\bot^n$ checks of $\\gamma_g^{{\\mathrm{{opt}}}}$ "
            r"vs.\ full guard~\cite[eq.~(5.5)]{Yang2026R19}; "
            f"${c1['set_cover_targets_checked']}$ exact minimum set-cover lower-bound checks"
        ),
        (
            f"${c2['exhaustive_classes_constructed']}$ exhaustive classes over "
            r"$(3, 1), (3, 2), (3, 3), (5, 1), (5, 2)$ ($m = 1..3$; "
            f"${fmt_int(c2['exhaustive_group_pair_checks'])}$ exhaustive plus "
            f"${fmt_int(c2['structured_sample_pair_checks'])}$ structured-sample pair checks); "
            f"${c2['representative_34_53_classes']}$ representative $(3, 4)$ and $(5, 3)$ classes "
            f"(${fmt_int(c2['representative_34_53_pair_checks'])}$ pair checks); "
            f"${c2['p3_N4_nondegenerate_skew_count']}$ nondegenerate skew forms and "
            f"${fmt_int(c2['p3_N4_nondegenerate_saving_classes'])}$ saving classes at $(3, 4)$; "
            f"exhaustive $r = 0, N = 2$ realizable counts "
            f"${r0['p=3,m=1'][0]}/{r0['p=3,m=1'][1]}, {r0['p=3,m=2'][0]}/{r0['p=3,m=2'][1]}, {r0['p=3,m=3'][0]}/{r0['p=3,m=3'][1]}$ "
            r"($p = 3$, $m = 1..3$) and "
            f"${r0['p=5,m=1'][0]}/{r0['p=5,m=1'][1]}, {r0['p=5,m=2'][0]}/{r0['p=5,m=2'][1]}$ "
            f"($p = 5$, $m = 1, 2$; ${fmt_int(c2['r0_N2_generator_lift_combos'])}$ generator-lift pairs); "
            f"exhaustive general $r = 1, p = 3, N = 2$ combos "
            f"(${fmt_int(r1['m=1'])}$ at $m = 1$, ${fmt_int(r1['m=2'])}$ at $m = 2$)"
        ),
        (
            f"${c4['width_vectors_tested']}$ width vectors (${c4['len_le4_max4_count']}$ of length at most $4$ "
            r"in $\{1..4\}$ plus $8$ mixed extras; "
            f"${c4['block_divisible_count']}$ block-divisible, ${c4['non_block_divisible_count']}$ non-block-divisible); "
            f"${fmt_int(c4['total_ordered_pairs'])}$ ordered pairs (${fmt_int(c4['total_additive_pairs'])}$ additive); "
            f"$(2, 6, 12, 1, 3, 9)$ on ${fmt_int(c4['two_block_2_6_12_1_3_9_elements_checked'])}$ elements "
            f"($\\max h_K = {c4['two_block_2_6_12_1_3_9_max_h_K']}$); "
            r"Table~\ref{tab:c4-spotlight}; negative checks at $(2, 3)$ and $(2, 3, 2)$; "
            f"${c4['nondivisible_transition_checks']}$ nondivisible and "
            f"${c4['divisible_transition_checks']}$ divisible transition checks"
        ),
    ]


# --------------------------------------------------------------------------- cache & cross-checks
def build_cache(ledger: dict[str, Any], ext_ledger: dict[str, Any]) -> dict[str, Any]:
    cache: dict[str, Any] = {"ledger": ledger, "ext_ledger": ext_ledger}

    # Crossroad A
    if math.comb(8, 3) != 56 or 4 * math.comb(2, 2) * 6 != 24 or math.comb(4, 3) * 8 != 32:
        raise GateError("T_{4,2} triple count mismatch")
    if phi_comp(1, 4) != 10:
        raise GateError("Phi_1(4) != 10")
    ca = ledger["crossroad_A"]
    if ca["A1_2_maslov_analytic_bound"]["analytic_bound_checks"] != 13 * 3:
        raise GateError("Maslov check count != 39")
    if ca["A2_prime_unconditional_and_streaming"]["semimodule_axiom_checks_s1_to_4"] != 1024:
        raise GateError("semimodule check count != 1024")
    if ca["A2_prime_unconditional_and_streaming"]["alt_zero_independence_checks"] != 1024:
        raise GateError("alt_zero check count != 1024")
    if ca["A3_repaired_and_horner_lift"]["non_faithful_R_ge0_x_Z_checks"] != 180:
        raise GateError("non-faithful check count != 180")
    if ca["A3_repaired_and_horner_lift"]["universal_A1_inequality_checks"] != 49:
        raise GateError("universal A1 inequality check count != 49")
    if ca["A4_tree_separation_repaired"]["T42_weak_ultrametric_strict_vs_equilateral"] != [24, 32]:
        raise GateError("ledger T_{4,2} mismatch")

    # Crossroad B
    phi2 = [phi_comp(2, y) for y in range(8)]
    l3 = [l_thresh(3, x) for x in range(1, 11)]
    p3 = [p_peel(3, x) for x in range(1, 11)]
    if p3 != [0, 1, 1, 1, 2, 3, 3, 4, 4, 4]:
        raise GateError(f"P_3(1..10) mismatch: {p3}")
    if p_peel(3, 11) != 5:
        raise GateError("P_3(11) != 5")
    if [p_peel(4, x) for x in (1, 2, 4)] != [0, 1, 1]:
        raise GateError("P_4(1,2,4) mismatch")
    u2 = [upper_shadow(2, x) for x in range(1, 6)]
    if u2 != [1, 2, 4, 5, 7]:
        raise GateError("U_2(1..5) mismatch")
    fibs = {
        "2": [x for x in range(5, 11) if p3[x - 1] == 2],
        "3": [x for x in range(5, 11) if p3[x - 1] == 3],
        "4": [x for x in range(5, 11) if p3[x - 1] == 4],
    }
    if fibs != {"2": [5], "3": [6, 7], "4": [8, 9, 10]}:
        raise GateError(f"P_3 fibers mismatch: {fibs}")
    gg_counts = {0: 0, 1: 0}
    for a in (0, 1):
        for alpha in (0, 1):
            for _gamma in (0, 1):
                gg_counts[a & alpha] += 1
    if gg_counts != {0: 6, 1: 2}:
        raise GateError("GG fiber mismatch")
    tris = [j * (j + 1) // 2 for j in range(1, 9)]
    ach = {0}
    for tv in tris:
        ach |= {s + tv for s in ach}
    holes = sorted(c for c in range(87) if c not in ach)
    if holes != [2, 5, 8, 12, 23, 33] or sum(tris) != 120 or 9 * 10 // 2 != 45:
        raise GateError("six-hole subset sums mismatch")
    fn3 = fnest_d3(20)
    if (fn3[8], fn3[9], fn3[18], fn3[19]) != (15, 14, 36, 34):
        raise GateError("F_3^nest dips mismatch")
    band_counts = {
        8: [count_exact_band(8, n) for n in (7, 8, 9)],
        9: [count_exact_band(9, n) for n in (8, 9, 10)],
        10: [count_exact_band(10, n) for n in (9, 10, 11)],
    }
    if band_counts != {8: [46, 46, 52], 9: [56, 55, 61], 10: [71, 70, 77]}:
        raise GateError(f"D=8..10 band counts mismatch: {band_counts}")
    # Verify exact Reed-Muller Pascal identities across 0 <= t <= 6, 1 <= q <= 6
    for t in range(7):
        for q in range(1, 7):
            want_q = rm_dim(t - 1, q) if t >= 1 else 0
            if rm_dim(t, q + 1) - rm_dim(t, q) != want_q:
                raise GateError(f"RM Pascal q-diff mismatch at t={t}, q={q}")
            if rm_dim(t + 1, q) - rm_dim(t, q) != math.comb(q, t + 1):
                raise GateError(f"RM Pascal t-diff mismatch at t={t}, q={q}")
    cb = ledger["crossroad_B"]
    if cb["B1_scoped_pillars"]["P3_1_to_10"] != p3:
        raise GateError("ledger P_3 mismatch")
    if cb["B1_scoped_pillars"]["P3_nonuniform_fibers_B3_3"] != fibs:
        raise GateError("ledger P_3 fibers mismatch")
    if cb["B1_scoped_pillars"]["six_holes_D3"] != holes:
        raise GateError("ledger six holes mismatch")
    if cb["B1_scoped_pillars"]["r16_singular_GG_fiber_sizes"] != {"0": 6, "1": 2}:
        raise GateError("ledger GG fibers mismatch")
    cache.update({"phi2": phi2, "l3": l3, "p3": p3, "u2": u2, "holes": holes, "band_counts": band_counts})

    # Crossroad C1
    graded: dict[tuple[int, int], tuple[int, int, int, int]] = {}
    for n in (3, 4):
        for k in (1, 2):
            zp = graded_z_poly(k, n)
            deg = len(zp) - 1
            if deg != max_slots_formula(k, n):
                raise GateError(f"deg Z mismatch at (n={n}, k={k})")
            val1 = sum(zp)
            ek = a_km(k, n - 1)
            if n == 3:
                di, da = 1, 1
            else:
                a2 = a_km(k, 2)
                di, da = (2 * a2 - 1) ** 3, a2**3
            fib = (ek ** (n - 1)) * (ek * di + 2 * n * da)
            if val1 != fib:
                raise GateError(f"Z(1) != fiber at (n={n}, k={k})")
            graded[(n, k)] = (zp[0], zp[1], deg, val1)
    cc = ledger["crossroad_C"]
    for (n, k), (z0, z1, deg, val1) in graded.items():
        rec = cc["C1_graded_and_compressed_guards"]["graded_partition_polynomials"][f"n={n},k={k}"]
        if (rec["z0"], rec["z1"], rec["deg_eq_max_slots"], rec["Z_at_1_eq_fiber"]) != (z0, z1, deg, val1):
            raise GateError(f"ledger graded Z mismatch at (n={n}, k={k})")
    orbits_n4 = {k: sum(math.comb(4, m) * r_km(k, m) for m in (1, 2, 3)) for k in (1, 2, 3)}
    if orbits_n4 != {1: 32, 2: 62, 3: 66}:
        raise GateError("n=4 orbit counts mismatch")
    evals_n4 = sum(orbits_n4[k] * ((2 * k + 1) ** 4) for k in (1, 2, 3))
    if evals_n4 != 199808 or cc["C1_graded_and_compressed_guards"]["compressed_guard_n4_k1_to_3_evals"] != 199808:
        raise GateError("199,808 compressed guard eval mismatch")
    if (math.comb(4, 1), r_km(2, 2) * math.comb(4, 1)) != (4, 12):
        raise GateError("EKR (5,2,2) mismatch")
    diff4 = {}
    for k in (1, 2):
        a2 = a_km(k, 2)
        di = (2 * a2 - 1) ** 3
        da = a2**3
        dn = 4 * ((a2 - 1) ** 3)
        diff4[k] = (di, da, di - da - dn, dn)
    if diff4[1] != (4913, 729, 2136, 2048) or diff4[2] != (704969, 91125, 273108, 340736):
        raise GateError("n=4 diffuse 3-way mismatch")
    cache.update({"graded": graded, "orbits_n4": orbits_n4, "evals_n4": evals_n4, "diff4": diff4})

    # Wall 4A
    coprime = 0
    for n in range(3, 10):
        for k in range(1, 6):
            ek = a_km(k, n - 1)
            mp = (ek + 2 * n) // math.gcd(ek, n)
            if math.gcd(mp, n * ek) != 1 or mp % 2 != 1:
                raise GateError(f"Wall 4A failure at (n={n}, k={k})")
            coprime += 1
    if coprime != 35 or cc["Wall4A_coprimality_upgrade"]["gcd_Mprime_nA_eq_1_pairs"] != 35:
        raise GateError("Wall 4A pair count != 35")

    # C2
    rq = cc["C2_repaired_and_sharpened"]["explicit_r_eq_q_realizations"]
    exh_sum = 0
    samp_sum = 0
    for rec in rq.values():
        if rec["mode"] == "exhaustive":
            exh_sum += rec["connecting_pair_checks_m1_to_3"]
        else:
            samp_sum += rec["connecting_pair_checks_m1_to_3"]
    if exh_sum != 29004 or samp_sum != 2415 or exh_sum + samp_sum != 31419:
        raise GateError(f"C2 totals mismatch: {exh_sum}, {samp_sum}")
    cache.update({"c2_exh": exh_sum, "c2_samp": samp_sum, "c2_tot": exh_sum + samp_sum})

    # C4
    vw_tot, vw_hom, vw_non = count_vw_criterion()
    if (vw_tot, vw_hom, vw_non) != (406, 151, 255):
        raise GateError("C4 width vector counts mismatch")
    c4_rec = cc["C4_cbs_d08_homomorphism_and_coboundary"]
    if (
        c4_rec["variable_width_vectors_tested"],
        c4_rec["homomorphic_count"],
        c4_rec["non_homomorphic_count"],
    ) != (406, 151, 255):
        raise GateError("ledger C4 width counts mismatch")
    cob = count_coboundary_by_p()
    cob_tot = sum(cob.values())
    if cob != {2: 84, 3: 819, 5: 16275, 7: 120099} or cob_tot != 137277:
        raise GateError("C4 coboundary counts mismatch")
    if c4_rec["total_coboundary_checks"] != cob_tot:
        raise GateError("ledger C4 coboundary total mismatch")
    cache.update({"vw": (vw_tot, vw_hom, vw_non), "cob": cob, "cob_tot": cob_tot})

    # Real mini Horner subtree-exclusion recurrence check in exact Fraction
    verify_horner_mini()

    # Independent cross-checks of the companion extension ledger
    es1 = ext_ledger["section_1_pure_cbs"]
    es2 = ext_ledger["section_2_cross_domain"]
    a3e = es2["A3_plus_endomorphism_semiring"]
    for s in (1, 2, 3):
        want_bt = sum(math.comb(s, c) * ((1 << s) - 1) ** c * (1 + (1 << (s - c))) for c in range(s + 1))
        if a3e["binary_triple_counts"][f"s={s}"] != want_bt:
            raise GateError(f"A3+ binary triple count mismatch at s={s}")
    if a3e["pair_checks_by_s"] != {"s=1": 25, "s=2": 1681, "s=3": 9928}:
        raise GateError("A3+ pair checks mismatch")
    if a3e["assoc_dist_triple_checks"] != 125 + 2744 + 512:
        raise GateError("A3+ assoc/dist triple count mismatch")
    if a3e["sn_admissible_dimensions_s1_to_6"] != {"n=2": [2, 4, 6], "n=3": [3, 6]}:
        raise GateError("A3+ S_n hierarchy mismatch")

    b1e = es1["B1_i_plus_uniform_fibers"]
    for deg in range(3, 26):
        f0 = [x for x in range(deg + 4) if p_peel(deg, x) == 0]
        f1 = [x for x in range(deg + 4) if p_peel(deg, x) == 1]
        f2 = [x for x in range(deg + 4) if p_peel(deg, x) == 2]
        if f0 != [0, 1] or f1 != list(range(2, deg + 2)) or f2 != [deg + 2] or p_peel(deg, deg + 3) != 3:
            raise GateError(f"B1(i)+ fiber mismatch at D={deg}")
    if b1e["degrees_checked"] != 23 or b1e["endpoint_identity_checks"] != 81:
        raise GateError("B1(i)+ count mismatch")

    b2e = es2["B2_maximal_adjunction_subsystem"]
    for q in (1, 2, 3):
        tot_sub = sum(gaussian_binom_2(1 << q, k) for k in range((1 << q) + 1))
        rec = b2e["subspace_enumeration"][f"q={q}"]
        if (rec["total"], rec["surviving_flag"], rec["rejected_off_flag"]) != (tot_sub, q + 2, tot_sub - q - 2):
            raise GateError(f"B2 subspace count mismatch at q={q}")
    want_chain = sum(rising_binom(d, q + 1) + 1 for d in range(2, 9) for q in range(1, 8))
    if want_chain != 24307 or b2e["chain_positions_checked"] != want_chain:
        raise GateError(f"B2 chain position mismatch: {want_chain}")

    c1e = es2["C1_iv_plus_optimal_guard"]
    kn_pairs = [(1, 2), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (3, 4)]
    tot_orb = 0
    tot_rn = 0
    for k, n in kn_pairs:
        orb = sum(math.comb(n, m) * r_km(k, m) for m in range(1, n))
        ev = orb * ((2 * k + 1) ** n)
        rec = c1e["per_pair"][f"k={k},n={n}"]
        if rec["orbits"] != orb or rec["rn_evals"] != ev:
            raise GateError(f"C1(iv)+ mismatch at (k={k}, n={n})")
        tot_orb += orb
        tot_rn += ev
    if (tot_orb, tot_rn) != (197, 205735) or c1e["total_orbits"] != tot_orb or c1e["total_rn_evals"] != tot_rn:
        raise GateError(f"C1(iv)+ totals mismatch: {(tot_orb, tot_rn)}")
    if c1e["total_bot_evals"] != 197 or c1e["set_cover_targets_checked"] != 61:
        raise GateError("C1(iv)+ bot/set-cover mismatch")

    c2e = es2["C2_plus_mixed_class_rank"]
    want_cls = sum(p ** (n * (n + 1) // 2) for p, n in ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2)))
    if want_cls != 889 or c2e["exhaustive_classes_constructed"] != 889:
        raise GateError("C2+ class count mismatch")
    want_exh = 3 * (3 * 9 + 27 * 81 + 5 * 25)
    if want_exh != 7017 or c2e["exhaustive_group_pair_checks"] != 7017:
        raise GateError("C2+ exhaustive pair check mismatch")
    rk2_34 = 2 * ((3**4 - 1) * (3**3 - 1) // ((3**2 - 1) * (3 - 1)))
    nd_34 = 3**6 - 1 - rk2_34
    if nd_34 != 468 or nd_34 * (3**4 - 1) != 37440:
        raise GateError("C2+ (3,4) nondegenerate count mismatch")
    if c2e["p3_N4_nondegenerate_skew_count"] != 468 or c2e["p3_N4_nondegenerate_saving_classes"] != 37440:
        raise GateError("C2+ ledger (3,4) mismatch")
    if c2e["r0_N2_realizable_counts"] != {
        "p=3,m=1": [25, 27],
        "p=3,m=2": [9, 27],
        "p=3,m=3": [9, 27],
        "p=5,m=1": [121, 125],
        "p=5,m=2": [25, 125],
    }:
        raise GateError("C2+ r=0 N=2 counts mismatch")

    c4e = es1["C4_plus_variable_width"]
    base_vecs = [kv for length in range(1, 5) for kv in itertools.product(range(1, 5), repeat=length)]
    extra_vecs = [tuple(v) for v in c4e["extra_mixed_vectors"]]
    all_vecs = base_vecs + extra_vecs
    bd_cnt = 0
    nbd_cnt = 0
    tot_ord = 0
    tot_add = 0
    for kv in all_vecs:
        ap, tp, _lk, _mh, is_bd = c4_vector_stats(kv)
        tot_ord += tp
        tot_add += ap
        if is_bd:
            bd_cnt += 1
        else:
            nbd_cnt += 1
    if (len(base_vecs), len(all_vecs), bd_cnt, nbd_cnt, tot_ord, tot_add) != (340, 348, 144, 204, 928139, 597152):
        raise GateError("C4+ 348-vector totals mismatch")
    if (
        c4e["width_vectors_tested"],
        c4e["block_divisible_count"],
        c4e["non_block_divisible_count"],
        c4e["total_ordered_pairs"],
        c4e["total_additive_pairs"],
    ) != (348, 144, 204, 928139, 597152):
        raise GateError("C4+ ledger totals mismatch")
    _, _, lk_2blk, mh_2blk, _ = c4_vector_stats((2, 6, 12, 1, 3, 9))
    if lk_2blk != 3888 or mh_2blk != 1 or c4e["two_block_2_6_12_1_3_9_elements_checked"] != 3888:
        raise GateError("C4+ two-block (2,6,12,1,3,9) mismatch")
    spotlight_cache: dict[tuple[int, ...], tuple[int, int, int, int]] = {}
    for kstr, rec in c4e["spotlight_vectors"].items():
        kv = tuple(int(tok) for tok in kstr.strip("()").split(","))
        ap, tp, lk, mh, _ = c4_vector_stats(kv)
        if (rec["additive_pairs"], rec["total_pairs"], rec["L_K_size"], rec["max_h_K"]) != (ap, tp, lk, mh):
            raise GateError(f"C4+ spotlight mismatch at {kv}")
        spotlight_cache[kv] = (ap, tp, lk, mh)
    nd_tr = sum(1 for a in range(2, 16) for b in range(2, 16) if b % a != 0)
    dv_tr = sum(1 for a in range(2, 16) for b in range(2, 16) if b % a == 0)
    if (nd_tr, dv_tr) != (166, 30) or c4e["nondivisible_transition_checks"] != 166 or c4e["divisible_transition_checks"] != 30:
        raise GateError("C4+ transition counts mismatch")
    cache["c4_spotlight"] = spotlight_cache
    return cache


# --------------------------------------------------------------------------- manifest builder
def build_manifest(bib_text: str) -> dict[str, Any]:
    _, dois, note_dois, isbns = parse_bib(bib_text)
    return {
        "schema_version": "1.1",
        "release": "carrier-cbs-crossroads",
        "version": "1.0.0",
        "locked_artifacts": {
            "src/verify_l5_crossroads_v2.py": {
                "bytes": 99381,
                "sha256": "22010d14222ecf9bc92aa3744d4d593a042f65a1534b89dc1f10e119c8f63a50",
            },
            "data/l5_crossroads_v2_verification.json": {
                "bytes": 6504,
                "sha256": "ae88312467738a9552ac527e029d90915658fb9596c587b119829aa99b7b56ec",
            },
            "src/verify_l5_extensions.py": {
                "bytes": 90140,
                "sha256": "639d880f34113ba1024e166260f50d2942d88001ed6050e12c70d9dc898d3826",
            },
            "data/l5_extensions_verification.json": {
                "bytes": 6411,
                "sha256": "6a137325a5df03f95fb8fb855e3d6912c0882e5b93762949d8ac091f14789933",
            },
            "data/data_manifest_sha256.json": {
                "bytes": 1989,
                "sha256": "cf335297af250802e91f2c2ab1248cb1a9b98a6d103b7c1e8d6dff7cf93ccdf0",
            },
        },
        "dois": dois,
        "note_dois": note_dois,
        "isbns": isbns,
        "bib_entry_count": 36,
        "tables": {
            "tab:main-results": {
                "file": S01,
                "headers": ["Result (tag)", "Mathematical content", "Classification", "Evidence"],
                "expected_rows": [
                    [r"Theorem~\ref{thm:A1} (A1)", "Rooted-tree LCA semiring factorization and stream", "bridge", "proved"],
                    [r"Corollary~\ref{cor:A1-spec} (A1)", "Four specializations of the tree-kernel recurrence", "bridge", "proved"],
                    [r"Theorem~\ref{thm:A2} (A2')", r"Uniqueness of $\odot_f$ from (D) and (U), defect law", "bridge", "proved"],
                    [r"Theorem~\ref{thm:A3} (A3)", "Semiring action law, A1 inequality, Horner lift", "obstruction, lift", "proved"],
                    [r"Theorem~\ref{thm:A3plus} (A3+)", r"Endomorphism semiring $\EndS_s$ and $S_n$ hierarchy", "classification", "proved"],
                    [r"Proposition~\ref{prop:A4} (A4)", r"Tree-class incomparability for all $L \ge 2$", "separation", "proved"],
                    [r"Remark~\ref{rem:B0} (B0)", r"Galois adjunctions and lower-unitriangular $\ext_g$", "generic parallel", "proved"],
                    [r"Theorem~\ref{thm:B1} (B1)", r"Four-pillar separation for all $D \ge 3$", "scoped separation", "proved"],
                    [r"Theorem~\ref{thm:B2} (B2)", "Maximal simultaneous-adjunction subsystem", "bridge, rigidity", "proved"],
                    [r"Theorem~\ref{thm:C1} (C1)", r"Graded $\mathcal{Z}_{k,n}(z)$, capacities, exact $P_{\min}$ guards", "bridge", "proved"],
                    [r"Proposition~\ref{prop:W4A} (W4A)", r"Exact coprimality $\gcd(M'(n,k), n A(k,n-1)) = 1$", "separation wall", "proved"],
                    [r"Theorem~\ref{thm:C2} (C2+)", r"All-class $r_{\min}^{(m)}(\omega, \ell)$ and action-rank rigidity", "wall and lift", "proved"],
                    [r"Proposition~\ref{prop:C3} (C3)", r"Completion $\Gr(\smon) \cong (\RR^s,+)$, triviality", "separation wall", "proved"],
                    [r"Theorem~\ref{thm:C4} (C4)", "Variable-width criterion and integer coboundary", "cohomological", "proved"],
                    [r"Theorem~\ref{thm:C4plus} (C4+)", r"Block-divisible Bockstein, defects, and $L_K$", "cohomological", "proved"],
                ],
            },
            "tab:homonyms": {
                "file": S02,
                "headers": ["Symbol or term", "Distinct meanings kept separate", "Disambiguated notation"],
                "expected_rows": [
                    [r"$D$, $D_n(k)$, $D_i$, $D_{t,q}$", r"Diffuse cover ratio vs.\ multichain degree, prefix depth, and Reed--Muller dimension", r"$D_n(k)$ explicit with both arguments; $D$, $D_i$, $D_{t,q}$"],
                    [r"$(n, k)$ vs.\ $O_{k, n}$", r"Arity $n$ first in $(n, k)$ and $D_n(k)$; width $k$ first in $M_k$ and $O_{k, n}$", r"$(n, k) \leftrightarrow O_{k, n}$ always aligned"],
                    ["Clone counts", r"Layer count, fixed-base fiber, $R$-preserving restriction count, unreduced and reduced moduli", r"$\lvert L(n,k)\rvert$, $\fib_n(k)$, $\lvert O_{k,n}\rvert$, $M(n,k)$, $M'(n,k)$"],
                    [r"$\Phi$", r"Complementary Macaulay map vs.\ maximality map~\cite{Yang2026Maximality} vs.\ carry negation bijection", r"$\Phid{D}$ (\texttt{Macaulay.Phi}), \texttt{CbMax.Phi}, $\Phi_K$"],
                    [r"$S_D$ vs.\ $\partial^D$", r"Green hyperplane restriction vs.\ multiset lower shadow", r"$S_D(x) = x - x_{\langle D\rangle}$ vs.\ $\partial^D(x) = x_{\langle D\rangle}$"],
                    [r"$\mu$", r"Decoded mass on $\smon$ vs.\ Boolean M\"obius transform", r"$\mu : \smon \to \RR_{\ge 0}^s$ vs.\ $\mathcal{M}_{\mathrm{ANF}}$"],
                    ["peeling (item~29)", r"Degree subtraction in~\cite{Yang2026R16} vs.\ backward peel vs.\ subadditive inequality in~\cite{Yang2026CBS4}", r"$\mathrm{RM}\text{-}\mathrm{peel}$, $P_D^{\mathrm{Mac}} = P_D$, $(L_\Phi)$"],
                    [r"defect / $\Delta$ (item~30)", r"Collision defect vs.\ word deficit vs.\ diffuse discrepancy", r"$\Delta_2^{\mathrm{EDROH}}, \Delta_f^{(s)}$, $\Delta_d^{\mathrm{word}}(w)$, $\Delta_{\mathrm{diff}}(n,k)$"],
                    ["odd (item~31)", r"Odd prime characteristic/exponent~\cite{Yang2026R19} vs.\ odd flat carrier ($2k+1$ atoms)", r"odd prime $p \ge 3$ vs.\ odd flat carrier $M_k$"],
                    ["rooted tree (item~32)", r"Unordered fan-in $\ge 2$ tree vs.\ ordered $L$-tree vs.\ prefix label tree", r"\texttt{GTree}/\texttt{BTree}, $L$-tree, prefix tree"],
                ],
            },
            "tab:defect-boundaries": {
                "file": S03,
                "headers": [
                    r"State $y \in A_f^{(2)}$",
                    r"$\mu(y)$",
                    r"$\pi_{\mathrm{val}}(y)$",
                    r"$\pi_{\mathrm{supp}}(y)$",
                    r"$2\Delta_f^{(2)}(y)$",
                    r"$\CancelAmp$",
                ],
                "expected_rows": [
                    [r"$0_s$ (\texttt{UNK})", r"$(0, 0)$", r"$0$", r"$0$", r"$0$", r"undefined ($\pi_{\mathrm{val}} = 0$)"],
                    [r"$0_R = \sfK(0, 0)$", r"$(0, 0)$", r"$0$", r"$0$", r"$0$", r"undefined ($\pi_{\mathrm{val}} = 0$)"],
                    [r"$\sfK(t, 0)$", r"$(t, 0)$", r"$t$", r"$t$", r"$0$", r"$1$"],
                    [r"$\sfK(t, t)$", r"$(t, t)$", r"$0$", r"$2t$", r"$2t$", r"undefined ($\pi_{\mathrm{val}} = 0$)"],
                    [
                        r"$\sfK(m_1, m_2)$",
                        r"$(m_1, m_2)$",
                        r"$m_1 - m_2$",
                        r"$m_1 + m_2$",
                        r"$2\min(m_1, m_2)$",
                        r"$1 + 2\Delta_f^{(2)} / \lvert \pi_{\mathrm{val}} \rvert$",
                    ],
                ],
            },
            "tab:d8-d10": {
                "file": S04,
                "headers": ["Degree $D$", "$n = D - 1$", "$n = D$", "$n = D + 1$", "Affine slope $s_D$"],
                "rows": 3,
                "slopes": {"8": 6, "9": 6, "10": 7},
            },
            "tab:graded-Z": {
                "file": S05,
                "headers": [
                    "$(n, k)$",
                    r"$[z^0]\mathcal{Z}_{k, n}$",
                    r"$[z^1]\mathcal{Z}_{k, n}$",
                    r"$\deg \mathcal{Z}_{k, n}$",
                    r"$\mathcal{Z}_{k, n}(1) = \fib_n(k)$",
                ],
                "pairs": [[3, 1], [3, 2], [4, 1], [4, 2]],
            },
            "tab:c2-regimes": {
                "file": S05,
                "headers": [
                    "Class regime",
                    r"$r_{\min}^{(1)}$",
                    r"$r_{\min}^{(m)}$ ($m \ge 2$)",
                    r"$\min \rkp\,\rho(G)$",
                    r"Action ranks at $r_*$",
                ],
                "expected_rows": [
                    [r"$\omega = 0$, any $\ell$", "$0$", "$0$", "$0$", r"$\{0, 1\}$"],
                    [r"$\ell = 0$, $t \ge 1$", "$t$", "$t$", "$t$", r"$\{t, t + 1\}$"],
                    [r"$\ell \neq 0$, $\ell|_{R_\omega} = 0$ ($t \ge 1$)", "$t - 1$", "$t$", "$t$", r"$\{t\}$ ($m = 1$), $\{t, t + 1\}$ ($m \ge 2$)"],
                    [r"$\ell|_{R_\omega} \neq 0$, $t \ge 1$", "$t$", "$t$", "$t$", r"$\{t, t + 1\}$"],
                ],
            },
            "tab:theorem-checks": {
                "file": SA,
                "headers": ["Statement", "Record block", "Scope and exact check counts"],
                "expected_col0": [
                    r"Theorem~\ref{thm:A1}, Corollary~\ref{cor:A1-spec}",
                    r"Theorem~\ref{thm:A2}",
                    r"Theorem~\ref{thm:A3}",
                    r"Proposition~\ref{prop:A4}",
                    r"Remark~\ref{rem:B0}",
                    r"Theorem~\ref{thm:B1}",
                    r"Theorem~\ref{thm:C1}",
                    r"Proposition~\ref{prop:W4A}",
                    r"Theorem~\ref{thm:C2}",
                    r"Proposition~\ref{prop:C3}",
                    r"Theorem~\ref{thm:C4}",
                ],
                "expected_blocks": [
                    "A1_1--A1_4",
                    "A2_prime_unconditional_and_streaming",
                    "A3_repaired_and_horner_lift",
                    "A4_tree_separation_repaired",
                    "B0_galois_and_unitriangular",
                    "B1_scoped_pillars",
                    "C1_graded_and_compressed_guards",
                    "Wall4A_coprimality_upgrade",
                    "C2_repaired_and_sharpened",
                    "C3_universal_completion_and_finite_group_triviality",
                    "C4_cbs_d08_homomorphism_and_coboundary",
                ],
            },
            "tab:ext-checks": {
                "file": SA,
                "headers": ["Statement", "Record block", "Scope and exact check counts"],
                "expected_col0": [
                    r"Theorem~\ref{thm:A3plus} (A3+)",
                    r"Theorem~\ref{thm:B1}(i)",
                    r"Theorem~\ref{thm:B2} (B2)",
                    r"Theorem~\ref{thm:C1}(iv)",
                    r"Theorem~\ref{thm:C2} (C2+)",
                    r"Theorem~\ref{thm:C4plus} (C4+)",
                ],
                "expected_blocks": [
                    "A3_plus_endomorphism_semiring",
                    "B1_i_plus_uniform_fibers",
                    "B2_maximal_adjunction_subsystem",
                    "C1_iv_plus_optimal_guard",
                    "C2_plus_mixed_class_rank",
                    "C4_plus_variable_width",
                ],
            },
            "tab:c4-spotlight": {
                "file": SA,
                "headers": ["Width vector $K$", "Additive pairs", "Total pairs", r"$\lvert L_K \rvert$", r"$\max h_K$"],
                "vectors": [[2, 3], [3, 2], [4, 2], [2, 3, 2], [2, 3, 2, 3, 2], [2, 6, 12], [3, 1, 2, 4, 1, 5]],
            },
            "tab:c2-checks": {
                "file": SA,
                "headers": [
                    "$(q, p)$",
                    "Mode",
                    "Pair checks ($m = 1..3$)",
                    r"$\rk(\comm)$",
                    r"$\rkp\,\rho(G)$",
                ],
                "pairs": [[1, 3], [1, 5], [1, 7], [2, 3], [2, 5], [2, 7], [3, 3], [3, 5], [3, 7]],
            },
            "tab:verif-map": {
                "file": SA,
                "headers": ["Artifact", "Bytes", "Role and SHA-256"],
                "first_column": [
                    r"\texttt{src/verify\_l5\_crossroads\_v2.py}",
                    r"\texttt{data/l5\_crossroads\_v2\_verification.json}",
                    r"\texttt{src/verify\_l5\_extensions.py}",
                    r"\texttt{data/l5\_extensions\_verification.json}",
                    r"\texttt{data/data\_manifest\_sha256.json}",
                    r"\texttt{verification/verify\_release26\_gate.py}",
                    r"\texttt{verification/test\_release26\_gate.py}",
                    r"\texttt{paper/verify\_paper\_numbers.py}",
                    r"\texttt{paper/number\_manifest.json}",
                    r"\texttt{paper/build\_paper.py}",
                ],
            },
        },
        "positional_claims": [
            # Abstract (S00)
            {
                "id": "abs_odi1",
                "file": S00,
                "regex": r"evaluates ancestor-factored streams in \$(O\(D_i \+ 1\))\$ operations",
                "expected": ["O(D_i + 1)"],
            },
            {
                "id": "abs_a3_f03_iff",
                "file": S00,
                "regex": (
                    r"(some) non-zerosumfree semirings admit non-faithful actions, and a commutative unital semiring "
                    r"(admits an action if and only if) it admits a unital homomorphism to \$(\\RR_\{\\ge 0\})\$"
                ),
                "expected": ["some", "admits an action if and only if", r"\RR_{\ge 0}"],
            },
            {
                "id": "abs_a3plus",
                "file": S00,
                "regex": (
                    r"\\End\(A_f\^\{\(s\)\}\) \\cong (\\EndS_s).*?"
                    r"1 \+ 2\^\{s - \\lvert C\(M\) \\rvert\}.*?"
                    r"M_n\(\\RR_\{\\ge 0\}\).*?S_n.*?if and only if \$(n \\mid s)\$"
                ),
                "expected": [r"\EndS_s", r"n \mid s"],
            },
            {
                "id": "abs_ineq_rho_nontrivial",
                "file": S00,
                "regex": (
                    r"K\(x,x\)K\(y,y\)\s*(\\ge)\s*K\(x,y\)K\(y,x\).*?"
                    r"(ancestor-factored in the sense of~\\eqref\{eq:ancestor-kernel\}) to "
                    r"\$\\rho\s*\\in\s*\[(\d+),(\d+)\]\$ on every (nontrivial) tree.*?"
                    r"all\s*\$\\rho\s*(>)\s*(\d+)\$"
                ),
                "expected": [
                    r"\ge",
                    r"ancestor-factored in the sense of~\eqref{eq:ancestor-kernel}",
                    "0",
                    "1",
                    "nontrivial",
                    ">",
                    "0",
                ],
            },
            {
                "id": "abs_c_block",
                "file": S00,
                "regex": (
                    r"P_\{\\min\} = n - (\d+)\$ \(\$b = 1\$\) and \$n \+ \\binom\{b\}\{(\d+)\}\$ \(\$b \\ge 2\$\).*?"
                    r"\\gcd\(M'\(n,k\),\s*n\s*A\(k,n-1\)\)\s*=\s*(\d+).*?"
                    r"H\^2\(C_p\^N; \\FF_p\) = \\ker\(\\comm\) \\oplus \\ker\(\\powp\)\$ for (odd primes) \$p\$.*?"
                    r"(r_\{\\min\}\^\{\(m\)\}\(\\omega, \\ell\)).*?"
                    r"(\\\{t, \\dots, \\min\(N, r_\* \+ 1\)\\\})"
                ),
                "expected": [
                    "1",
                    "2",
                    "1",
                    "odd primes",
                    r"r_{\min}^{(m)}(\omega, \ell)",
                    r"\{t, \dots, \min(N, r_* + 1)\}",
                ],
            },
            {
                "id": "abs_open_lean",
                "file": S00,
                "regex": (
                    r"All new results are (proved) analytically and supported by (finite) checks.*?"
                    r"Lean~4 formalization remains (open)\."
                ),
                "expected": ["proved", "finite", "open"],
            },
            # Introduction (S01)
            {
                "id": "intro_wall1_3way",
                "file": S01,
                "regex": (
                    r"Wall~1 keeps (three) \$2\$-adic invariants (strictly separate), namely the Kummer \$2\$-adic valuation "
                    r"\$v_2\\binom\{k\+L-1\}\{L\}\$.*?Haruna's external CSS-code Bockstein obstruction \$\\beta_m\$ "
                    r"\((distinguished from) dual-rail carrier connecting maps in Release~10.*?"
                    r"internal split-positive \$2\$-adic tower \$(\\delta_m\(e_m\) = \\eta)\$ in Release~12"
                ),
                "expected": ["three", "strictly separate", "distinguished from", r"\delta_m(e_m) = \eta"],
            },
            {
                "id": "intro_maslov_bound",
                "file": S01,
                "regex": r"Maslov sandwich bound \$(\(\\log i\)/\\beta)\$",
                "expected": [r"(\log i)/\beta"],
            },
            {
                "id": "intro_a3_nontrivial",
                "file": S01,
                "regex": (
                    r"(ancestor-factored in the sense of~\\eqref\{eq:ancestor-kernel\}) "
                    r"to \$\\rho \\in \[(\d+), (\d+)\]\$ on every nontrivial tree \(\$\\lvert V\(T\) \\rvert \\ge (\d+)\$\)"
                ),
                "expected": [r"ancestor-factored in the sense of~\eqref{eq:ancestor-kernel}", "0", "1", "2"],
            },
            {
                "id": "intro_a4_hierarchy",
                "file": S01,
                "regex": r"\$(\\TD_L \\subseteq \\classG_L \\subseteq \\classN_L)\$ \(strict for all \$L \\ge (\d+)\$, with \$B_L \\in \\classG_L \\setminus \\TD_L\$ already for \$L \\ge (\d+)\$\)",
                "expected": [r"\TD_L \subseteq \classG_L \subseteq \classN_L", "3", "2"],
            },
            {
                "id": "intro_c1_guards",
                "file": S01,
                "regex": r"block caps \$\\binom\{n-1\}\{s-1\}\$.*?exact minimum \$P_\{\\min\} = n - (\d+)\$ \(\$b = 1\$\) and \$n \+ \\binom\{b\}\{(\d+)\}\$",
                "expected": ["1", "2"],
            },
            {
                "id": "intro_c2_qualified",
                "file": S01,
                "regex": (
                    r"H\^2\(C_p\^N; \\FF_p\) = \\ker\(\\comm\) \\oplus \\ker\(\\powp\)\$ for (odd primes) \$p\$ and all \$N \\ge (\d+)\$.*?"
                    r"universal isotropy bound \$\\rkp\\,\\rho\(G\)\s*(\\ge)\s*t\$.*?"
                    r"r_\* = r_\{\\min\}\^\{\(m\)\}\(\\omega, \\ell\) = (t - \\mathbf\{1\}_\{\\\{m = 1,\\, \\ell \\neq 0,\\, \\ell\|_\{R_\\omega\} = 0\\\}\})"
                ),
                "expected": [
                    "odd primes",
                    "1",
                    r"\ge",
                    r"t - \mathbf{1}_{\{m = 1,\, \ell \neq 0,\, \ell|_{R_\omega} = 0\}}",
                ],
            },
            {
                "id": "intro_c4_iff",
                "file": S01,
                "regex": r"if and only if \$(k_\{i-1\})\s*\\mid\s*(k_i)\$ or \$(k_i)\s*=\s*(\d+)\$",
                "expected": ["k_{i-1}", "k_i", "k_i", "1"],
            },
            {
                "id": "intro_no_lean",
                "file": S01,
                "regex": r"None of the new statements in Table~\\ref\{tab:main-results\} is (machine-checked) in Lean~4\.",
                "expected": ["machine-checked"],
            },
            # Section 2 (S02)
            {
                "id": "s02_rm_tuple_and_dm1",
                "file": S02,
                "regex": (
                    r"setting \$(D_\{-1, q\} := 0)\$.*?"
                    r"ordered indexed tuple \$\(\(a_1, P_1\), \\dots, \(a_m, P_m\)\) \\in \(\\FF_2\^q \\times \\RM\(t, q\)\)\^m\$"
                ),
                "expected": ["D_{-1, q} := 0"],
            },
            {
                "id": "s02_mk_size",
                "file": S02,
                "regex": r"\$M_k\$ has \$(2k \+ \d+)\$ elements.*?of size \$(2k \+ \d+)\$",
                "expected": ["2k + 3", "2k + 1"],
            },
            {
                "id": "s02_okn_restriction_def",
                "file": S02,
                "regex": (
                    r"\$O_\{k, n\} := \\\{(t\|_\{R\^n\}) : t \\in \\CloneTerm\(n\),\\ t\(R\^n\) \\subseteq R\\\}\$ "
                    r"be the set of (restrictions) to \$R\^n\$.*?\\cite\[Definition~2\.1\]\{Yang2026R20\}"
                ),
                "expected": ["t|_{R^n}", "restrictions"],
            },
            {
                "id": "s02_r20_thms_locator",
                "file": S02,
                "regex": r"Release~20~\\cite\[(Theorems~4\.7 and~5\.2)\]\{Yang2026R20\}",
                "expected": ["Theorems~4.7 and~5.2"],
            },
            {
                "id": "s02_f02_witness",
                "file": S02,
                "regex": r"\$t\(x, y\) := x \\wedge \(\\nu\(y\) \\vee \\beta\(y, x\)\) \\in \\CloneTerm\(2\)\$.*?\$t\(a, \\bot\) = \\bot \\neq a\$",
                "expected": [],
            },
            {
                "id": "s02_ltree_base_and_cbs4_locators",
                "file": S02,
                "regex": (
                    r"Following~\\cite\[(Definitions~3\.1 and~5\.1, and Theorems~5\.2 and~5\.5)\]\{Yang2026CBS4\}, "
                    r"an \\emph\{ordered \$(\d+)\$-tree\} is a single leaf, and for \$L \\ge (\d+)\$.*?"
                    r"(empty-tail) node \$\\mathrm\{node\}\(\)\$.*?"
                    r"(left-aligned) ordered root- and depth-preserving embedding"
                ),
                "expected": ["Definitions~3.1 and~5.1, and Theorems~5.2 and~5.5", "0", "1", "empty-tail", "left-aligned"],
            },
            {
                "id": "s02_wall1_3way",
                "file": S02,
                "regex": (
                    r"Wall~1 \(distinct \$2\$-adic invariants\)\.\} (Three) \$2\$-adic objects remain (strictly separate)\. "
                    r"The first is the Kummer \$2\$-adic valuation \$v_2\\binom\{k \+ L - 1\}\{L\}\$.*?"
                    r"The second is Haruna's external CSS-code Bockstein obstruction \$\\beta_m\$, (distinguished from) the dual-rail carrier connecting maps in Release~10.*?"
                    r"The third is the dual-rail carrier's internal split-positive \$2\$-adic tower \$(\\delta_m\(e_m\) = \\eta)\$ in Release~12"
                ),
                "expected": ["Three", "strictly separate", "distinguished from", r"\delta_m(e_m) = \eta"],
            },
            {
                "id": "s02_ends_note",
                "file": S02,
                "regex": r"endomorphism semiring of \$\\smon\$ is denoted \$(\\EndS_s)\$ in Theorem~\\ref\{thm:A3plus\} to keep it distinct from the Macaulay exact locus \$(\\exactE_D)\$",
                "expected": [r"\EndS_s", r"\exactE_D"],
            },
            # Section 3 (S03)
            {
                "id": "a1_query_and_update",
                "file": S03,
                "regex": (
                    r"\\mathrm\{acc\}_p := (\\ell\(x_\{p - 1\} \\to x_p\)) \\odot \\mathrm\{acc\}_\{p - 1\} \\oplus_M \\delta\(x_p\) \\odot S_i\(x_p\).*?"
                    r"R_\{p - 1\} := (r\(x_\{p - 1\} \\to x_p\)) \\otimes R_p.*?Set \$(S_\{i \+ 1\}\(x_p\) := S_i\(x_p\) \\oplus_M R_p \\odot v_i)\$"
                ),
                "expected": [
                    r"\ell(x_{p - 1} \to x_p)",
                    r"r(x_{p - 1} \to x_p)",
                    r"S_{i + 1}(x_p) := S_i(x_p) \oplus_M R_p \odot v_i",
                ],
            },
            {
                "id": "a1_maslov_sandwich",
                "file": S03,
                "regex": r"(\d+)\s*(\\le)\s*\\frac\{1\}\{\\beta\}\s*\\log y_i\^\{\(\\beta\)\}\s*-\s*y_i\^\{\\mathrm\{trop\}\}\s*(\\le)\s*\\frac\{\\log i\}\{\\beta\}",
                "expected": ["0", r"\le", r"\le"],
            },
            {
                "id": "a2_defect_divfree",
                "file": S03,
                "regex": r"\\pi_\{\\mathrm\{supp\}\}\(y\)\s*-\s*\\bigl\\lvert\s*\\pi_\{\\mathrm\{val\}\}\(y\)\s*\\bigr\\rvert\s*=\s*(\d+)\\,\\Delta_f\^\{\((\d+)\)\}\(y\)",
                "expected": ["2", "2"],
            },
            {
                "id": "a2_tab3_caption_m1m2",
                "file": S03,
                "regex": r"with \$(m_1 \\neq m_2)\$ in the final column of the last row",
                "expected": [r"m_1 \neq m_2"],
            },
            {
                "id": "a3_raw_fail",
                "file": S03,
                "regex": r"a\(u \\sstar v\) - \(au\) \\sstar \(av\) = \(1 - a\) f \\onev_s\s*(\\neq)\s*(\d+)",
                "expected": [r"\neq", "0"],
            },
            {
                "id": "a3_rge0_x_z",
                "file": S03,
                "regex": r"(Some) non-zerosumfree semirings admit non-faithful actions, exemplified by \$S = (\\RR_\{\\ge 0\} \\times \\ZZ)\$",
                "expected": ["Some", r"\RR_{\ge 0} \times \ZZ"],
            },
            {
                "id": "a3_comm_iff",
                "file": S03,
                "regex": r"a commutative unital semiring \$S\$ admits a left \$S\$-semimodule action on \$\\smon\$ (if and only if) there exists a unital semiring homomorphism \$\\chi : S \\to \\RR_\{\\ge 0\}\$",
                "expected": ["if and only if"],
            },
            {
                "id": "a3_positivity_hyp",
                "file": S03,
                "regex": r"every choice of (nonnegative) weights \$\\ell, r : E\(T\) \\to (\\RR_\{\\ge 0\})\$ and \$\\delta : V\(T\) \\to (\\RR_\{\\ge 0\})\$",
                "expected": ["nonnegative", r"\RR_{\ge 0}", r"\RR_{\ge 0}"],
            },
            {
                "id": "a3_univ_ineq",
                "file": S03,
                "regex": r"K\(x, x\)\\, K\(y, y\)\s*(\\ge)\s*K\(x, y\)\\, K\(y, x\)",
                "expected": [r"\ge"],
            },
            {
                "id": "a3_rho_iff",
                "file": S03,
                "regex": r"If \$\\lvert V\(T\) \\rvert \\ge (\d+)\$ and \$\\rho \\in \\RR\$,.*?if and only if \$(\d+)\s*(\\le)\s*\\rho\s*(\\le)\s*(\d+)\$",
                "expected": ["2", "0", r"\le", r"\le", "1"],
            },
            {
                "id": "a3_horner_rho_pos",
                "file": S03,
                "regex": r"for all \$(\\rho > 0)\$\.\} Let \$(\\rho > 0)\$ be arbitrary",
                "expected": [r"\rho > 0", r"\rho > 0"],
            },
            {
                "id": "a3plus_core",
                "file": S03,
                "regex": (
                    r"\\EndS_s \\xrightarrow\{\\;\\sim\\;\} \\End\(A\).*?"
                    r"exact cardinality \$(1 \+ 2\^\{s - \\lvert C\(M\) \\rvert\})\$.*?"
                    r"\\Aut\(A\) \\cong \(\\RR_\{>0\}\)\^s \\rtimes S_s.*?"
                    r"M_n\(\\RR_\{\\ge 0\}\)\$ admits (no) left semimodule action.*?"
                    r"\\BB \\times M_2\(\\RR_\{\\ge 0\}\)\$ admits (no) left semimodule action.*?"
                    r"\\smon \\iff (n \\mid s)"
                ),
                "expected": [r"1 + 2^{s - \lvert C(M) \rvert}", "no", "no", r"n \mid s"],
            },
            {
                "id": "a3plus_hypotheses",
                "file": S03,
                "regex": r"P_\\sigma\^\{-1\},\\, \\varepsilon,\\, (\\sigma\(T\))\).*?For each integer \$(n \\ge 2)\$, the subset \$S_n",
                "expected": [r"\sigma(T)", r"n \ge 2"],
            },
            {
                "id": "b2_fwd_intertwine",
                "file": S04,
                "regex": r"(f \\circ \\mathcal\{D\} = P_D \\circ f)\s*\\qquad \\text\{and\} \\qquad\s*(f \\circ \\mathcal\{U\} = J \\circ f)",
                "expected": [r"f \circ \mathcal{D} = P_D \circ f", r"f \circ \mathcal{U} = J \circ f"],
            },
            {
                "id": "c2plus_m_ge_1",
                "file": S05,
                "regex": r"Let \$p \\ge 3\$ be odd, \$(m \\ge 1)\$, and \$\[c\] \\in H\^2\(G; \\FF_p\)\$",
                "expected": [r"m \ge 1"],
            },
            {
                "id": "a3plus_ops",
                "file": S03,
                "regex": (
                    r"\(M, \\varepsilon, T\)\(N, \\eta, U\) &:= \\bigl\(MN,\\, \\varepsilon \\eta,\\, "
                    r"\(\\varepsilon U\) \\cup N\^\{-1\}_\{\\mathrm\{supp\}\}\(T\)\\bigr\)"
                ),
                "expected": [],
            },
            {
                "id": "a4_t42_triples",
                "file": S03,
                "regex": r"\\binom\{(\d+)\}\{(\d+)\} = (\d+)\$ leaf triples \(\$(\d+)\$ strict triples with sorted heights \$\((\d+, \d+, \d+)\)\$ and \$(\d+)\$ equilateral triples \$\((\d+, \d+, \d+)\)\$\)\. Yet \$\\sigma_1\(T_\{4, 2\}\) = (\d+)\$ and \$\\sigma_2\(T_\{4, 2\}\) = (\d+)\s*(<)\s*(\d+) = \\Phid\{1\}\(4\)\$",
                "expected": ["8", "3", "56", "24", "1, 1, 2", "32", "1, 1, 1", "4", "8", "<", "10"],
            },
            {
                "id": "a4_p3_weights",
                "file": S03,
                "regex": r"weight triples \$\((\d+, \d+, \d+)\)\$ and \$\((\d+, \d+, \d+)\)\$ both evaluate via~\\eqref\{eq:tree-eval\} to \$(\d+) x_0\$",
                "expected": ["1, 2, 1", "2, 1, 1", "4"],
            },
            # Section 4 (S04)
            {
                "id": "b0_step_01",
                "file": S04,
                "regex": r"L_D\(x \+ 1\) - L_D\(x\) \\in \\\{([0-9, ]+)\\\}.*?P_D\(x \+ 1\) - P_D\(x\) \\in \\\{([0-9, ]+)\\\}",
                "expected": ["0, 1", "0, 1"],
            },
            {
                "id": "b1_all_d_fibers",
                "file": S04,
                "regex": r"P_D\^\{-1\}\(1\) = \\\{2, \\dots, D \+ 1\\\}, \\qquad P_D\^\{-1\}\(2\) = \\\{D \+ 2\\\}",
                "expected": [],
            },
            {
                "id": "b1_p3_vals",
                "file": S04,
                "regex": r"\\bigl\(P_3\(1\), \\dots, P_3\(10\)\\bigr\) = \(([0-9, ]+)\)",
                "expected": ["0, 1, 1, 1, 2, 3, 3, 4, 4, 4"],
            },
            {
                "id": "b1_pd_nonadd",
                "file": S04,
                "regex": r"\$P_D\(1 \+ 1\) = (\d+)\s*(>)\s*(\d+) = 2 P_D\(1\)\$ and \$P_D\(2 \+ 2\) = (\d+)\s*(<)\s*(\d+) = 2 P_D\(2\)\$",
                "expected": ["1", ">", "0", "1", "<", "2"],
            },
            {
                "id": "b1_u2_vals",
                "file": S04,
                "regex": r"\$\(U_2\(1\), \\dots, U_2\(5\)\) = \(([0-9, ]+)\)\$ obeys \$U_2\(1 \+ 2\) = (\d+)\s*(>)\s*(\d+)",
                "expected": ["1, 2, 4, 5, 7", "4", ">", "3"],
            },
            {
                "id": "b1_p3_fibers",
                "file": S04,
                "regex": r"P_3\^\{-1\}\(2\) = \\\{([0-9, ]+)\\\}, \\qquad P_3\^\{-1\}\(3\) = \\\{([0-9, ]+)\\\}, \\qquad P_3\^\{-1\}\(4\) = \\\{([0-9, ]+)\\\}",
                "expected": ["5", "6, 7", "8, 9, 10"],
            },
            {
                "id": "b1_d4_initial",
                "file": S04,
                "regex": r"\$(2n - 1)\$ for all \$n \\ge 1\$ at \$D = 3\$, and \$([0-9, ]+)\$ for \$n = 1, 2, 3\$ followed by \$(3n - 2)\$",
                "expected": ["2n - 1", "1, 4, 9", "3n - 2"],
            },
            {
                "id": "b1_density_formula",
                "file": S04,
                "regex": r"\\sim (s_D \(D - 1\)!\\, n\^\{-\(D - 2\)\})",
                "expected": [r"s_D (D - 1)!\, n^{-(D - 2)}"],
            },
            {
                "id": "b1_density_d3_d4",
                "file": S04,
                "regex": r"giving \$(\d+/n)\$ at \$D = 3\$ and \$(\d+/n\^2)\$ at \$D = 4\$",
                "expected": ["4/n", "18/n^2"],
            },
            {
                "id": "b1_gg_fibers",
                "file": S04,
                "regex": r"the \$(\d+)\$ libraries partition into two observation fibers of sizes \$(\d+)\$ and \$(\d+)\$, both divisible by \$(\d+)\$",
                "expected": ["8", "6", "2", "2"],
            },
            {
                "id": "b1_six_holes",
                "file": S04,
                "regex": r"\\holes_3 := \\\{([0-9, ]+)\\\}",
                "expected": ["2, 5, 8, 12, 23, 33"],
            },
            {
                "id": "b1_hole_threshold",
                "file": S04,
                "regex": r"\$(n \\ge 2c \+ 1)\$",
                "expected": [r"n \ge 2c + 1"],
            },
            {
                "id": "b1_fnest_dips",
                "file": S04,
                "regex": r"\\Fnest\{3\}\(8\) = (\d+)\s*(>)\s*(\d+) = \\Fnest\{3\}\(9\)\$ and \$\\Fnest\{3\}\(18\) = (\d+)\s*(>)\s*(\d+) = \\Fnest\{3\}\(19\)\$",
                "expected": ["15", ">", "14", "36", ">", "34"],
            },
            {
                "id": "b1_d_ge_9_drop",
                "file": S04,
                "regex": r"from \$n = D - 1\$ to \$n = D\$ for all \$D \\ge (\d+)\$",
                "expected": ["9"],
            },
            {
                "id": "b1_rm_pascal_proof",
                "file": S04,
                "regex": (
                    r"\$D_\{t, q \+ 1\} - D_\{t, q\} = (D_\{t - 1, q\})\$ for all \$t \\ge 0\$ "
                    r"\(equal to \$0\$ when \$t = 0\$, and equal to \$(\\sum_\{j = 0\}\^\{t - 1\} \\binom\{q\}\{j\}) \\ge \\binom\{q\}\{0\} = 1 > 0\$ "
                    r"for every \$t \\ge 1\$\) and \$D_\{t \+ 1, q\} - D_\{t, q\} = (\\binom\{q\}\{t \+ 1\})\$"
                ),
                "expected": [r"D_{t - 1, q}", r"\sum_{j = 0}^{t - 1} \binom{q}{j}", r"\binom{q}{t + 1}"],
            },
            {
                "id": "b1_s8_t9",
                "file": S04,
                "regex": r"At \$m = (\d+)\$, \$S_8 = (\d+)\$.*?\[(\d+), (\d+)\] = \[34, S_8 - 34\].*?\$T_9 = (\d+)\s*(\\le)\s*(\d+) = S_8 - (\d+)\$",
                "expected": ["8", "120", "34", "86", "45", r"\le", "53", "67"],
            },
            {
                "id": "b1_mod2_order",
                "file": S04,
                "regex": r"\$D \+ 2 \\in \\\{([0-9, ]+)\\\}\$ and mod-\$2\$ order \$(\d+)\$",
                "expected": ["5, 6, 7", "8"],
            },
            {
                "id": "b2_theorem",
                "file": S04,
                "regex": (
                    r"\\mathcal\{X\} = \\\{F_0, F_1, \\dots, F_\{q \+ 1\}\\\}\$ and \$(f\(F_r\) = N_D\(r\))\$.*?"
                    r"unique map \$g : C \\to \\mathcal\{L\}_q\$ \(with no monotonicity assumed\) satisfying "
                    r"\$g \\circ P_D = \\mathcal\{D\} \\circ g\$ and \$g \\circ J = \\mathcal\{U\} \\circ g\$ is \$(g\(x\) = F_\{b\(x\)\})\$"
                ),
                "expected": ["f(F_r) = N_D(r)", "g(x) = F_{b(x)}"],
            },
            {
                "id": "b2_phi_step",
                "file": S04,
                "regex": r"\\Phid\{d\}\\bigl\(N_d\(m\) \+ 1\\bigr\) = N_\{d \+ 1\}\(m\) \+ m \+ 1",
                "expected": [],
            },
            # Section 5 (S05)
            {
                "id": "c1_ekr_522",
                "file": S05,
                "regex": r"\$(\d+)\$ blocks and \$(\d+)\$ gap orbits at \$n = (\d+)\$, \$s = (\d+)\$, \$k = (\d+)\$",
                "expected": ["4", "12", "5", "2", "2"],
            },
            {
                "id": "c1_deg_piecewise",
                "file": S05,
                "regex": (
                    r"\\sum_\{s = (\(\s*n \+ 1\s*\)/2)\}\^\{(n - 1)\} \\binom\{n\}\{s\}\\, r_k\(s\) & \\text\{if \} n \\text\{ is odd\}.*?"
                    r"(\\frac\{1\}\{2\}\\binom\{n\}\{n/2\})\\, r_k\(n/2\) \+ \\sum_\{s = (n/2 \+ 1)\}\^\{(n - 1)\} \\binom\{n\}\{s\}\\, r_k\(s\) & \\text\{if \} n \\text\{ is even\}"
                ),
                "expected": ["(n + 1)/2", "n - 1", r"\frac{1}{2}\binom{n}{n/2}", "n/2 + 1", "n - 1"],
            },
            {
                "id": "c1_nonstar_lower",
                "file": S05,
                "regex": r"d_\{\\mathrm\{nonstar\}\}\(n, k\)\s*(\\ge)\s*\\binom\{n\}\{(\d+)\}\(A\(k, 2\) - 1\)\^3",
                "expected": [r"\ge", "3"],
            },
            {
                "id": "c1_diffuse_n4",
                "file": S05,
                "regex": r"\$([0-9{,}]+) = ([0-9{,}]+) \+ ([0-9{,}]+) \+ ([0-9{,}]+)\$ at \$k = 1\$ and \$([0-9{,}]+) = ([0-9{,}]+) \+ ([0-9{,}]+) \+ ([0-9{,}]+)\$ at \$k = 2\$",
                "expected": ["4{,}913", "729", "2{,}136", "2{,}048", "704{,}969", "91{,}125", "273{,}108", "340{,}736"],
            },
            {
                "id": "c1_r22_proof",
                "file": S05,
                "regex": r"r_2\(2\) = S\(2, 1\) \\cdot (\d+) \+ S\(2, 2\) \\cdot (\d+) = (\d+)",
                "expected": ["2", "1", "3"],
            },
            {
                "id": "c1_pmin_guard",
                "file": S05,
                "regex": (
                    r"P_\{\\min\} =\s*\\begin\{cases\}\s*n - (\d+) & \\text\{if \} b = 1, \\\\\s*"
                    r"n \+ \\binom\{b\}\{(\d+)\} & \\text\{if \} b \\ge 2,\s*\\end\{cases\}"
                ),
                "expected": ["1", "2"],
            },
            {
                "id": "w4a_gcd",
                "file": S05,
                "regex": r"\\gcd\\bigl\(M'\(n, k\),\\, n\\, A\(k, n - 1\)\\bigr\) = (\d+)",
                "expected": ["1"],
            },
            {
                "id": "w4a_prime_bound",
                "file": S05,
                "regex": r"\$p\s*(>)\s*(\d+)\\min\(k, n - 1\) \+ (\d+)\$",
                "expected": [">", "2", "1"],
            },
            {
                "id": "w4a_r21_credit",
                "file": S05,
                "regex": r"unified coprimality consequence of Release~21 version~1\.0\.1~\\cite\[(Theorem~4\.2)\]\{Yang2026R21\}",
                "expected": ["Theorem~4.2"],
            },
            {
                "id": "w4a_s44_example",
                "file": S05,
                "regex": r"exponent \$S\(4, 4\) 2\^0 = (\d+)\$ in \$A\(4, 4\)\$",
                "expected": ["1"],
            },
            {
                "id": "c2_powp_start_j0",
                "file": S05,
                "regex": r"\\comm\(c\)\(g, h\) := c\(g, h\) - c\(h, g\) \\bmod p,.*?\\powp\(c\)\(g\) := \\sum_\{j = (\d+)\}\^\{p - 1\} c\(jg, g\) \\bmod p",
                "expected": ["0"],
            },
            {
                "id": "c2_odd_scoping",
                "file": S05,
                "regex": r"In parts~\\textup\{\(i\)\}--\\textup\{\(iii\)\}, assume \$p \\ge (\d+)\$ is an odd prime\. Part~\\textup\{\(iv\)\} treats \$p = (\d+)\$\.",
                "expected": ["3", "2"],
            },
            {
                "id": "c2_h2_dim",
                "file": S05,
                "regex": r"dimension \$(N\(N \+ \d+\)/2)\$ \(equal to \$(q\(2q \+ \d+\))\$ when \$N = 2q\$\)",
                "expected": ["N(N + 1)/2", "q(2q + 1)"],
            },
            {
                "id": "c2_split",
                "file": S05,
                "regex": r"H\^2\(C_p\^N; \\FF_p\) = \\ker\(\\comm\) \\oplus \\ker\(\\powp\)",
                "expected": [],
            },
            {
                "id": "c2_isotropy",
                "file": S05,
                "regex": r"\\rkp\\,\\rho\(G\)\s*(\\ge)\s*q",
                "expected": [r"\ge"],
            },
            {
                "id": "c2plus_rmin",
                "file": S05,
                "regex": (
                    r"r_\* := r_\{\\min\}\^\{\(m\)\}\(\\omega, \\ell\) &=\s*\\begin\{cases\}\s*"
                    r"(\\frac\{1\}\{2\}\\rk\(\\omega\|_\{?\\ker \\ell\}?\)).*?"
                    r"(\\frac\{1\}\{2\}\\rk\(\\omega\)).*?"
                    r"(t - \\mathbf\{1\}_\{\\\{m = 1,\\ \\ell \\neq 0,\\ \\ell\|_\{R_\\omega\} = 0\\\}\})"
                ),
                "expected": [
                    r"\frac{1}{2}\rk(\omega|_{\ker \ell})",
                    r"\frac{1}{2}\rk(\omega)",
                    r"t - \mathbf{1}_{\{m = 1,\ \ell \neq 0,\ \ell|_{R_\omega} = 0\}}",
                ],
            },
            {
                "id": "c2plus_rigidity",
                "file": S05,
                "regex": r"\\bigl\\\{t,\\, t \+ 1,\\, \\dots,\\, \\min\(N, r_\* \+ 1\)\\bigr\\\}",
                "expected": [],
            },
            {
                "id": "c2_r_eq_q_iff",
                "file": S05,
                "regex": r"realizes \$\[c_\{p, q\}\]\$ if and only if \$q = (\d+)\$\. At \$N = 2q\$ and \$r = (q)\$",
                "expected": ["1", "q"],
            },
            {
                "id": "c2_explicit_lift",
                "file": S05,
                "regex": r"\\rho\(a, b\)\(u, v\) := \\bigl\(u \+ p\^m \\langle b, v \\rangle \\bmod p\^\{m \+ 1\},\\ v\\bigr\),\s*\\qquad\s*(d\(a, b\) := \(0, a\))",
                "expected": ["d(a, b) := (0, a)"],
            },
            {
                "id": "c2_c32_c52_counts",
                "file": S05,
                "regex": r"yielding \$(\d+)\$ classes realizable at \$r = 0\$ for \$m = 1\$ and \$(\d+)\$ for \$m \\ge 2\$ \(similarly \$(\d+)\$ of \$(\d+)\$ at \$m = 1\$ and \$(\d+)\$ of \$(\d+)\$ at \$m \\ge 2\$",
                "expected": ["25", "9", "121", "125", "25", "125"],
            },
            {
                "id": "c3_completion",
                "file": S05,
                "regex": r"\\Gr\(\\smon\) \\cong \(\\RR\^s, \+\)",
                "expected": [],
            },
            {
                "id": "c3_submonoid",
                "file": S05,
                "regex": r"\$\\psi\(\\smon\)\$ is a (commutative submonoid) of \$H\$",
                "expected": ["commutative submonoid"],
            },
            {
                "id": "c4_iff_eq",
                "file": S05,
                "regex": r"(k_\{i - 1\})\s*\\mid\s*(k_i)\s*\\quad\s*\\text\{or\}\s*\\quad\s*(k_i)\s*=\s*(\d+)",
                "expected": ["k_{i - 1}", "k_i", "k_i", "1"],
            },
            {
                "id": "c4_int_cob",
                "file": S05,
                "regex": r"\\delta c\(b, b'\) := c\(b\) \+ c\(b'\) - c\(b \\oplus_p b'\) = \\sum_\{i = 1\}\^\{H\} \\kappa_p\(b_i, b'_i\) \+ \\kappa_p\\bigl\(e\(b\), e\(b'\)\\bigr\)",
                "expected": [],
            },
            {
                "id": "c4plus_core",
                "file": S05,
                "regex": (
                    r"\\delta c_K\(x, y\) = \\sum_\{i = 1\}\^\{H\} \\kappa_\{k_i\}\(x_i, y_i\) \+ \\sum_B \\kappa_\{L_B\}\\bigl\(E_B\(x\), E_B\(y\)\\bigr\).*?"
                    r"\\beta_\{L_B, d\}\(E_B\) = -\\sum_\{i \\in B\} \\beta_\{k_i, d\}\(\\pi_i\).*?"
                    r"D_\{i \+ 1\}\(x, y\) := \\left\\lfloor \\frac\{k_\{i \+ 1\} D_i\(x, y\) \+ s_i\(x\) \+ s_i\(y\)\}\{k_i\} \\right\\rfloor.*?"
                    r"\[G_K : L_K\] = \\prod_\{i \\in I_\{>1\}\} q_i.*?"
                    r"\\prod_\{i \\in I_\{>1\}\} \\frac\{q_i \+ 1\}\{2 q_i\}.*?"
                    r"\\max_\{x \\in G_K\} h_K\(x\) = \\left\\lfloor \\sum_\{i = 1\}\^\{H\} \\frac\{k_i - \\gcd\(k_i, k_\{i \+ 1\}\)\}\{k_i k_\{i \+ 1\}\} \\right\\rfloor"
                ),
                "expected": [],
            },
            {
                "id": "c4plus_neg_witnesses",
                "file": S05,
                "regex": r"at \$K = \(2, 3\)\$.*?= (\d+)\$ differs from .*?= (\d+)\$.*?At \$K = \(2, 3, 2\)\$.*?\\delta c_K = (\d+)\$, coordinate-carry sum \$(\d+)\$, canonical terminal carry \$\\kappa_6\(E\(x\), E\(y\)\) = (\d+)\$, and correction \$\\delta h_K = (\d+)\$",
                "expected": ["0", "1", "4", "2", "0", "2"],
            },
            {
                "id": "c4_zero_class_remark",
                "file": S05,
                "regex": r"representing the (zero class) in \$H\^2\(C_p\^H; \\FF_p\)\$.*?whose (nonzero) classes lie outside.*?(\\ker\(\\comm\) \\cap \\ker\(\\powp\) = \\\{0\\\})",
                "expected": ["zero class", "nonzero", r"\ker(\comm) \cap \ker(\powp) = \{0\}"],
            },
            # Section 6 (S06)
            {
                "id": "s06_disclosure_zero_lean",
                "file": S06,
                "regex": r"with (zero) new Lean~4 formalization",
                "expected": ["zero"],
            },
            # Appendix A (SA)
            {
                "id": "app_a12_rounding",
                "file": SA,
                "regex": r"rounds each reported maximum error to \$(\d+)\$ decimal places",
                "expected": ["6"],
            },
            {
                "id": "app_f05_baseline_note",
                "file": SA,
                "regex": (
                    r"\$67 \\times 67 = 4\{,\}489\$.*?"
                    r"\$40\$ non-flag and \$5\$ flag subspaces \(\$45 \\times 45 = 2\{,\}025\$ pairs\).*?"
                    r"\$2\^\{10\} = 1\{,\}024\$ subsets"
                ),
                "expected": [],
            },
            {
                "id": "app_c2_totals",
                "file": SA,
                "regex": r"totaling \$([0-9{,}]+)\$ pair checks.*?totaling \$([0-9{,}]+)\$ pair checks.*?combined total of \$([0-9{,}]+)\$ connecting-cocycle checks",
                "expected": ["29{,}004", "2{,}415", "31{,}419"],
            },
            {
                "id": "app_c1_sum",
                "file": SA,
                "regex": r"\$([0-9{,}]+) = (\d+) \\cdot 3\^4 \+ (\d+) \\cdot 5\^4 \+ (\d+) \\cdot 7\^4\$",
                "expected": ["199{,}808", "32", "62", "66"],
            },
        ],
    }


# --------------------------------------------------------------------------- validation
def check_wall2(texts: dict[str, str]) -> None:
    s2 = texts[S02]
    m_dom2 = re.search(
        r"\\subsection\{Domain II\. Coffee bean systems\}.*?\\subsection\{Separation walls",
        s2,
        re.DOTALL,
    )
    if not m_dom2:
        raise GateError("Section 2.2 (Domain II) boundary not found")
    dom2_low = m_dom2.group(0).lower()
    for tok in WALL2_FORBIDDEN:
        if tok in dom2_low:
            raise GateError(f"Wall 2 violation in Section 2.2: {tok!r}")

    s5 = texts[S05]
    m_c4_sec = re.search(
        r"\\subsection\{Variable-width homomorphism criterion and carry cohomology\}.*?To connect Theorems~\\ref\{thm:C4\}",
        s5,
        re.DOTALL,
    )
    if not m_c4_sec:
        raise GateError("Section 5.4 (pure Domain II C4/C4+) boundary not found")
    c4_low = m_c4_sec.group(0).lower()
    for tok in WALL2_FORBIDDEN:
        if tok in c4_low:
            raise GateError(f"Wall 2 violation in Section 5.4 (C4/C4+): {tok!r}")

    # Notation guards: no \mathcal{E}_s / \exactE_s collision, no phantom CBS-4 Theorem F
    for rel, txt in texts.items():
        if r"\mathcal{E}_s" in txt or r"\exactE_s" in txt:
            raise GateError(f"Notation collision (endomorphism semiring vs exact locus) in {rel}")
        if re.search(r"Theorem[ ~]F(?![a-zA-Z0-9])", txt):
            raise GateError(f"Phantom CBS-4 'Theorem F' reference in {rel}")


def check_cross_file_dois(
    bib_dois: dict[str, str],
    bib_note_dois: dict[str, list[str]],
    zenodo_data: dict[str, Any] | None,
    cff_text: str | None,
) -> None:
    doi_pat = re.compile(r"10\.5281/zenodo\.\d+")
    for key, primary, concept in SHARED_WORK_DOIS:
        if bib_dois.get(key) != primary:
            raise GateError(f"references.bib {key} primary DOI mismatch: {bib_dois.get(key)!r} != {primary!r}")
        if concept is not None and concept not in bib_note_dois.get(key, []):
            raise GateError(f"references.bib {key} missing concept DOI {concept!r} in note")
    if zenodo_data is not None:
        rels = zenodo_data.get("related_identifiers", [])
        rel_ids = {item["identifier"] for item in rels}
        if len(rel_ids) != len(rels):
            raise GateError(".zenodo.json contains duplicate related_identifiers")
        rel_map = {item["identifier"]: (item.get("relation"), item.get("resource_type")) for item in rels}
        for _key, primary, concept in SHARED_WORK_DOIS:
            if primary not in rel_ids:
                raise GateError(f".zenodo.json missing related_identifier {primary!r}")
            if concept is not None and concept not in rel_ids:
                raise GateError(f".zenodo.json missing concept related_identifier {concept!r}")
        if rel_map.get("10.5281/zenodo.25184326") != ("continues", "publication-workingpaper"):
            raise GateError(".zenodo.json Joint Bridge Note relation/resource_type mismatch")
        if rel_map.get("10.5281/zenodo.25284190") != ("references", "software"):
            raise GateError(".zenodo.json R21 v1.0.1 relation/resource_type mismatch")
        # Bind inline Zenodo version-DOI-to-role relationships in description and notes
        desc = str(zenodo_data.get("description", ""))
        notes = str(zenodo_data.get("notes", ""))
        expected_desc_roles = (
            ("Joint Bridge Note", "10.5281/zenodo.25184326", r"Joint Bridge Note \(10\.5281/zenodo\.25184326\)"),
            ("Release 21 v1.0.1", "10.5281/zenodo.25284190", r"Release 21 v1\.0\.1,\s*10\.5281/zenodo\.25284190"),
            ("Release 21 concept", "10.5281/zenodo.25221839", r"concept 10\.5281/zenodo\.25221839"),
            ("CBS-8", "10.5281/zenodo.25284779", r"CBS-8 at 10\.5281/zenodo\.25284779"),
            ("cbs-lean v1.5.0", "10.5281/zenodo.25284657", r"cbs-lean v1\.5\.0 at 10\.5281/zenodo\.25284657"),
        )
        allowed_desc_dois = set()
        for label, doi, pat in expected_desc_roles:
            if not re.search(pat, desc):
                raise GateError(f".zenodo.json inline description DOI-role mismatch for {label} ({doi})")
            allowed_desc_dois.add(doi)
        found_desc_dois = Counter(doi_pat.findall(desc))
        if not allowed_desc_dois.issubset(rel_ids) or found_desc_dois != Counter(allowed_desc_dois):
            raise GateError(f".zenodo.json description inline Zenodo DOIs unexpected: {sorted(found_desc_dois.items())}")
        if not re.search(r"Memory paper \(10\.5281/zenodo\.22071007\)", notes):
            raise GateError(".zenodo.json notes Memory paper concept DOI-role mismatch")
        found_notes_dois = Counter(doi_pat.findall(notes))
        if found_notes_dois != Counter({"10.5281/zenodo.22071007"}):
            raise GateError(f".zenodo.json notes inline Zenodo DOIs unexpected: {sorted(found_notes_dois.items())}")
    if cff_text is not None:
        cff_blocks = parse_cff_ref_blocks(cff_text)
        cff_map = {p: extras for p, extras in cff_blocks if p is not None}
        for _key, primary, concept in SHARED_WORK_DOIS:
            if primary not in cff_map:
                raise GateError(f"CITATION.cff missing reference DOI {primary!r}")
            if concept is not None and concept not in cff_map[primary]:
                raise GateError(f"CITATION.cff reference {primary!r} missing concept identifier {concept!r}")


def validate(
    texts: dict[str, str],
    bib_text: str,
    manifest: dict[str, Any],
    cache: dict[str, Any],
    extra_denylist: tuple[str, ...] = (),
    zenodo_data: dict[str, Any] | None = None,
    cff_text: str | None = None,
) -> None:
    for rel in TEX_FILES:
        if rel not in texts:
            raise GateError(f"missing TeX file {rel!r}")
        check_hygiene_text(rel, texts[rel], extra_denylist=extra_denylist)
    check_hygiene_text("references.bib", bib_text, extra_denylist=extra_denylist)
    check_wall2(texts)

    # Bibliography: entry count, exact DOIs, note/concept DOIs, ISBNs, 100% cited
    bib_keys, bib_dois, bib_note_dois, bib_isbns = parse_bib(bib_text)
    if len(bib_keys) != manifest["bib_entry_count"] or len(set(bib_keys)) != len(bib_keys):
        raise GateError(f"bibliography key count/uniqueness mismatch: {len(bib_keys)}")
    if bib_dois != manifest["dois"]:
        raise GateError("bibliography DOIs differ from manifest")
    if bib_note_dois != manifest["note_dois"]:
        raise GateError("bibliography note/concept DOIs differ from manifest")
    if bib_isbns != manifest["isbns"]:
        raise GateError("bibliography ISBNs differ from manifest")
    check_cross_file_dois(bib_dois, bib_note_dois, zenodo_data, cff_text)

    all_tex = "\n".join(texts.values())
    cited: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", all_tex):
        for k in m.group(1).split(","):
            ks = k.strip()
            if ks:
                cited.add(ks)
    uncited = sorted(set(bib_keys) - cited)
    if uncited:
        raise GateError(f"uncited bibliography entries: {uncited}")
    undef = sorted(cited - set(bib_keys))
    if undef:
        raise GateError(f"undefined citations: {undef}")

    tables = manifest["tables"]
    led = cache["ledger"]

    def get_table(label: str) -> list[list[str]]:
        spec = tables[label]
        hs, rs = extract_table(texts[spec["file"]], label)
        if hs != spec["headers"]:
            raise GateError(f"{label} header mismatch: {hs} != {spec['headers']}")
        for row in rs:
            if len(row) != len(hs):
                raise GateError(f"{label} column count mismatch in {row}")
        return rs

    # tab:main-results (all 4 columns exact)
    main_rs = get_table("tab:main-results")
    exp_main = tables["tab:main-results"]["expected_rows"]
    if len(main_rs) != len(exp_main):
        raise GateError("tab:main-results row count mismatch")
    for row, exp in zip(main_rs, exp_main):
        if row != exp:
            raise GateError(f"tab:main-results mismatch: {row} != {exp}")
        if "machine-checked" in row[3].lower():
            raise GateError("tab:main-results claims machine-checked on a new theorem")

    # tab:homonyms (all 3 columns exact)
    hom_rs = get_table("tab:homonyms")
    exp_hom = tables["tab:homonyms"]["expected_rows"]
    if hom_rs != exp_hom:
        raise GateError(f"tab:homonyms mismatch: {hom_rs} != {exp_hom}")

    # tab:defect-boundaries (all 5 rows x 6 cells exact)
    def_rs = get_table("tab:defect-boundaries")
    exp_def = tables["tab:defect-boundaries"]["expected_rows"]
    if def_rs != exp_def:
        raise GateError(f"tab:defect-boundaries mismatch: {def_rs} != {exp_def}")

    # tab:d8-d10
    d8_rs = get_table("tab:d8-d10")
    if len(d8_rs) != 3:
        raise GateError("tab:d8-d10 row count mismatch")
    for idx, dim in enumerate((8, 9, 10)):
        row = d8_rs[idx]
        if parse_int(row[0]) != dim:
            raise GateError(f"tab:d8-d10 row {idx} degree mismatch")
        got = [parse_int(row[1]), parse_int(row[2]), parse_int(row[3])]
        if got != cache["band_counts"][dim]:
            raise GateError(f"tab:d8-d10 D={dim} counts mismatch: {got}")
        if parse_int(row[4]) != tables["tab:d8-d10"]["slopes"][str(dim)]:
            raise GateError(f"tab:d8-d10 D={dim} slope mismatch")

    # tab:graded-Z
    gz_rs = get_table("tab:graded-Z")
    pairs = [tuple(p) for p in tables["tab:graded-Z"]["pairs"]]
    if len(gz_rs) != len(pairs):
        raise GateError("tab:graded-Z row count mismatch")
    for row, (n, k) in zip(gz_rs, pairs):
        if row[0] != f"$({n}, {k})$":
            raise GateError(f"tab:graded-Z pair mismatch: {row[0]}")
        got = tuple(parse_int(c) for c in row[1:])
        if got != cache["graded"][(n, k)]:
            raise GateError(f"tab:graded-Z mismatch at {(n, k)}: {got}")

    # tab:c2-regimes (all 4 rows x 5 cells exact)
    c2r_rs = get_table("tab:c2-regimes")
    if c2r_rs != tables["tab:c2-regimes"]["expected_rows"]:
        raise GateError(f"tab:c2-regimes mismatch: {c2r_rs}")

    # tab:theorem-checks (all 3 columns exact for all 11 rows)
    tc_rs = get_table("tab:theorem-checks")
    exp_col0 = tables["tab:theorem-checks"]["expected_col0"]
    exp_blocks = tables["tab:theorem-checks"]["expected_blocks"]
    if len(tc_rs) != len(exp_blocks):
        raise GateError("tab:theorem-checks row count mismatch")
    for idx, (row, want_c0, blk) in enumerate(zip(tc_rs, exp_col0, exp_blocks)):
        if row[0] != want_c0:
            raise GateError(f"tab:theorem-checks row {idx} col 0 mismatch: {row[0]!r} != {want_c0!r}")
        clean_blk = re.sub(r"\\texttt\{([^}]*)\}", r"\1", strip_allowbreak(row[1])).replace(r"\_", "_")
        if clean_blk != blk:
            raise GateError(f"tab:theorem-checks block mismatch: {clean_blk!r} != {blk!r}")
    exp_tc_cells = expected_theorem_check_rows(led, cache)
    for idx, (row, want_cell) in enumerate(zip(tc_rs, exp_tc_cells)):
        if row[2] != want_cell:
            raise GateError(f"tab:theorem-checks row {idx} cell mismatch:\n  got:  {row[2]!r}\n  want: {want_cell!r}")

    # tab:ext-checks (all 3 columns exact for all 6 rows)
    ext_led = cache["ext_ledger"]
    ec_rs = get_table("tab:ext-checks")
    exp_ec_c0 = tables["tab:ext-checks"]["expected_col0"]
    exp_ec_blk = tables["tab:ext-checks"]["expected_blocks"]
    if len(ec_rs) != len(exp_ec_blk):
        raise GateError("tab:ext-checks row count mismatch")
    for idx, (row, want_c0, blk) in enumerate(zip(ec_rs, exp_ec_c0, exp_ec_blk)):
        if row[0] != want_c0:
            raise GateError(f"tab:ext-checks row {idx} col 0 mismatch: {row[0]!r} != {want_c0!r}")
        clean_blk = re.sub(r"\\texttt\{([^}]*)\}", r"\1", strip_allowbreak(row[1])).replace(r"\_", "_")
        if clean_blk != blk:
            raise GateError(f"tab:ext-checks block mismatch: {clean_blk!r} != {blk!r}")
    exp_ec_cells = expected_ext_check_rows(ext_led)
    for idx, (row, want_cell) in enumerate(zip(ec_rs, exp_ec_cells)):
        if row[2] != want_cell:
            raise GateError(f"tab:ext-checks row {idx} cell mismatch:\n  got:  {row[2]!r}\n  want: {want_cell!r}")

    # tab:c4-spotlight (all 7 rows x 5 cells verified against independent cache)
    sp_rs = get_table("tab:c4-spotlight")
    sp_vecs = [tuple(v) for v in tables["tab:c4-spotlight"]["vectors"]]
    if len(sp_rs) != len(sp_vecs):
        raise GateError("tab:c4-spotlight row count mismatch")
    for row, kv in zip(sp_rs, sp_vecs):
        want_lbl = "$(" + ", ".join(str(x) for x in kv) + ")$"
        if row[0] != want_lbl:
            raise GateError(f"tab:c4-spotlight vector mismatch: {row[0]!r} != {want_lbl!r}")
        got = tuple(parse_int(c) for c in row[1:])
        if got != cache["c4_spotlight"][kv]:
            raise GateError(f"tab:c4-spotlight mismatch at {kv}: {got}")

    # tab:c2-checks
    cc = led["crossroad_C"]
    c2_rs = get_table("tab:c2-checks")
    c2_pairs = [tuple(p) for p in tables["tab:c2-checks"]["pairs"]]
    if len(c2_rs) != len(c2_pairs):
        raise GateError("tab:c2-checks row count mismatch")
    rq = cc["C2_repaired_and_sharpened"]["explicit_r_eq_q_realizations"]
    for row, (q, p) in zip(c2_rs, c2_pairs):
        if row[0] != f"$({q}, {p})$":
            raise GateError(f"tab:c2-checks pair mismatch: {row[0]}")
        rec = rq[f"q={q},p={p}"]
        if rec["mode"] == "exhaustive":
            if row[1] != "exhaustive":
                raise GateError(f"tab:c2-checks mode mismatch at {(q, p)}")
        else:
            cnt = re.fullmatch(r"structured_sample\((\d+)_elems\)", rec["mode"])
            assert cnt is not None
            if row[1] != f"structured sample (${cnt.group(1)}$ elements)":
                raise GateError(f"tab:c2-checks sample mode mismatch at {(q, p)}: {row[1]}")
        if (
            parse_int(row[2]) != rec["connecting_pair_checks_m1_to_3"]
            or parse_int(row[3]) != rec["comm_rank"]
            or parse_int(row[4]) != rec["rk_p_rho_G"]
        ):
            raise GateError(f"tab:c2-checks numeric mismatch at {(q, p)}")

    # tab:verif-map
    vm_rs = get_table("tab:verif-map")
    clean_first = [strip_allowbreak(r[0]) for r in vm_rs]
    if clean_first != tables["tab:verif-map"]["first_column"]:
        raise GateError(f"tab:verif-map first column mismatch: {clean_first}")
    locked = manifest["locked_artifacts"]
    for idx, rel in enumerate(
        (
            "src/verify_l5_crossroads_v2.py",
            "data/l5_crossroads_v2_verification.json",
            "src/verify_l5_extensions.py",
            "data/l5_extensions_verification.json",
            "data/data_manifest_sha256.json",
        )
    ):
        info = locked[rel]
        if parse_int(vm_rs[idx][1]) != info["bytes"]:
            raise GateError(f"tab:verif-map byte count mismatch at row {idx}")
        if info["sha256"] not in strip_allowbreak(vm_rs[idx][2]):
            raise GateError(f"tab:verif-map SHA-256 mismatch at row {idx}")

    # Direct cache-to-proof check for Phi_2(0..7) and L_3(1..10) in 04:49
    phi2_want = ", ".join(f"$\\Phid{{2}}({y}) = {v}$" for y, v in enumerate(cache["phi2"][:-1]))
    phi2_want += f", and $\\Phid{{2}}(7) = {cache['phi2'][7]}$"
    if phi2_want not in texts[S04]:
        raise GateError(f"04 proof Phi_2(0..7) mismatch (expected {phi2_want!r})")
    l3_want = f"$(L_3(1), \\dots, L_3(10)) = ({', '.join(str(v) for v in cache['l3'])})$"
    if l3_want not in texts[S04]:
        raise GateError(f"04 proof L_3(1..10) mismatch (expected {l3_want!r})")

    # Positional prose/equation claims (exact occurrence count so no duplicate masks tampering)
    for claim in manifest["positional_claims"]:
        txt = texts[claim["file"]]
        matches = list(re.finditer(claim["regex"], txt, re.DOTALL))
        want_count = claim.get("count", 1)
        if len(matches) != want_count:
            raise GateError(
                f"positional claim {claim['id']!r} count {len(matches)} != {want_count}"
            )
        for m in matches:
            got = [g.strip() for g in m.groups()]
            if got != claim["expected"]:
                raise GateError(
                    f"positional claim {claim['id']!r} mismatch: {got} != {claim['expected']}"
                )


def verify_locked_files(manifest: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    locked = manifest["locked_artifacts"]
    for rel, path in (
        ("src/verify_l5_crossroads_v2.py", SRC_SCRIPT_PATH),
        ("data/l5_crossroads_v2_verification.json", LEDGER_PATH),
        ("src/verify_l5_extensions.py", EXT_SCRIPT_PATH),
        ("data/l5_extensions_verification.json", EXT_LEDGER_PATH),
        ("data/data_manifest_sha256.json", DATA_MANIFEST_PATH),
    ):
        if not path.is_file():
            raise GateError(f"locked artifact missing: {rel}")
        raw = path.read_bytes()
        if b"\r" in raw:
            raise GateError(f"locked artifact has CR byte: {rel}")
        if len(raw) != locked[rel]["bytes"]:
            raise GateError(f"locked artifact size mismatch for {rel}: {len(raw)} != {locked[rel]['bytes']}")
        digest = hashlib.sha256(raw).hexdigest()
        if digest != locked[rel]["sha256"]:
            raise GateError(f"locked artifact SHA-256 mismatch for {rel}: {digest}")
    dm = json.loads(read_utf8_lf(DATA_MANIFEST_PATH))
    if dm.get("file_count") != 4 or len(dm.get("files", [])) != 4:
        raise GateError(f"data_manifest_sha256.json file_count mismatch: {dm.get('file_count')}")
    tot_b = 0
    for entry in dm["files"]:
        rel = entry["file"]
        if entry["sha256"] != locked[rel]["sha256"] or entry["bytes"] != locked[rel]["bytes"]:
            raise GateError(f"data_manifest_sha256.json disagrees with manifest on {rel}")
        tot_b += entry["bytes"]
    if dm.get("total_bytes") != tot_b:
        raise GateError(f"data_manifest_sha256.json total_bytes mismatch: {dm.get('total_bytes')} != {tot_b}")
    return json.loads(read_utf8_lf(LEDGER_PATH)), json.loads(read_utf8_lf(EXT_LEDGER_PATH))


# --------------------------------------------------------------------------- adversarial mutations
def run_mutations(
    texts: dict[str, str],
    bib_text: str,
    manifest: dict[str, Any],
    cache: dict[str, Any],
    zenodo_data: dict[str, Any] | None = None,
    cff_text: str | None = None,
) -> list[str]:
    rejected: list[str] = []
    accepted: list[str] = []

    def must_fail(
        name: str,
        mod_texts: dict[str, str] | None = None,
        mod_bib: str | None = None,
        mod_manifest: dict[str, Any] | None = None,
        extra_denylist: tuple[str, ...] = (),
        mod_zenodo: dict[str, Any] | None = None,
        mod_cff: str | None = None,
    ) -> None:
        try:
            validate(
                texts if mod_texts is None else mod_texts,
                bib_text if mod_bib is None else mod_bib,
                manifest if mod_manifest is None else mod_manifest,
                cache,
                extra_denylist=extra_denylist,
                zenodo_data=zenodo_data if mod_zenodo is None else mod_zenodo,
                cff_text=cff_text if mod_cff is None else mod_cff,
            )
        except GateError:
            rejected.append(name)
            return
        accepted.append(name)

    def mut(rel: str, old: str, new: str) -> dict[str, str]:
        if old not in texts[rel]:
            raise AssertionError(f"anchor missing in {rel}: {old!r}")
        out = dict(texts)
        out[rel] = texts[rel].replace(old, new, 1)
        return out

    def mut_swap(rel: str, a: str, b: str) -> dict[str, str]:
        src = texts[rel]
        if a not in src or b not in src:
            raise AssertionError(f"swap anchor missing in {rel}")
        tag = "@@SWAP_TMP@@"
        out = dict(texts)
        out[rel] = src.replace(a, tag, 1).replace(b, a, 1).replace(tag, b, 1)
        return out

    cases: list[tuple[str, Callable[[], dict[str, str]]]] = [
        ("evidence_flip_A1", lambda: mut(S01, r"Theorem~\ref{thm:A1} (A1) & Rooted-tree LCA semiring factorization and stream & bridge & proved \\", r"Theorem~\ref{thm:A1} (A1) & Rooted-tree LCA semiring factorization and stream & bridge & machine-checked \\")),
        ("evidence_flip_A2", lambda: mut(S01, r"Theorem~\ref{thm:A2} (A2') & Uniqueness of $\odot_f$ from (D) and (U), defect law & bridge & proved \\", r"Theorem~\ref{thm:A2} (A2') & Uniqueness of $\odot_f$ from (D) and (U), defect law & bridge & machine-checked \\")),
        ("evidence_flip_C4", lambda: mut(S01, r"Theorem~\ref{thm:C4} (C4) & Variable-width criterion and integer coboundary & cohomological & proved \\", r"Theorem~\ref{thm:C4} (C4) & Variable-width criterion and integer coboundary & cohomological & machine-checked \\")),
        ("class_flip_B1", lambda: mut(S01, "& scoped separation & proved", "& bridge & proved")),
        ("tab1_col2_L2_to_L3", lambda: mut(S01, r"Tree-class incomparability for all $L \ge 2$", r"Tree-class incomparability for all $L \ge 3$")),
        ("header_swap_main", lambda: mut(S01, "Classification & Evidence", "Evidence & Classification")),
        ("tab3_2t_to_99t", lambda: mut(S03, r"& $2t$ & $2t$ &", r"& $2t$ & $99t$ &")),
        ("tab3_swap_val_supp", lambda: mut(S03, r"& $m_1 - m_2$ & $m_1 + m_2$ &", r"& $m_1 + m_2$ & $m_1 - m_2$ &")),
        ("tab3_caption_drop_neq", lambda: mut(S03, r"$m_1 \neq m_2$", r"$m_1 = m_2$")),
        ("header_swap_graded_Z", lambda: mut(S05, r"$[z^0]\mathcal{Z}_{k, n}$ & $[z^1]\mathcal{Z}_{k, n}$", r"$[z^1]\mathcal{Z}_{k, n}$ & $[z^0]\mathcal{Z}_{k, n}$")),
        ("cell_swap_graded_Z", lambda: mut(S05, "$18$ & $6$", "$6$ & $18$")),
        ("row_swap_graded_Z", lambda: mut_swap(S05, r"$(3, 1)$ & $1$ & $18$ & $6$ & $1{,}215$ \\", r"$(3, 2)$ & $1$ & $30$ & $9$ & $103{,}275$ \\")),
        ("cell_change_fiber42", lambda: mut(S05, "140{,}625$", "140{,}626$")),
        ("row_swap_d8_d10", lambda: mut_swap(S04, r"$8$ & $46$ & $46$ & $52$ & $6$ \\", r"$9$ & $56$ & $55$ & $61$ & $6$ \\")),
        ("cell_swap_d9", lambda: mut(S04, "$56$ & $55$", "$55$ & $56$")),
        ("header_swap_c2", lambda: mut(SA, r"$\rk(\comm)$ & $\rkp\,\rho(G)$", r"$\rkp\,\rho(G)$ & $\rk(\comm)$")),
        ("cell_swap_c2_ranks", lambda: mut(SA, "$243$ & $2$ & $1$", "$243$ & $1$ & $2$")),
        ("mode_flip_c2", lambda: mut(SA, "$(2, 5)$ & structured sample ($11$ elements)", "$(2, 5)$ & exhaustive")),
        ("tab6_beta_swap", lambda: mut(SA, r"$\beta \in \{10, 40, 90\}$", r"$\beta \in \{90, 40, 10\}$")),
        ("tab6_rho_tamper", lambda: mut(SA, r"$\rho \in \{0, 1/3, 3/5, 1\}$", r"$\rho \in \{0, 1/3, 3/5, 2\}$")),
        ("tab6_c3_tamper", lambda: mut(SA, r"$N \in \{2, 3, 5, 12\}$", r"$N \in \{2, 3, 5, 13\}$")),
        ("tab6_rounding_drop", lambda: mut(SA, r"rounded to $6$ decimal places", r"rounded to $9$ decimal places")),
        ("ineq_flip_A3_univ", lambda: mut(S03, r"K(x, x)\, K(y, y) \ge K(x, y)\, K(y, x)", r"K(x, x)\, K(y, y) \le K(x, y)\, K(y, x)")),
        ("ineq_flip_abs_rho", lambda: mut(S00, r"\rho \in [0,1]", r"\rho \in [0,2]")),
        ("abs_odi1_tamper", lambda: mut(S00, "$O(D_i + 1)$", "$O(1)$")),
        ("abs_drop_nontrivial", lambda: mut(S00, "on every nontrivial tree", "on every trivial tree")),
        ("abs_drop_ancestor_factored", lambda: mut(S00, r"ancestor-factored in the sense of~\eqref{eq:ancestor-kernel}", "nonnegative factorizations")),
        ("abs_drop_odd_primes", lambda: mut(S00, "for odd primes $p$", "for all primes $p$")),
        ("abs_drop_some", lambda: mut(S00, "some non-zerosumfree semirings", "all non-zerosumfree semirings")),
        ("intro_maslov_tamper", lambda: mut(S01, r"$(\log i)/\beta$", r"$(\log i)/(2\beta)$")),
        ("intro_wall1_flip", lambda: mut(S01, "strictly separate", "identical")),
        ("s02_wall1_flip", lambda: mut(S02, "strictly separate", "identical")),
        ("s02_wall1_r10_flip", lambda: mut(S02, "distinguished from the dual-rail", "identified with the dual-rail")),
        ("s02_f02_drop_restriction", lambda: mut(S02, r"be the set of restrictions to $R^n$", r"be the $R$-preserving fragment")),
        ("s02_f08_phantom_thm_f", lambda: mut(S02, r"\cite[Theorems~5.2 and~5.5]{Yang2026CBS4}", r"\cite[Theorem~F]{Yang2026CBS4}")),
        ("s02_notation_collision", lambda: {**texts, S03: texts[S03] + "\n% \\mathcal{E}_s\n"}),
        ("s02_mk_size_tamper", lambda: mut(S02, "has $2k + 3$ elements", "has $2k + 1$ elements")),
        ("s02_homonyms_col2_tamper", lambda: mut(S02, r"$R$-preserving restriction count", r"total clone count")),
        ("a1_update_r_to_l", lambda: mut(S03, r"R_{p - 1} := r(x_{p - 1} \to x_p)", r"R_{p - 1} := \ell(x_{p - 1} \to x_p)")),
        ("a3_positivity_drop", lambda: mut(S03, r"\ell, r : E(T) \to \RR_{\ge 0}", r"\ell, r : E(T) \to \RR")),
        ("a3_some_drop", lambda: mut(S03, "Some non-zerosumfree semirings", "All non-zerosumfree semirings")),
        ("a3_ring_x_z_tamper", lambda: mut(S03, r"$S = \RR_{\ge 0} \times \ZZ$", r"$S = \RR \times \ZZ$")),
        ("a3plus_fiber_tamper", lambda: mut(S03, r"1 + 2^{s - \lvert C(M) \rvert}", r"2^{s - \lvert C(M) \rvert}")),
        ("a3plus_div_flip", lambda: mut(S03, r"\iff n \mid s", r"\iff s \mid n")),
        ("a3_comm_iff_drop", lambda: mut(S03, r"on $\smon$ if and only if there exists a unital semiring homomorphism", r"on $\smon$ if there exists a unital semiring homomorphism")),
        ("a3_horner_rho_ge0", lambda: mut(S03, r"Let $\rho > 0$ be arbitrary", r"Let $\rho \ge 0$ be arbitrary")),
        ("a3plus_sigma_inv", lambda: mut(S03, r"P_\sigma^{-1},\, \varepsilon,\, \sigma(T))", r"P_\sigma^{-1},\, \varepsilon,\, \sigma^{-1}(T))")),
        ("a3plus_n_ge_1", lambda: mut(S03, r"For each integer $n \ge 2$, the subset $S_n :=", r"For each integer $n \ge 1$, the subset $S_n :=")),
        ("b2_fwd_d_to_j", lambda: mut(S04, r"f \circ \mathcal{D} = P_D \circ f", r"f \circ \mathcal{D} = J \circ f")),
        ("c2plus_m_ge_2", lambda: mut(S05, r"Let $p \ge 3$ be odd, $m \ge 1$, and $[c] \in H^2(G; \FF_p)$", r"Let $p \ge 3$ be odd, $m \ge 2$, and $[c] \in H^2(G; \FF_p)$")),
        ("ineq_flip_A4_t42", lambda: mut(S03, r"\sigma_2(T_{4, 2}) = 8 < 10", r"\sigma_2(T_{4, 2}) = 8 > 10")),
        ("swap_t42_triples", lambda: mut(S03, "($24$ strict triples with sorted heights $(1, 1, 2)$ and $32$ equilateral", "($32$ strict triples with sorted heights $(1, 1, 2)$ and $24$ equilateral")),
        ("b0_step_01_tamper", lambda: mut(S04, r"P_D(x + 1) - P_D(x) \in \{0, 1\}", r"P_D(x + 1) - P_D(x) \in \{0, 2\}")),
        ("ineq_flip_PD_nonadd", lambda: mut(S04, "$P_D(1 + 1) = 1 > 0 = 2 P_D(1)$", "$P_D(1 + 1) = 1 < 0 = 2 P_D(1)$")),
        ("b1_all_d_fiber_tamper", lambda: mut(S04, r"P_D^{-1}(2) = \{D + 2\}", r"P_D^{-1}(2) = \{D + 1\}")),
        ("fiber_slip_P3_8", lambda: mut(S04, r"P_3^{-1}(3) = \{6, 7\}, \qquad P_3^{-1}(4) = \{8, 9, 10\}", r"P_3^{-1}(3) = \{6, 7, 8\}, \qquad P_3^{-1}(4) = \{9, 10\}")),
        ("b1_d4_149_tamper", lambda: mut(S04, "$1, 4, 9$ for $n = 1, 2, 3$", "$1, 4, 10$ for $n = 1, 2, 3$")),
        ("b1_fact_tamper", lambda: mut(S04, r"s_D (D - 1)!\, n^{-(D - 2)}", r"s_D (D - 2)!\, n^{-(D - 2)}")),
        ("b1_density_4n_tamper", lambda: mut(S04, "giving $4/n$ at $D = 3$", "giving $2/n$ at $D = 3$")),
        ("b1_density_18n2_tamper", lambda: mut(S04, "and $18/n^2$ at $D = 4$", "and $16/n^2$ at $D = 4$")),
        ("swap_GG_fibers", lambda: mut(S04, "sizes $6$ and $2$", "sizes $2$ and $6$")),
        ("hole_tamper", lambda: mut(S04, "2, 5, 8, 12, 23, 33", "2, 5, 8, 12, 23, 32")),
        ("b1_thresh_tamper", lambda: mut(S04, r"n \ge 2c + 1", r"n \ge c + 1")),
        ("dip_flip_F3", lambda: mut(S04, r"\Fnest{3}(8) = 15 > 14", r"\Fnest{3}(8) = 15 < 14")),
        ("b1_dge9_tamper", lambda: mut(S04, r"for all $D \ge 9$", r"for all $D \ge 8$")),
        ("b1_phi2_tamper", lambda: mut(S04, r"\Phid{2}(5) = 9", r"\Phid{2}(5) = 8")),
        ("b1_l3_tamper", lambda: mut(S04, r"(1, 1, 2, 3, 3, 3, 4, 4, 5, 6)", r"(1, 1, 2, 3, 3, 3, 4, 4, 5, 7)")),
        ("b1_rm_pascal_tamper", lambda: mut(S04, r"$D_{t, q + 1} - D_{t, q} = D_{t - 1, q}$", r"$D_{t, q + 1} - D_{t, q} = \binom{q}{t - 1}$")),
        ("b1_dplus2_tamper", lambda: mut(S04, r"D + 2 \in \{5, 6, 7\}", r"D + 2 \in \{5, 6, 9\}")),
        ("b2_fwd_tamper", lambda: mut(S04, r"$f(F_r) = N_D(r)$", r"$f(F_r) = N_D(r + 1)$")),
        ("b2_rev_tamper", lambda: mut(S04, r"$g(x) = F_{b(x)}$", r"$g(x) = F_{x}$")),
        ("swap_EKR_522", lambda: mut(S05, "$4$ blocks and $12$ gap orbits", "$12$ blocks and $4$ gap orbits")),
        ("c1_deg_odd_bound_tamper", lambda: mut(S05, r"s = (n + 1)/2", r"s = n/2")),
        ("c1_deg_even_bound_tamper", lambda: mut(S05, r"s = n/2 + 1", r"s = n/2")),
        ("c1_half_mid_tamper", lambda: mut(S05, r"\frac{1}{2}\binom{n}{n/2}", r"\frac{1}{3}\binom{n}{n/2}")),
        ("c1_n3_tamper", lambda: mut(S05, r"\binom{n}{3}(A(k, 2) - 1)^3", r"\binom{n}{2}(A(k, 2) - 1)^3")),
        ("swap_diffuse_n4", lambda: mut(S05, "2{,}136 + 2{,}048", "2{,}048 + 2{,}136")),
        ("c1_r22_tamper", lambda: mut(S05, r"S(2, 2) \cdot 1 = 3", r"S(2, 2) \cdot 1 = 4")),
        ("c1_pmin_b1_tamper", lambda: mut(S05, r"n - 1 & \text{if } b = 1", r"n & \text{if } b = 1")),
        ("c1_pmin_b2_tamper", lambda: mut(S05, r"n + \binom{b}{2} & \text{if } b \ge 2", r"n + \binom{b}{3} & \text{if } b \ge 2")),
        ("ineq_flip_W4A", lambda: mut(S05, r"p > 2\min(k, n - 1) + 1", r"p < 2\min(k, n - 1) + 1")),
        ("w4a_r21_credit_drop", lambda: mut(S05, r"\cite[Theorem~4.2]{Yang2026R21}", r"\cite[Theorem~1.1]{Yang2026R21}")),
        ("w4a_s44_tamper", lambda: mut(S05, r"S(4, 4) 2^0 = 1", r"S(4, 4) 2^0 = 2")),
        ("c2_powp_j0_to_j1", lambda: mut(S05, r"\sum_{j = 0}^{p - 1} c(jg, g)", r"\sum_{j = 1}^{p - 1} c(jg, g)")),
        ("c2_dim_tamper", lambda: mut(S05, "dimension $N(N + 1)/2$", "dimension $N(N - 1)/2$")),
        ("c2_odd_scope_tamper", lambda: mut(S05, r"assume $p \ge 3$ is an odd prime", r"assume $p \ge 2$ is any prime")),
        ("ineq_flip_C2_iso", lambda: mut(S05, r"\rkp\,\rho(G) \ge q", r"\rkp\,\rho(G) \le q")),
        ("c2plus_rmin_tamper", lambda: mut(S05, r"\frac{1}{2}\rk(\omega|_{\ker \ell})", r"\rk(\omega|_{\ker \ell})")),
        ("c2plus_rigidity_tamper", lambda: mut(S05, r"\min(N, r_* + 1)", r"\min(N, r_* + 2)")),
        ("c2_c32_count_tamper", lambda: mut(S05, "yielding $25$ classes", "yielding $24$ classes")),
        ("c2_regimes_tamper", lambda: mut(S05, r"& $t - 1$ & $t$ &", r"& $t$ & $t$ &")),
        ("c2_lift_00", lambda: mut(S05, "d(a, b) := (0, a)", "d(a, b) := (0, 0)")),
        ("rank_tamper_C2", lambda: mut(S05, "At $N = 2q$ and $r = q$,", "At $N = 2q$ and $r = 1$,")),
        ("c3_submonoid_tamper", lambda: mut(S05, "commutative submonoid", "abelian subgroup")),
        ("div_flip_C4", lambda: mut(S05, r"k_{i - 1} \mid k_i", r"k_i \mid k_{i - 1}")),
        ("c4plus_prob_tamper", lambda: mut(S05, r"\frac{q_i + 1}{2 q_i}", r"\frac{q_i + 1}{q_i}")),
        ("c4plus_wall2_inject", lambda: mut(S05, r"Partition $\{i \in [H] : k_i > 1\}$", r"Partition " + ("carr" + "ier") + r" $\{i \in [H] : k_i > 1\}$")),
        ("abs_lean_flip", lambda: mut(S00, "Lean~4 formalization remains open.", "Lean~4 formalization remains closed.")),
        ("app_a2_col0_tamper", lambda: mut(SA, r"Theorem~\ref{thm:A2} & \texttt{A2\_prime", r"Theorem~\ref{thm:A1} & \texttt{A2\_prime")),
        ("app_ext_col0_tamper", lambda: mut(SA, r"Theorem~\ref{thm:B2} (B2) & \texttt{B2\_maximal", r"Theorem~\ref{thm:B1} (B2) & \texttt{B2\_maximal")),
        ("app_ext_b2_sub_tamper", lambda: mut(SA, "$417{,}199$", "$417{,}198$")),
        ("app_ext_c4_pairs_tamper", lambda: mut(SA, "$928{,}139$", "$928{,}138$")),
        ("app_c4_spot_tamper", lambda: mut(SA, "$(2, 3, 2)$ & $72$ & $144$", "$(2, 3, 2)$ & $71$ & $144$")),
        ("app_c1_eval_tamper", lambda: mut(SA, "$199{,}808$ exhaustive", "$199{,}809$ exhaustive")),
        ("app_c2_tot_tamper", lambda: mut(SA, "combined total of $31{,}419$", "combined total of $31{,}420$")),
        ("app_c4_swap_151_255", lambda: mut(SA, "$151$ homomorphic, $255$ non-homomorphic", "$255$ homomorphic, $151$ non-homomorphic")),
        ("app_c4_cob_tamper", lambda: mut(SA, "$137{,}277$ exact integer", "$137{,}278$ exact integer")),
        ("app_b0_adj_tamper", lambda: mut(SA, "$11{,}163$ checks", "$11{,}164$ checks")),
        ("app_sha_tamper", lambda: mut(SA, "22010d14222ecf9b", "22010d14222ecf9c")),
        ("app_ext_sha_tamper", lambda: mut(SA, "639d880f34113ba1", "639d880f34113ba0")),
        ("app_bytes_tamper", lambda: mut(SA, "$99{,}381$", "$99{,}382$")),
        ("header_swap_verif", lambda: mut(SA, "Bytes & Role and SHA-256", "Role and SHA-256 & Bytes")),
        ("wall2_dom2_inject", lambda: mut(S02, "causal tree-distance output is", "causal tree-distance " + ("carr" + "ier") + " output is")),
        ("wall2_dom2_rm_single", lambda: mut(S02, "causal tree-distance output is", "causal tree-distance " + ("reed-" + "muller") + " output is")),
        ("guard_cr_byte", lambda: {**texts, S01: texts[S01] + "\r"}),
        ("guard_vendor_camel", lambda: {**texts, S06: texts[S06] + "\n% My" + ("Clau" + "de") + "Model\n"}),
        ("guard_vendor_sub_a", lambda: {**texts, S06: texts[S06] + "\n% " + ("g" + "pt") + "6\n"}),
        ("guard_vendor_sub_b", lambda: {**texts, S06: texts[S06] + "\n% " + ("Qw" + "en") + "3\n"}),
        ("guard_vendor_word", lambda: {**texts, S06: texts[S06] + "\n% " + ("op" + "us") + "\n"}),
        ("guard_single_bs_drive", lambda: {**texts, SA: texts[SA] + "\n% " + ("C:" + "\\example") + "\n"}),
        ("guard_fwd_slash_drive", lambda: {**texts, SA: texts[SA] + "\n% " + ("d:" + "/etc") + "\n"}),
        ("guard_posix_home", lambda: {**texts, SA: texts[SA] + "\n% " + ("/home" + "/alice") + "\n"}),
        ("guard_posix_users", lambda: {**texts, SA: texts[SA] + "\n% " + ("/Users" + "/bob") + "\n"}),
        ("guard_superseded_doi", lambda: {**texts, SA: texts[SA] + "\n% 10.5281/zenodo." + ("2522" + "1840") + "\n"}),
    ]
    for name, fn in cases:
        must_fail(name, mod_texts=fn())

    # Raw-bytes CRLF check (would be masked by universal-newline read_text)
    try:
        check_hygiene_bytes("crlf_probe.tex", b"hello\r\nworld\r\n")
        accepted.append("guard_crlf_raw_bytes")
    except GateError:
        rejected.append("guard_crlf_raw_bytes")

    # External denylist synthetic token check
    synth = "synthetic_" + "blocked_tok_99"
    must_fail("guard_external_denylist", mod_texts={**texts, S06: texts[S06] + f"\n% {synth}\n"}, extra_denylist=(synth,))

    # BibTeX primary and concept DOI tampering
    must_fail("bib_doi_tamper", mod_bib=bib_text.replace("10.5281/zenodo.25284190", "10.5281/zenodo.25284191", 1))
    must_fail("bib_concept_doi_tamper", mod_bib=bib_text.replace("10.5281/zenodo.25221839", "10.5281/zenodo.25221838", 1))

    # Cross-file CFF / Zenodo DOI tampering when present
    if cff_text is not None:
        must_fail("cff_doi_tamper", mod_cff=cff_text.replace("10.5281/zenodo.25030209", "10.5281/zenodo.25030208", 1))
    if zenodo_data is not None:
        z_mod = copy.deepcopy(zenodo_data)
        z_mod["related_identifiers"][0]["identifier"] = "10.5281/zenodo.99999999"
        must_fail("zenodo_doi_tamper", mod_zenodo=z_mod)
        z_rel = copy.deepcopy(zenodo_data)
        z_rel["related_identifiers"][0]["relation"] = "references"
        must_fail("zenodo_relation_tamper", mod_zenodo=z_rel)
        z_desc = copy.deepcopy(zenodo_data)
        z_desc["description"] = z_desc["description"].replace("10.5281/zenodo.25284190", "10.5281/zenodo.25284191", 1)
        must_fail("zenodo_inline_desc_doi_tamper", mod_zenodo=z_desc)
        z_swap = copy.deepcopy(zenodo_data)
        z_swap["description"] = (
            z_swap["description"]
            .replace("10.5281/zenodo.25284779", "__Z_TMP__", 1)
            .replace("10.5281/zenodo.25284657", "10.5281/zenodo.25284779", 1)
            .replace("__Z_TMP__", "10.5281/zenodo.25284657", 1)
        )
        must_fail("zenodo_inline_desc_doi_swap", mod_zenodo=z_swap)
        z_notes = copy.deepcopy(zenodo_data)
        z_notes["notes"] = z_notes["notes"].replace("10.5281/zenodo.22071007", "10.5281/zenodo.22071008", 1)
        must_fail("zenodo_inline_notes_doi_tamper", mod_zenodo=z_notes)
        z_desc_extra = copy.deepcopy(zenodo_data)
        z_desc_extra["description"] = z_desc_extra["description"] + " (10.5281/zenodo.25179277)"
        must_fail("zenodo_inline_desc_extra_pinned_doi", mod_zenodo=z_desc_extra)
        z_notes_extra = copy.deepcopy(zenodo_data)
        z_notes_extra["notes"] = z_notes_extra["notes"] + " (10.5281/zenodo.25179277)"
        must_fail("zenodo_inline_notes_extra_pinned_doi", mod_zenodo=z_notes_extra)

    tampered = copy.deepcopy(manifest)
    tampered["locked_artifacts"]["src/verify_l5_crossroads_v2.py"]["bytes"] += 1
    must_fail("manifest_bytes_tamper", mod_manifest=tampered)
    if accepted:
        raise AssertionError(f"mutations accepted ({len(accepted)}): {accepted}")
    return rejected


def main() -> int:
    ap = argparse.ArgumentParser(description="Positional number gate for Companion Release 26.")
    ap.add_argument("--write-manifest", action="store_true", help="write number_manifest.json from current bindings")
    ap.add_argument("--mutation-test", action="store_true", help="run the adversarial in-memory mutation suite")
    ap.add_argument(
        "--denylist-file",
        default=None,
        help="optional external file with newline-separated lowercase forbidden substrings",
    )
    args = ap.parse_args()

    extra_denylist = load_denylist_file(Path(args.denylist_file)) if args.denylist_file else ()
    bib_text = read_utf8_lf(BIB_PATH)
    if args.write_manifest:
        manifest = build_manifest(bib_text)
        texts_now = {rel: read_utf8_lf(PAPER_DIR / rel) for rel in TEX_FILES}
        for claim in manifest["positional_claims"]:
            cnt = len(list(re.finditer(claim["regex"], texts_now[claim["file"]], re.DOTALL)))
            if cnt < 1:
                raise GateError(f"claim {claim['id']!r} matched 0 times in {claim['file']}")
            if cnt > 1:
                claim["count"] = cnt
        MANIFEST_PATH.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(f"Wrote {MANIFEST_PATH} ({len(manifest['positional_claims'])} claims, {len(manifest['tables'])} tables).")
        return 0

    manifest_raw = MANIFEST_PATH.read_bytes()
    manifest_str = check_hygiene_bytes("number_manifest.json", manifest_raw, extra_denylist=extra_denylist)
    manifest = json.loads(manifest_str)
    for py_name in ("build_paper.py", "verify_paper_numbers.py"):
        check_hygiene_bytes(py_name, (PAPER_DIR / py_name).read_bytes(), extra_denylist=extra_denylist)

    ledger, ext_ledger = verify_locked_files(manifest)
    cache = build_cache(ledger, ext_ledger)
    texts = {
        rel: check_hygiene_bytes(rel, (PAPER_DIR / rel).read_bytes(), extra_denylist=extra_denylist)
        for rel in TEX_FILES
    }
    zenodo_data = json.loads(read_utf8_lf(ZENODO_PATH)) if ZENODO_PATH.is_file() else None
    cff_text = read_utf8_lf(CITATION_PATH) if CITATION_PATH.is_file() else None
    validate(
        texts,
        bib_text,
        manifest,
        cache,
        extra_denylist=extra_denylist,
        zenodo_data=zenodo_data,
        cff_text=cff_text,
    )

    n_claims = len(manifest["positional_claims"])
    n_tables = len(manifest["tables"])
    n_dois = len(manifest["dois"])
    if args.mutation_test:
        rej = run_mutations(texts, bib_text, manifest, cache, zenodo_data=zenodo_data, cff_text=cff_text)
        print(
            f"verify_paper_numbers.py: PASS ({n_claims} claims, {n_tables} tables, {n_dois} DOIs, "
            f"5 locked artifacts, Wall 2 clean); {len(rej)}/{len(rej)} mutations rejected."
        )
    else:
        print(
            f"verify_paper_numbers.py: PASS ({n_claims} claims, {n_tables} tables, {n_dois} DOIs, "
            f"5 locked artifacts, Wall 2 clean)."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
