#!/usr/bin/env python3
r"""
Companion breakthrough verification suite for Companion Release 26 (carrier-cbs-crossroads).

Independently verifies the six strengthening and open-problem-closing results
added alongside the baseline suite (src/verify_l5_crossroads_v2.py), leaving
data/l5_crossroads_v2_verification.json strictly byte-identical:
  - Section 1 (Pure CBS — Wall 2 strictly observed; zero cross-domain terms):
      * Theorem C4+ (closes Open Problem 6.4): exact summed block-divisible
        integral identity (plus per-block c_K), arbitrary-width defect recurrence
        D_{i+1}, residue-defect congruence, maximal additive subgroup L_K index
        and exact additive-pair probability, universal Bockstein identity,
        exact max h_K, h(1) + h(-1) = 1 mod b nondivisibility check, and the
        two negative witnesses at K = (2, 3) and K = (2, 3, 2).
      * Theorem B1(i)+ (uniform all D >= 3): P_D^{-1}(1) = {2, ..., D + 1} and
        P_D^{-1}(2) = {D + 2} for D = 3..25, plus Macaulay endpoint transport.
  - Section 2 (Cross-domain):
      * Theorem C2+: exact r_min^{(m)}(omega, ell) = t - 1_{m=1, ell!=0, ell|_{R_omega}=0},
        explicit simultaneous-optimum construction, exhaustive r = 0 (and r = 1
        at (3, 2)) realizability counts, and action-rank rigidity.
      * Theorem C1(iv)+: exact optimal named-predicate guard P_min = n - 1
        (b = 1) and n + C(b, 2) (b >= 2) across all proper-gap orbits for
        (k, n) in {(1,2),(2,2),(1,3),(2,3),(3,3),(1,4),(2,4),(3,4)} against
        both the full R-#19 guard and the exact three-way truth table, plus
        exact minimum set-cover lower-bound checks.
      * Theorem A3+ (closes Open Problem 6.3): full endomorphism semiring
        triples (M, eps, T) for binary matrices at s = 1, 2, 3 (5, 41, 1,241),
        fiber size 1 + 2^{s - |C(M)|}, semiring laws and state evaluations,
        positive-monomial conjugation, exhaustive 16-case 2x2 matrix-unit
        obstruction, B x M_2 obstruction, and S_n block-diagonal hierarchy.
      * Theorem B2 (B+): exhaustive F_2-subspace enumeration for q = 1, 2, 3
        (5, 67, 417,199 subspaces) and band-height/endpoint intertwining for
        D = 2..8, q = 1..7.

Strict hygiene:
  - Pure stdlib Python only (exact int and fractions.Fraction arithmetic; ZERO
    imports from verify_l5_crossroads_v2.py).
  - Refuses python -O, sets sys.dont_write_bytecode = True, LF-only (0 CR).
  - Default --out writes to <TEMP>/l5_extensions_replay.json; refuses colliding
    or locked src/ and data/ paths (including hard links via os.path.samefile).
  - Emits strictly deterministic JSON (zero timestamps, timings, or host paths).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
import os
from pathlib import Path
import sys
import tempfile
import time
from typing import Any, Dict, List, Sequence, Tuple

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for verification"
    )


# ============================================================================
# SECTION 1: PURE CBS OPERATORS (Wall 2: strictly pure CBS domain; zero cross-domain terms)
# ============================================================================


def rising_binom(j: int, n: int) -> int:
    """Rising binomial N_j(n) = C(n + j - 1, j), with N_0(0)=0, N_0(n>=1)=1."""
    if j == 0:
        return 0 if n == 0 else 1
    if n <= 0:
        return 0
    return math.comb(n + j - 1, j)


def macaulay_rep(d: int, x: int) -> List[Tuple[int, int]]:
    """Unique greedy d-Macaulay representation x = sum C(a_j, j)."""
    assert d >= 1 and x >= 0
    terms: List[Tuple[int, int]] = []
    rem = x
    j = d
    while rem > 0 and j >= 1:
        a = j
        while math.comb(a + 1, j) <= rem:
            a += 1
        terms.append((a, j))
        rem -= math.comb(a, j)
        j -= 1
    assert rem == 0
    return terms


def macaulay_upper_shadow(d: int, x: int) -> int:
    """Macaulay upper shadow U_d(x) = x^{<d>}."""
    if x == 0:
        return 0
    return sum(math.comb(a + 1, j + 1) for a, j in macaulay_rep(d, x))


def macaulay_band_index(d: int, x: int) -> int:
    """Unique m >= 1 with N_d(m - 1) < x <= N_d(m) for x >= 1."""
    assert x >= 1
    m = 1
    while rising_binom(d, m) < x:
        m += 1
    return m


def phi_complementary(d: int, x: int) -> int:
    """Complementary Macaulay operator Phi_d(x) from CBS-4 / CBS-7."""
    if x == 0:
        return 0
    if d == 1:
        return x * (x + 1) // 2
    m = macaulay_band_index(d, x)
    return rising_binom(d + 1, m) - macaulay_upper_shadow(d - 1, rising_binom(d, m) - x)


def lmax_threshold(d: int, x: int) -> int:
    """Lower threshold L_d(x) = max{y <= x : Phi_{d-1}(y) <= x} for d >= 2."""
    assert d >= 2 and x >= 0
    lo, hi = 0, x
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if phi_complementary(d - 1, mid) <= x:
            lo = mid
        else:
            hi = mid - 1
    return lo


def peel_backward(d: int, x: int) -> int:
    """Backward peel operator P_d(x) = x - L_d(x) from CBS-7."""
    return x - lmax_threshold(d, x)


def peel_right_adjoint(d: int, y: int) -> int:
    """Right adjoint J_d(y) = max{x >= 0 : P_d(x) <= y} of monotone P_d."""
    assert d >= 2 and y >= 0
    n = 1
    while rising_binom(d, n) <= y:
        n += 1
    hi = rising_binom(d, n + 1)
    lo = 0
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if peel_backward(d, mid) <= y:
            lo = mid
        else:
            hi = mid - 1
    return lo


def vw_closed_exponent(widths: Sequence[int], digits: Sequence[int]) -> Tuple[int, List[int]]:
    """CBS-D08 variable-width cumulative sequence A_i and closed exponent c_K(b)."""
    h = len(widths)
    a_seq = [0] * h
    a_seq[0] = digits[0]
    for i in range(1, h):
        num = widths[i] * a_seq[i - 1]
        den = widths[i - 1]
        a_seq[i] = digits[i] + (num + den - 1) // den
    c_k = (a_seq[-1] + widths[-1] - 1) // widths[-1]
    return c_k, a_seq


def _split_nonunit_blocks(widths: Sequence[int]) -> List[Tuple[int, int]]:
    """Partition indices of non-unit widths into maximal consecutive inclusive blocks [a, b]."""
    blocks: List[Tuple[int, int]] = []
    start: int | None = None
    for i, k in enumerate(widths):
        if k > 1:
            if start is None:
                start = i
        else:
            if start is not None:
                blocks.append((start, i - 1))
                start = None
    if start is not None:
        blocks.append((start, len(widths) - 1))
    return blocks


def _is_block_divisible(widths: Sequence[int]) -> bool:
    return all(widths[i + 1] == 1 or widths[i + 1] % widths[i] == 0 for i in range(len(widths) - 1))


def _predicted_max_hk(widths: Sequence[int]) -> int:
    h = len(widths)
    ext = list(widths) + [1]
    total = Fraction(0)
    for i in range(h):
        g = math.gcd(ext[i], ext[i + 1])
        total += Fraction(ext[i] - g, ext[i] * ext[i + 1])
    return total.numerator // total.denominator


def verify_c4_plus_single_vector(widths: Tuple[int, ...]) -> Dict[str, Any]:
    """Exhaustively verify all Theorem C4+ identities on a single positive width vector."""
    h = len(widths)
    ext = list(widths) + [1]
    elems = list(itertools.product(*(range(k) for k in widths)))
    n_el = len(elems)
    strides = [1] * h
    for i in range(h - 2, -1, -1):
        strides[i] = strides[i + 1] * widths[i + 1]

    block_div = _is_block_divisible(widths)
    blocks = _split_nonunit_blocks(widths)
    block_lb = [widths[b] for _, b in blocks]
    lcm_k = math.lcm(*widths)
    lcm_weights = [lcm_k // k for k in widths]

    c_vals: List[int] = [0] * n_el
    psi_vals: List[Tuple[int, ...]] = [()] * n_el
    s_vals: List[Tuple[int, ...]] = [()] * n_el
    eb_vals: List[Tuple[int, ...]] = [()] * n_el
    e_lcm_vals: List[int] = [0] * n_el
    h_vals: List[int] = [0] * n_el
    div_lk_mask: List[bool] = [False] * n_el

    for idx, x in enumerate(elems):
        c_k, a_seq = vw_closed_exponent(widths, x)
        c_vals[idx] = c_k
        psi_vals[idx] = tuple(a_seq[i] % widths[i] for i in range(h))
        s_res = tuple((-ext[i + 1] * a_seq[i]) % widths[i] for i in range(h))
        s_vals[idx] = s_res
        div_lk_mask[idx] = all(s_res[i] == 0 for i in range(h - 1) if widths[i + 1] > 1)

        if block_div:
            eb_list: List[int] = []
            c_blk_sum = 0
            for (a_i, b_i), lb in zip(blocks, block_lb):
                sb = sum((lb // widths[j]) * x[j] for j in range(a_i, b_i + 1))
                c_blk_sum += (sb + lb - 1) // lb
                eb_list.append((-sb) % lb)
            assert c_k == c_blk_sum, f"Block-divisible c_K mismatch at K={widths}, x={x}"
            eb_vals[idx] = tuple(eb_list)

        s_num = sum(lcm_weights[i] * x[i] for i in range(h))
        ceil_s = (s_num + lcm_k - 1) // lcm_k
        e_lcm_vals[idx] = (-s_num) % lcm_k
        h_vals[idx] = c_k - ceil_s

    max_hk = max(h_vals)
    assert max_hk == _predicted_max_hk(widths), f"max h_K mismatch at K={widths}"

    # Verify coordinatewise addition index table implicitly via mixed-radix carries
    coord_add_tbl = [[(a + b) % k for b in range(k)] for k in widths for a in range(k)]
    coord_car_tbl = [[(a + b) // k for b in range(k)] for k in widths for a in range(k)]
    coord_off: List[int] = []
    acc_off = 0
    for k in widths:
        coord_off.append(acc_off)
        acc_off += k

    n_blocks = len(blocks)
    additive_pairs = 0
    univ_add_flags = [True] * n_el

    for ix in range(n_el):
        x = elems[ix]
        cx = c_vals[ix]
        px = psi_vals[ix]
        sx = s_vals[ix]
        ex = e_lcm_vals[ix]
        hx = h_vals[ix]
        ebx = eb_vals[ix] if block_div else ()
        x_rows = [coord_off[i] + x[i] for i in range(h)]
        is_univ = True

        for iy in range(n_el):
            y = elems[iy]
            iz = 0
            coord_carry = 0
            for i in range(h):
                row_i = x_rows[i]
                yi = y[i]
                iz += coord_add_tbl[row_i][yi] * strides[i]
                coord_carry += coord_car_tbl[row_i][yi]

            dc = cx + c_vals[iy] - c_vals[iz]
            py = psi_vals[iy]
            pz = psi_vals[iz]
            sy = s_vals[iy]

            d_cur = 0
            pair_add = True
            for i in range(h):
                ki = widths[i]
                if (px[i] + py[i] - pz[i] - d_cur) % ki != 0:
                    raise AssertionError(f"Residue-defect mismatch at K={widths}, x={x}, y={y}, i={i}")
                if d_cur % ki != 0:
                    pair_add = False
                d_cur = (ext[i + 1] * d_cur + sx[i] + sy[i]) // ki

            if dc != coord_carry + d_cur:
                raise AssertionError(f"Defect recurrence mismatch at K={widths}, x={x}, y={y}")

            if block_div:
                eby = eb_vals[iy]
                blk_car = 0
                for bi in range(n_blocks):
                    blk_car += (ebx[bi] + eby[bi]) // block_lb[bi]
                if dc != coord_carry + blk_car:
                    raise AssertionError(f"Block-divisible delta c_K mismatch at K={widths}, x={x}, y={y}")

            lcm_car = (ex + e_lcm_vals[iy]) // lcm_k
            dh = hx + h_vals[iy] - h_vals[iz]
            if dc != coord_carry + lcm_car + dh:
                raise AssertionError(f"Universal Bockstein identity mismatch at K={widths}, x={x}, y={y}")

            if pair_add:
                additive_pairs += 1
            else:
                is_univ = False

        univ_add_flags[ix] = is_univ

    # Check maximal additive subgroup L_K == universal additive translations
    assert div_lk_mask == univ_add_flags, f"L_K mismatch at K={widths}"
    lk_indices = [i for i, fl in enumerate(div_lk_mask) if fl]
    lk_size = len(lk_indices)
    lk_set = set(lk_indices)
    assert 0 in lk_set
    # Confirm L_K is closed under addition and matches index + probability formulas
    for ix in lk_indices:
        x = elems[ix]
        for iy in lk_indices:
            y = elems[iy]
            iz = sum(((x[i] + y[i]) % widths[i]) * strides[i] for i in range(h))
            assert iz in lk_set

    pred_index = 1
    prob_num = 1
    prob_den = 1
    for i in range(h - 1):
        if widths[i + 1] > 1:
            qi = widths[i] // math.gcd(widths[i], widths[i + 1])
            pred_index *= qi
            prob_num *= qi + 1
            prob_den *= 2 * qi

    assert n_el % lk_size == 0 and n_el // lk_size == pred_index
    total_pairs = n_el * n_el
    assert additive_pairs * prob_den == total_pairs * prob_num

    return {
        "widths": list(widths),
        "block_divisible": block_div,
        "group_size": n_el,
        "total_pairs": total_pairs,
        "additive_pairs": additive_pairs,
        "L_K_size": lk_size,
        "L_K_index": pred_index,
        "max_h_K": max_hk,
    }


def verify_section1_pure_cbs() -> Dict[str, Any]:
    """Verify Section 1 pure CBS breakthroughs: Theorem C4+ and Theorem B1(i)+."""
    print("=== SECTION 1 (Pure CBS): Theorem C4+ & Theorem B1(i)+ ===")

    # 1. C4+: all length <= 4 in {1..4} (340 vectors) + 8 mixed-width examples = 348 vectors
    vectors: List[Tuple[int, ...]] = []
    for length in (1, 2, 3, 4):
        vectors.extend(itertools.product((1, 2, 3, 4), repeat=length))
    assert len(vectors) == 4 + 16 + 64 + 256 == 340

    extra_vectors: Tuple[Tuple[int, ...], ...] = (
        (2, 3, 2, 3, 2),
        (2, 6, 12),
        (3, 1, 2, 4, 1, 5),
        (2, 4, 1, 3, 9),
        (1, 1, 2, 1, 1),
        (5,),
        (2, 5, 3),
        (6, 4, 2),
    )
    vectors.extend(extra_vectors)
    assert len(vectors) == 348 and len(set(vectors)) == 348

    total_pairs = 0
    total_additive_pairs = 0
    block_div_count = 0
    spotlight_keys = {
        (2, 3),
        (3, 2),
        (4, 2),
        (2, 3, 2),
        (2, 3, 2, 3, 2),
        (2, 6, 12),
        (3, 1, 2, 4, 1, 5),
    }
    spotlight: Dict[str, Dict[str, Any]] = {}

    for widths in vectors:
        res = verify_c4_plus_single_vector(widths)
        total_pairs += res["total_pairs"]
        total_additive_pairs += res["additive_pairs"]
        if res["block_divisible"]:
            block_div_count += 1
        if widths in spotlight_keys:
            key = "(" + ",".join(str(k) for k in widths) + ")"
            spotlight[key] = {
                "additive_pairs": res["additive_pairs"],
                "total_pairs": res["total_pairs"],
                "L_K_size": res["L_K_size"],
                "L_K_index": res["L_K_index"],
                "max_h_K": res["max_h_K"],
            }

    # Check exact spotlight values from the theory
    assert spotlight["(2,3)"]["additive_pairs"] == 27 and spotlight["(2,3)"]["L_K_size"] == 3
    assert spotlight["(2,3)"]["max_h_K"] == 0
    assert spotlight["(3,2)"]["additive_pairs"] == 24 and spotlight["(3,2)"]["L_K_size"] == 2
    assert spotlight["(4,2)"]["additive_pairs"] == 48 and spotlight["(4,2)"]["L_K_size"] == 4
    assert spotlight["(2,3,2)"]["additive_pairs"] == 72 and spotlight["(2,3,2)"]["max_h_K"] == 1
    assert spotlight["(2,3,2,3,2)"]["additive_pairs"] == 1296 and spotlight["(2,3,2,3,2)"]["max_h_K"] == 1
    assert spotlight["(2,6,12)"]["additive_pairs"] == 20736 and spotlight["(2,6,12)"]["max_h_K"] == 0
    assert spotlight["(3,1,2,4,1,5)"]["additive_pairs"] == 14400 and spotlight["(3,1,2,4,1,5)"]["max_h_K"] == 2

    # Additional single-element check for K = (2, 6, 12, 1, 3, 9) (two blocks separated by 1)
    k_twoblk = (2, 6, 12, 1, 3, 9)
    blks_tb = _split_nonunit_blocks(k_twoblk)
    assert blks_tb == [(0, 2), (4, 5)]
    tb_elems = list(itertools.product(*(range(k) for k in k_twoblk)))
    assert len(tb_elems) == 3888
    lcm_tb = math.lcm(*k_twoblk)
    assert lcm_tb == 36
    max_hk_tb = 0
    for x in tb_elems:
        c_k, _ = vw_closed_exponent(k_twoblk, x)
        s1 = 6 * x[0] + 2 * x[1] + x[2]
        s2 = 3 * x[4] + x[5]
        assert c_k == (s1 + 11) // 12 + (s2 + 8) // 9
        s_num = sum((lcm_tb // k) * xi for k, xi in zip(k_twoblk, x))
        hk = c_k - (s_num + lcm_tb - 1) // lcm_tb
        if hk > max_hk_tb:
            max_hk_tb = hk
    assert max_hk_tb == _predicted_max_hk(k_twoblk) == 1

    # Negative test 1: K = (2, 3), naive terminal carry fails cocycle identity on ((0,1),(1,0),(1,0))
    def _e_naive_23(pt: Tuple[int, int]) -> int:
        _, a_seq = vw_closed_exponent((2, 3), pt)
        return (-a_seq[-1]) % 3

    def _f_naive_23(u: Tuple[int, int], v: Tuple[int, int]) -> int:
        return (_e_naive_23(u) + _e_naive_23(v)) // 3

    def _add_23(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return ((u[0] + v[0]) % 2, (u[1] + v[1]) % 3)

    nx, ny, nz = (0, 1), (1, 0), (1, 0)
    naive_lhs = _f_naive_23(nx, ny) + _f_naive_23(_add_23(nx, ny), nz)
    naive_rhs = _f_naive_23(nx, _add_23(ny, nz)) + _f_naive_23(ny, nz)
    assert naive_lhs == 1 and naive_rhs == 0 and naive_lhs != naive_rhs

    # Negative test 2: K = (2, 3, 2), x = y = (1, 0, 1) gives delta c_K = 4, coord = 2, L-term = 0, delta h_K = 2
    k232 = (2, 3, 2)
    pt232 = (1, 0, 1)
    sum232 = tuple((a + b) % k for a, b, k in zip(pt232, pt232, k232))
    c_pt, _ = vw_closed_exponent(k232, pt232)
    c_sum, _ = vw_closed_exponent(k232, sum232)
    dc_232 = 2 * c_pt - c_sum
    coord_232 = sum((a + b) // k for a, b, k in zip(pt232, pt232, k232))
    lcm_232 = math.lcm(*k232)
    assert lcm_232 == 6
    sn_pt = sum((lcm_232 // k) * a for k, a in zip(k232, pt232))
    sn_sum = sum((lcm_232 // k) * a for k, a in zip(k232, sum232))
    e_pt = (-sn_pt) % lcm_232
    lcar_232 = (2 * e_pt) // lcm_232
    h_pt = c_pt - (sn_pt + lcm_232 - 1) // lcm_232
    h_sum = c_sum - (sn_sum + lcm_232 - 1) // lcm_232
    dh_232 = 2 * h_pt - h_sum
    assert (dc_232, coord_232, lcar_232, dh_232) == (4, 2, 0, 2)
    assert dc_232 == coord_232 + lcar_232 + dh_232

    # Nondivisible transition necessity check: h(1) + h(-1) = 1 mod b for a -> b, b > 1, a !| b
    nondiv_checked = 0
    div_checked = 0
    for a in range(1, 16):
        for b in range(2, 16):
            h1 = ((b * 1 + a - 1) // a) % b
            hm1 = ((b * ((a - 1) % a) + a - 1) // a) % b
            if b % a != 0:
                assert (h1 + hm1) % b == 1
                nondiv_checked += 1
            else:
                if a > 1:
                    assert (h1 + hm1) % b == 0
                    div_checked += 1

    # 2. B1(i)+: uniform fibers P_D^{-1}(1) = {2..D+1}, P_D^{-1}(2) = {D+2} for D = 3..25
    b1_degrees = list(range(3, 26))
    for d in b1_degrees:
        assert peel_backward(d, 0) == 0
        assert peel_backward(d, 1) == 0
        assert peel_backward(d, 2) == 1
        assert peel_backward(d, 4) == 1
        assert peel_backward(d, 2) > 2 * peel_backward(d, 1)
        assert peel_backward(d, 4) < 2 * peel_backward(d, 2)
        vals = [peel_backward(d, x) for x in range(0, d + 5)]
        assert [x for x, v in enumerate(vals) if v == 0] == [0, 1]
        assert [x for x, v in enumerate(vals) if v == 1] == list(range(2, d + 2))
        assert [x for x, v in enumerate(vals) if v == 2] == [d + 2]
        assert vals[d + 3] >= 3 and vals[d + 4] >= vals[d + 3]

    # Endpoint identity Phi_d(N_d(n) + 1) = N_{d+1}(n) + n + 1 used in band-height transport
    endpoint_checks = 0
    for d in range(1, 10):
        for n in range(0, 9):
            nd = rising_binom(d, n)
            nd1 = rising_binom(d + 1, n)
            assert phi_complementary(d, nd) == nd1
            if n >= 1:
                assert phi_complementary(d, nd + 1) == nd1 + n + 1
            endpoint_checks += 1

    print(
        f"  [PASS] Section 1 verified: {len(vectors)} C4+ vectors "
        f"({total_pairs:,} pairs, {total_additive_pairs:,} additive), "
        f"{len(b1_degrees)} B1(i)+ degrees."
    )
    return {
        "C4_plus_variable_width": {
            "width_vectors_tested": len(vectors),
            "len_le4_max4_count": 340,
            "extra_mixed_vectors": [list(v) for v in extra_vectors],
            "block_divisible_count": block_div_count,
            "non_block_divisible_count": len(vectors) - block_div_count,
            "total_ordered_pairs": total_pairs,
            "total_additive_pairs": total_additive_pairs,
            "spotlight_vectors": spotlight,
            "two_block_2_6_12_1_3_9_elements_checked": len(tb_elems),
            "two_block_2_6_12_1_3_9_max_h_K": max_hk_tb,
            "negative_K23_naive_cocycle_sides": [naive_lhs, naive_rhs],
            "negative_K232_delta_tuple": [dc_232, coord_232, lcar_232, dh_232],
            "nondivisible_transition_checks": nondiv_checked,
            "divisible_transition_checks": div_checked,
        },
        "B1_i_plus_uniform_fibers": {
            "degree_range": [b1_degrees[0], b1_degrees[-1]],
            "degrees_checked": len(b1_degrees),
            "fiber_sizes_pattern_verified": True,
            "endpoint_identity_checks": endpoint_checks,
        },
    }


# ============================================================================
# SECTION 2: CROSS-DOMAIN EXTENSIONS (C2+, C1(iv)+, A3+, B2/B+)
# ============================================================================


def _fp_rref(rows: Sequence[Sequence[int]], n_cols: int, p: int) -> Tuple[List[List[int]], List[int]]:
    mat = [[v % p for v in r] for r in rows]
    n_rows = len(mat)
    total_cols = len(mat[0]) if n_rows else n_cols
    pivs: List[int] = []
    r_i = 0
    for c_i in range(n_cols):
        piv = None
        for r in range(r_i, n_rows):
            if mat[r][c_i] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[r_i], mat[piv] = mat[piv], mat[r_i]
        inv_v = pow(mat[r_i][c_i], p - 2, p)
        row_p = mat[r_i]
        for j in range(c_i, total_cols):
            row_p[j] = (row_p[j] * inv_v) % p
        for r in range(n_rows):
            if r != r_i:
                fac = mat[r][c_i]
                if fac:
                    rr = mat[r]
                    for j in range(c_i, total_cols):
                        rr[j] = (rr[j] - fac * row_p[j]) % p
        pivs.append(c_i)
        r_i += 1
    return mat, pivs


def _fp_rank(rows: Sequence[Sequence[int]], n_cols: int, p: int) -> int:
    _, pivs = _fp_rref(rows, n_cols, p)
    return len(pivs)


def _fp_nullspace(rows: Sequence[Sequence[int]], n_cols: int, p: int) -> List[List[int]]:
    mat, pivs = _fp_rref(rows, n_cols, p)
    piv_set = set(pivs)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis: List[List[int]] = []
    for fc in free_cols:
        vec = [0] * n_cols
        vec[fc] = 1
        for r_i, pc in enumerate(pivs):
            vec[pc] = (-mat[r_i][fc]) % p
        basis.append(vec)
    return basis


def _fp_solve(mat_rows: Sequence[Sequence[int]], rhs: Sequence[int], p: int) -> List[int]:
    n_cols = len(mat_rows[0])
    aug = [list(r) + [b % p] for r, b in zip(mat_rows, rhs)]
    rref, pivs = _fp_rref(aug, n_cols, p)
    for r_i in range(len(pivs), len(rref)):
        assert rref[r_i][n_cols] == 0, "Inconsistent F_p linear system"
    sol = [0] * n_cols
    for r_i, pc in enumerate(pivs):
        sol[pc] = rref[r_i][n_cols]
    return sol


def _fp_dot(u: Sequence[int], v: Sequence[int], p: int) -> int:
    return sum(a * b for a, b in zip(u, v)) % p


def _fp_mat_vec(mat: Sequence[Sequence[int]], v: Sequence[int], p: int) -> List[int]:
    return [sum(mat[i][j] * v[j] for j in range(len(v))) % p for i in range(len(mat))]


def _fp_vec_mat(v: Sequence[int], mat: Sequence[Sequence[int]], p: int) -> List[int]:
    n = len(mat[0])
    return [sum(v[i] * mat[i][j] for i in range(len(v))) % p for j in range(n)]


def _check_c2_plus_construction(
    p: int,
    n_dim: int,
    omega: List[List[int]],
    ell: Tuple[int, ...],
    m_list: Sequence[int],
    exhaustive_pairs: bool,
) -> Tuple[int, int]:
    """Verify explicit C2+ optimal construction & rank-rigidity upper attainment."""
    rk_om = _fp_rank(omega, n_dim, p)
    assert rk_om % 2 == 0
    t = rk_om // 2
    rad = _fp_nullspace(omega, n_dim, p)
    ell_zero = all(x == 0 for x in ell)
    ell_on_rad_zero = all(_fp_dot(ell, v, p) == 0 for v in rad)

    # Check restricted rank identity once for (omega, ell)
    ker_ell = _fp_nullspace([list(ell)], n_dim, p)
    if ker_ell:
        res_mat = [
            [_fp_dot(ker_ell[i], _fp_mat_vec(omega, ker_ell[j], p), p) for j in range(len(ker_ell))]
            for i in range(len(ker_ell))
        ]
        rk_res = _fp_rank(res_mat, len(ker_ell), p)
    else:
        rk_res = 0
    assert rk_res % 2 == 0
    saving_flag = (not ell_zero) and ell_on_rad_zero
    assert rk_res // 2 == t - (1 if saving_flag else 0)

    # Build group sample for connecting-cocycle check
    g_basis = [tuple(1 if j == i else 0 for j in range(n_dim)) for i in range(n_dim)]
    if exhaustive_pairs:
        sample_g = list(itertools.product(range(p), repeat=n_dim))
    else:
        sset = {tuple([0] * n_dim), tuple([1] * n_dim), *g_basis}
        for i in range(n_dim):
            for j in range(i + 1, n_dim):
                v = [0] * n_dim
                v[i] = 1
                v[j] = 1
                sset.add(tuple(v))
                v2 = [0] * n_dim
                v2[i] = 1
                v2[j] = p - 1
                sset.add(tuple(v2))
        sset.add(tuple((i + 1) % p for i in range(n_dim)))
        sset.add(tuple((2 * i + 1) % p for i in range(n_dim)))
        sample_g = sorted(sset)

    def _peel_symplectic(rem: List[List[int]]) -> List[Tuple[List[int], List[int]]]:
        cur = [list(row) for row in rem]
        pairs: List[Tuple[List[int], List[int]]] = []
        while True:
            found = None
            for i in range(n_dim):
                for j in range(i + 1, n_dim):
                    if cur[i][j] != 0:
                        found = (i, j, cur[i][j])
                        break
                if found is not None:
                    break
            if found is None:
                break
            i0, j0, cval = found
            inv_c = pow(cval, p - 2, p)
            x_vec = [1 if k == i0 else 0 for k in range(n_dim)]
            y_vec = [inv_c if k == j0 else 0 for k in range(n_dim)]
            a_fn = _fp_mat_vec(cur, y_vec, p)
            b_fn = _fp_vec_mat(x_vec, cur, p)
            for u in range(n_dim):
                for v in range(n_dim):
                    cur[u][v] = (cur[u][v] - (a_fn[u] * b_fn[v] - a_fn[v] * b_fn[u])) % p
            pairs.append((a_fn, b_fn))
        return pairs

    pair_checks = 0
    for m in m_list:
        pm = p**m
        mod_m1 = p ** (m + 1)
        pm1 = p ** (m - 1)
        use_saving = (m == 1) and saving_flag
        r_star = t - (1 if use_saving else 0)
        rem = [list(row) for row in omega]
        if use_saving:
            # Solve x^T omega = ell, equivalently omega^T x = -omega x = ell
            neg_ell = [(-e) % p for e in ell]
            x_vec = _fp_solve(omega, neg_ell, p)
            assert _fp_vec_mat(x_vec, omega, p) == list(ell)
            y_idx = next(i for i in range(n_dim) if ell[i] != 0)
            inv_ey = pow(ell[y_idx], p - 2, p)
            y_vec = [inv_ey if i == y_idx else 0 for i in range(n_dim)]
            alpha = _fp_mat_vec(omega, y_vec, p)
            for u in range(n_dim):
                for v in range(n_dim):
                    rem[u][v] = (rem[u][v] - (alpha[u] * ell[v] - alpha[v] * ell[u])) % p
        else:
            alpha = [0] * n_dim

        sym_pairs = _peel_symplectic(rem)
        assert len(sym_pairs) == r_star
        a_list = [ap for ap, _ in sym_pairs]
        b_list = [bp for _, bp in sym_pairs]

        # Reconstruct omega directly
        for u in range(n_dim):
            for v in range(n_dim):
                rec = 0
                if m == 1:
                    rec = (alpha[u] * ell[v] - alpha[v] * ell[u]) % p
                for af, bf in sym_pairs:
                    rec = (rec + af[u] * bf[v] - af[v] * bf[u]) % p
                assert rec == omega[u][v]

        def _verify_realization(alpha_vec: Sequence[int], expected_rk: int, do_pairs: bool) -> int:
            def c_star(g: Tuple[int, ...], h: Tuple[int, ...]) -> int:
                lg = _fp_dot(ell, g, p)
                lh = _fp_dot(ell, h, p)
                val = (lg + lh) // p
                if m == 1:
                    val += _fp_dot(alpha_vec, g, p) * lh
                for af, bf in sym_pairs:
                    val += _fp_dot(af, g, p) * _fp_dot(bf, h, p)
                return val % p

            # Verify comm(c_*) == omega and pow_p(c_*) == ell on basis
            for i in range(n_dim):
                gi = g_basis[i]
                for j in range(n_dim):
                    gj = g_basis[j]
                    assert (c_star(gi, gj) - c_star(gj, gi)) % p == omega[i][j]
                pw = sum(c_star(tuple((s * x) % p for x in gi), gi) for s in range(p)) % p
                assert pw == ell[i]

            def rho_act(g: Tuple[int, ...], u_el: Tuple[int, Tuple[int, ...]]) -> Tuple[int, Tuple[int, ...]]:
                z, v = u_el
                inc = _fp_dot(alpha_vec, g, p) * (z % p)
                for j in range(r_star):
                    inc += _fp_dot(a_list[j], g, p) * v[j]
                return ((z + pm * (inc % p)) % mod_m1, v)

            def d_lift(g: Tuple[int, ...]) -> Tuple[int, Tuple[int, ...]]:
                return (pm1 * _fp_dot(ell, g, p), tuple(_fp_dot(b_list[j], g, p) for j in range(r_star)))

            # Check action fixes K and compute rk_p rho(V)
            u_basis = [(1, tuple([0] * r_star))] + [
                (0, tuple(1 if i == j else 0 for i in range(r_star))) for j in range(r_star)
            ]
            k_gen = (pm % mod_m1, tuple([0] * r_star))
            act_rows: List[List[int]] = []
            for gi in g_basis:
                assert rho_act(gi, k_gen) == k_gen
                row_fp: List[int] = []
                for ub in u_basis:
                    img = rho_act(gi, ub)
                    assert img[1] == ub[1]
                    diff = (img[0] - ub[0]) % mod_m1
                    assert diff % pm == 0
                    row_fp.append((diff // pm) % p)
                act_rows.append(row_fp)
                for gj in g_basis:
                    gij = tuple((x + y) % p for x, y in zip(gi, gj))
                    for ub in u_basis:
                        assert rho_act(gi, rho_act(gj, ub)) == rho_act(gij, ub)
            assert _fp_rank(act_rows, 1 + r_star, p) == expected_rk

            cnt = 0
            if do_pairs:
                for g in sample_g:
                    dg = d_lift(g)
                    for h in sample_g:
                        dh = d_lift(h)
                        gh = tuple((x + y) % p for x, y in zip(g, h))
                        dgh = d_lift(gh)
                        rdh = rho_act(g, dh)
                        dz = (dg[0] + rdh[0] - dgh[0]) % mod_m1
                        dv = tuple((dg[1][j] + rdh[1][j] - dgh[1][j]) % p for j in range(r_star))
                        assert dv == tuple([0] * r_star)
                        assert dz % pm == 0 and (dz // pm) == c_star(g, h)
                        cnt += 1
            return cnt

        pair_checks += _verify_realization(alpha, t, do_pairs=True)

        # Verify rigidity upper bound t + 1 when r_* == t and N > t
        if r_star == t and n_dim > t:
            if m == 1 and not ell_zero:
                # ell|_{R_omega} != 0 so ell is independent of span(a_list) and ell ^ ell == 0
                alpha_hi = list(ell)
            else:
                # Pick first standard dual vector outside span(a_list)
                alpha_hi = None
                for i in range(n_dim):
                    cand = [1 if j == i else 0 for j in range(n_dim)]
                    if _fp_rank(a_list + [cand], n_dim, p) == t + 1:
                        alpha_hi = cand
                        break
                assert alpha_hi is not None
            _verify_realization(alpha_hi, t + 1, do_pairs=False)

    return 1, pair_checks


def _enumerate_c2_r0_n2(p: int, m: int) -> Tuple[int, Dict[Tuple[int, int, int], List[int]]]:
    """Exhaust all admissible r = 0 actions and normalized lifts for C_p^2 on Z/p^{m+1}."""
    pm = p**m
    mod_m1 = p ** (m + 1)
    pm1 = p ** (m - 1)
    # All units u = 1 + p*k mod p^{m+1} of order dividing p (fixing K = p^m Z/p^{m+1})
    valid_u = [u for u in range(1, mod_m1, p) if pow(u, p, mod_m1) == 1]
    assert valid_u == [1 + pm * a for a in range(p)]

    realized: Dict[Tuple[int, int, int], set] = {}
    combos = 0
    for u1 in valid_u:
        for u2 in valid_u:
            # All 1-cocycles C_p^2 -> Z/p^m (trivial action): determined by (z1, z2) in p^{m-1} Z/p^m
            a1 = (u1 - 1) // pm
            a2 = (u2 - 1) // pm
            rk = 0 if (a1 == 0 and a2 == 0) else 1
            for b1 in range(p):
                for b2 in range(p):
                    # Lift d(g1, g2) = p^{m-1} * ((b1*g1 + b2*g2) % p)
                    def d_fn(g1: int, g2: int, _b1: int = b1, _b2: int = b2) -> int:
                        return pm1 * ((_b1 * g1 + _b2 * g2) % p)

                    def rho_fn(g1: int, g2: int, z: int, _u1: int = u1, _u2: int = u2) -> int:
                        return (pow(_u1, g1, mod_m1) * pow(_u2, g2, mod_m1) * z) % mod_m1

                    def c_fn(g: Tuple[int, int], h: Tuple[int, int]) -> int:
                        gh = ((g[0] + h[0]) % p, (g[1] + h[1]) % p)
                        diff = (d_fn(*g) + rho_fn(g[0], g[1], d_fn(*h)) - d_fn(*gh)) % mod_m1
                        assert diff % pm == 0
                        return diff // pm

                    om01 = (c_fn((1, 0), (0, 1)) - c_fn((0, 1), (1, 0))) % p
                    l1 = sum(c_fn((j % p, 0), (1, 0)) for j in range(p)) % p
                    l2 = sum(c_fn((0, j % p), (0, 1)) for j in range(p)) % p
                    realized.setdefault((om01, l1, l2), set()).add(rk)
                    combos += 1
    return combos, {k: sorted(v) for k, v in realized.items()}


def _enumerate_c2_r1_p3_n2(m: int) -> Tuple[int, Dict[Tuple[int, int, int], List[int]]]:
    """Exhaust all general (including non-triangular) r = 1 actions & lifts for C_3^2 on Z/3^{m+1} (+) F_3."""
    p = 3
    pm = p**m
    mod_m1 = p ** (m + 1)

    def mat_mul(x: Tuple[int, int, int, int], y: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
        u1, l1, c1, d1 = x
        u2, l2, c2, d2 = y
        # [[u1, pm*l1], [c1, d1]] * [[u2, pm*l2], [c2, d2]]
        u = (u1 * u2 + pm * l1 * c2) % mod_m1
        lam = (u1 * l2 + l1 * d2) % p
        c = (c1 * (u2 % p) + d1 * c2) % p
        d = (d1 * d2) % p
        return (u, lam, c, d)

    ident = (1, 0, 0, 1)
    # All automorphisms fixing K = p^m Z/p^{m+1} (+) 0 with order dividing 3
    order3: List[Tuple[int, int, int, int]] = []
    for u in range(1, mod_m1, p):
        for lam in range(p):
            for c in range(p):
                for d in (1, 2):
                    mat = (u, lam, c, d)
                    m2 = mat_mul(mat, mat)
                    if mat_mul(m2, mat) == ident:
                        order3.append(mat)

    def act_u(mat: Tuple[int, int, int, int], z: int, v: int) -> Tuple[int, int]:
        u, lam, c, d = mat
        return ((u * z + pm * lam * v) % mod_m1, (c * (z % p) + d * v) % p)

    # All quotient pairs (z, v) in Z/3^m (+) F_3
    q_elems = [(z, v) for z in range(pm) for v in range(p)]
    realized: Dict[Tuple[int, int, int], set] = {}
    combos = 0
    for m1 in order3:
        m1_2 = mat_mul(m1, m1)
        m1_p = [ident, m1, m1_2]
        for m2 in order3:
            if mat_mul(m1, m2) != mat_mul(m2, m1):
                continue
            m2_2 = mat_mul(m2, m2)
            m2_p = [ident, m2, m2_2]
            # Compute actual rk_3 rho(V) = log_3 |rho(V)|
            img_size = len({mat_mul(m1_p[i], m2_p[j]) for i in range(3) for j in range(3)})
            rk = {1: 0, 3: 1, 9: 2}[img_size]

            # Valid generator quotient values (z1, v1), (z2, v2) in U/K
            valid_g1 = []
            for z1, v1 in q_elems:
                az1, av1 = act_u(m1, z1, v1)
                bz1, bv1 = act_u(m1_2, z1, v1)
                if (z1 + az1 + bz1) % pm == 0 and (v1 + av1 + bv1) % p == 0:
                    valid_g1.append((z1, v1))
            valid_g2 = []
            for z2, v2 in q_elems:
                az2, av2 = act_u(m2, z2, v2)
                bz2, bv2 = act_u(m2_2, z2, v2)
                if (z2 + az2 + bz2) % pm == 0 and (v2 + av2 + bv2) % p == 0:
                    valid_g2.append((z2, v2))

            for z1, v1 in valid_g1:
                m2_d1 = act_u(m2, z1, v1)
                for z2, v2 in valid_g2:
                    m1_d2 = act_u(m1, z2, v2)
                    # Cocycle compatibility mod K: d1 + m1*d2 == d2 + m2*d1 in Z/3^m (+) F_3
                    if (z1 + m1_d2[0] - z2 - m2_d1[0]) % pm != 0:
                        continue
                    if (v1 + m1_d2[1] - v2 - m2_d1[1]) % p != 0:
                        continue
                    # Exact lift d(g1, g2) via d(g1*e1) + m1^{g1} d(g2*e2)
                    # Commutator c(e1, e2) - c(e2, e1):
                    # With standard lift d(1,1) = (z1 + m1_d2[0], v1 + m1_d2[1]) mod (mod_m1, p):
                    # c(e1, e2) = 0, c(e2, e1) = ((z2 + m2_d1[0]) - (z1 + m1_d2[0])) % mod_m1 // pm
                    diff_comm = ((z1 + m1_d2[0]) - (z2 + m2_d1[0])) % mod_m1
                    assert diff_comm % pm == 0
                    om01 = diff_comm // pm
                    # pow_3 on e1: (I + m1 + m1^2) d1 // pm
                    az1, _ = act_u(m1, z1, v1)
                    bz1, _ = act_u(m1_2, z1, v1)
                    s1 = (z1 + az1 + bz1) % mod_m1
                    assert s1 % pm == 0
                    l1 = s1 // pm
                    # pow_3 on e2:
                    az2, _ = act_u(m2, z2, v2)
                    bz2, _ = act_u(m2_2, z2, v2)
                    s2 = (z2 + az2 + bz2) % mod_m1
                    assert s2 % pm == 0
                    l2 = s2 // pm
                    realized.setdefault((om01, l1, l2), set()).add(rk)
                    combos += 1
    return combos, {k: sorted(v) for k, v in realized.items()}


def _all_skew_matrices(p: int, n_dim: int) -> List[List[List[int]]]:
    upper = [(i, j) for i in range(n_dim) for j in range(i + 1, n_dim)]
    mats: List[List[List[int]]] = []
    for vals in itertools.product(range(p), repeat=len(upper)):
        m = [[0] * n_dim for _ in range(n_dim)]
        for (i, j), v in zip(upper, vals):
            m[i][j] = v
            m[j][i] = (-v) % p
        mats.append(m)
    return mats


def verify_c2_plus() -> Dict[str, Any]:
    """Verify Theorem C2+ exact minimum auxiliary rank and action-rank rigidity."""
    print("  [C2+] Checking mixed-class formula, constructions, and exhaustive r=0/r=1...")
    exhaustive_pairs_cfg = ((3, 1, True), (3, 2, True), (3, 3, False), (5, 1, True), (5, 2, False))
    classes_constructed = 0
    exhaustive_group_pair_checks = 0
    sampled_group_pair_checks = 0
    per_pair_counts: Dict[str, int] = {}
    per_pair_modes: Dict[str, str] = {}

    for p, n_dim, do_exh in exhaustive_pairs_cfg:
        skews = _all_skew_matrices(p, n_dim)
        ells = list(itertools.product(range(p), repeat=n_dim))
        cnt = 0
        for om in skews:
            for ell in ells:
                c_inc, p_inc = _check_c2_plus_construction(p, n_dim, om, ell, (1, 2, 3), do_exh)
                cnt += c_inc
                if do_exh:
                    exhaustive_group_pair_checks += p_inc
                else:
                    sampled_group_pair_checks += p_inc
        assert cnt == p ** (math.comb(n_dim, 2) + n_dim)
        per_pair_counts[f"p={p},N={n_dim}"] = cnt
        per_pair_modes[f"p={p},N={n_dim}"] = "exhaustive_pairs" if do_exh else "structured_sample_pairs"
        classes_constructed += cnt

    # Representative (3, 4) and (5, 3) constructions across all 4 regimes (plus exhaustive saving count for (3,4))
    rep_checks = 0
    rep_pair_checks = 0
    om34_nondeg = [[0, 1, 0, 0], [2, 0, 0, 0], [0, 0, 0, 1], [0, 0, 2, 0]]
    om34_rk2 = [[0, 1, 0, 0], [2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
    om34_zero = [[0] * 4 for _ in range(4)]
    for om, ell in (
        (om34_zero, (0, 0, 0, 0)),
        (om34_zero, (1, 2, 0, 1)),
        (om34_rk2, (0, 0, 0, 0)),
        (om34_rk2, (1, 2, 0, 0)),  # saving: 1 -> 0
        (om34_rk2, (1, 0, 1, 0)),  # non-saving: ell|_{rad} != 0
        (om34_nondeg, (0, 0, 0, 0)),
        (om34_nondeg, (1, 0, 0, 0)),  # saving: 2 -> 1
        (om34_nondeg, (2, 1, 1, 2)),  # saving: 2 -> 1
    ):
        c_inc, p_inc = _check_c2_plus_construction(3, 4, om, ell, (1, 2, 3), False)
        rep_checks += c_inc
        rep_pair_checks += p_inc

    om53_rk2 = [[0, 2, 1], [3, 0, 4], [4, 1, 0]]  # 3x3 skew rank 2, rad = span((4, 1, 2)?) -> auto-computed
    om53_zero = [[0] * 3 for _ in range(3)]
    rad53 = _fp_nullspace(om53_rk2, 3, 5)
    assert len(rad53) == 1
    rv = rad53[0]
    ell53_save = tuple(_fp_vec_mat([1, 0, 0], om53_rk2, 5))
    assert _fp_dot(ell53_save, rv, 5) == 0 and any(ell53_save)
    ell53_nosave = tuple(1 if i == 0 else 0 for i in range(3))
    if _fp_dot(ell53_nosave, rv, 5) == 0:
        ell53_nosave = tuple(1 if rv[i] != 0 and all(rv[j] == 0 for j in range(i)) else 0 for i in range(3))
    assert _fp_dot(ell53_nosave, rv, 5) != 0
    for om, ell in (
        (om53_zero, (0, 0, 0)),
        (om53_zero, (3, 1, 4)),
        (om53_rk2, (0, 0, 0)),
        (om53_rk2, ell53_save),
        (om53_rk2, ell53_nosave),
    ):
        c_inc, p_inc = _check_c2_plus_construction(5, 3, om, ell, (1, 2, 3), False)
        rep_checks += c_inc
        rep_pair_checks += p_inc

    # Fast exact count of all nondegenerate 4x4 skew matrices over F_3 (Pfaffian != 0) -> saving classes = 37,440
    nondeg_34 = 0
    for a01, a02, a03, a12, a13, a23 in itertools.product(range(3), repeat=6):
        pf = (a01 * a23 - a02 * a13 + a03 * a12) % 3
        if pf != 0:
            nondeg_34 += 1
    saving_nondeg_34 = nondeg_34 * (3**4 - 1)
    assert nondeg_34 == 468 and saving_nondeg_34 == 37440

    # Exhaustive r = 0 realizability counts and action-rank rigidity
    r0_counts: Dict[str, List[int]] = {}
    r0_combos = 0
    for p, m_vals in ((3, (1, 2, 3)), (5, (1, 2))):
        total_cls = p**3
        for m in m_vals:
            combos, r0_map = _enumerate_c2_r0_n2(p, m)
            r0_combos += combos
            r0_counts[f"p={p},m={m}"] = [len(r0_map), total_cls]
            # Verify exact rank-rigidity on every r_* = 0 class
            for om01, l1, l2 in itertools.product(range(p), repeat=3):
                t = 0 if om01 == 0 else 1
                saving = (m == 1) and (om01 != 0) and (l1 != 0 or l2 != 0)
                r_star = t - (1 if saving else 0)
                if r_star == 0:
                    exp_rks = list(range(t, min(2, r_star + 1) + 1))
                    assert r0_map.get((om01, l1, l2)) == exp_rks
                else:
                    assert (om01, l1, l2) not in r0_map

    assert r0_counts == {
        "p=3,m=1": [25, 27],
        "p=3,m=2": [9, 27],
        "p=3,m=3": [9, 27],
        "p=5,m=1": [121, 125],
        "p=5,m=2": [25, 125],
    }

    # Exhaustive general (non-triangular included!) r = 1 check for (p, N) = (3, 2) at m = 1, 2
    r1_combos_32: Dict[str, int] = {}
    for m in (1, 2):
        combos1, r1_map = _enumerate_c2_r1_p3_n2(m)
        assert len(r1_map) == 27
        r1_combos_32[f"m={m}"] = combos1
        for om01, l1, l2 in itertools.product(range(3), repeat=3):
            t = 0 if om01 == 0 else 1
            saving = (m == 1) and (om01 != 0) and (l1 != 0 or l2 != 0)
            r_star = t - (1 if saving else 0)
            if r_star == 1:
                exp_rks = list(range(t, min(2, r_star + 1) + 1))
                assert r1_map[(om01, l1, l2)] == exp_rks

    return {
        "exhaustive_classes_constructed": classes_constructed,
        "exhaustive_counts_by_pair": per_pair_counts,
        "pair_check_modes_by_pair": per_pair_modes,
        "exhaustive_group_pair_checks": exhaustive_group_pair_checks,
        "structured_sample_pair_checks": sampled_group_pair_checks,
        "representative_34_53_classes": rep_checks,
        "representative_34_53_pair_checks": rep_pair_checks,
        "p3_N4_nondegenerate_skew_count": nondeg_34,
        "p3_N4_nondegenerate_saving_classes": saving_nondeg_34,
        "r0_N2_realizable_counts": r0_counts,
        "r0_N2_generator_lift_combos": r0_combos,
        "r1_p3_N2_general_combos": r1_combos_32,
    }


# --- C1(iv)+ ---


def _mk_inv_p(u: Any) -> Any:
    if isinstance(u, tuple):
        return ("atom", u[1], 1 - u[2])
    return u


def _mk_meet(u: Any, v: Any) -> Any:
    if u == "top":
        return v
    if v == "top":
        return u
    return u if u == v else "bot"


def _mk_join(u: Any, v: Any) -> Any:
    if u == "bot":
        return v
    if v == "bot":
        return u
    return u if u == v else "top"


def _mk_nu(z: Any) -> Any:
    return _mk_join(z, _mk_inv_p(z))


def _mk_beta(z: Any, w: Any) -> Any:
    zm = _mk_meet(z, _mk_inv_p(z))
    return _mk_meet(_mk_join(zm, w), _mk_join(zm, _mk_inv_p(w)))


def _mk_beta_bar(z: Any, w: Any) -> Any:
    nz = _mk_join(z, _mk_inv_p(z))
    return _mk_join(_mk_meet(w, nz), _mk_meet(_mk_inv_p(w), nz))


def _mk_ds(u: Any, v: Any) -> Any:
    return _mk_join(_mk_meet(u, v), _mk_meet(_mk_inv_p(u), _mk_inv_p(v)))


def _mk_dc(u: Any, v: Any) -> Any:
    return _mk_join(_mk_meet(u, _mk_inv_p(v)), _mk_meet(_mk_inv_p(u), v))


def _mk_dx(u: Any, v: Any) -> Any:
    return _mk_meet(
        _mk_meet(_mk_join(u, v), _mk_join(u, _mk_inv_p(v))),
        _mk_meet(_mk_join(_mk_inv_p(u), v), _mk_join(_mk_inv_p(u), _mk_inv_p(v))),
    )


def _gap_canonical_orbit(tup: Tuple[Any, ...]) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
    b_mask = 0
    pair_map: Dict[int, Tuple[int, int]] = {}
    sig: List[Tuple[int, int]] = []
    next_cls = 0
    for idx, val in enumerate(tup):
        if val == "neut":
            b_mask |= 1 << idx
        else:
            _, pair_id, bit = val
            if pair_id not in pair_map:
                pair_map[pair_id] = (next_cls, bit)
                next_cls += 1
            cls_id, first_bit = pair_map[pair_id]
            sig.append((cls_id, bit ^ first_bit))
    return b_mask, tuple(sig)


def _exact_min_set_cover(universe: int, sets: Sequence[int]) -> int:
    """Exact minimum set cover of bitmask `universe` using branch-and-bound."""
    # Deduplicate and remove empty or dominated sets
    uniq = sorted({s & universe for s in sets if s & universe}, key=lambda m: m.bit_count(), reverse=True)
    pruned: List[int] = []
    for s in uniq:
        if any((p & s) == s for p in pruned):
            continue
        pruned.append(s)

    union_all = 0
    for s in pruned:
        union_all |= s
    assert union_all == universe, "Universe cannot be covered by candidate sets"

    # Greedy upper bound
    rem = universe
    greedy = 0
    while rem:
        best_s = max(pruned, key=lambda s: (s & rem).bit_count())
        rem &= ~best_s
        greedy += 1
    best = [greedy]

    # Map each element bit to covering candidate indices
    cover_by_bit: Dict[int, List[int]] = {}
    tmp = universe
    while tmp:
        lsb = tmp & -tmp
        cover_by_bit[lsb] = [idx for idx, s in enumerate(pruned) if s & lsb]
        tmp ^= lsb

    def dfs(remaining: int, chosen: int) -> None:
        if remaining == 0:
            if chosen < best[0]:
                best[0] = chosen
            return
        if chosen + 1 >= best[0]:
            return
        # Pick uncovered element with fewest covering sets (MRV)
        best_bit = 0
        best_cands: List[int] = []
        t = remaining
        while t:
            lsb = t & -t
            cands = cover_by_bit[lsb]
            if best_bit == 0 or len(cands) < len(best_cands):
                best_bit = lsb
                best_cands = cands
                if len(best_cands) == 1:
                    break
            t ^= lsb
        # Lower bound via max remaining gain
        max_gain = max((s & remaining).bit_count() for s in pruned)
        rem_cnt = remaining.bit_count()
        if chosen + (rem_cnt + max_gain - 1) // max_gain >= best[0]:
            return
        for idx in sorted(best_cands, key=lambda i: (pruned[i] & remaining).bit_count(), reverse=True):
            dfs(remaining & ~pruned[idx], chosen + 1)

    dfs(universe, 0)
    return best[0]


def verify_c1_iv_plus() -> Dict[str, Any]:
    """Verify Theorem C1(iv)+ optimal named-predicate guard and exact set-cover lower bounds."""
    print("  [C1(iv)+] Checking optimal named-predicate guards & set-cover lower bounds...")
    # Regression checks on _exact_min_set_cover (including sibling-incumbent-shrinking witness)
    assert _exact_min_set_cover(31, [6, 9, 12, 21, 25]) == 2  # 6 | 25 == 31
    assert _exact_min_set_cover(0, [1, 2]) == 0
    assert _exact_min_set_cover(63, [63, 7, 56]) == 1
    assert _exact_min_set_cover(63, [0b011100, 0b100011, 0b110000, 0b001100, 0b000011, 0b101010]) == 2
    # Cross-check against exhaustive brute force over 200 deterministic 6-element coverable instances
    sc_state = 0x9E3779B9
    sc_checked = 0
    while sc_checked < 200:
        n_sets = 5 + (sc_state & 3)  # 5..8 sets
        sc_state = (sc_state * 1103515245 + 12345) & 0xFFFFFFFF
        cand = []
        union_m = 0
        for _ in range(n_sets):
            m_val = (sc_state >> 16) & 63
            sc_state = (sc_state * 1103515245 + 12345) & 0xFFFFFFFF
            if m_val:
                cand.append(m_val)
                union_m |= m_val
        if union_m != 63:
            continue
        bf_opt = len(cand)
        for sub in range(1, 1 << len(cand)):
            bc = sub.bit_count()
            if bc >= bf_opt:
                continue
            cov = 0
            for idx, mv in enumerate(cand):
                if (sub >> idx) & 1:
                    cov |= mv
            if cov == 63:
                bf_opt = bc
        assert _exact_min_set_cover(63, cand) == bf_opt
        sc_checked += 1
    kn_pairs = ((1, 2), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4), (3, 4))
    total_orbits = 0
    total_rn_evals = 0
    total_bot_evals = 0
    per_pair: Dict[str, Dict[str, int]] = {}
    set_cover_targets_checked = 0

    for k, n in kn_pairs:
        full_mask = (1 << n) - 1
        atoms = [("atom", j, b) for j in range(k) for b in (0, 1)]
        r_elems: List[Any] = ["neut"] + atoms
        all_inputs = list(itertools.product(r_elems, repeat=n))
        n_inp = len(all_inputs)
        bot_n = tuple(["bot"] * n)

        # Precompute bitmasks (bot_mask, neut_mask) on R^n for every named predicate on variables
        pred_masks: Dict[Tuple[str, Tuple[int, ...]], Tuple[int, int]] = {}
        pred_bot: Dict[Tuple[str, Tuple[int, ...]], str] = {}

        def _register_pred(key: Tuple[str, Tuple[int, ...]], fn: Any) -> None:
            bm = 0
            nm = 0
            for idx, inp in enumerate(all_inputs):
                val = fn(inp)
                if val == "bot":
                    bm |= 1 << idx
                elif val == "neut":
                    nm |= 1 << idx
                else:
                    assert val == "top", f"Predicate {key} returned non-chain value {val!r}"
            pred_masks[key] = (bm, nm)
            pred_bot[key] = fn(bot_n)

        for u in range(n):
            _register_pred(("nu", (u,)), lambda x, _u=u: _mk_nu(x[_u]))
            for v in range(n):
                _register_pred(("beta", (u, v)), lambda x, _u=u, _v=v: _mk_beta(x[_u], x[_v]))
                _register_pred(("beta_bar", (u, v)), lambda x, _u=u, _v=v: _mk_beta_bar(x[_u], x[_v]))
                if u <= v:
                    _register_pred(("ds", (u, v)), lambda x, _u=u, _v=v: _mk_ds(x[_u], x[_v]))
                    _register_pred(("dc", (u, v)), lambda x, _u=u, _v=v: _mk_dc(x[_u], x[_v]))
                    _register_pred(("dx", (u, v)), lambda x, _u=u, _v=v: _mk_dx(x[_u], x[_v]))

        # Partition inputs into canonical orbits
        orbit_reps: Dict[Tuple[int, Tuple[Tuple[int, int], ...]], Tuple[Any, ...]] = {}
        orbit_idx_mask: Dict[Tuple[int, Tuple[Tuple[int, int], ...]], int] = {}
        bmask_idx_mask: Dict[int, int] = {}
        for idx, inp in enumerate(all_inputs):
            orb = _gap_canonical_orbit(inp)
            orbit_idx_mask[orb] = orbit_idx_mask.get(orb, 0) | (1 << idx)
            bmask_idx_mask[orb[0]] = bmask_idx_mask.get(orb[0], 0) | (1 << idx)
            if 0 < orb[0] < full_mask and orb not in orbit_reps:
                orbit_reps[orb] = inp

        def _meet_preds(preds: Sequence[Tuple[str, Tuple[int, ...]]]) -> Tuple[int, int, str]:
            bm = 0
            nm = 0
            bv = "top"
            for pk in preds:
                pbm, pnm = pred_masks[pk]
                bm |= pbm
                nm |= pnm
                bv = _mk_meet(bv, pred_bot[pk])
            nm &= ~bm
            return bm, nm, bv

        all_inp_mask = (1 << n_inp) - 1
        max_saved_vs_full = 0
        for orb, rep in orbit_reps.items():
            t_bmask = orb[0]
            b_idx = [i for i in range(n) if rep[i] == "neut"]
            c_idx = [i for i in range(n) if rep[i] != "neut"]
            classes: Dict[int, List[int]] = {}
            for j in c_idx:
                classes.setdefault(rep[j][1], []).append(j)
            class_list = list(classes.values())
            b_num = len(class_list)
            reps = [members[0] for members in class_list]
            r1 = reps[0]

            # Optimal C1(iv)+ guard
            opt_preds: List[Tuple[str, Tuple[int, ...]]] = []
            for i in b_idx:
                opt_preds.append(("beta", (i, r1)))
            for members in class_list:
                r0 = members[0]
                for u in members[1:]:
                    a0, a1 = (r0, u) if r0 <= u else (u, r0)
                    opt_preds.append(("ds" if rep[r0] == rep[u] else "dc", (a0, a1)))
            for i in range(b_num):
                for j in range(i + 1, b_num):
                    a0, a1 = (reps[i], reps[j]) if reps[i] <= reps[j] else (reps[j], reps[i])
                    opt_preds.append(("dx", (a0, a1)))
            if b_num >= 2:
                for t in range(b_num):
                    opt_preds.append(("beta_bar", (reps[t], reps[(t + 1) % b_num])))

            p_min = (n - 1) if b_num == 1 else (n + math.comb(b_num, 2))
            assert len(opt_preds) == len(set(opt_preds)) == p_min

            # Full R-#19 guard
            full_preds: List[Tuple[str, Tuple[int, ...]]] = []
            if len(c_idx) == 1:
                full_preds.append(("nu", (c_idx[0],)))
            else:
                for t in range(len(c_idx)):
                    full_preds.append(("beta_bar", (c_idx[t], c_idx[(t + 1) % len(c_idx)])))
            for i in b_idx:
                full_preds.append(("beta", (i, r1)))
            for i in range(len(c_idx)):
                for j in range(i + 1, len(c_idx)):
                    u, v = c_idx[i], c_idx[j]
                    if rep[u] == rep[v]:
                        full_preds.append(("ds", (u, v)))
                    elif rep[u][1] == rep[v][1]:
                        full_preds.append(("dc", (u, v)))
                    else:
                        full_preds.append(("dx", (u, v)))

            saved = len(full_preds) - len(opt_preds)
            if saved > max_saved_vs_full:
                max_saved_vs_full = saved

            exp_top = orbit_idx_mask[orb]
            exp_neut = 0
            for bm_k, m_bits in bmask_idx_mask.items():
                if (t_bmask | bm_k) == full_mask:
                    exp_neut |= m_bits
            exp_bot = all_inp_mask ^ exp_top ^ exp_neut

            opt_bm, opt_nm, opt_bv = _meet_preds(opt_preds)
            full_bm, full_nm, full_bv = _meet_preds(full_preds)
            assert (opt_bm, opt_nm, opt_bv) == (exp_bot, exp_neut, "bot")
            assert (full_bm, full_nm, full_bv) == (exp_bot, exp_neut, "bot")

            # Exact set-cover lower-bound check on ALL targets for n <= 3, and representative n = 4 targets
            run_sc = (n <= 3) or (
                (k, n) == (1, 4) and len(c_idx) == 3 and b_num == 1
            ) or (
                (k, n) == (2, 4) and (
                    (len(c_idx) == 2 and b_num == 2)
                    or (len(c_idx) == 3 and b_num == 2 and rep == ("neut", ("atom", 0, 0), ("atom", 0, 1), ("atom", 1, 0)))
                )
            ) or (
                (k, n) == (3, 4) and b_num == 3 and rep == ("neut", ("atom", 0, 0), ("atom", 1, 0), ("atom", 2, 0))
            )
            if run_sc:
                # Candidate predicates that evaluate to top at rep and never send exp_neut to bot
                cand_sets: List[int] = []
                for pk, (pbm, pnm) in pred_masks.items():
                    if (pbm & exp_top) == 0 and (pnm & exp_top) == 0 and (pbm & exp_neut) == 0:
                        cand_sets.append(pbm & exp_bot)
                sc_min = _exact_min_set_cover(exp_bot, cand_sets)
                assert sc_min == p_min, f"Set-cover mismatch at k={k}, n={n}, rep={rep}: {sc_min} != {p_min}"
                set_cover_targets_checked += 1

        n_orb = len(orbit_reps)
        rn_ev = n_orb * n_inp
        total_orbits += n_orb
        total_rn_evals += rn_ev
        total_bot_evals += n_orb
        per_pair[f"k={k},n={n}"] = {
            "orbits": n_orb,
            "rn_evals": rn_ev,
            "max_saved_vs_full_r19": max_saved_vs_full,
        }

    return {
        "kn_pairs_checked": len(kn_pairs),
        "total_orbits": total_orbits,
        "total_rn_evals": total_rn_evals,
        "total_bot_evals": total_bot_evals,
        "set_cover_targets_checked": set_cover_targets_checked,
        "per_pair": per_pair,
    }


# --- A3+ ---


Triple = Tuple[Tuple[Tuple[int, ...], ...], int, int]


def _col_support_mask(mat: Sequence[Sequence[Any]], s: int) -> int:
    mask = 0
    for j in range(s):
        if any(mat[i][j] != 0 for i in range(s)):
            mask |= 1 << j
    return mask


def _triple_is_legal(tr: Triple, s: int) -> bool:
    mat, eps, t_mask = tr
    full = (1 << s) - 1
    if eps not in (0, 1):
        return False
    if not (0 <= t_mask <= full):
        return False
    if eps == 1 and t_mask != full:
        return False
    cm = _col_support_mask(mat, s)
    return (cm & ~t_mask) == 0


def _triple_add(a: Triple, b: Triple, s: int) -> Triple:
    ma, ea, ta = a
    mb, eb, tb = b
    mc = tuple(tuple(ma[i][j] + mb[i][j] for j in range(s)) for i in range(s))
    return (mc, ea | eb, ta | tb)


def _triple_mul(a: Triple, b: Triple, s: int) -> Triple:
    ma, ea, ta = a
    mb, eb, tb = b
    mc = tuple(tuple(sum(ma[i][k] * mb[k][j] for k in range(s)) for j in range(s)) for i in range(s))
    n_inv = 0
    for j in range(s):
        for i in range(s):
            if ((ta >> i) & 1) and mb[i][j] > 0:
                n_inv |= 1 << j
                break
    tc = (tb if ea == 1 else 0) | n_inv
    return (mc, ea & eb, tc)


def _srail_merge_raw(u: Tuple[Fraction, ...], v: Tuple[Fraction, ...], f: Fraction) -> Tuple[Fraction, ...]:
    if all(x == 0 for x in u):
        return v
    if all(x == 0 for x in v):
        return u
    return tuple(a + b - f for a, b in zip(u, v))


def _eval_triple_raw(tr: Tuple[Any, int, int], u: Tuple[Fraction, ...], f: Fraction) -> Tuple[Fraction, ...]:
    """Evaluate F_{M, eps, T} directly on a raw floor-monoid state u in A_f^{(s)}."""
    mat, eps, t_mask = tr
    s = len(u)
    if all(x == 0 for x in u):
        return u
    mass = [x - f for x in u]
    supp = 0
    for j in range(s):
        if mass[j] > 0:
            supp |= 1 << j
    if eps == 1 or (supp & t_mask) != 0:
        out_m = [sum(mat[i][j] * mass[j] for j in range(s)) for i in range(s)]
        return tuple(om + f for om in out_m)
    return tuple(Fraction(0) for _ in range(s))


def verify_a3_plus() -> Dict[str, Any]:
    """Verify Theorem A3+ endomorphism semiring, matrix obstructions, and S_n hierarchy."""
    print("  [A3+] Checking binary triples, semiring laws, obstructions, and S_n hierarchy...")
    f_floor = Fraction(5, 2)
    counts_by_s: Dict[str, int] = {}
    triples_by_s: Dict[int, List[Triple]] = {}

    for s in (1, 2, 3):
        full = (1 << s) - 1
        triples: List[Triple] = []
        for bits in itertools.product((0, 1), repeat=s * s):
            mat = tuple(tuple(bits[i * s : (i + 1) * s]) for i in range(s))
            cm = _col_support_mask(mat, s)
            fiber: List[Triple] = []
            # eps = 1 forces T = [s]
            fiber.append((mat, 1, full))
            # eps = 0 allows any T superset of C(M)
            for t_mask in range(1 << s):
                if (cm & ~t_mask) == 0:
                    fiber.append((mat, 0, t_mask))
            assert len(fiber) == 1 + (1 << (s - cm.bit_count()))
            for tr in fiber:
                assert _triple_is_legal(tr, s)
            triples.extend(fiber)
        counts_by_s[f"s={s}"] = len(triples)
        triples_by_s[s] = triples

    assert counts_by_s == {"s=1": 5, "s=2": 41, "s=3": 1241}

    # Verify addition, multiplication, identity, zero, and state evaluations for s = 1, 2 (all pairs)
    def _sample_states(s: int) -> List[Tuple[Fraction, ...]]:
        zero_s = tuple(Fraction(0) for _ in range(s))
        floor_s = tuple(f_floor for _ in range(s))
        states = [zero_s, floor_s]
        for j in range(s):
            v = [f_floor] * s
            v[j] = f_floor + Fraction(j + 2, 3)
            states.append(tuple(v))
        states.append(tuple(f_floor + Fraction(j + 1, 2) for j in range(s)))
        if s >= 2:
            v = [f_floor] * s
            v[0] = f_floor + Fraction(3, 5)
            v[-1] = f_floor + Fraction(7, 4)
            states.append(tuple(v))
        return states

    def _srail_merge_int(u: Tuple[int, ...], v: Tuple[int, ...], f_i: int) -> Tuple[int, ...]:
        if not any(u):
            return v
        if not any(v):
            return u
        return tuple(a + b - f_i for a, b in zip(u, v))

    def _eval_triple_int(tr: Triple, u: Tuple[int, ...], f_i: int) -> Tuple[int, ...]:
        mat, eps, t_mask = tr
        s_len = len(u)
        if not any(u):
            return u
        mass = [x - f_i for x in u]
        supp = 0
        for j in range(s_len):
            if mass[j] > 0:
                supp |= 1 << j
        if eps == 1 or (supp & t_mask) != 0:
            return tuple(sum(mat[i][j] * mass[j] for j in range(s_len)) + f_i for i in range(s_len))
        return tuple(0 for _ in range(s_len))

    scale_i = 60  # clears denominators 1, 2, 3, 4, 5 in _sample_states exactly (f_floor = 5/2 -> 150)
    f_int = int(f_floor * scale_i)
    pair_checks_by_s: Dict[str, int] = {}
    for s in (1, 2):
        zero_t: Triple = (tuple(tuple(0 for _ in range(s)) for _ in range(s)), 0, 0)
        one_t: Triple = (tuple(tuple(1 if i == j else 0 for j in range(s)) for i in range(s)), 1, (1 << s) - 1)
        trs = triples_by_s[s]
        states_f = _sample_states(s)
        states_i = [tuple(int(x * scale_i) for x in u) for u in states_f]
        cnt = 0
        for a in trs:
            assert _triple_add(a, zero_t, s) == a and _triple_add(zero_t, a, s) == a
            assert _triple_mul(a, one_t, s) == a and _triple_mul(one_t, a, s) == a
            assert _triple_mul(a, zero_t, s) == zero_t and _triple_mul(zero_t, a, s) == zero_t
            if s == 1 or cnt < 200:
                for u in states_f[:4]:
                    for v in states_f[:4]:
                        assert _eval_triple_raw(a, _srail_merge_raw(u, v, f_floor), f_floor) == _srail_merge_raw(
                            _eval_triple_raw(a, u, f_floor), _eval_triple_raw(a, v, f_floor), f_floor
                        )
            for b in trs:
                ab_add = _triple_add(a, b, s)
                ab_mul = _triple_mul(a, b, s)
                assert _triple_is_legal(ab_add, s) and _triple_is_legal(ab_mul, s)
                assert ab_add == _triple_add(b, a, s)
                if s == 1:
                    for u in states_f:
                        assert _eval_triple_raw(ab_add, u, f_floor) == _srail_merge_raw(
                            _eval_triple_raw(a, u, f_floor), _eval_triple_raw(b, u, f_floor), f_floor
                        )
                        assert _eval_triple_raw(ab_mul, u, f_floor) == _eval_triple_raw(
                            a, _eval_triple_raw(b, u, f_floor), f_floor
                        )
                else:
                    for u in states_i:
                        assert _eval_triple_int(ab_add, u, f_int) == _srail_merge_int(
                            _eval_triple_int(a, u, f_int), _eval_triple_int(b, u, f_int), f_int
                        )
                        assert _eval_triple_int(ab_mul, u, f_int) == _eval_triple_int(
                            a, _eval_triple_int(b, u, f_int), f_int
                        )
                cnt += 1
        pair_checks_by_s[f"s={s}"] = cnt

    # Associativity & distributivity at s = 1 (all 125 triples), s = 2 (structured 14^3 = 2,744), s = 3 (8^3 = 512)
    assoc_dist_checks = 0
    for a in triples_by_s[1]:
        for b in triples_by_s[1]:
            for c in triples_by_s[1]:
                assert _triple_mul(_triple_mul(a, b, 1), c, 1) == _triple_mul(a, _triple_mul(b, c, 1), 1)
                assert _triple_add(_triple_add(a, b, 1), c, 1) == _triple_add(a, _triple_add(b, c, 1), 1)
                assert _triple_mul(a, _triple_add(b, c, 1), 1) == _triple_add(_triple_mul(a, b, 1), _triple_mul(a, c, 1), 1)
                assert _triple_mul(_triple_add(a, b, 1), c, 1) == _triple_add(_triple_mul(a, c, 1), _triple_mul(b, c, 1), 1)
                assoc_dist_checks += 1

    sub2 = triples_by_s[2][::3]  # 14 representative triples covering diverse (M, eps, T)
    assert len(sub2) == 14
    for a in sub2:
        for b in sub2:
            for c in sub2:
                assert _triple_mul(_triple_mul(a, b, 2), c, 2) == _triple_mul(a, _triple_mul(b, c, 2), 2)
                assert _triple_add(_triple_add(a, b, 2), c, 2) == _triple_add(a, _triple_add(b, c, 2), 2)
                assert _triple_mul(a, _triple_add(b, c, 2), 2) == _triple_add(_triple_mul(a, b, 2), _triple_mul(a, c, 2), 2)
                assert _triple_mul(_triple_add(a, b, 2), c, 2) == _triple_add(_triple_mul(a, c, 2), _triple_mul(b, c, 2), 2)
                assoc_dist_checks += 1

    # s = 3 structured pairs (all 1,241 x 8 = 9,928 pairs)
    trs3 = triples_by_s[3]
    zero3: Triple = (((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0)
    one3: Triple = (((1, 0, 0), (0, 1, 0), (0, 0, 1)), 1, 7)
    probes3: List[Triple] = [
        zero3,
        one3,
        (((0, 0, 0), (0, 0, 0), (0, 0, 0)), 1, 7),
        (((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0b101),
        (((0, 1, 0), (0, 0, 1), (1, 0, 0)), 0, 7),
        (((1, 0, 0), (0, 0, 0), (1, 0, 0)), 0, 0b011),
        (((0, 0, 1), (1, 1, 0), (0, 0, 0)), 1, 7),
        (((1, 1, 1), (0, 1, 1), (0, 0, 1)), 0, 7),
    ]
    states3 = _sample_states(3)
    states3_i = [tuple(int(x * scale_i) for x in u) for u in states3[:4]]
    cnt3 = 0
    for a in trs3:
        assert _triple_add(a, zero3, 3) == a and _triple_mul(a, one3, 3) == a
        assert _triple_mul(a, zero3, 3) == zero3 and _triple_mul(zero3, a, 3) == zero3
        for b in probes3:
            ab_add = _triple_add(a, b, 3)
            ab_mul = _triple_mul(a, b, 3)
            assert _triple_is_legal(ab_add, 3) and _triple_is_legal(ab_mul, 3)
            for u in states3_i:
                assert _eval_triple_int(ab_add, u, f_int) == _srail_merge_int(
                    _eval_triple_int(a, u, f_int), _eval_triple_int(b, u, f_int), f_int
                )
                assert _eval_triple_int(ab_mul, u, f_int) == _eval_triple_int(
                    a, _eval_triple_int(b, u, f_int), f_int
                )
            cnt3 += 1
    assert cnt3 == 9928
    pair_checks_by_s["s=3"] = cnt3

    for a in probes3:
        for b in probes3:
            for c in probes3:
                assert _triple_mul(_triple_mul(a, b, 3), c, 3) == _triple_mul(a, _triple_mul(b, c, 3), 3)
                assert _triple_add(_triple_add(a, b, 3), c, 3) == _triple_add(a, _triple_add(b, c, 3), 3)
                assert _triple_mul(a, _triple_add(b, c, 3), 3) == _triple_add(_triple_mul(a, b, 3), _triple_mul(a, c, 3), 3)
                assert _triple_mul(_triple_add(a, b, 3), c, 3) == _triple_add(_triple_mul(a, c, 3), _triple_mul(b, c, 3), 3)
                assoc_dist_checks += 1

    # Positive-monomial conjugation check with exact Fractions at s = 3
    diag = (Fraction(2, 3), Fraction(5, 2), Fraction(7, 4))
    perm = (1, 2, 0)  # e_j -> diag[j] * e_{perm[j]}
    p_mat = [[Fraction(0)] * 3 for _ in range(3)]
    pinv_mat = [[Fraction(0)] * 3 for _ in range(3)]
    for j in range(3):
        p_mat[perm[j]][j] = diag[j]
        pinv_mat[j][perm[j]] = Fraction(1) / diag[j]
    p_tr = (p_mat, 1, 7)
    pinv_tr = (pinv_mat, 1, 7)

    for tr in probes3:
        mat_f = [[Fraction(v) for v in row] for row in tr[0]]
        conj_m = [
            [
                sum(p_mat[i][k] * mat_f[k][r] * pinv_mat[r][j] for k in range(3) for r in range(3))
                for j in range(3)
            ]
            for i in range(3)
        ]
        # Transport T by perm: perm[j] in T' iff j in T
        conj_t = 0
        for j in range(3):
            if (tr[2] >> j) & 1:
                conj_t |= 1 << perm[j]
        conj_tr = (conj_m, tr[1], conj_t)
        for u in states3:
            lhs = _eval_triple_raw(conj_tr, u, f_floor)
            rhs = _eval_triple_raw(p_tr, _eval_triple_raw((mat_f, tr[1], tr[2]), _eval_triple_raw(pinv_tr, u, f_floor), f_floor), f_floor)
            assert lhs == rhs

    # Exhaust all 16 Boolean assignments to 2x2 matrix units (E_11, E_12, E_21, E_22)
    valid_bool_m2 = 0
    for e11, e12, e21, e22 in itertools.product((0, 1), repeat=4):
        if (e11 | e22) != 1:
            continue
        if (e12 & e21) != e11 or (e21 & e12) != e22:
            continue
        if (e11 & e22) != 0 or (e22 & e11) != 0:
            continue
        valid_bool_m2 += 1
    assert valid_bool_m2 == 0

    # B x M_2(R_{>=0}) obstruction: for s = 1, 2, 3, a=(1,0) and b=(0,I) force M_a=0, M_b=I, eps_b=0, eps_a=1 => a*b != 0
    bxm2_cases = 0
    for s in (1, 2, 3):
        full = (1 << s) - 1
        zero_m = tuple(tuple(0 for _ in range(s)) for _ in range(s))
        id_m = tuple(tuple(1 if i == j else 0 for j in range(s)) for i in range(s))
        zero_t = (zero_m, 0, 0)
        one_t = (id_m, 1, full)
        cand_a = [tr for tr in triples_by_s[s] if tr[0] == zero_m and _triple_add(tr, tr, s) == tr]
        cand_b = [tr for tr in triples_by_s[s] if tr[0] == id_m and tr[1] == 0]
        for a in cand_a:
            for b in cand_b:
                if _triple_add(a, b, s) == one_t:
                    prod = _triple_mul(a, b, s)
                    assert prod == (zero_m, 0, full) and prod != zero_t
                    pos_state = tuple(f_floor + Fraction(1) for _ in range(s))
                    assert _eval_triple_raw(prod, pos_state, f_floor) == tuple(f_floor for _ in range(s))
                    bxm2_cases += 1
    assert bxm2_cases == 3

    # S_n = {lambda I_n : lambda >= 0} u M_n(R_{>0}) block-diagonal hierarchy for n = 2, 3, s = 1..6
    sn_admissible: Dict[str, List[int]] = {}
    for n in (2, 3):
        ok_s: List[int] = []
        for s in range(1, 7):
            # Check equal-block partition of [s] into n parts exists iff n | s
            has_equal_part = any(
                all(assign.count(blk) == assign.count(0) for blk in range(n))
                for assign in itertools.product(range(n), repeat=s)
            )
            assert has_equal_part == (s % n == 0)
            if s % n == 0:
                copies = s // n

                def _blk_diag(mat_n: Sequence[Sequence[Fraction]], _c: int = copies, _n: int = n, _s: int = s) -> List[List[Fraction]]:
                    out = [[Fraction(0)] * _s for _ in range(_s)]
                    for cp in range(_c):
                        off = cp * _n
                        for i in range(_n):
                            for j in range(_n):
                                out[off + i][off + j] = mat_n[i][j]
                    return out

                z_n = [[Fraction(0)] * n for _ in range(n)]
                i_n = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
                a_n = [[Fraction(i + 2 * j + 1, 3) for j in range(n)] for i in range(n)]
                b_n = [[Fraction(3 * i + j + 2, 5) for j in range(n)] for i in range(n)]
                ab_n = [[sum(a_n[i][k] * b_n[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
                ba_n = [[sum(b_n[i][k] * a_n[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
                apb_n = [[a_n[i][j] + b_n[i][j] for j in range(n)] for i in range(n)]
                assert ab_n != ba_n  # strictly noncommuting

                full = (1 << s) - 1
                ta = (_blk_diag(a_n), 1, full)
                tb = (_blk_diag(b_n), 1, full)
                tab = (_blk_diag(ab_n), 1, full)
                tba = (_blk_diag(ba_n), 1, full)
                tapb = (_blk_diag(apb_n), 1, full)
                tz = (_blk_diag(z_n), 0, 0)
                ti = (_blk_diag(i_n), 1, full)
                assert tab != tba and ta != tb and ta != tz and ta != ti

                st = tuple(f_floor + Fraction(j + 1, 7) for j in range(s))
                st0 = tuple(f_floor for _ in range(s))
                for u in (tuple(Fraction(0) for _ in range(s)), st0, st):
                    assert _eval_triple_raw(tab, u, f_floor) == _eval_triple_raw(ta, _eval_triple_raw(tb, u, f_floor), f_floor)
                    assert _eval_triple_raw(tapb, u, f_floor) == _srail_merge_raw(
                        _eval_triple_raw(ta, u, f_floor), _eval_triple_raw(tb, u, f_floor), f_floor
                    )
                    assert _eval_triple_raw(tz, u, f_floor) == tuple(Fraction(0) for _ in range(s))
                    assert _eval_triple_raw(ti, u, f_floor) == u
                ok_s.append(s)
        sn_admissible[f"n={n}"] = ok_s
    assert sn_admissible == {"n=2": [2, 4, 6], "n=3": [3, 6]}

    return {
        "binary_triple_counts": counts_by_s,
        "pair_checks_by_s": pair_checks_by_s,
        "assoc_dist_triple_checks": assoc_dist_checks,
        "positive_monomial_conjugation_verified": True,
        "m2_boolean_assignments_tested": 16,
        "m2_valid_boolean_characters": valid_bool_m2,
        "bxm2_obstruction_cases_verified": bxm2_cases,
        "sn_admissible_dimensions_s1_to_6": sn_admissible,
    }


# --- B+ (Theorem B2) ---


def _enumerate_rref_subspaces_f2(dim_n: int) -> List[Tuple[int, ...]]:
    """Enumerate all F_2-subspaces of F_2^{dim_n} as canonical RREF row-bitmask tuples."""
    # Order pivot columns from 0..dim_n-1; each basis row is an int bitmask with bits < dim_n.
    results: List[Tuple[int, ...]] = []
    for k in range(dim_n + 1):
        for pivs in itertools.combinations(range(dim_n), k):
            # For row i with pivot p_i, free columns are {c > p_i : c not in pivs}
            free_lists = [[c for c in range(p_i + 1, dim_n) if c not in pivs] for p_i in pivs]
            row_options: List[List[int]] = []
            for p_i, fcols in zip(pivs, free_lists):
                base = 1 << p_i
                opts = [base]
                for c in fcols:
                    bit = 1 << c
                    opts.extend([o | bit for o in opts])
                row_options.append(opts)
            if k == 0:
                results.append(())
            else:
                results.extend(itertools.product(*row_options))
    return results


def _check_b_plus_subspaces(q: int) -> Dict[str, int]:
    """Exhaust all F_2-subspaces of F_2^{F_2^q} via dual ANF RREF and test Theorem B2 lifting."""
    n_pts = 1 << q
    # Order ANF monomials by increasing Hamming weight so degree-q monomial is index n_pts - 1
    monomials = sorted(range(n_pts), key=lambda m: (m.bit_count(), m))
    mon_pos = {m: idx for idx, m in enumerate(monomials)}
    top_bit = 1 << (n_pts - 1)
    assert monomials[-1] == n_pts - 1

    # Flag F_r = RM(r - 1, q) masks: monomials with bit_count <= r - 1
    flag_dims = [sum(1 for m in monomials if m.bit_count() <= r - 1) for r in range(q + 2)]
    flag_rref_rows = [tuple(1 << i for i in range(d)) for d in flag_dims]

    # For k = 1..q, precompute image of each dual mask under all k-fold partial_S^T (|S| = k)
    k_pt_tables: Dict[int, List[List[int]]] = {}
    for k in range(1, q + 1):
        sub_tbls: List[List[int]] = []
        for comb in itertools.combinations(range(q), k):
            cmask = sum(1 << i for i in comb)
            bit_img = [0] * n_pts
            for idx, m in enumerate(monomials):
                if (m & cmask) == 0:
                    bit_img[idx] = 1 << mon_pos[m | cmask]
            tbl = [0] * (1 << n_pts)
            for mask in range(1, 1 << n_pts):
                lsb = mask & -mask
                tbl[mask] = tbl[mask ^ lsb] ^ bit_img[lsb.bit_length() - 1]
            sub_tbls.append(tbl)
        k_pt_tables[k] = sub_tbls

    # Enumerate subspaces by their orthogonal complement C = W^perp (bijection on all subspaces!)
    # Note: W is a flag space F_r iff W^perp = span(e_i : i >= flag_dims[r])!
    # Also W >= F_r iff W^perp <= F_r^perp iff every row of C has low `flag_dims[r]` bits == 0!
    # And W <= F_r iff every row of W has bits < flag_dims[r], iff F_r^perp <= W^perp,
    # iff e_j in C for all j >= flag_dims[r]!
    # And U^k(W) contains a degree-q polynomial iff e_{n_pts - 1} is NOT in (U^k(W))^perp!
    # Wait: (U^k(W))^perp = span(partial_S^T(c) : |S| = k, c in C) since partial_i^2 = 0!
    flag_perp_low_masks = [(1 << d) - 1 for d in flag_dims]

    total = 0
    surviving = 0
    rejected = 0

    for k_dim in range(n_pts + 1):
        for pivs in itertools.combinations(range(n_pts), k_dim):
            piv_set = set(pivs)
            free_lists = [[c for c in range(p_i + 1, n_pts) if c not in piv_set] for p_i in pivs]
            row_options: List[List[int]] = []
            for p_i, fcols in zip(pivs, free_lists):
                base = 1 << p_i
                opts = [base]
                for c in fcols:
                    bit = 1 << c
                    opts.extend([o | bit for o in opts])
                row_options.append(opts)

            # Check membership of e_j in C (since C is in RREF, e_j in C iff row has single bit 1<<j)
            prod_iter = [()] if k_dim == 0 else itertools.product(*row_options)
            for c_rows in prod_iter:
                total += 1
                or_c = 0
                for rw in c_rows:
                    or_c |= rw
                # v = max{r : F_r <= W} = max{r : or_c & ((1 << flag_dims[r]) - 1) == 0}
                v_idx = 0
                for r in range(q + 1, -1, -1):
                    if (or_c & flag_perp_low_masks[r]) == 0:
                        v_idx = r
                        break
                if k_dim == n_pts - flag_dims[v_idx]:
                    # Since F_v <= W and dim W = dim F_v, W == F_v (exact flag space!)
                    surviving += 1
                    continue
                # Off-flag space: W strictly contains F_{v_idx}, so h(W) > v_idx and v_idx < q
                assert 0 <= v_idx < q
                k_lift = q - v_idx
                # Build (U^{k_lift}(W))^perp from c_rows and confirm top_bit IS in it (so h(U^{k_lift} W) < q + 1!)
                u_perp: List[Tuple[int, int]] = []
                for tbl in k_pt_tables[k_lift]:
                    for rw in c_rows:
                        img = tbl[rw]
                        if img:
                            for pbit, brow in u_perp:
                                if img & pbit:
                                    img ^= brow
                            if img:
                                u_perp.append((img & -img, img))
                # Check top_bit in u_perp
                rem = top_bit
                for pbit, brow in u_perp:
                    if rem & pbit:
                        rem ^= brow
                assert rem == 0, f"Off-flag space survived at q={q}, c_rows={c_rows}, v={v_idx}"
                rejected += 1

    # Also cross-check literal D/U set enumeration on q = 1, 2
    if q in (1, 2):
        # Verify flag_rref_rows satisfy D(F_{r+1}) == F_r and U(F_r) == F_{r+1}
        p_fwd: List[List[int]] = []
        for i_var in range(q):
            vbit = 1 << i_var
            bit_img = [0] * n_pts
            for idx, m in enumerate(monomials):
                if m & vbit:
                    bit_img[idx] = 1 << mon_pos[m ^ vbit]
            tbl = [0] * (1 << n_pts)
            for mask in range(1, 1 << n_pts):
                lsb = mask & -mask
                tbl[mask] = tbl[mask ^ lsb] ^ bit_img[lsb.bit_length() - 1]
            p_fwd.append(tbl)

        def _span(rows: Sequence[int]) -> set:
            sp = {0}
            for r in rows:
                sp |= {x ^ r for x in sp}
            return sp

        all_w = [_span(rref) for rref in _enumerate_rref_subspaces_f2(n_pts)]
        assert len(all_w) == total
        flags = [_span(rref) for rref in flag_rref_rows]
        for r in range(q + 1):
            d_img = _span([p_fwd[i][f] for f in flags[r + 1] for i in range(q)])
            assert d_img == flags[r]
            u_pre = {f for f in range(1 << n_pts) if all(p_fwd[i][f] in flags[r] for i in range(q))}
            assert u_pre == flags[r + 1]
        # Verify EVERY off-flag W directly fails h(U^k W) == q + 1 for some k = q - v
        def _h_val(w_sp: set) -> int:
            return next(r for r in range(q + 2) if w_sp.issubset(flags[r]))

        def _u_iter(w_sp: set, steps: int) -> set:
            cur = w_sp
            for _ in range(steps):
                cur = {f for f in range(1 << n_pts) if all(p_fwd[i][f] in cur for i in range(q))}
            return cur

        lit_surv = 0
        for w_sp in all_w:
            hv = _h_val(w_sp)
            if all(_h_val(_u_iter(w_sp, ks)) == min(q + 1, hv + ks) for ks in range(1, q + 2)):
                assert w_sp in flags
                lit_surv += 1
        assert lit_surv == surviving == q + 2

    assert surviving == q + 2 and surviving + rejected == total
    return {"total": total, "surviving_flag": surviving, "rejected_off_flag": rejected}


def verify_b_plus() -> Dict[str, Any]:
    """Verify Theorem B2 (B+) maximal simultaneous-adjunction subsystem."""
    print("  [B2/B+] Checking exhaustive subspaces (q=1,2,3) and band-height intertwining...")
    subspaces: Dict[str, Dict[str, int]] = {}
    for q in (1, 2, 3):
        subspaces[f"q={q}"] = _check_b_plus_subspaces(q)

    assert subspaces["q=1"] == {"total": 5, "surviving_flag": 3, "rejected_off_flag": 2}
    assert subspaces["q=2"] == {"total": 67, "surviving_flag": 4, "rejected_off_flag": 63}
    assert subspaces["q=3"] == {"total": 417199, "surviving_flag": 5, "rejected_off_flag": 417194}

    # Band-height identities for D = 2..8, q = 1..7
    chain_positions = 0
    for d in range(2, 9):
        max_n = rising_binom(d, 8)
        # Precompute P_D and band height b(x) on 0..max_n for fast exact evaluation
        pd_tbl = [peel_backward(d, x) for x in range(max_n + 1)]
        b_tbl = [0] * (max_n + 1)
        cur_r = 1
        cur_cap = rising_binom(d, 1)
        for x in range(1, max_n + 1):
            while x > cur_cap:
                cur_r += 1
                cur_cap = rising_binom(d, cur_r)
            b_tbl[x] = cur_r
        # Precompute J_D(y) = max{x : P_D(x) <= y} via monotone pd_tbl
        jd_tbl: Dict[int, int] = {}
        for x, y in enumerate(pd_tbl):
            jd_tbl[y] = x
        assert jd_tbl[0] == peel_right_adjoint(d, 0)

        for q in range(1, 8):
            top_c = rising_binom(d, q + 1)
            for x in range(top_c + 1):
                px = pd_tbl[x]
                jx = min(top_c, jd_tbl.get(x, top_c))
                assert b_tbl[px] == max(0, b_tbl[x] - 1)
                assert b_tbl[jx] == min(q + 1, b_tbl[x] + 1)
                # f(g(x)) = N_D(b(x))
                assert rising_binom(d, b_tbl[x]) <= top_c
                chain_positions += 1
            for r in range(q + 2):
                fr = rising_binom(d, r)
                assert b_tbl[fr] == r  # g(f(F_r)) = F_r
                assert pd_tbl[fr] == rising_binom(d, max(0, r - 1))
                assert min(top_c, jd_tbl.get(fr, top_c)) == rising_binom(d, min(q + 1, r + 1))

    assert chain_positions == 24307
    return {
        "subspace_enumeration": subspaces,
        "band_height_D_range": [2, 8],
        "band_height_q_range": [1, 7],
        "chain_positions_checked": chain_positions,
    }


def verify_section2_cross_domain() -> Dict[str, Any]:
    """Run all four Section 2 cross-domain breakthrough verifications."""
    print("=== SECTION 2 (Cross-domain): C2+, C1(iv)+, A3+, B2 ===")
    res = {
        "C2_plus_mixed_class_rank": verify_c2_plus(),
        "C1_iv_plus_optimal_guard": verify_c1_iv_plus(),
        "A3_plus_endomorphism_semiring": verify_a3_plus(),
        "B2_maximal_adjunction_subsystem": verify_b_plus(),
    }
    print("  [PASS] Section 2 verified.")
    return res


def default_output_path() -> Path:
    """Return the default replay JSON path inside the OS temporary directory."""
    return Path(tempfile.gettempdir()) / "l5_extensions_replay.json"


def run_all_verifications() -> Dict[str, Any]:
    """Run both verification sections and return the strictly deterministic payload."""
    return {
        "version": "extensions-v1",
        "section_1_pure_cbs": verify_section1_pure_cbs(),
        "section_2_cross_domain": verify_section2_cross_domain(),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Companion breakthrough verification suite for Companion Release 26 "
            "(carrier-cbs-crossroads). Emits strictly deterministic JSON with no "
            "timestamps, timings, or host paths."
        )
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help=(
            "Output path for the deterministic verification JSON "
            "(defaults to <TEMP>/l5_extensions_replay.json so running this "
            "script never overwrites locked data/ artifacts)."
        ),
    )
    parser.add_argument(
        "--timing-out",
        type=Path,
        default=None,
        help="Optional separate JSON file for non-deterministic wall-clock elapsed_sec metadata.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    out_path = (args.out if args.out is not None else default_output_path()).resolve()
    timing_path = args.timing_out.resolve() if args.timing_out is not None else None

    def _norm_key(p: Path) -> str:
        return os.path.normcase(str(p))

    def _same_existing_file(a: Path, b: Path) -> bool:
        try:
            return a.exists() and b.exists() and os.path.samefile(a, b)
        except OSError:
            return False

    repo_root = Path(__file__).resolve().parents[1]
    locked_targets: List[Tuple[Path, str]] = [
        (Path(__file__).resolve(), "src/verify_l5_extensions.py"),
        ((repo_root / "src" / "verify_l5_crossroads_v2.py").resolve(), "src/verify_l5_crossroads_v2.py"),
        (
            (repo_root / "data" / "l5_extensions_verification.json").resolve(),
            "data/l5_extensions_verification.json",
        ),
        (
            (repo_root / "data" / "l5_crossroads_v2_verification.json").resolve(),
            "data/l5_crossroads_v2_verification.json",
        ),
        ((repo_root / "data" / "data_manifest_sha256.json").resolve(), "data/data_manifest_sha256.json"),
    ]
    out_key = _norm_key(out_path)
    for locked_path, locked_label in locked_targets:
        if out_key == _norm_key(locked_path) or _same_existing_file(out_path, locked_path):
            parser.error(f"Refusing to overwrite locked artifact via --out: {locked_label}")
    if timing_path is not None:
        timing_key = _norm_key(timing_path)
        for locked_path, locked_label in locked_targets:
            if timing_key == _norm_key(locked_path) or _same_existing_file(timing_path, locked_path):
                parser.error(
                    f"Refusing to overwrite locked artifact via --timing-out: {locked_label}"
                )
        if out_key == timing_key or _same_existing_file(out_path, timing_path):
            parser.error("--out and --timing-out must resolve to distinct files")

    t0 = time.perf_counter()
    results = run_all_verifications()
    elapsed_sec = round(time.perf_counter() - t0, 3)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")

    if timing_path is not None:
        timing_path.parent.mkdir(parents=True, exist_ok=True)
        timing_path.write_text(
            json.dumps({"elapsed_sec": elapsed_sec}, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    print(f"ALL L5 EXTENSIONS CHECKS PASSED ({elapsed_sec:.3f}s) -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
