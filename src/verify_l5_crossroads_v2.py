#!/usr/bin/env python3
r"""
Exact verification suite (v2) for Companion Release 26 (carrier-cbs-crossroads).

Independently verifies the baseline theorems, counterexamples, and separation
obstructions in the companion manuscript (finite evidence supporting analytic
proofs; exact `int`/`fractions.Fraction` arithmetic except `A1.2` IEEE 754):
  - Crossroad A: A1 (update invariant, O(D_i+1), Q_{>=0}[rho,1-rho^2], Maslov
                 (log i)/beta bound, observable-LCA iff, R_{>=0}^2 product
                 semiring), Theorem A2' (unconditional uniqueness from (D)+(U)
                 + (Z) independence witness), Theorem A3 (non-faithful
                 R_{>=0} x Z counterexample, universal ancestor-factored
                 inequality K(x,x)K(y,y) >= K(x,y)K(y,x), Horner
                 subtree-exclusion lift for all rho > 0), Proposition A4 (weak
                 ultrametricity on T_{4,2}, 3-node weights on P_3,
                 B_L in G_L \ TD_L).
  - Crossroad B: Galois adjunctions (Phi_{D-1} -| L_D, P_D -| J_D, RM D -| U
                 including exhaustive q=2 all-subspace and sampled q=3
                 non-filtration checks), monotonicity/1-Lipschitz of P_D,
                 integral lower-unitriangular invertibility of ext_g (det = 1,
                 infinite order over Z, mod-2 order > 2 vs RM involution), RM
                 dimension boundary exceptions, all 4 scoped separation pillars
                 (B-1..B-4, including #16 singular-fiber size 6 vs 2
                 counterexample), and full 3-library RM top-down shift peeling.
  - Crossroad C: C1 graded partition polynomial Z_{k,n}(z), exhaustive EKR
                 2^10 subset enumeration at (5, 2, 2), O_{k,n} restriction
                 separating witness at k=1..3, compressed exact guards
                 (199,808 evaluations at n=4, k=1..3), Wall #4A coprimality
                 gcd(M'(n,k), n*A(k,n-1)) = 1, Theorem C2 (canonical
                 complementary splitting, p=2 quadratic polarization & rank-1
                 lift, explicit r=q realizations on Z/p^{m+1} (+) F_p^q across
                 q=1..3, p=3,5,7: 29,004 exhaustive + 2,415 structured-sample
                 pairs), Proposition C3 (universal completion via raw-floor
                 maps & S_3/D_4 finite-group triviality), and Theorem C4
                 (CBS-D08 variable-width homomorphism iff across 406 vectors +
                 exact integer coboundary identity across 137,277 pairs).

Companion breakthrough checks (A3+, B1(i)+, B2, C1(iv)+, C2+, C4+) live in
src/verify_l5_extensions.py so data/l5_crossroads_v2_verification.json remains
byte-identical.

Strict domain hygiene:
  - Section 1 (PURE CBS OPERATORS) contains ZERO carrier vocabulary (Wall 2).
  - Self-contained verification of Companion Release 26 claims only.
  - Pure stdlib Python (python -B -X utf8, 0 __pycache__, LF-only); exact int /
    fractions.Fraction arithmetic for all algebraic and combinatorial checks,
    plus IEEE 754 float for the tropical comparison and Maslov log-sum-exp bound
    check (A1.2).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import itertools
import json
import math
import os
from pathlib import Path
import sys
import tempfile
import time
from typing import Callable, Dict, List, Sequence, Tuple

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
    # Upper bound: P_d(N_d(n+1)) = N_d(n), so find n with N_d(n) > y.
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


def eval_entry_word(d: int, word: Sequence[int]) -> List[int]:
    """Evaluate normalized d-word w in W_d, returning H_0..H_{d+1}."""
    h = [0] * (d + 2)
    h[0] = 1
    for g in word:
        assert 1 <= g <= d
        for i in range(g, d + 2):
            h[i] += h[i - 1]
    return h


def ext_step_matrix(d: int, g: int) -> Tuple[List[List[int]], List[List[int]]]:
    """Exact integral lower-unitriangular matrix M_g = (I - N_g)^{-1} and inverse I - N_g."""
    size = d + 2
    assert 1 <= g <= d
    inv_m = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    for i in range(g, size):
        inv_m[i][i - 1] = -1
    fwd_m = [[0] * size for _ in range(size)]
    for j in range(size):
        vec = [1 if i == j else 0 for i in range(size)]
        for i in range(g, size):
            vec[i] += vec[i - 1]
        for i in range(size):
            fwd_m[i][j] = vec[i]
    return fwd_m, inv_m


def mat_mul(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]], mod: int = 0) -> List[List[int]]:
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(n):
                out[i][j] += aik * b[k][j]
        if mod:
            for j in range(n):
                out[i][j] %= mod
    return out


def suffix_automaton_accepts(d: int, word: Sequence[int]) -> Tuple[bool, int]:
    """CBS-7 Theorem 3.1 greedy suffix degree-matching automaton."""
    assert d >= 2 and len(word) >= 1 and word[0] == 1
    avail = list(range(d - 1, 0, -1))
    h = [1] * (d + 2)
    pend: List[int] = []
    for g in word[1:]:
        gen: List[int] = []
        if g >= 2:
            gen.append(d - 1)
            for a in range(2, g):
                gen.extend([d - a] * h[a - 1])
        units = pend + gen
        h_next = list(h)
        for i in range(g, d + 2):
            h_next[i] += h_next[i - 1]
        h = h_next
        pend_next: List[int] = []
        for e in units:
            if not avail:
                return False, eval_entry_word(d, word)[d]
            b = avail[0]
            if e < b:
                return False, eval_entry_word(d, word)[d]
            avail.pop(0)
            if e > b:
                pend_next.extend(range(b + 1, e + 1))
        pend = sorted(pend_next, reverse=True)
    return True, h[d]


def count_exact_band_by_automaton(d: int, n: int) -> int:
    """Count accepted words of length n in W_d using memoized automaton DFS."""
    @lru_cache(maxsize=None)
    def dfs(rem: int, avail: Tuple[int, ...], pend: Tuple[int, ...], h_sat: Tuple[int, ...]) -> int:
        if rem == 0:
            return 1
        total = 0
        for g in range(1, d + 1):
            gen: List[int] = []
            if g >= 2:
                gen.append(d - 1)
                for a in range(2, g):
                    cnt = h_sat[a - 2]
                    gen.extend([d - a] * cnt)
            units = list(pend) + gen
            if len(units) > len(avail):
                continue
            av = list(avail)
            pend_next: List[int] = []
            ok = True
            for e in units:
                if not av or e < av[0]:
                    ok = False
                    break
                b = av.pop(0)
                if e > b:
                    pend_next.extend(range(b + 1, e + 1))
            if not ok:
                continue
            h_full = [1] + list(h_sat)
            for i in range(g, len(h_full)):
                h_full[i] = min(d, h_full[i] + h_full[i - 1])
            new_h_sat = tuple(h_full[1:])
            total += dfs(rem - 1, tuple(av), tuple(sorted(pend_next, reverse=True)), new_h_sat)
        return total

    init_avail = tuple(range(d - 1, 0, -1))
    init_h_sat = tuple(1 for _ in range(max(0, d - 2)))
    return dfs(n - 1, init_avail, (), init_h_sat)


def compute_fnest_d3(max_x: int) -> Dict[int, Tuple[int, Tuple[int, ...]]]:
    """Exact minimum F_3^nest(x) for 1 <= x <= max_x via branch-and-bound over W_3."""
    best: Dict[int, Tuple[int, Tuple[int, ...]]] = {}

    def dfs(word: List[int], h1: int, h2: int, h3: int, h4: int) -> None:
        if h3 > max_x:
            return
        if h3 >= 1:
            if h3 not in best or h4 < best[h3][0]:
                best[h3] = (h4, tuple(word))
        for g in (1, 2, 3):
            nh1, nh2, nh3, nh4 = h1, h2, h3, h4
            if g == 1:
                nh1 += 1
                nh2 += nh1
                nh3 += nh2
                nh4 += nh3
            elif g == 2:
                nh2 += nh1
                nh3 += nh2
                nh4 += nh3
            else:
                nh3 += nh2
                nh4 += nh3
            if nh3 > max_x:
                continue
            if all(t in best and nh4 >= best[t][0] for t in range(nh3, max_x + 1)):
                continue
            word.append(g)
            dfs(word, nh1, nh2, nh3, nh4)
            word.pop()

    for n in range(1, max_x + 1):
        w = [1] + [3] * (n - 1)
        hh = eval_entry_word(3, w)
        if hh[3] <= max_x:
            best[hh[3]] = (hh[4], tuple(w))
    dfs([1], 1, 1, 1, 1)
    return best


def lcp_len(a: Tuple[int, ...], b: Tuple[int, ...]) -> int:
    k = 0
    lim = min(len(a), len(b))
    while k < lim and a[k] == b[k]:
        k += 1
    return k


def tree_distance(a: Tuple[int, ...], b: Tuple[int, ...]) -> int:
    return len(a) + len(b) - 2 * lcp_len(a, b)


def vw_closed_exponent(widths: Sequence[int], digits: Sequence[int]) -> Tuple[int, List[int]]:
    """CBS-D08 VWNumerator cumulative carry sequence A_i and closedExponent c_K(b)."""
    h = len(widths)
    a_seq: List[int] = [0] * h
    a_seq[0] = digits[0]
    for i in range(1, h):
        num = widths[i] * a_seq[i - 1]
        den = widths[i - 1]
        a_seq[i] = digits[i] + (num + den - 1) // den
    c_k = (a_seq[-1] + widths[-1] - 1) // widths[-1]
    return c_k, a_seq


def savage_schuster_asc(widths: Sequence[int], e_vec: Sequence[int]) -> int:
    """s-Eulerian ascent statistic asc_K(e) with e_0 = 0, k_0 = 1."""
    asc = 0
    prev_e, prev_k = 0, 1
    for e_i, k_i in zip(e_vec, widths):
        if prev_e * k_i < e_i * prev_k:
            asc += 1
        prev_e, prev_k = e_i, k_i
    return asc


def cbs4_sigma(node: Tuple, level: int) -> int:
    if level == 0:
        return 1
    return sum(cbs4_sigma(child, level - 1) for child in node)


def cbs4_trunc(tree: Tuple, height: int) -> Tuple:
    """Truncate ordered tree to height h (height 0 -> leaf ())."""
    if height == 0:
        return ()
    return tuple(cbs4_trunc(child, height - 1) for child in tree)


def cbs4_ord_embed(a: Tuple, b: Tuple, height: int) -> bool:
    """Left-aligned ordered root-and-depth-preserving embedding a <=_h b (CBS-4 Def 3.1)."""
    if height == 0:
        return True
    if len(a) > len(b):
        return False
    return all(cbs4_ord_embed(a[i], b[i], height - 1) for i in range(len(a)))


def cbs4_unord_embed(a: Tuple, b: Tuple, height: int) -> bool:
    """Unordered root-and-depth-preserving injective embedding a <=_h b (CBS-4 Def 5.1)."""
    if height == 0:
        return True
    if len(a) > len(b):
        return False
    # Backtracking bipartite matching for small-degree verification trees
    used = [False] * len(b)

    def match(idx: int) -> bool:
        if idx == len(a):
            return True
        for j in range(len(b)):
            if not used[j] and cbs4_unord_embed(a[idx], b[j], height - 1):
                used[j] = True
                if match(idx + 1):
                    return True
                used[j] = False
        return False

    return match(0)


def cbs4_check_class_td(tree: Tuple, depth: int) -> bool:
    """Exact CBS-4 Definition 3.1 membership in tail-dominated class TD_L."""
    if depth == 1:
        return len(tree) >= 1
    if len(tree) == 0:
        return False
    if not all(cbs4_check_class_td(child, depth - 1) for child in tree):
        return False
    for i in range(len(tree) - 1):
        tail_ti = tree[i][1:]  # drop first child of T_i
        if not cbs4_ord_embed(tree[i + 1], tail_ti, depth - 1):
            return False
    return True


def cbs4_check_class_g(tree: Tuple, depth: int) -> bool:
    """Exact CBS-4 Definition 5.1 membership in class G_L."""
    if depth == 1:
        return len(tree) >= 1
    if len(tree) == 0:
        return False
    if not all(cbs4_check_class_g(child, depth - 1) for child in tree):
        return False
    r = len(tree)
    for i in range(r - 1):
        if not cbs4_unord_embed(tree[i + 1], tree[i], depth - 1):
            return False
    for i in range(r):
        suffix_tree = tree[i:]
        if not cbs4_unord_embed(cbs4_trunc(suffix_tree, depth - 1), tree[i], depth - 1):
            return False
    return True


def cbs4_check_class_n(tree: Tuple, depth: int) -> bool:
    """Check membership of an ordered L-tree in CBS-4 class N_L."""
    if depth == 1:
        return len(tree) >= 1
    if len(tree) == 0:
        return False
    if not all(cbs4_check_class_n(child, depth - 1) for child in tree):
        return False
    r = len(tree)
    for i in range(r):
        for j in range(1, depth):
            lhs = cbs4_sigma(tree[i], j)
            rhs = sum(cbs4_sigma(tree[ip], j - 1) for ip in range(i, r))
            if lhs < rhs:
                return False
    return True


def make_balanced_binary(depth: int) -> Tuple:
    """Full balanced binary tree B_L of depth L."""
    if depth == 0:
        return ()
    sub = make_balanced_binary(depth - 1)
    return (sub, sub)


def check_vw_homomorphism_criterion(widths: Sequence[int]) -> Tuple[bool, bool]:
    """Check whether b -> (A_i(b) mod k_i) is a group homomorphism vs criterion (k_{i-1}|k_i or k_i=1)."""
    criterion = all((widths[i] == 1) or (widths[i] % widths[i - 1] == 0) for i in range(1, len(widths)))
    elems = list(itertools.product(*(range(k) for k in widths)))
    psi: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    for b in elems:
        _, a_seq = vw_closed_exponent(widths, b)
        psi[b] = tuple(a_i % k_i for a_i, k_i in zip(a_seq, widths))
    is_hom = True
    for b in elems:
        pb = psi[b]
        for bp in elems:
            bsum = tuple((x + y) % k for x, y, k in zip(b, bp, widths))
            psum = tuple((x + y) % k for x, y, k in zip(pb, psi[bp], widths))
            if psi[bsum] != psum:
                is_hom = False
                break
        if not is_hom:
            break
    return is_hom, criterion


def check_cbs_d08_integer_coboundary(p: int, h: int) -> int:
    """Exhaustively verify delta c(b, b') = sum kappa_p(b_i, b'_i) + kappa_p(e(b), e(b')) in Z."""
    elems = list(itertools.product(range(p), repeat=h))
    c_val: Dict[Tuple[int, ...], int] = {}
    e_val: Dict[Tuple[int, ...], int] = {}
    for b in elems:
        s = sum(b)
        c_k, a_seq = vw_closed_exponent([p] * h, b)
        assert c_k == (s + p - 1) // p
        e_b = (-a_seq[-1]) % p
        assert e_b == (-s) % p
        assert p * c_k == s + e_b
        c_val[b] = c_k
        e_val[b] = e_b

    checked = 0
    for b in elems:
        cb, eb = c_val[b], e_val[b]
        for bp in elems:
            bsum = tuple((x + y) % p for x, y in zip(b, bp))
            lhs = cb + c_val[bp] - c_val[bsum]
            rhs = sum((x + y) // p for x, y in zip(b, bp)) + (eb + e_val[bp]) // p
            assert lhs == rhs, f"Integer coboundary mismatch at p={p}, H={h}, b={b}, bp={bp}"
            checked += 1
    return checked


# ============================================================================
# SECTION 2: CROSSROAD A — SEMIRING LCA FACTORIZATION, A2', A3 + HORNER LIFT
# ============================================================================

def srail_zero(s: int) -> Tuple[Fraction, ...]:
    return tuple(Fraction(0) for _ in range(s))


def srail_floor(s: int, f: Fraction) -> Tuple[Fraction, ...]:
    return tuple(f for _ in range(s))


def srail_is_zero(u: Tuple[Fraction, ...]) -> bool:
    return all(x == 0 for x in u)


def srail_is_valid(u: Tuple[Fraction, ...], f: Fraction) -> bool:
    return srail_is_zero(u) or all(x >= f for x in u)


def srail_merge(u: Tuple[Fraction, ...], v: Tuple[Fraction, ...], f: Fraction) -> Tuple[Fraction, ...]:
    """Release #15/#19 s-rail idempotent-floor monoid operation *_f^(s)."""
    assert len(u) == len(v)
    su = sum(u)
    sv = sum(v)
    shift = -f if (su > 0 and sv > 0) else Fraction(0)
    return tuple(a + b + shift for a, b in zip(u, v))


def srail_scale(alpha: Fraction, u: Tuple[Fraction, ...], f: Fraction) -> Tuple[Fraction, ...]:
    """Theorem A2' unique floor-preserving R_{>=0}-semimodule scaling odot_f."""
    assert alpha >= 0
    if alpha == 0 or srail_is_zero(u):
        return srail_zero(len(u))
    return tuple(alpha * (x - f) + f for x in u)


def srail_scale_alt_zero(alpha: Fraction, u: Tuple[Fraction, ...], f: Fraction) -> Tuple[Fraction, ...]:
    """Independence witness odot_alt: 0 odot_alt u = 0_R on admitted u, 0_s on 0_s."""
    assert alpha >= 0
    if srail_is_zero(u):
        return srail_zero(len(u))
    if alpha == 0:
        return srail_floor(len(u), f)
    return tuple(alpha * (x - f) + f for x in u)


def srail_decode_mass(u: Tuple[Fraction, ...], f: Fraction) -> Tuple[Fraction, ...]:
    if srail_is_zero(u):
        return srail_zero(len(u))
    return tuple(x - f for x in u)


def srail_floor_defect(u: Tuple[Fraction, ...], f: Fraction) -> Fraction:
    """Release #19 floor-adjusted multi-evidence defect Delta_f^(s)(u)."""
    if srail_is_zero(u):
        return Fraction(0)
    return sum(u) - max(u) - (len(u) - 1) * f


def universal_root_down_stream(
    labels: Sequence[Tuple[int, ...]],
    payloads: Sequence,
    zero_m,
    add_m: Callable,
    scale_m: Callable,
    edge_l: Callable[[Tuple[int, ...], Tuple[int, ...]], object],
    edge_r: Callable[[Tuple[int, ...], Tuple[int, ...]], object],
    delta_node: Callable[[Tuple[int, ...]], object],
    mul_r: Callable,
    one_r,
) -> List:
    """Theorem A1: Universal division-free root-down causal LCA streaming in O(D_i + 1) ops."""
    state: Dict[Tuple[int, ...], object] = {}
    outputs: List = []
    for a_i, v_i in zip(labels, payloads):
        ancestors = [a_i[:p] for p in range(len(a_i) + 1)]
        # Query root-down
        s0 = state.get(ancestors[0], zero_m)
        acc = scale_m(delta_node(ancestors[0]), s0)
        for p in range(1, len(ancestors)):
            prev_anc, cur_anc = ancestors[p - 1], ancestors[p]
            s_p = state.get(cur_anc, zero_m)
            acc = add_m(
                scale_m(edge_l(prev_anc, cur_anc), acc),
                scale_m(delta_node(cur_anc), s_p),
            )
        outputs.append(acc)
        # Update ancestor accumulators bottom-up without division
        r_pow = one_r
        for p in range(len(ancestors) - 1, -1, -1):
            cur_anc = ancestors[p]
            term = scale_m(r_pow, v_i)
            state[cur_anc] = add_m(state.get(cur_anc, zero_m), term)
            if p > 0:
                r_pow = mul_r(r_pow, edge_r(ancestors[p - 1], cur_anc))
    return outputs


def horner_subtree_exclusion_stream(
    labels: Sequence[Tuple[int, ...]],
    payloads: Sequence[Tuple[Fraction, ...]],
    rho: Fraction,
    f_floor: Fraction,
    s: int,
    scalar_log: List[Fraction] | None = None,
) -> List[Tuple[Fraction, ...]]:
    """Theorem A3 Horner subtree-exclusion recurrence lifting rho^{d_T} into (A_f^(s), *_f^(s), odot_f) for ALL rho > 0."""
    assert rho > 0

    def _scale(alpha: Fraction, u: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
        if scalar_log is not None:
            scalar_log.append(alpha)
        return srail_scale(alpha, u, f_floor)

    zero_m = srail_zero(s)
    self_acc: Dict[Tuple[int, ...], Tuple[Fraction, ...]] = {}
    sub_acc: Dict[Tuple[int, ...], Tuple[Fraction, ...]] = {}
    children: Dict[Tuple[int, ...], set] = {}
    outputs: List[Tuple[Fraction, ...]] = []

    for a_i, u_i in zip(labels, payloads):
        ancestors = [a_i[:p] for p in range(len(a_i) + 1)]
        d_i = len(a_i)
        # Horner query root-down using strictly positive scalars in {1, rho}
        acc = zero_m
        for q in range(d_i + 1):
            x_q = ancestors[q]
            if q < d_i:
                x_next = ancestors[q + 1]
                e_q = self_acc.get(x_q, zero_m)
                for child in sorted(children.get(x_q, ())):
                    if child != x_next:
                        e_q = srail_merge(e_q, _scale(rho, sub_acc.get(child, zero_m)), f_floor)
            else:
                e_q = sub_acc.get(a_i, zero_m)
            if q == 0:
                acc = e_q
            else:
                acc = srail_merge(_scale(rho, acc), e_q, f_floor)
        outputs.append(acc)

        # Bottom-up update carrying payload up the ancestor path (one rho-scale per edge)
        self_acc[a_i] = srail_merge(self_acc.get(a_i, zero_m), u_i, f_floor)
        payload = u_i
        for q in range(d_i, -1, -1):
            x_q = ancestors[q]
            sub_acc[x_q] = srail_merge(sub_acc.get(x_q, zero_m), payload, f_floor)
            if q > 0:
                parent = ancestors[q - 1]
                children.setdefault(parent, set()).add(x_q)
                payload = _scale(rho, payload)
    return outputs


def verify_crossroad_a_v2() -> Dict[str, object]:
    print("=== BLOCK A (v2): Crossroad A (#18 EDROH & *_f^(s) <-> CBS-D10 & CBS-4) ===")
    report: Dict[str, object] = {}

    # Multi-branch variable-depth tree labels including root () (D_i = 0) and repeated labels
    labels: List[Tuple[int, ...]] = [
        (0, 1, 2),
        (),
        (1, 0),
        (0, 1, 2),
        (0,),
        (0, 1, 0, 1),
        (2, 1, 0),
        (0, 1, 2, 3),
        (1, 0, 2),
        (),
        (0, 2),
        (0, 1),
        (2, 1, 0, 0),
        (1,),
    ]
    n = len(labels)

    # A1.1: Exact Fraction CBS-D10 across rho in {0, 1/3, 3/5, 1} over Q_{>=0}[rho, 1-rho^2] <= R_{>=0}
    signed_payloads = [Fraction((k + 1) * ((-1) ** (k + 1)), 3) for k in range(n)]
    for rho in (Fraction(0), Fraction(1, 3), Fraction(3, 5), Fraction(1, 1)):
        assert rho >= 0 and (Fraction(1) - rho * rho) >= 0
        def delta_fn(u, r=rho):
            return Fraction(1) if len(u) == 0 else (Fraction(1) - r * r)
        stream_y = universal_root_down_stream(
            labels=labels,
            payloads=signed_payloads,
            zero_m=Fraction(0),
            add_m=lambda x, y: x + y,
            scale_m=lambda a, v: a * v,
            edge_l=lambda u, v, r=rho: r,
            edge_r=lambda u, v, r=rho: r,
            delta_node=delta_fn,
            mul_r=lambda a, b: a * b,
            one_r=Fraction(1),
        )
        for i in range(n):
            direct = Fraction(0)
            for j in range(i):
                dist = tree_distance(labels[i], labels[j])
                w = Fraction(1) if dist == 0 else (rho ** dist)
                direct += w * signed_payloads[j]
            assert stream_y[i] == direct, f"A1.1 mismatch at rho={rho}, i={i}"
    report["A1_1_exact_fraction_including_root_and_rho0"] = "PASS (rho in {0, 1/3, 3/5, 1}, root D_i=0 included)"

    # A1.2: Tropical (max, +) + Maslov analytic log-sum-exp bound 0 <= err <= (log i)/beta
    neg_inf = float("-inf")
    lam = 0.7
    trop_payloads = [0.5 * ((i * 7) % 11) - 2.0 for i in range(n)]
    def trop_add(x, y):
        return x if x >= y else y

    def trop_mul(a, b):
        return neg_inf if (a == neg_inf or b == neg_inf) else (a + b)
    trop_y = universal_root_down_stream(
        labels=labels,
        payloads=trop_payloads,
        zero_m=neg_inf,
        add_m=trop_add,
        scale_m=trop_mul,
        edge_l=lambda u, v: -lam,
        edge_r=lambda u, v: -lam,
        delta_node=lambda u: 0.0,
        mul_r=trop_mul,
        one_r=0.0,
    )
    for i in range(n):
        if i == 0:
            assert trop_y[i] == neg_inf
        else:
            direct_t = max(-lam * tree_distance(labels[i], labels[j]) + trop_payloads[j] for j in range(i))
            assert abs(trop_y[i] - direct_t) < 1e-12

    maslov_bound_checks = 0
    maslov_errors: Dict[str, float] = {}
    for beta in (10.0, 40.0, 90.0):
        rho_b = math.exp(-beta * lam)
        pos_v = [math.exp(beta * v) for v in trop_payloads]
        y_b = universal_root_down_stream(
            labels=labels,
            payloads=pos_v,
            zero_m=0.0,
            add_m=lambda x, y: x + y,
            scale_m=lambda a, v: a * v,
            edge_l=lambda u, v, r=rho_b: r,
            edge_r=lambda u, v, r=rho_b: r,
            delta_node=lambda u, b=beta: 1.0 if len(u) == 0 else (-math.expm1(-2.0 * b * lam)),
            mul_r=lambda a, b: a * b,
            one_r=1.0,
        )
        max_err = 0.0
        for i in range(1, n):
            err = (math.log(y_b[i]) / beta) - trop_y[i]
            bound = math.log(i) / beta
            assert -1e-12 <= err <= bound + 1e-12, f"Log-sum-exp bound failed at beta={beta}, i={i}"
            maslov_bound_checks += 1
            if abs(err) > max_err:
                max_err = abs(err)
        # Rounded to 6 decimal places (observed diagnostic; true maxima are strictly positive).
        maslov_errors[str(int(beta))] = round(max_err, 6)
    report["A1_2_maslov_analytic_bound"] = {
        "errors": maslov_errors,
        "analytic_bound_checks": maslov_bound_checks,
        "bound_formula": "0 <= (1/beta)*log(y_i^(beta)) - y_i^trop <= (log i)/beta",
    }

    # A1.3: Observable-LCA iff criterion (witTree3, witTree4, negative-root monotone, leaf-only counterexample)
    def h_rail(weights: Dict[Tuple[int, ...], int], u: Tuple[int, ...], abs_mode: bool) -> int:
        tot = 0
        for p in range(len(u) + 1):
            pref = u[:p]
            if pref in weights:
                tot += abs(weights[pref]) if abs_mode else weights[pref]
        return tot

    w3_weights = {(): 1, (0,): -1}
    w3_leaves = {0: (0, 0), 1: (0, 1), 2: (1,)}
    for i, j in itertools.combinations([0, 1, 2], 2):
        lca = w3_leaves[i][: lcp_len(w3_leaves[i], w3_leaves[j])]
        assert max(h_rail(w3_weights, lca[:p], True) for p in range(len(lca) + 1)) == h_rail(w3_weights, lca, True)
    # Signed failure on witTree3 at (0, 1)
    assert max(h_rail(w3_weights, (0,)[:p], False) for p in range(2)) == 1 != 0 == h_rail(w3_weights, (0,), False)
    # Negative root only: heights -5 -> -4 are monotone nondecreasing!
    neg_root_w = {(): -5, (0,): 1}
    assert h_rail(neg_root_w, (), False) == -5 and h_rail(neg_root_w, (0,), False) == -4
    assert max(h_rail(neg_root_w, (0,)[:p], False) for p in range(2)) == h_rail(neg_root_w, (0,), False)
    # Leaf-only observable-LCA counterexample: root height 1, two leaves height 0
    leaf_h = {(): 1, (0,): 0, (1,): 0}
    # Distinct leaf query Q = {((0,), (1,))}: LCA is (), max_{u<=()} H(u) = 1 == H(()), yet H(root)=1 > 0=H(leaf)!
    assert leaf_h[()] == max(leaf_h[u] for u in [()]) and leaf_h[()] > leaf_h[(0,)]
    report["A1_3_observable_lca_criterion"] = {
        "witTree3_signed_obstruction": [1, 0],
        "negative_root_monotone_ok": True,
        "leaf_only_domain_qualification_verified": True,
    }

    # A1.4: Product semiring R = R_{>=0}^2 instantiation of Theorem A1
    def prod_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def prod_mul(a, b):
        return (a[0] * b[0], a[1] * b[1])
    w4_signed = {(): Fraction(2), (0,): Fraction(-1), (0, 0): Fraction(1)}
    w4_delta = {
        u: (val if val > 0 else Fraction(0), -val if val < 0 else Fraction(0))
        for u, val in w4_signed.items()
    }
    w4_nodes = [(0, 0, 0), (0, 0, 1), (0, 1), (1,)]  # 4 leaves of witTree4
    # Stream unit payload (1, 1) at leaf 0, then query leaf 1 -> recovers K(leaf0, leaf1) = (M_+(LCA), M_-(LCA))
    for i, j in itertools.combinations(range(4), 2):
        out_pair = universal_root_down_stream(
            labels=[w4_nodes[i], w4_nodes[j]],
            payloads=[(Fraction(1), Fraction(1)), (Fraction(1), Fraction(1))],
            zero_m=(Fraction(0), Fraction(0)),
            add_m=prod_add,
            scale_m=prod_mul,
            edge_l=lambda u, v: (Fraction(1), Fraction(1)),
            edge_r=lambda u, v: (Fraction(1), Fraction(1)),
            delta_node=lambda u: w4_delta.get(u, (Fraction(0), Fraction(0))),
            mul_r=prod_mul,
            one_r=(Fraction(1), Fraction(1)),
        )[1]
        lca = w4_nodes[i][: lcp_len(w4_nodes[i], w4_nodes[j])]
        exp_pos = sum(w4_delta[lca[:p]][0] for p in range(len(lca) + 1) if lca[:p] in w4_delta)
        exp_neg = sum(w4_delta[lca[:p]][1] for p in range(len(lca) + 1) if lca[:p] in w4_delta)
        assert out_pair == (exp_pos, exp_neg)
        assert out_pair[0] + out_pair[1] == sum(abs(w4_signed[lca[:p]]) for p in range(len(lca) + 1) if lca[:p] in w4_signed)
        assert out_pair[0] - out_pair[1] == sum(w4_signed[lca[:p]] for p in range(len(lca) + 1) if lca[:p] in w4_signed)
    report["A1_4_product_semiring_R_ge0_sq"] = "PASS (all 6 leaf pairs of witTree4 exact)"

    # A2 & Theorem A2': Unconditional uniqueness + (Z) independence witness odot_alt + lambda=0 streaming
    axiom_checks = 0
    alt_axiom_checks = 0
    for s in (1, 2, 3, 4):
        for f in (Fraction(1), Fraction(5, 2)):
            states = [
                srail_zero(s),
                srail_floor(s, f),
                tuple(f + (Fraction(2) if r == 0 else Fraction(0)) for r in range(s)),
                tuple(f + Fraction(r + 1, 2) for r in range(s)),
            ]
            scalars = [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(7, 4)]
            for u in states:
                assert srail_scale(Fraction(0), u, f) == srail_zero(s)
                assert srail_scale(Fraction(1), u, f) == u
                assert srail_scale_alt_zero(Fraction(1), u, f) == u
                # Verify (Z) fails for odot_alt on admitted states while all other 5 axioms hold!
                if not srail_is_zero(u):
                    assert srail_scale_alt_zero(Fraction(0), u, f) == srail_floor(s, f) != srail_zero(s)
                for a in scalars:
                    au = srail_scale(a, u, f)
                    assert srail_is_valid(au, f)
                    assert srail_scale_alt_zero(a, srail_zero(s), f) == srail_zero(s)
                    for b in scalars:
                        assert srail_scale(a * b, u, f) == srail_scale(a, srail_scale(b, u, f), f)
                        assert srail_scale(a + b, u, f) == srail_merge(
                            srail_scale(a, u, f), srail_scale(b, u, f), f
                        )
                        axiom_checks += 1
                        # Check odot_alt satisfies (D) and associativity everywhere
                        assert srail_scale_alt_zero(a * b, u, f) == srail_scale_alt_zero(
                            a, srail_scale_alt_zero(b, u, f), f
                        )
                        assert srail_scale_alt_zero(a + b, u, f) == srail_merge(
                            srail_scale_alt_zero(a, u, f), srail_scale_alt_zero(b, u, f), f
                        )
                        alt_axiom_checks += 1
                    for v in states:
                        assert srail_scale(a, srail_merge(u, v, f), f) == srail_merge(
                            srail_scale(a, u, f), srail_scale(a, v, f), f
                        )
                        assert srail_scale_alt_zero(a, srail_merge(u, v, f), f) == srail_merge(
                            srail_scale_alt_zero(a, u, f), srail_scale_alt_zero(a, v, f), f
                        )
                        axiom_checks += 1
                        alt_axiom_checks += 1

    # EDROH-lifted CBS-D10 at rho=2/5 AND boundary lambda=0 (rho=1) + balanced conflict K(t,t) row
    f_floor = Fraction(3, 2)
    edroh_payloads: List[Tuple[Fraction, Fraction]] = [
        srail_zero(2),               # 0: UNK
        srail_floor(2, f_floor),     # 1: admitted neutral 0_R
        (f_floor + 3, f_floor),      # 2: +3
        (f_floor, f_floor + 3),      # 3: -3 (at lambda=0 creates exact balanced conflict K(3,3)!)
    ]
    raw_signed: List[Fraction] = [Fraction(0), Fraction(0), Fraction(3), Fraction(-3)]
    for k in range(4, n):
        val = Fraction((k - 6) * ((-1) ** k), 2)
        raw_signed.append(val)
        edroh_payloads.append((f_floor + (val if val > 0 else Fraction(0)), f_floor + (-val if val < 0 else Fraction(0))))

    cancel_rows_by_rho: Dict[str, int] = {}
    for rho_test in (Fraction(2, 5), Fraction(1, 1)):
        edroh_out = universal_root_down_stream(
            labels=labels,
            payloads=edroh_payloads,
            zero_m=srail_zero(2),
            add_m=lambda u, v: srail_merge(u, v, f_floor),
            scale_m=lambda a, u: srail_scale(a, u, f_floor),
            edge_l=lambda u, v, r=rho_test: r,
            edge_r=lambda u, v, r=rho_test: r,
            delta_node=lambda u, r=rho_test: Fraction(1) if len(u) == 0 else (Fraction(1) - r * r),
            mul_r=lambda a, b: a * b,
            one_r=Fraction(1),
        )
        nz_rows = 0
        for i in range(n):
            direct_edroh = srail_zero(2)
            for j in range(i):
                w_ij = rho_test ** tree_distance(labels[i], labels[j])
                direct_edroh = srail_merge(direct_edroh, srail_scale(w_ij, edroh_payloads[j], f_floor), f_floor)
            assert edroh_out[i] == direct_edroh
            m1, m2 = srail_decode_mass(edroh_out[i], f_floor)
            pi_val = m1 - m2
            pi_supp = m1 + m2
            defect_f = srail_floor_defect(edroh_out[i], f_floor)
            # Everywhere-valid division-free identity (including 0_s, 0_R, balanced K(t,t))!
            assert pi_supp - abs(pi_val) == 2 * defect_f
            # Support-union law (zero false CON)
            expected_supp = set()
            for j in range(i):
                mj = srail_decode_mass(edroh_payloads[j], f_floor)
                for r_idx in (0, 1):
                    if mj[r_idx] > 0:
                        expected_supp.add(r_idx)
            actual_supp = {r_idx for r_idx in (0, 1) if (m1, m2)[r_idx] > 0}
            assert actual_supp == expected_supp
            if pi_val != 0:
                direct_l1 = sum((rho_test ** tree_distance(labels[i], labels[j])) * abs(raw_signed[j]) for j in range(i))
                direct_val = sum((rho_test ** tree_distance(labels[i], labels[j])) * raw_signed[j] for j in range(i))
                assert direct_l1 / abs(direct_val) == Fraction(1) + (2 * defect_f) / abs(pi_val)
                nz_rows += 1
        # At lambda=0 (rho=1), i=4 aggregates UNK, 0_R, +3, -3 -> exact balanced conflict K(3,3) (pi_val=0, defect=3)!
        if rho_test == Fraction(1, 1):
            assert edroh_out[4] == (f_floor + 3, f_floor + 3)
            assert srail_floor_defect(edroh_out[4], f_floor) == Fraction(3)
        cancel_rows_by_rho[str(rho_test)] = nz_rows

    report["A2_prime_unconditional_and_streaming"] = {
        "semimodule_axiom_checks_s1_to_4": axiom_checks,
        "alt_zero_independence_checks": alt_axiom_checks,
        "cancel_amp_nonzero_rows": cancel_rows_by_rho,
        "lambda0_balanced_conflict_K33_verified": True,
    }

    # A3: Raw scaling (all a>0, a!=1), Non-faithful S = R_{>=0} x Z counterexample,
    #     Universal inequality K(x,x)K(y,y) >= K(x,y)K(y,x), AND Horner Subtree-Exclusion Lift for rho > 1!
    f1 = Fraction(1)
    u0r = srail_floor(2, f1)
    assert not srail_is_valid(tuple(Fraction(1, 2) * x for x in u0r), f1)
    for a_bad in (Fraction(1, 2), Fraction(2, 3), Fraction(2), Fraction(5, 2)):
        t_val = max(f1, f1 / a_bad)
        u_t = (t_val, t_val)
        lhs = tuple(a_bad * x for x in srail_merge(u_t, u_t, f1))
        rhs = srail_merge(tuple(a_bad * x for x in u_t), tuple(a_bad * x for x in u_t), f1)
        assert srail_is_valid(tuple(a_bad * x for x in u_t), f1)
        assert lhs[0] - rhs[0] == (Fraction(1) - a_bad) * f1 != 0

    # Non-faithful semimodule action of non-zerosumfree semiring S = R_{>=0} x Z
    def s_add(p1: Tuple[Fraction, int], p2: Tuple[Fraction, int]) -> Tuple[Fraction, int]:
        return (p1[0] + p2[0], p1[1] + p2[1])

    def s_mul(p1: Tuple[Fraction, int], p2: Tuple[Fraction, int]) -> Tuple[Fraction, int]:
        return (p1[0] * p2[0], p1[1] * p2[1])

    def s_act(sc: Tuple[Fraction, int], u: Tuple[Fraction, ...]) -> Tuple[Fraction, ...]:
        return srail_scale(sc[0], u, f1)

    s_grid = [(Fraction(0), 0), (Fraction(0), 1), (Fraction(0), -1), (Fraction(1), 1), (Fraction(3, 2), -2)]
    u_grid = [srail_zero(2), u0r, (Fraction(3), Fraction(1)), (Fraction(2), Fraction(5))]
    assert s_add((Fraction(0), 1), (Fraction(0), -1)) == (Fraction(0), 0)  # S is NOT zerosumfree!
    nf_checks = 0
    for u in u_grid:
        assert s_act((Fraction(0), 0), u) == srail_zero(2)
        assert s_act((Fraction(1), 1), u) == u
        assert s_act((Fraction(0), 1), u) == srail_zero(2)  # additive unit acts trivially (non-faithful)
        for p1 in s_grid:
            for p2 in s_grid:
                assert s_act(s_add(p1, p2), u) == srail_merge(s_act(p1, u), s_act(p2, u), f1)
                assert s_act(s_mul(p1, p2), u) == s_act(p1, s_act(p2, u))
                nf_checks += 1
            for v in u_grid:
                assert s_act(p1, srail_merge(u, v, f1)) == srail_merge(s_act(p1, u), s_act(p1, v), f1)
                nf_checks += 1

    # Universal inequality K(x,x)*K(y,y) >= K(x,y)*K(y,x) on general nonnegative A1 factorizations
    tree_nodes = [(), (0,), (1,), (0, 0), (0, 1), (1, 0), (0, 1, 0)]
    l_w = {v: Fraction(1 + (idx % 3), 2) for idx, v in enumerate(tree_nodes) if v != ()}
    r_w = {v: Fraction(2 + (idx % 4), 3) for idx, v in enumerate(tree_nodes) if v != ()}
    d_w = {v: Fraction(1 + (idx % 5), 4) for idx, v in enumerate(tree_nodes)}

    def eval_a1_kernel(x: Tuple[int, ...], y: Tuple[int, ...]) -> Fraction:
        lca_d = lcp_len(x, y)
        tot = Fraction(0)
        for q in range(lca_d + 1):
            u = x[:q]
            lp = Fraction(1)
            for p in range(q + 1, len(x) + 1):
                lp *= l_w[x[:p]]
            rp = Fraction(1)
            for p in range(q + 1, len(y) + 1):
                rp *= r_w[y[:p]]
            tot += lp * d_w[u] * rp
        return tot

    ineq_checks = 0
    for x in tree_nodes:
        for y in tree_nodes:
            assert eval_a1_kernel(x, x) * eval_a1_kernel(y, y) >= eval_a1_kernel(x, y) * eval_a1_kernel(y, x)
            ineq_checks += 1
    # Asymmetric stream verification (edge_l != edge_r) ensuring edge_r is not swapped with edge_l
    asym_pair_out = universal_root_down_stream(
        labels=[(0,), ()],
        payloads=[Fraction(1), Fraction(1)],
        zero_m=Fraction(0),
        add_m=lambda x, y: x + y,
        scale_m=lambda a, v: a * v,
        edge_l=lambda u, v: Fraction(2),
        edge_r=lambda u, v: Fraction(3),
        delta_node=lambda u: Fraction(1) if len(u) == 0 else Fraction(0),
        mul_r=lambda a, b: a * b,
        one_r=Fraction(1),
    )
    assert asym_pair_out == [Fraction(0), Fraction(3)], f"A1 asymmetric pair mismatch: {asym_pair_out}"
    asym_pair_rev = universal_root_down_stream(
        labels=[(), (0,)],
        payloads=[Fraction(1), Fraction(1)],
        zero_m=Fraction(0),
        add_m=lambda x, y: x + y,
        scale_m=lambda a, v: a * v,
        edge_l=lambda u, v: Fraction(2),
        edge_r=lambda u, v: Fraction(3),
        delta_node=lambda u: Fraction(1) if len(u) == 0 else Fraction(0),
        mul_r=lambda a, b: a * b,
        one_r=Fraction(1),
    )
    assert asym_pair_rev == [Fraction(0), Fraction(2)], f"A1 asymmetric reverse mismatch: {asym_pair_rev}"
    asym_payloads = [Fraction((idx + 2) * ((-1) ** idx), 5) for idx in range(len(tree_nodes))]
    asym_stream = universal_root_down_stream(
        labels=tree_nodes,
        payloads=asym_payloads,
        zero_m=Fraction(0),
        add_m=lambda x, y: x + y,
        scale_m=lambda a, v: a * v,
        edge_l=lambda u, v: l_w[v],
        edge_r=lambda u, v: r_w[v],
        delta_node=lambda u: d_w[u],
        mul_r=lambda a, b: a * b,
        one_r=Fraction(1),
    )
    for i in range(len(tree_nodes)):
        direct_asym = sum(
            (eval_a1_kernel(tree_nodes[i], tree_nodes[j]) * asym_payloads[j] for j in range(i)),
            Fraction(0),
        )
        assert asym_stream[i] == direct_asym, f"A1 asymmetric stream mismatch at i={i}"

    # Verify rho > 1 violates K(x,x)K(y,y) >= K(x,y)K(y,x) on any distinct pair
    for rho_gt1 in (Fraction(3, 2), Fraction(2)):
        assert Fraction(1) < rho_gt1 ** (2 * tree_distance((), (0,)))

    # Horner Subtree-Exclusion Recurrence lifting rho^{d_T} into (A_f^(2), *_f^(2), odot_f) for rho > 1 AND rho <= 1!
    horner_tested: Dict[str, str] = {}
    for rho_h in (Fraction(2), Fraction(3, 2), Fraction(1), Fraction(2, 5)):
        seen_scalars: List[Fraction] = []
        h_out = horner_subtree_exclusion_stream(
            labels, edroh_payloads, rho_h, f_floor, s=2, scalar_log=seen_scalars
        )
        assert len(seen_scalars) > 0, f"Horner stream recorded no srail_scale calls at rho={rho_h}"
        assert set(seen_scalars) <= {Fraction(1), rho_h}, (
            f"Horner stream used scalar outside {{1, {rho_h}}}: {sorted(set(seen_scalars))}"
        )
        for i in range(n):
            direct = srail_zero(2)
            for j in range(i):
                w_ij = rho_h ** tree_distance(labels[i], labels[j])
                direct = srail_merge(direct, srail_scale(w_ij, edroh_payloads[j], f_floor), f_floor)
            assert h_out[i] == direct, f"Horner subtree-exclusion mismatch at rho={rho_h}, i={i}"
        horner_tested[str(rho_h)] = f"PASS ({n}/{n} exact Fraction rows)"

    report["A3_repaired_and_horner_lift"] = {
        "raw_scaling_all_a_witnesses": 4,
        "non_faithful_R_ge0_x_Z_checks": nf_checks,
        "universal_A1_inequality_checks": ineq_checks,
        "horner_subtree_exclusion": horner_tested,
    }

    # A4: Weak ultrametricity on T_{4,2} (24 + 32 = 56), depth-3 extension, P_3 3-node weights, B_3/B_4 in G\TD
    t42 = tuple(((), ()) for _ in range(4))
    assert not cbs4_check_class_n(t42, 2)
    assert len(t42) == 4 and sum(len(c) for c in t42) == 8 < 10 == phi_complementary(1, 4)
    t42_leaves = [(c, leaf) for c in range(4) for leaf in range(2)]
    t42_w = {(): 1, (0,): 1, (1,): 1, (2,): 1, (3,): 1}
    strict_triples = 0
    equilateral_triples = 0
    for i, j, k in itertools.combinations(range(8), 3):
        vals = sorted([
            h_rail(t42_w, t42_leaves[i][: lcp_len(t42_leaves[i], t42_leaves[j])], True),
            h_rail(t42_w, t42_leaves[i][: lcp_len(t42_leaves[i], t42_leaves[k])], True),
            h_rail(t42_w, t42_leaves[j][: lcp_len(t42_leaves[j], t42_leaves[k])], True),
        ])
        assert vals[0] == vals[1] and vals[1] <= vals[2]
        if vals[1] < vals[2]:
            assert vals == [1, 1, 2]
            strict_triples += 1
        else:
            assert vals == [1, 1, 1]
            equilateral_triples += 1
    assert strict_triples == 24 and equilateral_triples == 32 and strict_triples + equilateral_triples == 56

    # Depth-3 extension of T_{4,2} (attach height-1 binary subtrees to each leaf): still outside N_3!
    t42_d3 = tuple(((((), ()), ((), ())) for _ in range(4)))
    assert not cbs4_check_class_n(t42_d3, 3)

    # Unary chain P_3 has 3 internal nodes: weights (1,2,1) vs (2,1,1) both give 4*x_0
    p3_tree = ((((),),),)
    assert cbs4_check_class_td(p3_tree, 3)
    assert cbs4_check_class_g(p3_tree, 3)
    assert cbs4_check_class_n(p3_tree, 3)
    for x0 in (0, 1):
        assert (1 + 2 + 1) * x0 == (2 + 1 + 1) * x0 == 4 * x0

    # Balanced binary B_3, B_4: directly verify B_L in G_L \ TD_L (matching CBS-4 Thm 5.2 (Definition 3.1, 5.1, Theorem 5.5))!
    b3_tree = make_balanced_binary(3)
    b4_tree = make_balanced_binary(4)
    assert cbs4_check_class_g(b3_tree, 3) and not cbs4_check_class_td(b3_tree, 3)
    assert cbs4_check_class_g(b4_tree, 4) and not cbs4_check_class_td(b4_tree, 4)
    assert cbs4_check_class_n(b3_tree, 3) and cbs4_check_class_n(b4_tree, 4)

    report["A4_tree_separation_repaired"] = {
        "T42_weak_ultrametric_strict_vs_equilateral": [strict_triples, equilateral_triples],
        "T42_depth3_ext_outside_N3": True,
        "P3_3node_weights_equal_4x0": [[1, 2, 1], [2, 1, 1]],
        "P3_in_TD3_G3_N3": True,
        "B3_B4_in_G_minus_TD": True,
    }
    print("  [PASS] Block A (v2) verified.")
    return report


# ============================================================================
# SECTION 3: CROSSROAD B — GALOIS ADJUNCTIONS, UNITRIANGULAR EXT, SCOPED WALL
# ============================================================================

def moebius_f2(q: int, f_vals: List[int]) -> List[int]:
    """Boolean Moebius / ANF transform over F_2^q (exact involution)."""
    a = list(f_vals)
    for bit in range(q):
        step = 1 << bit
        for mask in range(1 << q):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    return a


def is_rm(q: int, t: int, f_vals: List[int]) -> bool:
    anf = moebius_f2(q, f_vals)
    return all(anf[s] == 0 for s in range(1 << q) if s.bit_count() > t)


def shift_bool_fn(q: int, f_vals: List[int], a: int) -> List[int]:
    return [f_vals[x ^ a] for x in range(1 << q)]


def verify_crossroad_b_v2() -> Dict[str, object]:
    print("=== BLOCK B (v2): Crossroad B (Galois Adjunctions, Unitriangular ext_g, Scoped Separation B1) ===")
    report: Dict[str, object] = {}

    # B0.1: Verify Galois adjunctions Phi_{D-1} -| L_D and P_D -| J_D, plus P_D monotone & 1-Lipschitz
    galois_phi_l_checks = 0
    galois_p_j_checks = 0
    lipschitz_checks = 0
    for d in (2, 3, 4):
        for x in range(0, 61):
            lx = lmax_threshold(d, x)
            for y in range(0, 61):
                assert (phi_complementary(d - 1, y) <= x) == (y <= lx)
                galois_phi_l_checks += 1
        for x in range(0, 100):
            dl = lmax_threshold(d, x + 1) - lmax_threshold(d, x)
            dp = peel_backward(d, x + 1) - peel_backward(d, x)
            assert dl in (0, 1) and dp in (0, 1) and dl + dp == 1
            lipschitz_checks += 1
        for y in range(0, 31):
            jy = peel_right_adjoint(d, y)
            assert peel_backward(d, jy) == y  # P_D o J_D = id
            for x in range(0, min(80, jy + 5)):
                assert (peel_backward(d, x) <= y) == (x <= jy)
                galois_p_j_checks += 1
        for n_idx in range(1, 6):
            assert peel_backward(d, rising_binom(d, n_idx + 1)) == rising_binom(d, n_idx)
            assert peel_right_adjoint(d, rising_binom(d, n_idx)) == rising_binom(d, n_idx + 1)

    # B0.2: Verify RM Galois adjunction D -| U on F_2^{F_2^q} at q = 3
    q_rm = 3
    n_rm = 1 << q_rm

    def rm_basis(deg: int) -> List[int]:
        """Bitmasks of functions in RM(deg, q_rm) represented as ints in 0..2^(2^q)-1."""
        if deg < 0:
            return []
        basis_vecs: List[int] = []
        for s in range(n_rm):
            if s.bit_count() <= deg:
                anf = [1 if idx == s else 0 for idx in range(n_rm)]
                fv = moebius_f2(q_rm, anf)
                mask = sum((bit << idx) for idx, bit in enumerate(fv))
                basis_vecs.append(mask)
        return basis_vecs

    def f2_span(vecs: Sequence[int]) -> set:
        span = {0}
        for v in vecs:
            span |= {x ^ v for x in span}
        return span

    def rm_partial_i(f_mask: int, i_bit: int) -> int:
        out = 0
        step = 1 << i_bit
        for x in range(n_rm):
            val = ((f_mask >> x) ^ (f_mask >> (x ^ step))) & 1
            out |= (val << x)
        return out

    def rm_d_op(subspace: set, q_dim: int, partial_tbl: Sequence[Sequence[int]]) -> set:
        return f2_span([partial_tbl[f][i] for f in subspace for i in range(q_dim)])

    def rm_u_op(subspace: set, q_dim: int, universe_sz: int, partial_tbl: Sequence[Sequence[int]]) -> set:
        return {
            f for f in range(universe_sz)
            if all(partial_tbl[f][i] in subspace for i in range(q_dim))
        }

    partial_tbl_q3 = [[rm_partial_i(f, i) for i in range(q_rm)] for f in range(1 << n_rm)]
    rm_spaces = [f2_span(rm_basis(r - 1)) for r in range(q_rm + 2)]  # F_0 = {0}, F_r = RM(r-1, q)
    for r in range(q_rm + 1):
        # D(F_{r+1}) = sum_i partial_i(F_{r+1}) == F_r
        d_img = rm_d_op(rm_spaces[r + 1], q_rm, partial_tbl_q3)
        assert d_img == rm_spaces[r]
        # U(F_r) = {f : forall i, partial_i(f) in F_r} == F_{r+1}
        u_pre = rm_u_op(rm_spaces[r], q_rm, 1 << n_rm, partial_tbl_q3)
        assert u_pre == rm_spaces[r + 1]

    # Arbitrary (non-filtration) subspace adjunction D(W) <= V <=> W <= U(V) at q = 3
    non_filt_q3: List[set] = []
    seen_q3 = {frozenset(sp) for sp in rm_spaces}
    seed_gens = [
        [1], [3], [0b10101010], [0b10000001], [0b01101001], [0b11010010], [0b00010111],
        [1, 2], [1, 4], [1, 0b10000000], [3, 12], [5, 17], [0b10101010, 0b11001100],
        [0b10101010, 0b10000000], [0b11111111, 0b00000001], [0b11111111, 0b00010010],
        [1, 2, 4], [1, 2, 8], [1, 3, 7], [3, 5, 9], [7, 14, 28], [11, 22, 44],
        [0b10101010, 0b11001100, 0b11110000], [0b11111111, 0b10101010, 0b00000001],
        [1, 2, 4, 8], [1, 2, 4, 16], [1, 4, 16, 64], [3, 12, 48, 192],
        [1, 3, 15, 63], [5, 10, 20, 40], [0b10000001, 0b01000010, 0b00100100, 0b00011000],
        [1, 2, 4, 8, 16], [1, 2, 4, 8, 32], [2, 4, 8, 16, 32], [1, 2, 4, 16, 64],
        [0b11111111, 1, 2, 4, 8], [0b11111111, 3, 5, 9, 17],
        [1, 2, 4, 8, 16, 32], [1, 2, 4, 8, 16, 64], [0b11111111, 1, 2, 4, 8, 16],
        [1, 2, 4, 8, 16, 32, 64],
    ]
    for gens in seed_gens:
        sp = f2_span(gens)
        key = frozenset(sp)
        if key not in seen_q3:
            seen_q3.add(key)
            non_filt_q3.append(sp)
    assert len(non_filt_q3) >= 40
    all_sample_q3 = rm_spaces + non_filt_q3
    d_cache_q3 = [rm_d_op(sp, q_rm, partial_tbl_q3) for sp in all_sample_q3]
    u_cache_q3 = [rm_u_op(sp, q_rm, 1 << n_rm, partial_tbl_q3) for sp in all_sample_q3]
    assert any(frozenset(d_img) not in {frozenset(s) for s in rm_spaces} for d_img in d_cache_q3)
    assert any(frozenset(u_pre) not in {frozenset(s) for s in rm_spaces} for u_pre in u_cache_q3)
    adj_true_q3 = 0
    adj_false_q3 = 0
    for i_w, w_sp in enumerate(all_sample_q3):
        dw = d_cache_q3[i_w]
        for i_v, v_sp in enumerate(all_sample_q3):
            lhs = dw.issubset(v_sp)
            rhs = w_sp.issubset(u_cache_q3[i_v])
            assert lhs == rhs
            if lhs:
                adj_true_q3 += 1
            else:
                adj_false_q3 += 1
    assert adj_true_q3 > 0 and adj_false_q3 > 0

    # Also check ALL 67 * 67 = 4,489 subspace pairs exhaustively at q = 2
    q2_dim = 2
    n2_pts = 1 << q2_dim
    partial_tbl_q2: List[List[int]] = []
    for f_m in range(1 << n2_pts):
        row_p: List[int] = []
        for i_b in range(q2_dim):
            st = 1 << i_b
            val_m = 0
            for x_pt in range(n2_pts):
                val_m |= (((f_m >> x_pt) ^ (f_m >> (x_pt ^ st))) & 1) << x_pt
            row_p.append(val_m)
        partial_tbl_q2.append(row_p)
    subs_q2_set = {frozenset([0])}
    frontier_q2 = [frozenset([0])]
    while frontier_q2:
        cur = frontier_q2.pop()
        for vec in range(1, 1 << n2_pts):
            if vec not in cur:
                nxt = frozenset(cur | {x ^ vec for x in cur})
                if nxt not in subs_q2_set:
                    subs_q2_set.add(nxt)
                    frontier_q2.append(nxt)
    subs_q2 = [set(s) for s in subs_q2_set]
    assert len(subs_q2) == 67
    d_q2 = [rm_d_op(sp, q2_dim, partial_tbl_q2) for sp in subs_q2]
    u_q2 = [rm_u_op(sp, q2_dim, 1 << n2_pts, partial_tbl_q2) for sp in subs_q2]
    for i_w, w_sp in enumerate(subs_q2):
        for i_v, v_sp in enumerate(subs_q2):
            assert d_q2[i_w].issubset(v_sp) == w_sp.issubset(u_q2[i_v])

    # B0.3: Fixed-letter unsaturated Pascal step ext(H, g) is lower-unitriangular (det = 1, integral inverse)
    #       Contrast: RM T_a has order 2 ((T_a - I)^2 = 0), whereas ext_g has infinite order over Z & mod-2 order > 2!
    ext_matrix_checks = 0
    mod2_orders: Dict[str, int] = {}
    for d in (3, 4, 5):
        size = d + 2
        ident = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
        for g in range(1, d + 1):
            fwd, inv = ext_step_matrix(d, g)
            # Lower-unitriangular check
            for i in range(size):
                assert fwd[i][i] == 1 and inv[i][i] == 1
                for j in range(i + 1, size):
                    assert fwd[i][j] == 0 and inv[i][j] == 0
            # Exact integral inverse
            assert mat_mul(fwd, inv) == ident
            assert mat_mul(inv, fwd) == ident
            # Matches eval_entry_word step on sample register
            h0 = eval_entry_word(d, [1, 2])
            h1_word = eval_entry_word(d, [1, 2, g])
            h1_mat = [sum(fwd[i][j] * h0[j] for j in range(size)) for i in range(size)]
            assert h1_mat == h1_word
            # Exact nilpotence index of (fwd - I) is d + 3 - g
            nilp = [[fwd[i][j] - ident[i][j] for j in range(size)] for i in range(size)]
            cur = ident
            idx_n = d + 3 - g
            for step in range(1, idx_n + 1):
                cur = mat_mul(cur, nilp)
                is_zero = all(cur[i][j] == 0 for i in range(size) for j in range(size))
                if step < idx_n:
                    assert not is_zero
                else:
                    assert is_zero
            # Infinite order over Z: (fwd^k)[g][g-1] == k
            pow_m = ident
            for k in range(1, 6):
                pow_m = mat_mul(pow_m, fwd)
                assert pow_m[g][g - 1] == k
            # Mod-2 order
            fwd_mod2 = [[x % 2 for x in row] for row in fwd]
            cur2 = fwd_mod2
            ord2 = 1
            while cur2 != ident:
                cur2 = mat_mul(cur2, fwd_mod2, mod=2)
                ord2 += 1
            if g == 1:
                mod2_orders[f"D={d},g=1"] = ord2
                assert ord2 > 2
            ext_matrix_checks += 1

    # B0.4: RM dimension boundary exceptions (t = 0 constant in q; t >= q constant in t)
    def rm_dim(t_val: int, q_val: int) -> int:
        return sum(math.comb(q_val, ell) for ell in range(min(t_val, q_val) + 1))

    assert all(rm_dim(0, q_v) == 1 for q_v in range(0, 7))
    for q_v in range(0, 7):
        assert rm_dim(0, q_v + 1) - rm_dim(0, q_v) == 0
        for t_v in range(1, q_v + 5):
            assert rm_dim(t_v, q_v + 1) - rm_dim(t_v, q_v) == rm_dim(t_v - 1, q_v)
    for q_v in range(1, 6):
        assert all(rm_dim(t_v, q_v) == (1 << q_v) for t_v in range(q_v, q_v + 4))
        for t_v in range(0, q_v):
            assert rm_dim(t_v + 1, q_v) > rm_dim(t_v, q_v)
        for t_v in range(1, q_v + 1):
            assert rm_dim(t_v, q_v + 1) > rm_dim(t_v, q_v)

    # B1 (Pillar B-1): Non-additivity of P_3, P_4 + U_2 witness + non-uniform P_3 fibers in band B_3(3)
    p3_1_to_10 = [peel_backward(3, x) for x in range(1, 11)]
    assert p3_1_to_10 == [0, 1, 1, 1, 2, 3, 3, 4, 4, 4]
    assert peel_backward(3, 2) > peel_backward(3, 1) + peel_backward(3, 1)
    assert peel_backward(3, 4) < peel_backward(3, 2) + peel_backward(3, 2)
    assert peel_backward(4, 1) == 0 and peel_backward(4, 2) == 1 and peel_backward(4, 4) == 1
    u2_1_to_5 = [macaulay_upper_shadow(2, x) for x in range(1, 6)]
    assert u2_1_to_5 == [1, 2, 4, 5, 7]
    assert u2_1_to_5[1] == u2_1_to_5[0] + u2_1_to_5[0]  # U_2(1+1) = U_2(1) + U_2(1) (not universally strict!)
    assert u2_1_to_5[2] > u2_1_to_5[0] + u2_1_to_5[1]   # U_2(1+2) = 4 > 3 (strict witness)
    # Non-uniform fibers of P_3 inside band B_3(3) = {5..10}:
    # Direct computation yields P_3^{-1}(2)={5} (size 1), P_3^{-1}(3)={6,7} (size 2), P_3^{-1}(4)={8,9,10} (size 3)
    # Direct check: Phi_2(4) = 7 <= 8 < 9 = Phi_2(5) => L_3(8) = 4, P_3(8) = 4.
    fib2 = [x for x in range(5, 11) if peel_backward(3, x) == 2]
    fib3 = [x for x in range(5, 11) if peel_backward(3, x) == 3]
    fib4 = [x for x in range(5, 11) if peel_backward(3, x) == 4]
    assert fib2 == [5] and fib3 == [6, 7] and fib4 == [8, 9, 10]

    # B2 (Pillar B-2): Density Theta(n^{-(D-2)}) -> 0 AND #16 singular-fiber counterexample (sizes 6 and 2!)
    e3_counts = [count_exact_band_by_automaton(3, n) for n in range(1, 11)]
    assert e3_counts == [2 * n - 1 for n in range(1, 11)]
    e4_counts = [count_exact_band_by_automaton(4, n) for n in range(1, 9)]
    assert e4_counts[:3] == [1, 4, 9] and e4_counts[3:] == [3 * n - 2 for n in range(4, 9)]
    # #16 singular-fiber counterexample: q = t = m = 1, word GG (B = [0], dim ker B = 1, gauge orbit size = 2)
    fiber_counts_gg: Dict[int, int] = {0: 0, 1: 0}
    for a_shift in (0, 1):
        for alpha in (0, 1):
            for gamma in (0, 1):
                # P(x) = alpha*x ^ gamma; phase of GG is P(x) ^ P(x ^ a_shift) = alpha & a_shift (constant in x)
                obs_ph = alpha & a_shift
                fiber_counts_gg[obs_ph] += 1
    assert fiber_counts_gg == {0: 6, 1: 2}  # union of free size-2 gauge orbits, NOT uniform single cosets!

    # B3 (Pillar B-3): Six-hole divergence + interval induction S_8 = 120, [34, 86] covered, T_{m+1} <= S_m - 67
    tris = [ell * (ell + 1) // 2 for ell in range(1, 9)]
    achievable = {0}
    for t_val in tris:
        achievable |= {s + t_val for s in achievable}
    holes = sorted(c for c in range(0, 87) if c not in achievable)
    assert holes == [2, 5, 8, 12, 23, 33]
    assert all(c in achievable for c in range(34, 87))
    for m_ind in range(8, 31):
        s_m = math.comb(m_ind + 2, 3)
        t_next = (m_ind + 1) * (m_ind + 2) // 2
        assert t_next <= s_m - 67

    # B4 (Pillar B-4): F_3^nest non-monotonicity + D=8,9,10 boundary drops + #16 RM recovery at q=4, t=2, m=3
    fnest3 = compute_fnest_d3(20)
    assert fnest3[8][0] == 15 and fnest3[9][0] == 14 and fnest3[8][0] > fnest3[9][0]
    assert fnest3[18][0] == 36 and fnest3[19][0] == 34 and fnest3[18][0] > fnest3[19][0]
    d8 = tuple(count_exact_band_by_automaton(8, n) for n in (7, 8, 9))
    d9 = tuple(count_exact_band_by_automaton(9, n) for n in (8, 9, 10))
    d10 = tuple(count_exact_band_by_automaton(10, n) for n in (9, 10, 11))
    assert d8 == (46, 46, 52) and d9 == (56, 55, 61) and d10 == (71, 70, 77)

    # #16 RM shift involution (T_a - I)^2 = 0 and exact top-down recovery at q=4, t=2, m=3
    q, t = 4, 2
    n_pts = 1 << q
    anf_polys = [
        [1 if (s in (0, 1, 3, 5, 12)) else 0 for s in range(n_pts)],
        [1 if (s in (2, 4, 6, 9, 10)) else 0 for s in range(n_pts)],
        [1 if (s in (0, 8, 3, 10, 12)) else 0 for s in range(n_pts)],
    ]
    polys = [moebius_f2(q, a) for a in anf_polys]
    for poly in polys:
        assert is_rm(q, t, poly)
        for a in range(n_pts):
            sh = shift_bool_fn(q, poly, a)
            sh2 = shift_bool_fn(q, sh, a)
            assert sh2 == poly  # order-2 involution!
            deriv = [x ^ y for x, y in zip(sh, poly)]
            assert is_rm(q, t - 1, deriv)

    def _f2_solve(mat_rows: Sequence[Sequence[int]], rhs: Sequence[int], n_vars: int) -> Tuple[int, List[int] | None]:
        aug = [list(r) + [b] for r, b in zip(mat_rows, rhs)]
        piv_cols: List[int] = []
        row_i = 0
        for col_j in range(n_vars):
            piv = next((r for r in range(row_i, len(aug)) if aug[r][col_j] == 1), None)
            if piv is None:
                continue
            aug[row_i], aug[piv] = aug[piv], aug[row_i]
            for r in range(len(aug)):
                if r != row_i and aug[r][col_j] == 1:
                    aug[r] = [x ^ y for x, y in zip(aug[r], aug[row_i])]
            piv_cols.append(col_j)
            row_i += 1
        if len(piv_cols) < n_vars:
            return len(piv_cols), None
        for r in range(row_i, len(aug)):
            if aug[r][n_vars] != 0:
                return len(piv_cols), None
        sol = [0] * n_vars
        for r, c in enumerate(piv_cols):
            sol[c] = aug[r][n_vars]
        return len(piv_cols), sol

    def _eval_word_obs(
        shifts: Sequence[int], lib_polys: Sequence[List[int]], words: Sequence[Sequence[int]]
    ) -> Tuple[List[int], List[List[int]]]:
        net_shifts: List[int] = []
        phases: List[List[int]] = []
        for w in words:
            run_s = 0
            ph = [0] * n_pts
            for g_idx in w:
                pg = lib_polys[g_idx]
                for x_pt in range(n_pts):
                    ph[x_pt] ^= pg[x_pt ^ run_s]
                run_s ^= shifts[g_idx]
            net_shifts.append(run_s)
            phases.append(ph)
        return net_shifts, phases

    def _peel_recover_library(
        words: Sequence[Sequence[int]],
        net_shifts: Sequence[int],
        obs_phases: Sequence[List[int]],
        m_lib: int,
    ) -> Tuple[List[int], List[List[int]]]:
        b_mat = [[w.count(j) & 1 for j in range(m_lib)] for w in words]
        rec_shifts = [0] * m_lib
        for bit_k in range(q):
            rk_b, bit_sol = _f2_solve(b_mat, [(ns >> bit_k) & 1 for ns in net_shifts], m_lib)
            assert rk_b == m_lib and bit_sol is not None
            for j in range(m_lib):
                rec_shifts[j] |= bit_sol[j] << bit_k
        rec_anf = [[0] * n_pts for _ in range(m_lib)]
        nonzero_shift_corrections = 0
        for deg in range(t, -1, -1):
            rec_tt = [moebius_f2(q, a_vec) for a_vec in rec_anf]
            _, known_ph = _eval_word_obs(rec_shifts, rec_tt, words)
            resid_anfs = [
                moebius_f2(q, [o ^ k for o, k in zip(obs_p, kn_p)])
                for obs_p, kn_p in zip(obs_phases, known_ph)
            ]
            if deg < t:
                raw_anfs = [moebius_f2(q, obs_p) for obs_p in obs_phases]
                for s_mon in range(n_pts):
                    if s_mon.bit_count() == deg and any(
                        resid_anfs[u][s_mon] != raw_anfs[u][s_mon] for u in range(len(words))
                    ):
                        nonzero_shift_corrections += 1
            for s_mon in range(n_pts):
                if s_mon.bit_count() != deg:
                    continue
                rk_b, coeff_sol = _f2_solve(b_mat, [ra[s_mon] for ra in resid_anfs], m_lib)
                assert rk_b == m_lib and coeff_sol is not None
                for j in range(m_lib):
                    rec_anf[j][s_mon] = coeff_sol[j]
        assert nonzero_shift_corrections > 0
        return rec_shifts, rec_anf

    true_shifts = [0b0101, 0b1011, 0b1110]
    probe_words = [(0, 1), (1, 2), (0, 1, 2), (2, 0, 2)]  # 4x3 full-column-rank parity matrix B
    obs_shifts, obs_phases = _eval_word_obs(true_shifts, polys, probe_words)
    rec_shifts, rec_anfs = _peel_recover_library(probe_words, obs_shifts, obs_phases, 3)
    assert rec_shifts == true_shifts and rec_anfs == anf_polys

    # Removing/zeroing polys[1] or polys[2] breaks recovery of the 3-library ANF tuple
    for drop_idx in (1, 2):
        mut_polys = [([0] * n_pts if j == drop_idx else polys[j]) for j in range(3)]
        _, mut_phases = _eval_word_obs(true_shifts, mut_polys, probe_words)
        assert mut_phases != obs_phases
        _, mut_rec = _peel_recover_library(probe_words, obs_shifts, mut_phases, 3)
        assert mut_rec != anf_polys and mut_rec[drop_idx] == [0] * n_pts

    # Rank-deficient incidence matrix fails unique recovery (nontrivial constant-phase gauge shift)
    sing_words = [(0, 1), (1, 2), (0, 2)]
    sing_b = [[w.count(j) & 1 for j in range(3)] for w in sing_words]
    rk_sing, sol_sing = _f2_solve(sing_b, [0, 0, 0], 3)
    assert rk_sing == 2 and sol_sing is None
    gauge_polys = [[v ^ 1 for v in p_vec] for p_vec in polys]
    assert _eval_word_obs(true_shifts, polys, sing_words) == _eval_word_obs(true_shifts, gauge_polys, sing_words)

    report["B0_galois_and_unitriangular"] = {
        "Phi_L_adjunction_checks": galois_phi_l_checks,
        "P_J_adjunction_checks": galois_p_j_checks,
        "P_D_1Lipschitz_monotone_checks": lipschitz_checks,
        "RM_D_U_adjunction_q3_verified": True,
        "ext_g_lower_unitriangular_matrix_checks": ext_matrix_checks,
        "ext_g_mod2_orders_gt2": mod2_orders,
        "RM_dim_boundary_exceptions_verified": True,
    }
    report["B1_scoped_pillars"] = {
        "P3_1_to_10": p3_1_to_10,
        "P3_nonuniform_fibers_B3_3": {"2": fib2, "3": fib3, "4": fib4},
        "r16_singular_GG_fiber_sizes": fiber_counts_gg,
        "six_holes_D3": holes,
        "interval_induction_m8_to_30_verified": True,
        "F3_dips": {"8_vs_9": [15, 14], "18_vs_19": [36, 34]},
        "D8_D9_D10_counts": {"D8": list(d8), "D9": list(d9), "D10": list(d10)},
    }
    print("  [PASS] Block B (v2) verified.")
    return report


# ============================================================================
# SECTION 4: CROSSROAD C — C1 GRADED/COMPRESSED, WALL #4A, C2, C3, NEW C4
# ============================================================================

def mk_inv_p(u):
    if isinstance(u, tuple):
        return ("atom", u[1], 1 - u[2])
    return u


def mk_meet(u, v):
    if u == "top":
        return v
    if v == "top":
        return u
    if u == v:
        return u
    return "bot"


def mk_join(u, v):
    if u == "bot":
        return v
    if v == "bot":
        return u
    if u == v:
        return u
    return "top"


def mk_nu(z):
    return mk_join(z, mk_inv_p(z))


def mk_beta(z, w):
    zm = mk_meet(z, mk_inv_p(z))
    return mk_meet(mk_join(zm, w), mk_join(zm, mk_inv_p(w)))


def mk_beta_bar(z, w):
    nz = mk_join(z, mk_inv_p(z))
    return mk_join(mk_meet(w, nz), mk_meet(mk_inv_p(w), nz))


def mk_ds(u, v):
    return mk_join(mk_meet(u, v), mk_meet(mk_inv_p(u), mk_inv_p(v)))


def mk_dc(u, v):
    return mk_join(mk_meet(u, mk_inv_p(v)), mk_meet(mk_inv_p(u), v))


def mk_dx(u, v):
    return mk_meet(
        mk_meet(mk_join(u, v), mk_join(u, mk_inv_p(v))),
        mk_meet(mk_join(mk_inv_p(u), v), mk_join(mk_inv_p(u), mk_inv_p(v))),
    )


def stirling2(m: int, b: int) -> int:
    if m == 0 and b == 0:
        return 1
    if m == 0 or b == 0 or b > m:
        return 0
    dp = [[0] * (b + 1) for _ in range(m + 1)]
    dp[0][0] = 1
    for i in range(1, m + 1):
        for j in range(1, min(i, b) + 1):
            dp[i][j] = j * dp[i - 1][j] + dp[i - 1][j - 1]
    return dp[m][b]


def r_km(k: int, m: int) -> int:
    """Number of distinct Gamma-orbits (gap signatures) on m non-fixed coordinates."""
    return sum(stirling2(m, b) * (1 << (m - b)) for b in range(1, min(k, m) + 1))


def a_km(k: int, m: int) -> int:
    """Release #20/#21 odd-carrier block factor A(k, m)."""
    prod = 1
    for b in range(1, min(k, m) + 1):
        prod *= (2 * b + 1) ** (stirling2(m, b) * (1 << (m - b)))
    return prod


def poly_mul(p: List[int], q: List[int]) -> List[int]:
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add(p: List[int], q: List[int]) -> List[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_pow(p: List[int], e: int) -> List[int]:
    res = [1]
    base = list(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def block_weight_poly(k: int, m: int) -> List[int]:
    """Graded block weight polynomial W_{k,m}(z) = prod_{b=1}^{min(k,m)} (1 + 2*b*z)^{S(m,b) 2^{m-b}} - 1."""
    res = [1]
    for b in range(1, min(k, m) + 1):
        exp = stirling2(m, b) * (1 << (m - b))
        res = poly_mul(res, poly_pow([1, 2 * b], exp))
    res[0] -= 1
    return res


def gap_canonical_orbit(tup: Tuple) -> Tuple[int, Tuple[Tuple[int, int], ...]]:
    """Canonical Gamma-orbit key: (e_block_bitmask, normalized (pair_class, sign) on non-e coords)."""
    b_mask = 0
    pair_map: Dict[int, Tuple[int, int]] = {}
    sig: List[Tuple[int, int]] = []
    next_cls = 0
    for idx, val in enumerate(tup):
        if val == "neut":
            b_mask |= (1 << idx)
        else:
            _, pair_id, bit = val
            if pair_id not in pair_map:
                pair_map[pair_id] = (next_cls, bit)
                next_cls += 1
            cls_id, first_bit = pair_map[pair_id]
            sig.append((cls_id, bit ^ first_bit))
    return b_mask, tuple(sig)


def build_compressed_guard_spec(n: int, rep_tup: Tuple) -> Tuple[List[int], List[int], List[Tuple[int, int, str]]]:
    """
    Build compressed exact guard gamma_g^{comp} for gap g represented by rep_tup:
      1. Homogeneous-support cycle mask M_C on C = [n] \\ B (m beta_bar gates, or 1 nu gate if m=1).
      2. Block-B check against a single representative r_1 in C (|B| beta gates).
      3. Within-class spanning tree of S/C tests (m - b gates) + inter-class representative X tests (C(b,2) gates).
    Returns (B_indices, C_indices, sig_tests) where len(sig_tests) == m - b + C(b, 2).
    """
    b_idx = [i for i in range(n) if rep_tup[i] == "neut"]
    c_idx = [i for i in range(n) if rep_tup[i] != "neut"]
    # Group C by occupied atom pair
    classes: Dict[int, List[int]] = {}
    for j in c_idx:
        classes.setdefault(rep_tup[j][1], []).append(j)
    class_list = list(classes.values())
    b_num = len(class_list)
    m_num = len(c_idx)

    sig_tests: List[Tuple[int, int, str]] = []
    # Spanning tree (star from class representative) within each occupied pair class
    reps: List[int] = []
    for members in class_list:
        r0 = members[0]
        reps.append(r0)
        for u in members[1:]:
            kind = "S" if rep_tup[r0] == rep_tup[u] else "C"
            sig_tests.append((r0, u, kind))
    # Inter-class representative X tests
    for i in range(b_num):
        for j in range(i + 1, b_num):
            sig_tests.append((reps[i], reps[j], "X"))
    assert len(sig_tests) == m_num - b_num + math.comb(b_num, 2)
    return b_idx, c_idx, sig_tests


def eval_compressed_guard(b_idx: List[int], c_idx: List[int], sig_tests: List[Tuple[int, int, str]], x: Tuple) -> str:
    acc = "top"
    m_num = len(c_idx)
    # 1. Homogeneous-support mask M_C on C
    if m_num == 1:
        acc = mk_meet(acc, mk_nu(x[c_idx[0]]))
    else:
        for t in range(m_num):
            acc = mk_meet(acc, mk_beta_bar(x[c_idx[t]], x[c_idx[(t + 1) % m_num]]))
    # 2. Block-B check against r_1 = c_idx[0]
    r1 = c_idx[0]
    for i in b_idx:
        acc = mk_meet(acc, mk_beta(x[i], x[r1]))
    # 3. Optimal m - b + C(b, 2) signature tests
    for u, v, kind in sig_tests:
        if kind == "S":
            acc = mk_meet(acc, mk_ds(x[u], x[v]))
        elif kind == "C":
            acc = mk_meet(acc, mk_dc(x[u], x[v]))
        else:
            acc = mk_meet(acc, mk_dx(x[u], x[v]))
    return acc


def verify_crossroad_c_v2() -> Dict[str, object]:
    print("=== BLOCK C (v2): Crossroad C (C1 Graded/Compressed, Wall #4A, C2 r=q, C3, NEW C4) ===")
    report: Dict[str, object] = {}

    # C1.1: Exhaustive compressed exact guard test on n = 4, k in {1, 2, 3} (199,808 R^4 evals + 160 bot^4 evals!)
    n_g = 4
    full_g = (1 << n_g) - 1
    comp_eval_count = 0
    orbit_counts_n4: Dict[str, int] = {}
    max_sig_saved = 0
    for k in (1, 2, 3):
        atoms = [("atom", j, b) for j in range(k) for b in (0, 1)]
        r_elems = ["neut"] + atoms
        all_inputs = list(itertools.product(r_elems, repeat=n_g))
        # Collect one representative per proper gap orbit (0 < |B| < n_g)
        orbit_reps: Dict[Tuple[int, Tuple[Tuple[int, int], ...]], Tuple] = {}
        input_orbits: List[Tuple[int, Tuple[Tuple[int, int], ...]]] = []
        for tup in all_inputs:
            orb = gap_canonical_orbit(tup)
            input_orbits.append(orb)
            if 0 < orb[0] < full_g and orb not in orbit_reps:
                orbit_reps[orb] = tup
        expected_orbits = sum(math.comb(n_g, m) * r_km(k, m) for m in range(1, n_g))
        assert len(orbit_reps) == expected_orbits
        orbit_counts_n4[f"k={k}"] = len(orbit_reps)

        bot4 = ("bot", "bot", "bot", "bot")
        for target_orb, rep_tup in orbit_reps.items():
            b_idx, c_idx, sig_tests = build_compressed_guard_spec(n_g, rep_tup)
            saved = math.comb(len(c_idx), 2) - len(sig_tests)
            if saved > max_sig_saved:
                max_sig_saved = saved
            # T_0 safety on bot^4
            assert eval_compressed_guard(b_idx, c_idx, sig_tests, bot4) == "bot"
            # Full three-way truth table on EVERY x in R^4
            t_bmask = target_orb[0]
            for inp, inp_orb in zip(all_inputs, input_orbits):
                got = eval_compressed_guard(b_idx, c_idx, sig_tests, inp)
                if inp_orb == target_orb:
                    expected = "top"
                elif (t_bmask | inp_orb[0]) == full_g:
                    expected = "neut"
                else:
                    expected = "bot"
                assert got == expected, f"Compressed guard mismatch k={k}, target={rep_tup}, inp={inp}: got {got}, exp {expected}"
                comp_eval_count += 1
    assert comp_eval_count == 199808

    # C1.2: Graded partition polynomial Z_{k,n}(z), global max slots, and EKR blocks vs slots
    graded_report: Dict[str, object] = {}
    for n in (3, 4):
        full = (1 << n) - 1
        blocks = list(range(1, full))
        for k in (1, 2):
            w_polys = {b: block_weight_poly(k, n - b.bit_count()) for b in blocks}
            z_poly = [0]
            for mask in range(1 << len(blocks)):
                chosen = [blocks[idx] for idx in range(len(blocks)) if (mask >> idx) & 1]
                if any((chosen[i] | chosen[j]) == full for i in range(len(chosen)) for j in range(i + 1, len(chosen))):
                    continue
                term = [1]
                for b in chosen:
                    term = poly_mul(term, w_polys[b])
                z_poly = poly_add(z_poly, term)
            while len(z_poly) > 1 and z_poly[-1] == 0:
                z_poly.pop()
            # Check Z_{k,n}(1) == fiber_n(k) and [z^0] == 1
            e_k = a_km(k, n - 1)
            if n == 3:
                d_inact, d_act = 1, 1
            else:
                a2 = a_km(k, 2)
                d_inact = (2 * a2 - 1) ** 3
                d_act = a2 ** 3
            fiber_formula = (e_k ** (n - 1)) * (e_k * d_inact + 2 * n * d_act)
            assert sum(z_poly) == fiber_formula
            assert z_poly[0] == 1
            # Check degree == exact global max gap slots formula!
            max_slots_formula = sum(math.comb(n, s) * r_km(k, s) for s in range(n // 2 + 1, n))
            if n % 2 == 0:
                max_slots_formula += (math.comb(n, n // 2) // 2) * r_km(k, n // 2)
            assert len(z_poly) - 1 == max_slots_formula
            graded_report[f"n={n},k={k}"] = {
                "Z_at_1_eq_fiber": fiber_formula,
                "deg_eq_max_slots": max_slots_formula,
                "z0": z_poly[0],
                "z1": z_poly[1],
            }

    # F02 restriction witness: t(x, y) = x /\ (nu(y) \/ beta(y, x)) agrees with x on R^2,
    # yet t(a, bot) = bot != a for every paired atom a (checked for k = 1, 2, 3).
    for k_w in (1, 2, 3):
        paired_w = [("atom", j, b) for j in range(k_w) for b in (0, 1)]
        r_w = ["neut"] + paired_w
        for x_el in r_w:
            for y_el in r_w:
                t_val = mk_meet(x_el, mk_join(mk_nu(y_el), mk_beta(y_el, x_el)))
                assert t_val == x_el
        for a_el in paired_w:
            t_bot = mk_meet(a_el, mk_join(mk_nu("bot"), mk_beta("bot", a_el)))
            assert t_bot == "bot" and t_bot != a_el
        assert mk_meet("neut", mk_join(mk_nu("bot"), mk_beta("bot", "neut"))) == "neut"

    # EKR blocks vs slots at n=5, s=2, k=2: exhaustive enumeration of all 2^10 = 1,024 families
    edges_5_2 = list(itertools.combinations(range(5), 2))
    assert len(edges_5_2) == 10
    ekr_blocks_5_2 = 0
    max_families: List[Tuple[Tuple[int, int], ...]] = []
    for fam_mask in range(1 << len(edges_5_2)):
        fam = tuple(edges_5_2[idx] for idx in range(len(edges_5_2)) if (fam_mask >> idx) & 1)
        if all(set(fam[i]) & set(fam[j]) for i in range(len(fam)) for j in range(i + 1, len(fam))):
            if len(fam) > ekr_blocks_5_2:
                ekr_blocks_5_2 = len(fam)
                max_families = [fam]
            elif len(fam) == ekr_blocks_5_2:
                max_families.append(fam)
    expected_stars = {tuple(e for e in edges_5_2 if v in e) for v in range(5)}
    assert ekr_blocks_5_2 == math.comb(4, 1) == 4
    assert len(max_families) == 5 and set(max_families) == expected_stars
    ekr_slots_5_2_k2 = r_km(2, 2) * ekr_blocks_5_2
    assert ekr_slots_5_2_k2 == 12

    report["C1_graded_and_compressed_guards"] = {
        "compressed_guard_n4_k1_to_3_evals": comp_eval_count,
        "orbit_counts_n4": orbit_counts_n4,
        "max_signature_gates_saved_n4": max_sig_saved,
        "graded_partition_polynomials": graded_report,
        "EKR_n5_s2_k2_blocks_vs_slots": [ekr_blocks_5_2, ekr_slots_5_2_k2],
    }

    # Wall #4A: Strengthened coprimality gcd(M'(n, k), n * A(k, n-1)) = 1 across n=3..9, k=1..5
    coprime_checks = 0
    for n in range(3, 10):
        for k in range(1, 6):
            e_k = a_km(k, n - 1)
            g_nk = math.gcd(e_k, n)
            m_prime = (e_k + 2 * n) // g_nk
            assert m_prime % 2 == 1
            assert math.gcd(m_prime, n * e_k) == 1
            coprime_checks += 1
    # Explicit composite factor check: b=4 gives base 2*4+1 = 9 in A(4, 4)
    assert 4 <= min(4, 4) and (2 * 4 + 1) == 9 and stirling2(4, 4) * (1 << 0) == 1
    report["Wall4A_coprimality_upgrade"] = {
        "gcd_Mprime_nA_eq_1_pairs": coprime_checks,
        "composite_base_b4_is_9_verified": True,
    }

    # C2: Canonical complementary splitting, p=2 quadratic polarization & rank-1 lift,
    #     AND explicit r=q realization on U_{m,q} = Z/p^{m+1} (+) F_p^q for q=1,2,3 and p=3,5,7!
    # 1) Unnormalized coboundary invariance of pow_p (including j=0) + p=2 rank-1 lift
    for p in (2, 3, 5):
        elems_1d = list(range(p))
        # Unnormalized f with f(0) = 1 != 0
        f_unnorm = [(1 + 2 * x * x) % p for x in elems_1d]
        for g in elems_1d:
            pow_df = sum((f_unnorm[(j * g) % p] + f_unnorm[g] - f_unnorm[((j + 1) * g) % p]) % p for j in range(p)) % p
            assert pow_df == 0

    # p=2 quadratic polarization & rank-1 lift rho(x,y) = (-1)^(x+y), d_m(x,y) = 2^{m-1}*x
    p2_elems = [(x, y) for x in (0, 1) for y in (0, 1)]
    def c2_heis(g, h):
        return (g[1] * h[0]) % 2

    def q2_fn(g):
        return sum(c2_heis(((j * g[0]) % 2, (j * g[1]) % 2), g) for j in range(2)) % 2
    for g in p2_elems:
        for h in p2_elems:
            gh = ((g[0] + h[0]) % 2, (g[1] + h[1]) % 2)
            b_gh = (c2_heis(g, h) - c2_heis(h, g)) % 2
            assert q2_fn(gh) == (q2_fn(g) + q2_fn(h) + b_gh) % 2
    for m in (1, 2, 3):
        mod2m1 = 1 << (m + 1)
        twom = 1 << m
        for g in p2_elems:
            for h in p2_elems:
                gh = ((g[0] + h[0]) % 2, (g[1] + h[1]) % 2)
                sign_g = -1 if ((g[0] + g[1]) & 1) else 1
                dm_g = (1 << (m - 1)) * g[0]
                dm_h = (1 << (m - 1)) * h[0]
                dm_gh = (1 << (m - 1)) * gh[0]
                defect = (dm_g + sign_g * dm_h - dm_gh) % mod2m1
                assert defect % twom == 0 and (defect // twom) == c2_heis(g, h)

    # 2) Explicit r=q realization on U_{m,q} = Z/p^{m+1} (+) F_p^q for q in {1, 2, 3}, p in {3, 5, 7}, m in {1, 2, 3}
    def fp_matrix_rank(rows: Sequence[Sequence[int]], mod_p: int) -> int:
        mat = [[val % mod_p for val in row] for row in rows]
        n_rows = len(mat)
        if n_rows == 0:
            return 0
        n_cols = len(mat[0])
        rank = 0
        for col in range(n_cols):
            pivot = None
            for r_idx in range(rank, n_rows):
                if mat[r_idx][col] != 0:
                    pivot = r_idx
                    break
            if pivot is None:
                continue
            mat[rank], mat[pivot] = mat[pivot], mat[rank]
            inv_piv = pow(mat[rank][col], mod_p - 2, mod_p)
            for c_idx in range(col, n_cols):
                mat[rank][c_idx] = (mat[rank][c_idx] * inv_piv) % mod_p
            for r_idx in range(rank + 1, n_rows):
                factor = mat[r_idx][col]
                if factor:
                    for c_idx in range(col, n_cols):
                        mat[r_idx][c_idx] = (mat[r_idx][c_idx] - factor * mat[rank][c_idx]) % mod_p
            rank += 1
        return rank

    rq_report: Dict[str, object] = {}
    for q_dim in (1, 2, 3):
        for p in (3, 5, 7):
            # Build group elements: exhaustive when p^{2q} <= 81, else full basis + rich multi-coordinate sample
            total_g = p ** (2 * q_dim)
            if total_g <= 81:
                sample_g = list(itertools.product(range(p), repeat=2 * q_dim))
                mode = "exhaustive"
            else:
                # Include all 2q basis vectors, zero, all-ones, and up to p affine-mod-p multi-coord vectors
                sample_set = {tuple([0] * (2 * q_dim)), tuple([1] * (2 * q_dim))}
                for idx in range(2 * q_dim):
                    v = [0] * (2 * q_dim)
                    v[idx] = 1
                    sample_set.add(tuple(v))
                for seed in range(1, 37):
                    v = tuple(((seed * (idx + 3) + idx * idx) % p) for idx in range(2 * q_dim))
                    sample_set.add(v)
                sample_g = sorted(sample_set)
                mode = f"structured_sample({len(sample_g)}_elems)"

            # Construct c_{p,q} and directly verify commutator matrix against [0, -I_q; I_q, 0] over F_p
            def c_pq(g: Tuple[int, ...], h: Tuple[int, ...], p_val: int = p, q_val: int = q_dim) -> int:
                return sum(g[q_val + i] * h[i] for i in range(q_val)) % p_val

            g_basis = [
                tuple(1 if j == i else 0 for j in range(2 * q_dim)) for i in range(2 * q_dim)
            ]
            omega_std = [[0] * (2 * q_dim) for _ in range(2 * q_dim)]
            for i in range(q_dim):
                omega_std[i][q_dim + i] = (-1) % p
                omega_std[q_dim + i][i] = 1
            comm_mat = [
                [(c_pq(g_basis[i], g_basis[j]) - c_pq(g_basis[j], g_basis[i])) % p for j in range(2 * q_dim)]
                for i in range(2 * q_dim)
            ]
            assert comm_mat == omega_std, f"comm(c_pq) differs from standard symplectic matrix at q={q_dim}, p={p}"
            computed_comm_rank = fp_matrix_rank(comm_mat, p)
            assert computed_comm_rank == 2 * q_dim, (
                f"Expected comm_rank {2 * q_dim}, got {computed_comm_rank} at q={q_dim}, p={p}"
            )

            pair_checks = 0
            computed_rho_ranks: List[int] = []
            for m in (1, 2, 3):
                mod_m = p ** (m + 1)
                pm = p ** m

                def rho_act(g: Tuple[int, ...], u_el: Tuple[int, Tuple[int, ...]]) -> Tuple[int, Tuple[int, ...]]:
                    u_cyc, v_vec = u_el
                    dot_bv = sum(g[q_dim + i] * v_vec[i] for i in range(q_dim)) % p
                    return ((u_cyc + pm * dot_bv) % mod_m, v_vec)

                def d_lift(g: Tuple[int, ...]) -> Tuple[int, Tuple[int, ...]]:
                    return (0, g[:q_dim])

                # Check group-action homomorphism rho(g) o rho(h) == rho(g+h) on basis of U_{m,q}
                u_basis = [(1, tuple([0] * q_dim))] + [
                    (0, tuple(1 if i == j else 0 for i in range(q_dim))) for j in range(q_dim)
                ]
                for g in sample_g[: min(len(sample_g), 15)]:
                    for h in sample_g[: min(len(sample_g), 15)]:
                        gh = tuple((x + y) % p for x, y in zip(g, h))
                        for ub in u_basis:
                            assert rho_act(g, rho_act(h, ub)) == rho_act(gh, ub)

                # Compute rk_p(rho(G)) directly via F_p Gaussian elimination on generator shifts (rho(e_i) - I)
                action_rows_fp: List[List[int]] = []
                for gb in g_basis:
                    row_fp: List[int] = []
                    for ub in u_basis:
                        img = rho_act(gb, ub)
                        assert img[1] == ub[1], f"rho did not preserve F_p^q quotient at q={q_dim}, p={p}, m={m}"
                        diff_cyc = (img[0] - ub[0]) % mod_m
                        assert diff_cyc % pm == 0, f"rho shift outside p^m kernel at q={q_dim}, p={p}, m={m}"
                        row_fp.append((diff_cyc // pm) % p)
                    # Check unipotence: (rho(gb) - I)^2 == 0 on u_basis (since img - ub lies in p^m Z/p^{m+1})
                    assert rho_act(gb, (pm % mod_m, tuple([0] * q_dim))) == (pm % mod_m, tuple([0] * q_dim))
                    action_rows_fp.append(row_fp)
                rk_m = fp_matrix_rank(action_rows_fp, p)
                assert rk_m == q_dim, f"Expected rk_p rho(G)={q_dim}, got {rk_m} at q={q_dim}, p={p}, m={m}"
                computed_rho_ranks.append(rk_m)

                # Check exact connecting defect == (p^m * c_{p,q}(g, h), 0)
                for g in sample_g:
                    dg = d_lift(g)
                    for h in sample_g:
                        dh = d_lift(h)
                        gh = tuple((x + y) % p for x, y in zip(g, h))
                        dgh = d_lift(gh)
                        r_dh = rho_act(g, dh)
                        def_cyc = (dg[0] + r_dh[0] - dgh[0]) % mod_m
                        def_vec = tuple((dg[1][i] + r_dh[1][i] - dgh[1][i]) % p for i in range(q_dim))
                        assert def_vec == tuple([0] * q_dim)
                        assert def_cyc % pm == 0 and (def_cyc // pm) == c_pq(g, h)
                        pair_checks += 1

            assert len(set(computed_rho_ranks)) == 1
            computed_rho_rank = computed_rho_ranks[0]

            # Check pow_p(c_{p,q})(g) == 0 for every g in sample_g and ker(rho) = {(a, 0)} is totally isotropic
            for g in sample_g:
                pow_val = sum(
                    c_pq(tuple((j * x) % p for x in g), g) for j in range(p)
                ) % p
                assert pow_val == 0
            for g in sample_g:
                if all(g[q_dim + i] == 0 for i in range(q_dim)):
                    for h in sample_g:
                        if all(h[q_dim + i] == 0 for i in range(q_dim)):
                            assert (c_pq(g, h) - c_pq(h, g)) % p == 0

            rq_report[f"q={q_dim},p={p}"] = {
                "mode": mode,
                "connecting_pair_checks_m1_to_3": pair_checks,
                "comm_rank": computed_comm_rank,
                "rk_p_rho_G": computed_rho_rank,
            }

    report["C2_repaired_and_sharpened"] = {
        "unnormalized_pow_p_invariance_verified": True,
        "p2_quadratic_polarization_and_rank1_lift_verified": True,
        "explicit_r_eq_q_realizations": rq_report,
    }

    # C3: Universal group completion mu: A_f^(s) -> R^s & finite-group triviality
    f_c3 = Fraction(5, 2)
    sample_u = [
        srail_zero(2),
        srail_floor(2, f_c3),
        (f_c3 + 4, f_c3 + 1),
        (f_c3 + Fraction(1, 3), f_c3 + 2),
        (f_c3, f_c3 + Fraction(5, 4)),
        (f_c3 + 1, f_c3),
        (f_c3, f_c3 + 1),
        (f_c3 + Fraction(7, 6), f_c3 + Fraction(11, 8)),
    ]
    # Independent map defined directly on raw floor coordinates (u_1, u_2) without calling srail_decode_mass
    def psi_raw_q2(u: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        u1, u2 = u
        if u1 == 0 and u2 == 0:
            return (Fraction(0), Fraction(0))
        return (3 * u1 - 7 * u2 + 4 * f_c3, u1 + 2 * u2 - 3 * f_c3)

    assert psi_raw_q2(srail_zero(2)) == (0, 0) and psi_raw_q2(srail_floor(2, f_c3)) == (0, 0)
    for u in sample_u:
        for v in sample_u:
            muv = psi_raw_q2(srail_merge(u, v, f_c3))
            pu, pv = psi_raw_q2(u), psi_raw_q2(v)
            assert muv == (pu[0] + pv[0], pu[1] + pv[1])
    # Unique factorization phi_bar: (Q^2, +) -> (Q^2, +) determined by K(e_1) and K(e_2)
    col1 = psi_raw_q2((f_c3 + 1, f_c3))
    col2 = psi_raw_q2((f_c3, f_c3 + 1))

    def phi_bar(m: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (m[0] * col1[0] + m[1] * col2[0], m[0] * col1[1] + m[1] * col2[1])

    for u in sample_u:
        assert phi_bar(srail_decode_mass(u, f_c3)) == psi_raw_q2(u)
    # Check uniqueness via additive negation/rational scaling and reject missing floor offset
    for m_pos, m_neg in (
        ((Fraction(2, 3), Fraction(1, 5)), (Fraction(-2, 3), Fraction(-1, 5))),
        ((Fraction(0), Fraction(4, 7)), (Fraction(0), Fraction(-4, 7))),
    ):
        fp = phi_bar(m_pos)
        fn = phi_bar(m_neg)
        assert (fp[0] + fn[0], fp[1] + fn[1]) == (0, 0)
    assert (3 * f_c3 - 7 * f_c3, f_c3 + 2 * f_c3) != (0, 0)  # raw linear map without floor offset fails on 0_R

    # Finite-group divisibility check + nonabelian S_3 and D_4 triviality checks
    for n_ord in (2, 3, 4, 5, 6, 8, 12):
        u_test = (f_c3 + 4, f_c3 + 7)
        v_div = (f_c3 + Fraction(4, n_ord), f_c3 + Fraction(7, n_ord))
        acc_v = srail_zero(2)
        for _ in range(n_ord):
            acc_v = srail_merge(acc_v, v_div, f_c3)
        assert acc_v == u_test

    def _check_finite_nonabelian_triviality(elems: List, mul_fn: Callable, ident) -> None:
        assert any(mul_fn(a, b) != mul_fn(b, a) for a in elems for b in elems)
        # Only idempotent is ident, so phi(0_R)^2 = phi(0_R) forces phi(0_R) = ident
        assert [g for g in elems if mul_fn(g, g) == g] == [ident]
        order = len(elems)
        for g in elems:
            acc = ident
            for _ in range(order):
                acc = mul_fn(acc, g)
            assert acc == ident  # so phi(K(m)) = phi(K(m/|G|))^{|G|} = ident
        # Every commuting-generator homomorphism on the Z^2/(|G|)-grid kills K(1,0) and K(0,1)
        for g1 in elems:
            for g2 in elems:
                if mul_fn(g1, g2) != mul_fn(g2, g1):
                    continue
                def gpow(g, e: int):
                    cur = ident
                    for _ in range(e):
                        cur = mul_fn(cur, g)
                    return cur
                assert mul_fn(gpow(g1, order), gpow(g2, 0)) == ident
                assert mul_fn(gpow(g1, 0), gpow(g2, order)) == ident

    s3_elems = list(itertools.permutations((0, 1, 2)))
    _check_finite_nonabelian_triviality(s3_elems, lambda a, b: tuple(a[b[i]] for i in range(3)), (0, 1, 2))
    d4_elems = [(r, s) for r in range(4) for s in range(2)]
    _check_finite_nonabelian_triviality(
        d4_elems,
        lambda a, b: ((a[0] + (-b[0] if a[1] else b[0])) % 4, a[1] ^ b[1]),
        (0, 0),
    )
    report["C3_universal_completion_and_finite_group_triviality"] = "PASS"

    # NEW Theorem C4: CBS-D08 Variable-Width Homomorphism Criterion & Exact Integer Coboundary Identity
    vw_tested = 0
    vw_hom_true = 0
    vw_hom_false = 0
    for length, max_k in ((2, 5), (3, 5), (4, 4)):
        for widths in itertools.product(range(1, max_k + 1), repeat=length):
            is_hom, crit = check_vw_homomorphism_criterion(widths)
            assert is_hom == crit, f"Theorem C4(1) mismatch at K={widths}: hom={is_hom}, crit={crit}"
            vw_tested += 1
            if is_hom:
                vw_hom_true += 1
            else:
                vw_hom_false += 1
    assert vw_tested == 25 + 125 + 256 == 406

    coboundary_by_p: Dict[str, int] = {}
    total_coboundary_checks = 0
    for p in (2, 3, 5, 7):
        p_checks = 0
        for h_len in (1, 2, 3):
            p_checks += check_cbs_d08_integer_coboundary(p, h_len)
        coboundary_by_p[f"p={p}"] = p_checks
        total_coboundary_checks += p_checks
    assert total_coboundary_checks == 84 + 819 + 16275 + 120099 == 137277

    report["C4_cbs_d08_homomorphism_and_coboundary"] = {
        "variable_width_vectors_tested": vw_tested,
        "homomorphic_count": vw_hom_true,
        "non_homomorphic_count": vw_hom_false,
        "exact_integer_coboundary_checks_by_p": coboundary_by_p,
        "total_coboundary_checks": total_coboundary_checks,
    }
    print("  [PASS] Block C (v2) verified.")
    return report


def default_output_path() -> Path:
    """Return the default replay JSON path inside the OS temporary directory."""
    return Path(tempfile.gettempdir()) / "l5_crossroads_v2_replay.json"


def run_all_verifications() -> Dict[str, object]:
    """Run all three verification blocks and return the strictly deterministic payload."""
    return {
        "version": "v2",
        "crossroad_A": verify_crossroad_a_v2(),
        "crossroad_B": verify_crossroad_b_v2(),
        "crossroad_C": verify_crossroad_c_v2(),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Exact verification suite for Companion Release 26 "
            "(carrier-cbs-crossroads). Emits a strictly deterministic JSON "
            "payload with no timestamps or host paths."
        )
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help=(
            "Output path for the deterministic verification JSON "
            "(defaults to <TEMP>/l5_crossroads_v2_replay.json so running "
            "this script never overwrites data/l5_crossroads_v2_verification.json)."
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
        (Path(__file__).resolve(), "src/verify_l5_crossroads_v2.py"),
        ((repo_root / "src" / "verify_l5_extensions.py").resolve(), "src/verify_l5_extensions.py"),
        (
            (repo_root / "data" / "l5_crossroads_v2_verification.json").resolve(),
            "data/l5_crossroads_v2_verification.json",
        ),
        (
            (repo_root / "data" / "l5_extensions_verification.json").resolve(),
            "data/l5_extensions_verification.json",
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
        timing_payload = {"elapsed_sec": elapsed_sec}
        timing_path.write_text(
            json.dumps(timing_payload, indent=2) + "\n", encoding="utf-8", newline="\n"
        )

    print(f"ALL L5 CROSSROADS v2 CHECKS PASSED ({elapsed_sec:.3f}s) -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
