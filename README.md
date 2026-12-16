# Companion Release 26: Algebraic Bridges and Scoped Separations Between Odd-Carrier Operator Hierarchies and Coffee Bean Systems

**Author:** Won Chul Yang — Independent Researcher ([wcy0969@gmail.com](mailto:wcy0969@gmail.com), ORCID: [`0009-0004-6447-2688`](https://orcid.org/0009-0004-6447-2688))
**Release:** Companion Release 26 · Version `1.0.0` (`2026-12-16`)
**Repository:** [`ycmath/carrier-cbs-crossroads`](https://github.com/ycmath/carrier-cbs-crossroads)
**Continuation of:** Joint Bridge Note ([`10.5281/zenodo.25184326`](https://doi.org/10.5281/zenodo.25184326))
**Licenses:** [Apache-2.0](LICENSE) for Python code and frozen JSON data (`src/`, `data/`, `verification/`); [CC BY 4.0](LICENSE-text) for manuscript and prose (`paper/`, documentation)

---

## Program Positioning & Scope

Companion Release 26 (`carrier-cbs-crossroads`, `v1.0.0`) examines three mathematical crossroads between two published research programs:

1. **Dual-Rail Carrier Program (Releases 14–21):** Building on `R-#13` (`10.5281/zenodo.21887403`) per-signature clone counting and surveying `R-#14` (`10.5281/zenodo.22069704`) through `R-#21 v1.0.1` (`10.5281/zenodo.25284190`, concept `10.5281/zenodo.25221839`). Published `R-#22` (`10.5281/zenodo.25226088`), `R-#23` (`10.5281/zenodo.25265366`), `R-#24` (`10.5281/zenodo.25265560`), and the planned preceding slot **Companion Release 25** (`odd-carrier-cover-ratios-ext`, DOI pending) lie outside the core surveyed scope and are recorded for future extension, with a single direct comparison to `R-#24 Proposition 3.3` in Section 5.
2. **Coffee Bean Systems (`CBS-4`, `CBS-7`, `CBS-8`) & Joint Bridge Note:** Drawing on `CBS-4` (`10.5281/zenodo.25182279`), `CBS-7` (`10.5281/zenodo.25220714`), `CBS-8` (`10.5281/zenodo.25284779`, concept `10.5281/zenodo.25284778`, backed by `cbs-lean v1.5.0` at `10.5281/zenodo.25284657`, concept `10.5281/zenodo.22070763`), `CBS-5` (`10.5281/zenodo.25182657`), the nested multichains preprint (`10.5281/zenodo.23373846`) and its corrigendum (`10.5281/zenodo.25046132`), and the Joint Bridge Note (`10.5281/zenodo.25184326`).

### Honest Claim Ceiling

- Published baseline anchors (`R-#13`–`R-#21`, `CBS-4`, `CBS-5`, `CBS-7`, `CBS-8`, `cbs-lean v1.5.0`, Joint Bridge Note) retain their published verification status.
- Every new theorem, proposition, counterexample, and separation result introduced in Companion Release 26 is **proved analytically in the manuscript and supported by finite Python checks (`pending Lean 4 formalization`)**. None of the new crossroad theorems is machine-checked in Lean 4 yet.
- All algebraic and combinatorial finite checks in `src/verify_l5_crossroads_v2.py` use exact pure-stdlib `int` and `fractions.Fraction` arithmetic. The `A1.2` block (both the tropical comparison and the numerical Maslov log-sum-exp sandwich check) uses IEEE 754 `float` (`math.exp` / `math.log`), and its reported max errors (`0.005126, 0.0, 0.0` at `beta in {10, 40, 90}`) are rounded to 6 decimal places (the underlying diagnostics are strictly positive). In `C2`, the `31,419` baseline connecting-cocycle checks across `m = 1..3` split into **`29,004` exhaustive** checks for the four pairs with `p^{2q} <= 81` (`(1, 3), (1, 5), (1, 7), (2, 3)`) plus **`2,415` structured-sample** deterministic checks for the five larger pairs (`(2, 5), (2, 7), (3, 3), (3, 5), (3, 7)`).
- The companion breakthrough verifier `src/verify_l5_extensions.py` uses **exact `int` and `fractions.Fraction` arithmetic exclusively** (zero floating-point checks), leaving the baseline frozen record `data/l5_crossroads_v2_verification.json` (`6,504` bytes) strictly byte-identical. In `C2+`, all `889` cohomology classes across `{(3, 1), (3, 2), (3, 3), (5, 1), (5, 2)}` are constructed explicitly, with `7,017` exhaustive group-pair checks on `(3, 1), (3, 2), (5, 1)` and `283,002` deterministic structured-sample pair checks on `(3, 3), (5, 2)` across `m = 1..3`.
- Former **Open Problems 6.3 and 6.4 are now solved** in this release by **Theorem A3+** (complete endomorphism semiring of `A_f^{(s)}` and noncommutative action criterion) and **Theorem C4+** (block-divisible and arbitrary-width variable-width cohomology and maximal additive subgroup `L_K`).

---

## Summary of Main Results

| Crossroad | Result | Classification | Verification Status & Headline Counts |
|---|---|---|---|
| **A** | **Theorem A1** (Universal rooted-tree LCA semiring factorization + 4 specializations) | Bridge | Proved, finite checks supporting analytic proof (`pending Lean 4 formalization`): exact `Fraction` at `rho in {0, 1/3, 3/5, 1}` + asymmetric `edge_l != edge_r` stream; `39` IEEE 754 Maslov bound checks & tropical comparison (`A1.2`, max errors `0.005126, 0.0, 0.0` rounded to 6 d.p.); observable-LCA criterion (`witTree3` `[1, 0]`, negative-root, leaf-only); `6` `witTree4` pairs |
| **A** | **Theorem A2'** (Unconditional uniqueness of `odot_f` from `(D)+(U)` alone + `CancelAmp` identity) | Bridge | Proved, exact `int`/`Fraction` finite checks (`pending Lean 4 formalization`): `1,024` semimodule + `1,024` `odot_alt` checks (`s = 1..4`), `11` / `9` nonzero `CancelAmp` rows (`rho = 2/5, 1`), `K(3, 3)` balanced conflict |
| **A** | **Theorem A3** (Commutative action criterion: a commutative unital semiring admits an action iff a unital semiring homomorphism to `R_{>=0}` exists; some non-zerosumfree semirings admit actions; universal ancestor-factored inequality `K(x,x)K(y,y) >= K(x,y)K(y,x)` on nontrivial trees; Horner subtree-exclusion lift for all `rho > 0`) | Obstruction + Lift | Proved, exact `int`/`Fraction` finite checks (`pending Lean 4 formalization`): `4` raw-scaling witnesses, `180` non-faithful `R_{>=0} x Z` checks, `49` inequality checks, `14/14` exact rows at `rho in {2, 3/2, 1, 2/5}` (scalars verified in `{1, rho}`) |
| **A** | **Theorem A3+** (Solves former Open Problem 6.3: full endomorphism semiring `End_s` of triples `(M, eps, T)`, fiber size `1 + 2^{s - card(C(M))}`, equivalence mod `(R_{>0})^s rtimes S_s`, `M_n(R_{>=0})` & `B x M_2(R_{>=0})` obstructions, `S_n` acts iff `n ∣ s`) | Classification (closes former OP 6.3) | Proved, exact `int`/`Fraction` finite checks (`pending Lean 4 formalization`): `5, 41, 1,241` binary-matrix triples (`s = 1, 2, 3`); `25 / 1,681 / 9,928` pair checks + `3,381` assoc/dist triple checks; positive-monomial conjugation; `16` `2x2` Boolean unit checks (`0` valid); `3` `B x M_2` checks; `S_n` hierarchy for `n = 2, 3`, `s = 1..6` |
| **A** | **Proposition A4** (Incomparability of `GTree` vs `TD_L subsetneq G_L subsetneq N_L`, citing `CBS-4` Def. 3.1, 5.1, Thm. 5.2, 5.5) | Separation | Proved, exact `int`/`Fraction` finite checks (`pending Lean 4 formalization`): `T_{4,2}` `24 + 32 = 56` triples, `P_3` weights `(1, 2, 1)` vs `(2, 1, 1)`, `B_3, B_4 in G \ TD` |
| **B** | **Remark B0** (Generic Galois adjunctions `Phi_{D-1} ⊣ L_D`, `P_D ⊣ J_D`, RM `D ⊣ U`; lower-unitriangular `ext_g`) | Generic parallel (retires unrestricted Wall 3) | Proved, exact `int` finite checks (`pending Lean 4 formalization`): `11,163` `Phi ⊣ L` + `2,867` `P ⊣ J` + `300` 1-Lipschitz checks; RM `D ⊣ U` across all `67 x 67 = 4,489` pairs at `q = 2` and `45 x 45 = 2,025` pairs (`40` non-filtration + `5` flag) at `q = 3`; `12` matrix checks (mod-2 order `8` at `g = 1, D = 3..5`); exact Pascal identity for `D_{t, q}` |
| **B** | **Theorem B1 & B1(i)+** (Four-pillar scoped separation + uniform all `D >= 3` fibers `P_D^{-1}(1) = {2..D+1}`, `P_D^{-1}(2) = {D+2}` + nilpotence/order contrast) | Scoped separation | Proved, exact `int` finite checks (`pending Lean 4 formalization`): `P_3(1..10) = [0,1,1,1,2,3,3,4,4,4]`, fibers `{5}`, `{6,7}`, `{8,9,10}`, `R-#16` `GG` fibers `{0: 6, 1: 2}`, 3-library RM top-down shift peeling (`q = 4, t = 2, m = 3`) + drop-polynomial & singular-`B` checks, six holes `{2,5,8,12,23,33}`, `F_3^nest` dips `(15,14)` & `(36,34)`, `D = 8, 9, 10` counts, plus `B1(i)+` across `D = 3..25` (`23` degrees, `81` endpoint checks) |
| **B** | **Theorem B2 (`B+`)** (Maximal simultaneous-adjunction subsystem: unique invariant `X = {F_0..F_{q+1}}`, `f(F_r) = N_D(r)`, `g(x) = F_{b(x)}`, no monotonicity assumed) | Exact bridge + maximality | Proved, exact `int` finite checks (`pending Lean 4 formalization`): exhaustive `F_2`-subspace enumeration for `q = 1, 2, 3` (`5` [`3/2`], `67` [`4/63`], `417,199` [`5/417,194`] total [flag/rejected]); `24,307` band-height/endpoint chain positions (`D = 2..8, q = 1..7`) |
| **C** | **Theorem C1 & C1(iv)+** (Graded `Cover_n` polynomial `Z_{k,n}(z)`, EKR blocks vs gap slots, 3-way diffuse decomposition, optimal compressed guards & exact total named-predicate optimum `P_min = n - 1` [`b = 1`] and `n + C(b, 2)` [`b >= 2`]) | Bridge (crediting `R-#19` `thm:covering_dichotomy`) | Proved, exact `int` finite checks (`pending Lean 4 formalization`): **`199,808`** baseline `R^4` evaluations (`32 + 62 + 66 = 160` orbits at `n = 4, k = 1..3`) + `160` `bot^4` checks; `deg Z_{k,n} in {6, 9, 22, 49}`; exhaustive `2^10 = 1,024` EKR enumeration (`5` stars of size `4`, `12` slots at `(5, 2, 2)`); `O_{k,n}` restriction witness at `k = 1..3`; `C1(iv)+` **`205,735`** `R^n` evaluations + `197` `bot^n` checks across `8` `(k, n)` pairs (`197` orbits) + `61` exact minimum set-cover checks |
| **C** | **Wall 4A** (Exact coprimality `gcd(M'(n, k), n A(k, n-1)) = 1`, crediting `R-#21 v1.0.1` Thm. 4.2) | Separation wall | Proved, exact `int` finite checks (`pending Lean 4 formalization`): `35` pairs (`n = 3..9, k = 1..5`), composite base `2*4 + 1 = 9` in `A(4, 4)` |
| **C** | **Theorem C2 & C2+** (For odd primes: `H^2(C_p^N; F_p)` splitting, exact `r_min^{(m)}(omega, ell) = t - 1_{m=1, ell != 0, ell(R_omega) = 0}`, min action rank `t`, rigidity `{t, ..., min(N, r_* + 1)}`; `p = 2` exception) | Separation wall (Wall 4B) + Lift | Proved, exact `int` finite checks (`pending Lean 4 formalization`): baseline **`31,419`** connecting-cocycle checks (`29,004` exhaustive + `2,415` structured-sample across `q = 1..3, p = 3, 5, 7, m = 1..3`); `C2+` **`889`** exhaustive classes constructed across `(3,1)..(5,2)` (`7,017` exhaustive + `283,002` structured-sample pair checks) + `13` representative `(3,4)/(5,3)` classes (`12,135` pair checks); `468` nondegenerate `F_3^4` skew forms (`37,440` saving classes); exhaustive `r = 0, N = 2` (`25/27, 9/27, 9/27` at `p = 3`; `121/125, 25/125` at `p = 5`; `1,493` combos) & general `r = 1, p = 3, N = 2` (`12,393` at `m = 1`, `24,057` at `m = 2`) |
| **C** | **Proposition C3** (Universal group completion `Gr(A_f^{(s)}) = (R^s, +)` & triviality into finite/bounded-exponent groups) | Separation wall (Wall 4B) | Proved, exact `int`/`Fraction` finite checks (`pending Lean 4 formalization`): independent raw-floor map into `(Q^2, +)` factoring uniquely through `mu`, missing-offset rejection, and nonabelian `S_3` & `D_4` triviality checks |
| **C** | **Theorem C4 & C4+** (Solves former Open Problem 6.4: `CBS-D08` variable-width homomorphism criterion `k_{i-1} ∣ k_i` or `k_i = 1`, block-divisible & mixed Bockstein identities, defect recurrence `D_{i+1}`, maximal additive subgroup `L_K`, additive-pair probability, universal Bockstein identity & `max h_K`) | Bridge / Cohomological identity (closes former OP 6.4) | Proved, exact `int`/`Fraction` finite checks (`pending Lean 4 formalization`): baseline **`406`** width vectors (`151` homomorphic, `255` non-homomorphic) & **`137,277`** exact integer coboundary pairs (`p in {2, 3, 5, 7}, H = 1..3`); `C4+` **`348`** width vectors (`144` block-divisible, `204` non-block-divisible), **`928,139`** ordered pairs (`597,152` additive), `(2,6,12,1,3,9)` (`3,888` elements, `max h_K = 1`), `K = (2, 3)` & `K = (2, 3, 2)` negative tests, `166` nondivisible + `30` divisible transition checks |

---

## Permanent Guardrails & Domain Hygiene

- **Wall 1 (Preserved):** Three 2-adic objects are kept strictly distinct: (1) the `CBS2` Kummer 2-adic valuation (`v_2 binom(k + L - 1, L)`), (2) Haruna's external CSS-code Bockstein obstruction (distinguished from carrier connecting maps in `R-#10`), and (3) the carrier's internal split-positive 2-adic tower (`delta_m(e_m) = eta` in `R-#12`).
- **Wall 2 (Preserved):** Domain I (Dual-Rail Carrier) and Domain II (Coffee Bean Systems) definitions are kept strictly separate before stating any cross-domain theorem or contrast. Section 1 of both `src/verify_l5_crossroads_v2.py` and `src/verify_l5_extensions.py` contains pure CBS operators only, with zero cross-domain vocabulary.
- **Homonym Firewall:** Explicit `D_n(k)` (never bare `D_n` for the diffuse ratio), aligned `(n, k) <-> O_{k,n}` where `O_{k,n} := {t|_{R^n} : t in CloneTerm(n), t(R^n) <= R}` denotes **restrictions** to `R^n` (not full-domain operations, per `R-#20` Definition 2.1), distinct counting layers (`|L(n, k)|`, `fiber_n(k)`, `|O_{k,n}|`, `M(n, k)`, `M'(n, k)`), qualified `Macaulay.Phi` vs `CbMax.Phi`, and explicit disambiguation of `peeling` (`RM-peel` vs `P_D^Mac` vs `(L_Phi)`), `defect` / `Delta`, `odd` (`odd-prime` `p` vs `odd flat carrier` `M_k`), and `rooted tree` (`GTree`/`BTree` vs ordered `L-tree` vs prefix tree).
- **Read-Only Anchor:** The Memory paper (`10.5281/zenodo.22071007`) is referenced read-only and is never revised by this release.

---

## Repository Layout & SHA-256 Lock

```text
carrier-cbs-crossroads/
├── .gitattributes                           # LF-only policy for text files; *.pdf binary
├── .gitignore
├── .zenodo.json
├── CITATION.cff
├── LICENSE                                  # Apache-2.0 (code & data)
├── LICENSE-text                             # CC BY 4.0 (manuscript & prose)
├── README.md
├── src/
│   ├── verify_l5_crossroads_v2.py           # Pure-stdlib baseline verifier (--out defaults to <TEMP>)
│   └── verify_l5_extensions.py              # Pure-stdlib extensions verifier (--out defaults to <TEMP>)
├── data/
│   ├── data_manifest_sha256.json            # SHA-256 manifest covering 2 data JSONs & 2 src scripts
│   ├── l5_crossroads_v2_verification.json   # Frozen baseline verification output (byte-identical)
│   └── l5_extensions_verification.json      # Frozen extensions verification output (0 host paths)
├── verification/
│   ├── verify_release26_gate.py             # Independent gate (0 imports from src/)
│   └── test_release26_gate.py               # Standalone pytest release gate
└── paper/                                   # LaTeX manuscript & deterministic PDF build
```

Locked artifact hashes (LF-only, `0` CR bytes):

| File | Bytes | SHA-256 |
|---|---:|---|
| `src/verify_l5_crossroads_v2.py` | `99,381` | `22010d14222ecf9bc92aa3744d4d593a042f65a1534b89dc1f10e119c8f63a50` |
| `data/l5_crossroads_v2_verification.json` | `6,504` | `ae88312467738a9552ac527e029d90915658fb9596c587b119829aa99b7b56ec` |
| `src/verify_l5_extensions.py` | `90,140` | `639d880f34113ba1024e166260f50d2942d88001ed6050e12c70d9dc898d3826` |
| `data/l5_extensions_verification.json` | `6,411` | `6a137325a5df03f95fb8fb855e3d6912c0882e5b93762949d8ac091f14789933` |
| `data/data_manifest_sha256.json` | `1,989` | `cf335297af250802e91f2c2ab1248cb1a9b98a6d103b7c1e8d6dff7cf93ccdf0` |

---

## Reproducing & Running the Release Gate

All Python scripts are pure-stdlib only, refuse `python -O`, set `sys.dont_write_bytecode = True`, stay LF-only (`0` CR bytes), and leave zero `__pycache__`, `.pytest_cache`, or `.ruff_cache` directories. The two verification scripts `src/verify_l5_crossroads_v2.py` and `src/verify_l5_extensions.py` write replay JSON to the OS temporary directory (`<TEMP>/l5_crossroads_v2_replay.json` and `<TEMP>/l5_extensions_replay.json`) by default and refuse `--out` or `--timing-out` paths that collide with each other or match locked artifacts in `src/` or `data/` (including existing hard links checked via `os.path.samefile`). Their emitted JSON contains strictly deterministic fields only (use `--timing-out` to save optional wall-clock `elapsed_sec` separately).

```bash
# 1. Replay the baseline and companion extension verification suites (write to OS temp dir)
python -B -X utf8 src/verify_l5_crossroads_v2.py
python -B -X utf8 src/verify_l5_extensions.py

# 2. Lint all Python files without leaving caches
ruff check --no-cache .

# 3. Run the independent release gate (0 imports from src/, requires compiled paper/paper.pdf)
python -B -X utf8 verification/verify_release26_gate.py --require-pdf

# 4. Optional: supply an external newline-separated lowercase denylist file
python -B -X utf8 verification/verify_release26_gate.py --require-pdf --denylist-file /path/to/local_denylist.txt

# 5. Run the standalone pytest gate (including negative mutation tests)
python -B -m pytest -p no:cacheprovider -v verification/test_release26_gate.py
```

---

## Verified Companion DOIs

- **Joint Bridge Note (continued by this release):** [`10.5281/zenodo.25184326`](https://doi.org/10.5281/zenodo.25184326)
- **Dual-Rail Carrier Program:**
  - `R-#13` [`10.5281/zenodo.21887403`](https://doi.org/10.5281/zenodo.21887403), `R-#14` [`10.5281/zenodo.22069704`](https://doi.org/10.5281/zenodo.22069704)
  - `R-#15` [`10.5281/zenodo.24722511`](https://doi.org/10.5281/zenodo.24722511), `R-#16` [`10.5281/zenodo.24722581`](https://doi.org/10.5281/zenodo.24722581), `R-#17` [`10.5281/zenodo.25030085`](https://doi.org/10.5281/zenodo.25030085), `R-#18` [`10.5281/zenodo.25030131`](https://doi.org/10.5281/zenodo.25030131), `R-#19` [`10.5281/zenodo.25030209`](https://doi.org/10.5281/zenodo.25030209)
  - `R-#20` `v1.0.0` [`10.5281/zenodo.25179277`](https://doi.org/10.5281/zenodo.25179277) (concept [`10.5281/zenodo.25179276`](https://doi.org/10.5281/zenodo.25179276))
  - `R-#21` `v1.0.1` [`10.5281/zenodo.25284190`](https://doi.org/10.5281/zenodo.25284190) (concept [`10.5281/zenodo.25221839`](https://doi.org/10.5281/zenodo.25221839))
  - Subsequent releases noted for context: `R-#22` [`10.5281/zenodo.25226088`](https://doi.org/10.5281/zenodo.25226088), `R-#23` [`10.5281/zenodo.25265366`](https://doi.org/10.5281/zenodo.25265366), `R-#24` [`10.5281/zenodo.25265560`](https://doi.org/10.5281/zenodo.25265560) (with one direct comparison to Proposition 3.3), and planned `R-#25` (`odd-carrier-cover-ratios-ext`, DOI pending)
- **Coffee Bean Systems:**
  - Nested multichains [`10.5281/zenodo.23373846`](https://doi.org/10.5281/zenodo.23373846), Corrigendum [`10.5281/zenodo.25046132`](https://doi.org/10.5281/zenodo.25046132)
  - `CBS-4` [`10.5281/zenodo.25182279`](https://doi.org/10.5281/zenodo.25182279), `CBS-5` [`10.5281/zenodo.25182657`](https://doi.org/10.5281/zenodo.25182657), `CBS-7` [`10.5281/zenodo.25220714`](https://doi.org/10.5281/zenodo.25220714)
  - `CBS-8` `v1.0.0` [`10.5281/zenodo.25284779`](https://doi.org/10.5281/zenodo.25284779) (concept [`10.5281/zenodo.25284778`](https://doi.org/10.5281/zenodo.25284778))
  - `cbs-lean` `v1.5.0` [`10.5281/zenodo.25284657`](https://doi.org/10.5281/zenodo.25284657) (concept [`10.5281/zenodo.22070763`](https://doi.org/10.5281/zenodo.22070763))
