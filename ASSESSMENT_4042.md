# Assessment: Formalizing Shao–Zhou (`OPT_FRANKL/`, `2807169/6944950`) vs Strengthening Yang–Zhang (`4003/10000`) in Lean 4

## Executive Summary

1. **Full Lean 4 formalization of `OPT_FRANKL/` (`2807169/6944950` ≈ `0.404202910028`) is currently intractable for Big O Speedrun's single-job `incore` verifier.**
   The certificate contains **46,841,663** ten-atom template pairs (663× larger than the 70,626 record pairs in `lukeivers/frankl-union-closed-4002-lean4`), **1,763,800** core corners, **144,123** moment intervals, **12,729** report intervals, **8,270** joint cost boxes, and **444** Gibbs cells, with **no** existing Lean formalization of Shao–Zhou's analytic reductions.
2. **Meanwhile, no row on `bigospeedrun.com/other/union-closed` is currently `Lean Verified`.**
   The highest public Lean 4.36.0 proof is `lukeivers/frankl-union-closed-4002-lean4` (`2001/5000 = 0.4002`, Apache-2.0, Lean `v4.36.0` + exact Big O Speedrun Mathlib pin `fc4f59e5`).
3. **We discovered that keeping ALL 70,626 packed 240-bit record pairs (`YZPairs01..12.lean`) unchanged and re-optimizing only the 12-band dual multipliers (`band01Cols..band12Cols`) pushes the Lean 4.36.0 proof from `2001/5000 = 0.4002` to `4003/10000 = 0.4003` (+0.0001).**
   - Naive `mNum/mDen` shift without changing `cols`: `4002009/10000000` (`+9.0e-7`, 76,044/76,044 exact integer corners pass, min residual `+4.51e-9` on `band01`).
   - Re-optimized `band01Cols..band12Cols` (exact Lean constraints `0 ≤ K`, `0 ≤ L ≤ 5*M/2`, `0 ≤ N`, `cA, cB ≥ 0`): **`4003/10000 = 0.4003`** (`+1.0e-4`, 110× larger than the naive shift, 76,044/76,044 exact integer corners pass, min residual `+1.99e-7` on `band01`).
   - `YangZhangLemma4` small-entropy regime (`0 < e_k ≤ 1/5000`) passes at `m = 5997/10000` with wide margin (`hfinal = +0.011129 > 0`, `2*m/11 = 0.109036 > 0.329² = 0.108241`, `e/m ≤ 2/5997 < 1/2500`).

## Quantitative Comparison: `OPT_FRANKL/` (`2807169/6944950`) vs `Frankl4003` (`4003/10000`)

| Component | `Frankl4003` (`4003/10000`) | `OPT_FRANKL/` (`2807169/6944950`) | Ratio |
|---|---|---|---|
| Upstream Lean 4.36.0 skeleton | `lukeivers/frankl-union-closed-4002-lean4` @ `5a66e6cc` | None (0 LOC in Lean) | — |
| Analytic reduction code to formalize | Already formalized (9 core `.lean` modules) | 19 Python modules (2,130 LOC) + 164 LOC C++17 + `note.pdf` | — |
| Record / ten-atom template pairs | 70,626 (packed 240-bit `decide +kernel`) | **46,841,663** (46 groups, depth ≤ 28 adaptive bisection, `__int128_t`) | **663×** |
| Corner checks | 76,044 (`checkCornerInt`, `U = 10^12`) | **1,763,800** (89,100 plain + 1,674,700 marked, 273 strips) | **23×** |
| Tail moment intervals | — | **144,123** (9 sectors, 657 bands in `duogain124_opt10.json`) | — |
| Causal report intervals | — | **12,729** (119 bands, 621 boxes in `weightedgain124.json`) | — |
| Joint cost / Gibbs cells | — | **8,270** joint boxes + **444** Gibbs cells + **20** `M.cm` profiles | — |
| Raw certificate data size | 6.93 MB total `.lean` source | `mix4042.zip` = 18.52 MB uncompressed (100 sheets) + 1.5 MB JSON/CM/DM | >150 MB as Lean terms |
| Reported verification cost | `lake build`: 104 s; 6-kernel paranoid: 8,391 s (Lean + nanoda only is smaller) | `verify.tail()` + `verify.core()` in Python: 2m19s; 46.8M C++17 UBSan pairs native | Orders of magnitude beyond 25 min / 16 GB RAM |

## Big O Speedrun Verifier Constraints (`union-closed`)

- Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Checker: `profiles/tools-incore-v4.36.0.json` (in-core Lean kernel + nanoda)
- Runner: `ubuntu-24.04` (4 vCPU, 16 GB RAM, 14 GB SSD), single-job route, Lean sources < 150 MB
- Trusted statement: `challenges/other-union-closed/Statement.lean` (SHA-256 `66d507372afec69741288791440c92e7dab186f51b9a8830a986e0eeea81ede8`)

## Exact Per-Band `checkCornerInt` Margins at `c = 4003/10000` (`m = 5997/10000`)

All 76,044 integer corner checks across all 12 bands pass with zero failures using the exact `checkCornerInt` formula from `YZCertCheck.lean` (and unchanged `zLoList`, `recLogsList`, `U = 10^12`):

| Band | Entropy range | `n` | `recs` | `min_res` (`4003/10000`) | Fails |
|---:|---|---:|---:|---:|---:|
| `band01` | `[0.0002, 0.0008]` | 76 | 101 | `+1.992035e-07` | 0 |
| `band02` | `[0.0008, 0.0027]` | 70 | 102 | `+2.190873e-07` | 0 |
| `band03` | `[0.0027, 0.0080]` | 64 | 126 | `+4.255173e-07` | 0 |
| `band04` | `[0.0080, 0.0200]` | 59 | 133 | `+1.673792e-06` | 0 |
| `band05` | `[0.0200, 0.0440]` | 54 | 140 | `+1.154502e-05` | 0 |
| `band06` | `[0.0440, 0.0850]` | 51 | 131 | `+5.443234e-06` | 0 |
| `band07` | `[0.0850, 0.1550]` | 48 | 105 | `+3.311072e-06` | 0 |
| `band08` | `[0.1550, 0.2600]` | 45 | 115 | `+9.077383e-06` | 0 |
| `band09` | `[0.2600, 0.3500]` | 42 | 87 | `+4.960599e-05` | 0 |
| `band10` | `[0.3500, 0.4400]` | 50 | 78 | `+4.972188e-06` | 0 |
| `band11` | `[0.4400, 0.5550]` | 50 | 84 | `+2.537596e-06` | 0 |
| `band12` | `[0.5550, 0.7000]` | 50 | 64 | `+4.453121e-07` | 0 |

At `c = 0.40035`, `band11` fails (`-2.085e-4`) and `band01` hits `-4.74e-9` under fixed `recs`/`rectRec`.

## Concrete Path to Formalizing `2807169/6944950` in Lean 4

1. **Formalize Shao–Zhou's analytic reductions first** (10-atom conditional resampling, marked/unmarked splitting, common-mask kink lemma, swap/future transfer planes, two-block Gibbs inequality) on top of `FranklEntropy.lean` / `YangZhangCore.lean`.
2. **Compress or replace the 46.8M-pair ten-atom core certificate**: either (a) prove a coarser supporting-plane/convexity envelope yielding a strictly weaker intermediate bound (e.g., `0.402`–`0.403`) with `< 200k` pairs, or (b) request a split-build / check-chain profile in `bigospeedrun/verifier` (like `catalan` and `3sat`) once a Lean checker exists.
3. **Retain `FINAL_SUBMISSIONS/frankl-union-closed-opt10` (`2807169/6944950`) for the Claimed/audit track** while submitting **`4003/10000`** for the **Lean Verified** track.
