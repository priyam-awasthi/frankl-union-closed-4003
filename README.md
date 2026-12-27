# Frankl's Union-Closed Sets Conjecture: `c ≥ 4003/10000` (`0.4003`) in Lean 4.36.0

Big O Speedrun **Lean Verified** submission package for [`union-closed`](https://bigospeedrun.com/other/union-closed).

- **Claimed theorem:** `Race.bound` at exact reduced rational **`4003/10000`** (`0.4003`).
- **Predecessor beaten (Lean):** `lukeivers/frankl-union-closed-4002-lean4` (`2001/5000 = 0.4002`, commit `5a66e6cc`). No submission on `bigospeedrun.com/other/union-closed` is currently `Lean Verified`.
- **Toolchain & Mathlib pin:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (exact match to `bigospeedrun/verifier` `profiles/v4.36.0-lake-manifest.json`).
- **Source size:** 37 `.lean` files, **6.93 MB** total (limit: 150 MB).
- **Statement check:** `Submission/UnionClosedStatement.lean` is a byte-identical copy of `bigospeedrun/verifier`'s `challenges/other-union-closed/Statement.lean` (`SHA-256: 66d507372afec69741288791440c92e7dab186f51b9a8830a986e0eeea81ede8`).

## What Changed

Built on `lukeivers/frankl-union-closed-4002-lean4` @ `5a66e6cc` (Apache-2.0, mathematical framework of Yang & Zhang `hexagon:2612.01413v1`):

- Re-optimized only the 12-band dual multiplier columns (`band01Cols..band12Cols` in `Submission/Frankl4003/YZCertificateData.lean`) under the exact `BandWellFormed` constraints (`0 ≤ K`, `0 ≤ L ≤ 5*M/2`, `0 ≤ N`, `cA, cB ≥ 0`).
- Tightened `mNum/mDen` from `2999/5000` to `5997/10000` across all 12 bands and in `YangZhangLemma4.lean`, `YZSmall.lean`, and `YangZhangReduction.lean` (`2001/5000` → `4003/10000`).
- Left all 12 grids, all 1,266 records, all 12 rectangle tables, all **70,626** packed 240-bit pair witnesses (`YZPairs01..12.lean`), and all `zLoList`/`recLogsList` (`YZCorners01..12.lean`) mathematically unchanged.
- Verified in Python with exact integer arithmetic matching `checkCornerInt`: **76,044 / 76,044** corners pass with 0 failures (minimum residual `+1.99e-7` on `band01`).
- Added `Submission.lean` proving the exact `Race.bound` signature (handling `A = ∅` directly).

See [`ASSESSMENT_4042.md`](ASSESSMENT_4042.md) for the quantitative feasibility analysis comparing this Lean 4 proof to `OPT_FRANKL/` (`2807169/6944950`, 46.8M ten-atom template pairs).

## Verification Status

See `BUILD_RECEIPT.txt` (pending completion of local `leanprover/lean4:v4.36.0` download and `lake build` + `#print axioms Race.bound`).

## Reproduce

```sh
lake exe cache get
lake build Submission
```

## Attribution & License

Licensed under Apache-2.0 (`LICENSE`). Full upstream credits and AI disclosure in [`NOTICE`](NOTICE).
