# mathoverflow-148467

Lean 4 formalization resolving [MathOverflow question 148467](https://mathoverflow.net/questions/148467)
(posed by `Manor Mendel` on November 10, 2013) in the negative, together with
sharp positive Walsh-Fourier and discrete-Laplacian inequalities and dimensional
thresholds for functions from the discrete hypercube `{-1, 1}^n` into complete
`CAT(0)` metric spaces.

## Main Results

All 32 public definitions and abbreviations, 12 metric/nonemptiness/completeness
instances, and 32 exported theorems (23 main theorems and 9 supporting
metric/nonemptiness/completeness theorems) live in namespace
`Mathoverflow148467` in `Mathoverflow148467.lean`:

- **Combined negative resolution** (`mathoverflow_148467`): refutes the
  universal dimension-free weak Parseval lower bound `c * V(f) <= P(f)` and both
  one-sided universal dimension-free discrete-Laplacian comparisons
  `c * E_Delta(f) <= E_Four(f)` and `E_Four(f) <= C * E_Delta(f)` across
  nonempty complete `CAT(0)` spaces.
- **Spectral collapse, injective collapse, and tripod threshold `n = 4`**
  (`starTree_isRTree`, `starTree_four_spectral_collapse`,
  `injective_spectral_collapse`, `tripod_spectral_collapse_threshold`): total
  Walsh collapse `P(f) = E_Four(f) = 0` with `V(f) = 1` and
  `E_Delta(f) = (2n - 2)^2` on `T_4` for all `n >= 2`; injective collapse with
  matching set-image and empirical barycenters on `T_{2^n}` for `n >= 2` and on
  the fixed tripod `T_3` for `n >= 6` via an `F_8^2` Desarguesian spread; and
  the sharp `T_3` threshold `P(f) = 0 <-> f constant` for `1 <= n <= 3` versus
  nonconstant collapse for all `n >= 4` via an `F_4^2` spread.
- **Laplacian upper-bound threshold `n = 3` and `Omega(sqrt(n))` divergence**
  (`tripod_laplacian_dim_three_exceeds`, `tripod_laplacian_sqrt_blowup`): on the
  fixed tripod `T_3`, `E_Four(f) = (7/24) E_Delta(f) > (1/4) E_Delta(f)` at
  `n = 3`, and a codimension-2 folded Rademacher walk achieves
  `E_Four(f) > (1/4) E_Delta(f)` and
  `E_Four(f) >= (1/384) * sqrt(n) * E_Delta(f)` for every `n >= 3`.
- **Positive inequalities and Heawood-cone one-sided separation**
  (`hilbert_parseval_and_laplacian`, `normed_bessel_dim_two_iff_inner`,
  `cat0_dim_one_identities`, `cat0_dim_two_sharp_bessel`,
  `leaveOneOut_variance_ge`, `cat0_random_halfSet_bessel`,
  `cat0_harmonic_iff_const`, `cat0_laplacian_poincare`, `cat0_levelOne_bessel`,
  `hilbertLog_bessel`, `hyperbolicSpace_bessel`, `rtree_bessel`,
  `l2Prod_cat0_and_bessel`, `heawoodCone_isCAT0`, `heawoodCone_posHalf_exceeds`,
  `heawoodCone_not_hasHilbertLog`): Jordan-von Neumann `n = 2` converse,
  universal `n in {1, 2}` sharp bounds, constant-1 random-half-set Bessel,
  harmonic rigidity and Enflo-Laplacian Poincare, constant-1 Walsh-Bessel on
  Hilbertian-log spaces including all `H^m`, dimension- and branching-free
  `P(f) <= (5/2) V(f)` on complete `R`-trees and `l_2`-products, and
  `P_+(f) = (9/8) V(f) > V(f)` for `n >= 3` on the complete `CAT(0)` cone over
  the girth-6 Heawood graph.

The companion paper is in `paper/mathoverflow_148467.pdf` (source in
`paper/mathoverflow_148467.tex`), and metadata is in `formalization.yaml`.

## Building

Requires Lean `v4.35.0-rc2` (via `elan`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

Challenge-solution checking is configured in `comparator.json` against
`Challenge.lean` and `Solution.lean`.

## Authors and License

Authors: Shubham Milind Phal and Gemini (Google DeepMind).
Licensed under Apache-2.0 (see `LICENSE`).
