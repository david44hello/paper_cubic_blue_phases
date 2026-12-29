<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check in Lean's own kernel | passed |
| nanoda | an independent proof checker | passed |
| Comparator | the 6 proved theorems are exactly the ones stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_cubic_blue_phases/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization — Cubic Blue Phases Beat Every One-Dimensional Pattern in Strongly Chiral Liquid Crystals at Certain Temperatures

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_cubic_blue_phases).

## What is proved

This Lean 4 (`v4.37.1`) package proves both main theorems of the paper (Theorems 1 and 2, equations (3.2)–(3.7); the cone (3.1) is taken as a hypothesis, and neither direction of its equivalence with coercivity is formalized) in 6 compared statements, collected in [`CubicBluePhases/Paper/Statements.lean`](CubicBluePhases/Paper/Statements.lean). Theorems 1(b), 2(a), and 2(b) are proved for `q₀, b, c > 0`, `a ∈ ℝ`, and `(L₁, L₂, L₃)` in the cone (3.1); Theorem 1(b) holds on every non-degenerate lattice with `A.det ≠ 0`. Throughout, all energies (`f_LdG` and dimensionless `f̃ = (c³/b⁴) f_LdG`) are cell-averaged energies per unit volume (per unit length in 1D), with zero reference energy at the isotropic liquid `Q = 0`. All definitions used by the compared statements live in [`CubicBluePhases/Defs.lean`](CubicBluePhases/Defs.lean). Every proof is derived directly from Mathlib using only Lean's three standard axioms, with no external numerical checks and no `native_decide` (the finite Fourier mode sums for the cell averages are evaluated inside Lean's kernel by `decide`).

- **Theorem 1(a)** (`theorem1_a_helicity_parseval`, `theorem1_a_m2_dominance`, `theorem1_a_boundary_and_crossing`): Parseval diagonalization of the periodic chiral Landau–de Gennes gradient energy on any non-degenerate 3-torus `ℝ³ / (A ℤ³)` into the five spin-2 helicity branches `μ_m(|k|)` (including periodic `L₃` integration by parts); for `q₀ > 0` and `(L₁, L₂, L₃)` in the cone `L₁ > 0, L₂ + L₃ > -(3/2) L₁`, exact minima of the five branches with the minimum over `k ≥ 0` of the `m = +2` branch strictly below the minima of the other four branches and ratio `γ ∈ (0, 1)`; boundary degeneracy at `L₂ + L₃ = -(3/2) L₁` (`k = 4 q₀`); and the fixed-`k` crossing criterion for `k > 0` and `L₂ + L₃ < 0`.
- **Theorem 1(b)** (`theorem1_b_global_lower_bound_and_isotropic`): the non-truncated global lower bound on `f_LdG[Q]` over all `Q ∈ H¹_per(𝕋³; S₀³)` (using a direct library proof of `H¹_per(𝕋³) ⊆ L⁴(𝕋³)` as membership — no norm estimate is stated for general `H¹_per` fields — so the quartic bulk energy is integrable) and the proof that the isotropic liquid `Q = 0` a.e. is the unique global minimizer whenever `a > 4 L₁ q₀² + b² / (27 c)`, equivalently `d > 1/27`.
- **Theorem 2(a)** (`theorem2_a_cubic_trace_and_1D_bound`): the sharp 5-component cubic trace inequality `tr(Q³) ≤ √(3/2) ρ |Q|²` on `S₀³` (strict for `ρ > 0`, zero for `ρ = 0`, with sharp supremum `√(3/2)` over `{Q ∈ S₀³ : ρ > 0}`); extension of every 1D periodic state `Q(z) ∈ H¹_per(ℝ / P ℤ; S₀³)` of arbitrary period `P > 0` to an `(x, y)`-constant 3D periodic field on `diag(1, 1, P)` with the same scaled energy `f̃`; and, whenever `(1 - γ) κ² + d > 1/3`, the all-harmonics lower bound `f̃[Q(z)] ≥ 0` for `d ≥ 0` and `f̃[Q(z)] ≥ -d² / (4 θ)` for `d < 0` with `θ ∈ (0, 1)`.
- **Theorem 2(b)** (`theorem2_b_cubic_blue_phases`): pointwise symmetric-traceless, divergence-free (`∇ · Q_G = 0`), and Beltrami curl-eigenfield (`∇ × Q_G = -2 q₀ Q_G`) proofs for the explicit 6-wave fields `Q_{O⁵}` and `Q_{O⁸}`; exact kernel-verified cell averages `(12, 69/4, 1497/8)` for `O⁵` and `(12, 15/√2, 1347/8)` for `O⁸` with exact critical thresholds `d_crit^{O⁵} = 529/17964` and `d_crit^{O⁸} = 50/4041`; exact trial-energy realization for the explicit fields `(b/c) A Q_G` at every real amplitude `A` and minimality of `f̃_G(d)` for `A ≥ 0`; openness of `regionBP_O5 γ` and `regionBP_O8 γ`, containment of the positive-`d` strip `κ ≥ 1 / √(3(1-γ))` with `0 < d < d_crit^G`, and existence of points with `d < 0` whenever `κ > 0` and `(1 - γ) κ² > 1/3`; and strict supremacy of the optimal trial fields `(b/c) A*(d) Q_{O⁵}` and `(b/c) A*(d) Q_{O⁸}` over the isotropic liquid (`0`) and every 1D periodic state of any period `P > 0` *inside those explicit open regions* (at certain temperatures).

Neither the paper nor this formalization claims global optimality of `O⁵` or `O⁸` among all three-dimensional periodic lattices, or supremacy outside the explicit regions `regionBP_O5 γ` and `regionBP_O8 γ`.

Concrete non-vacuous witnesses in [`CubicBluePhases/Witness.lean`](CubicBluePhases/Witness.lean) verify the hypotheses of Theorems 1(b), 2(a) (for `d ≥ 0`), and 2(b) on explicit parameters with `L₂ + L₃ = 0` and `d > 0`: at `κ = 1, d = 1/100, γ = 1/4`, the explicit optimal `O⁵` and `O⁸` trial fields have strictly negative energy and strictly beat a concrete non-zero 1D cholesteric helix of period `2π`, and at `d = 1/25 > 1/27` a non-zero constant 3D field has strictly positive energy.

## What is assumed

No outside result is assumed.

Every hypothesis in the compared statements specifies the physical parameters, the non-degenerate period lattice `A` (`A.det ≠ 0`), the periodic Sobolev state class defined in [`CubicBluePhases/Defs.lean`](CubicBluePhases/Defs.lean), or, in `theorem1_a_helicity_parseval`, a choice of right-handed orthonormal triads `(e₁(n), e₂(n), k̂(n))` for `n ≠ 0` (such triads exist for every nonzero wavevector, proved in the library as `exists_rhOrthonormalTriad`). See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for how each Lean definition corresponds to the paper.

## What is not formalized

- **Equivalence of the cone (3.1) with coercivity:** the inequalities `L₁ > 0, L₂ + L₃ > -(3/2) L₁` are taken as the hypothesis `CoerciveCone`; neither direction of the equivalence between (3.1) and coercivity of the gradient energy is formalized.
- **Spin-2 basis completeness and Theorem 2(a) approach path:** the compared statements do not separately state that the `M_m` form an orthonormal basis summing to `Q̂(k)` (the library proves Parseval norm addition), nor the explicit approach path `r₁ = 0, r₂ = 1, s ↑ 0⁻` in Theorem 2(a) (used inside the proof of sharpness, not part of the statement).
- **Crystallographic space-group actions and Step 2.4 prose remarks:** Lean proves the pointwise differential identities, exact cell-averaged invariants, and energy supremacy directly for the explicit six-wave fields `Q_{O⁵}` and `Q_{O⁸}` of equations (2.5)–(2.6); it does not formalize the crystallographic action of the 24-element cubic rotation group `O` (`I432`) or the non-symmorphic `4₁` screw axes (`I4₁32`), nor the prose mode counts (48 triads, 540 quartets) and point values (`Q_{O⁵}(x₀) = 0`, `Q_{O⁵}(0) = diag(-2, 4, -2)`).
- **Dimensionless lower bound in Section 1.2:** Theorem 1(b) states the exact dimensional lower bound (eq. (3.4)) and the equivalence `a > 4 L₁ q₀² + b² / (27 c) ↔ d > 1/27`; the rescaled dimensionless display in Section 1.2 is not stated separately.
- **Section 6 (`τ[Q]` remarks and open question) and decimal approximations:** Lean proves the exact rational thresholds `529/17964` and `50/4041` and exact algebraic expressions; the paper's decimal approximations (`≈ 0.0294478`, `≈ 0.0123732`, `d ≈ -0.189`, `d ≈ -0.126`, `τ[Q_{O⁵}] ≈ 0.795`, `τ[Q_{O⁸}] ≈ 0.334`) and Section 6 (the claims on `τ[Q]` as well as the open question on `τ_*`) are not formalized.
- **Section 5 numerical illustrations:** the FFT numerical minimizations in Table 2, the random-initial-state runs, the helicity fraction `h(k)`, Figure 1, and Table 1 are illustrations and not part of the proofs.

[`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) maps each compared statement to its place in version 1 of the paper.

## How to verify

Install [elan](https://github.com/leanprover/elan) (it selects the exact Lean version from `lean-toolchain`). Then run in this directory:

```bash
lake exe cache get && lake build CubicBluePhases RegistryChallenge RegistrySolution && lake env lean PrintAxioms.lean
```

Expected: `Build completed successfully`, followed by the types and axiom lists of all 6 compared statements and 2 concrete witnesses, each using only Lean's three standard axioms. `RegistryChallenge.lean` states the 6 compared theorems without proofs, so the build reports `declaration uses 'sorry'` for that file and for no other. To verify that the proved theorems match the independent statements, run `lake comparator` with `comparator.json`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
