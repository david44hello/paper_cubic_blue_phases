-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases.Defs
import CubicBluePhases.Algebra.HelicityDispersion
import CubicBluePhases.Algebra.CubicTrace1D
import CubicBluePhases.Analysis.PeriodicFourier
import CubicBluePhases.Analysis.SobolevEmbedding
import CubicBluePhases.CubicStates.BluePhases
import Mathlib.Tactic

/-!
# Main Paper Theorems

Collects the exact formal statements of Theorem 1 and Theorem 2 of *Cubic Blue Phases Beat Every
One-Dimensional Pattern in Strongly Chiral Liquid Crystals at Certain Temperatures* (version 1),
using only definitions from `CubicBluePhases.Defs` and Mathlib, with complete proofs depending
only on Lean's three standard axioms.

Precision note: Theorem 2(b) proves strict supremacy of `O⁵` (`I432`) and `O⁸` (`I4₁32`, BP I)
over the isotropic liquid and every 1D periodic state *inside the explicit open regions*
`regionBP_O5 γ` and `regionBP_O8 γ` (at certain temperatures); it does not claim global optimality
among all 3D periodic lattices.
-/

public section

open MeasureTheory Complex Matrix Set
open scoped BigOperators

namespace CubicBluePhases.Paper

/-- **Theorem 1(a), Parseval helicity diagonalization (eq. (3.2)):**
    For any elastic moduli `(L₁, L₂, L₃)`, chirality `q₀`, non-degenerate lattice `A` (`A.det ≠ 0`),
    periodic field `F : PeriodicQField A`, and any choice of right-handed orthonormal triads
    `(e₁ n, e₂ n, k̂(n))` for `n ≠ 0`, the cell-averaged gradient energy equals the sum over
    `n ∈ ℤ³ \ {0}` of `∑_{m=-2}^{2} μ_m(|k(n)|) |Q̂_m(n)|²`. -/
theorem theorem1_a_helicity_parseval (L₁ L₂ L₃ q₀ : ℝ) {A : Mat3} (hA : A.det ≠ 0)
    (F : PeriodicQField A)
    (e₁ e₂ : (Fin 3 → ℤ) → Vec3)
    (htriad : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      IsRHOrthonormalTriad (e₁ n) (e₂ n)
        (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i)) :
    HasSum (fun n : Fin 3 → ℤ =>
      if n = 0 then 0
      else
        (allHelicityModes.map fun m =>
          muBranch L₁ L₂ L₃ q₀ m (vecNorm (dualWavevec A n)) *
            cfrobNormSq (helicityComponent (e₁ n) (e₂ n)
              (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i) m
              (fieldFourierCoeff F n))).sum)
      (∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t) :=
  fGrad_parseval_helicity L₁ L₂ L₃ q₀ hA F e₁ e₂ htriad

/-- **Theorem 1(a), minima of the five dispersion branches and strict dominance of `min μ_{+2}` (eq. (3.3)):**
    For `q₀ > 0` and elastic moduli `(L₁, L₂, L₃)` in the periodic coercivity cone
    `L₁ > 0, L₂ + L₃ > -3/2 L₁`, the five dispersion branch minima over `k ≥ 0` (and over all
    `k ∈ ℝ` for `m ∈ {0, +1, +2}`) satisfy:
    - `min μ_{+2}(k) = -2 L₁ q₀²` (attained at `k = 2 q₀`),
    - `min μ_{+1}(k) = -L₁² q₀² / (2 (L₁ + (L₂ + L₃)/2))` (attained at `k = q₀ L₁ / (L₁ + (L₂ + L₃)/2)`),
    - `min μ_0(k) = min_{k ≥ 0} μ_{-1}(k) = min_{k ≥ 0} μ_{-2}(k) = 0` (attained at `k = 0`),
    with strict hierarchy `-2 L₁ q₀² < min μ_{+1} < 0`, ratio `γ = gammaRatio L₁ L₂ L₃ ∈ (0, 1)`,
    and `(min μ_{+1}) / (min μ_{+2}) = γ`. -/
theorem theorem1_a_m2_dominance (L₁ L₂ L₃ q₀ : ℝ) (hq0 : 0 < q₀) (hcone : CoerciveCone L₁ L₂ L₃) :
    (∀ k : ℝ, -2 * L₁ * q₀ ^ 2 ≤ muPlus2 L₁ q₀ k) ∧
    muPlus2 L₁ q₀ (2 * q₀) = -2 * L₁ * q₀ ^ 2 ∧
    (∀ k : ℝ, -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) ≤ muPlus1 L₁ L₂ L₃ q₀ k) ∧
    muPlus1 L₁ L₂ L₃ q₀ (q₀ * L₁ / (L₁ + (L₂ + L₃) / 2)) =
      -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) ∧
    (∀ k : ℝ, 0 ≤ muZero L₁ L₂ L₃ k) ∧ muZero L₁ L₂ L₃ 0 = 0 ∧
    (∀ k : ℝ, 0 ≤ k → 0 ≤ muMinus1 L₁ L₂ L₃ q₀ k) ∧ muMinus1 L₁ L₂ L₃ q₀ 0 = 0 ∧
    (∀ k : ℝ, 0 ≤ k → 0 ≤ muMinus2 L₁ q₀ k) ∧ muMinus2 L₁ q₀ 0 = 0 ∧
    -2 * L₁ * q₀ ^ 2 < -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) ∧
    -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) < 0 ∧
    0 < gammaRatio L₁ L₂ L₃ ∧ gammaRatio L₁ L₂ L₃ < 1 ∧
    (-(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2))) / (-2 * L₁ * q₀ ^ 2) = gammaRatio L₁ L₂ L₃ := by
  have hdom := universal_m2_strict_dominance L₁ L₂ L₃ q₀ hq0 hcone
  have hm2 := dispersion_m2_min L₁ q₀
  have hm1 := dispersion_m1_min L₁ L₂ L₃ q₀
  have hm0 := dispersion_m0_min L₁ L₂ L₃
  have hmm1 := dispersion_mNeg1_min L₁ L₂ L₃ q₀
  have hmm2 := dispersion_mNeg2_min L₁ q₀
  refine ⟨fun k => (hm2 k hcone.1).1, (hm2 (2 * q₀) hcone.1).2,
    fun k => (hm1 k hcone).1, (hm1 (q₀ * L₁ / (L₁ + (L₂ + L₃) / 2)) hcone).2,
    fun k => (hm0 k hcone).1, (hm0 0 hcone).2,
    fun k hk => (hmm1 k hcone hq0 hk).1, (hmm1 0 hcone hq0 le_rfl).2,
    fun k hk => (hmm2 k hcone.1 hq0 hk).1, (hmm2 0 hcone.1 hq0 le_rfl).2,
    hdom.1, hdom.2.1, hdom.2.2.2.1, hdom.2.2.2.2, hdom.2.2.1⟩

/-- **Theorem 1(a), boundary degeneracy and fixed-`k` crossing:**
    For `L₁ > 0` and `q₀ > 0`:
    1. When `L₁ + (L₂ + L₃)/2 > 0`, the closed formula `-(L₁² q₀²) / (2 (L₁ + (L₂ + L₃)/2))`
       equals `-2 L₁ q₀²` iff `L₂ + L₃ = -(3/2) L₁`, at which boundary `μ_{+1}(k) ≥ -2 L₁ q₀²` for
       all `k` with minimum attained at `k = 4 q₀`.
    2. For any `k > 0` and `L₂ + L₃ < 0`, `μ_{+1}(k) < μ_{+2}(k)` iff `4 q₀ L₁ / |L₂ + L₃| < k`. -/
theorem theorem1_a_boundary_and_crossing (L₁ L₂ L₃ q₀ : ℝ) (hL1 : 0 < L₁) (hq0 : 0 < q₀) :
    (L₁ + (L₂ + L₃) / 2 > 0 →
      (-(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) = -2 * L₁ * q₀ ^ 2 ↔
        L₂ + L₃ = -(3 / 2) * L₁) ∧
      (L₂ + L₃ = -(3 / 2) * L₁ →
        (∀ k : ℝ, -2 * L₁ * q₀ ^ 2 ≤ muPlus1 L₁ L₂ L₃ q₀ k) ∧
        muPlus1 L₁ L₂ L₃ q₀ (4 * q₀) = -2 * L₁ * q₀ ^ 2)) ∧
    (∀ k : ℝ, 0 < k → L₂ + L₃ < 0 →
      (muPlus1 L₁ L₂ L₃ q₀ k < muPlus2 L₁ q₀ k ↔ 4 * q₀ * L₁ / |L₂ + L₃| < k)) := by
  refine ⟨fun hpos => ?_, fun k hk hneg => ?_⟩
  · have hw := m1_wall_degeneracy L₁ L₂ L₃ q₀ hL1 hq0 (by linarith)
    exact ⟨hw.1, fun hwall => ⟨(hw.2 hwall).2, (hw.2 hwall).1⟩⟩
  · unfold muPlus1 muPlus2
    have habs : |L₂ + L₃| = -(L₂ + L₃) := abs_of_neg hneg
    have hpos_abs : 0 < |L₂ + L₃| := abs_pos.mpr (ne_of_lt hneg)
    rw [div_lt_iff₀ hpos_abs, habs]
    constructor <;> intro h <;> nlinarith

/-- **Theorem 1(b), global lower bound for all periodic states and unique isotropic minimality (eq. (3.4)):**
    For every coercive `(L₁, L₂, L₃)`, `q₀, b, c > 0`, `a ∈ ℝ`, and non-degenerate lattice `A`
    (`A.det ≠ 0`):
    1. There exists `q_* ≥ 0` minimizing `φ(q) = ((a - 4 L₁ q₀²)/2) q² - (b/(3√6)) q³ + (c/4) q⁴`
       over all `q ≥ 0`, and every `F : PeriodicQField A` satisfies `φ(q_*) ≤ fLdG[F]`.
    2. Whenever `a > 4 L₁ q₀² + b² / (27 c)` (equivalently `d > 1/27`), every `F : PeriodicQField A`
       satisfies `0 ≤ fLdG[F]`, with `fLdG[F] = 0 ↔ F.Q = 0` a.e. -/
theorem theorem1_b_global_lower_bound_and_isotropic
    (L₁ L₂ L₃ q₀ a b c : ℝ) (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c)
    (hcone : CoerciveCone L₁ L₂ L₃) {A : Mat3} (hA : A.det ≠ 0) :
    (∃ qStar : ℝ, 0 ≤ qStar ∧
      (∀ q : ℝ, 0 ≤ q →
        ((a - 4 * L₁ * q₀ ^ 2) / 2) * qStar ^ 2 - (b / (3 * Real.sqrt 6)) * qStar ^ 3 + (c / 4) * qStar ^ 4 ≤
        ((a - 4 * L₁ * q₀ ^ 2) / 2) * q ^ 2 - (b / (3 * Real.sqrt 6)) * q ^ 3 + (c / 4) * q ^ 4) ∧
      ∀ F : PeriodicQField A,
        ((a - 4 * L₁ * q₀ ^ 2) / 2) * qStar ^ 2 - (b / (3 * Real.sqrt 6)) * qStar ^ 3 + (c / 4) * qStar ^ 4 ≤
          fLdG L₁ L₂ L₃ q₀ a b c F) ∧
    (4 * L₁ * q₀ ^ 2 + b ^ 2 / (27 * c) < a ↔ (1 : ℝ) / 27 < reducedTemp a b c q₀ L₁) ∧
    ((1 : ℝ) / 27 < reducedTemp a b c q₀ L₁ →
      ∀ F : PeriodicQField A,
        0 ≤ fLdG L₁ L₂ L₃ q₀ a b c F ∧
        (fLdG L₁ L₂ L₃ q₀ a b c F = 0 ↔ F.Q =ᵐ[volume] 0)) := by
  refine ⟨⟨effBulkMinArg a L₁ q₀ b c, effBulkMinArg_nonneg hb hc,
      fun q hq => effBulkPoly_ge_min hcone.1 hb hc hq,
      fun F => le_trans (fLdG_lower_bound hq0 hb hc hcone hA F).1
        (fLdG_lower_bound hq0 hb hc hcone hA F).2⟩,
    reducedTemp_gt_inv27_iff a b c q₀ L₁ hcone.1 hb hc,
    fun hd F => isotropic_unique_minimizer hq0 hb hc hcone hd hA F⟩

/-- **Theorem 2(a), sharp 5-component cubic trace inequality and all-harmonics 1D lower bound (eqs. (3.5)–(3.6)):**
    For all coercive `(L₁, L₂, L₃)`, `q₀, b, c > 0`, and `a ∈ ℝ`:
    1. Every `Q ∈ S₀³` satisfies `tr(Q³) ≤ s³/√6 + (√6/4) s r₁² - (√6/2) s r₂² + (3/(2√2)) r₁² r₂ ≤ √(3/2) ρ |Q|²`
       (strict whenever `ρ > 0`; `tr(Q³) = 0` whenever `ρ = 0`), and `√(3/2)` is the sharp supremum
       of `tr(Q³) / (ρ |Q|²)` over `{Q ∈ S₀³ : ρ > 0}`.
    2. Every 1D periodic state `F1D : Periodic1DQField P` of any period `P > 0` extends to an
       `(x, y)`-constant 3D periodic field `F3D : PeriodicQField (lattice1D P)` with
       `F3D.Q t = F1D.Q (fun _ => t 2)` and equal scaled energy `fTilde F3D = fTilde1D F1D`.
    3. Whenever `(1 - γ) κ² + d > 1/3`, `θ = theta1D κ d γ ∈ (0, 1)` and every `P > 0` and
       `F1D : Periodic1DQField P` satisfies `fTilde1D F1D ≥ 0` for `d ≥ 0` and
       `fTilde1D F1D ≥ -d² / (4 θ)` for `d < 0`. -/
theorem theorem2_a_cubic_trace_and_1D_bound
    (L₁ L₂ L₃ q₀ a b c : ℝ) (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c)
    (hcone : CoerciveCone L₁ L₂ L₃) :
    (∀ Q : Mat3, IsTracelessSymm Q →
      trCube Q ≤ s_z Q ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s_z Q * r1_z Q ^ 2 -
          (Real.sqrt 6 / 2) * s_z Q * r2_z Q ^ 2 + (3 / (2 * Real.sqrt 2)) * r1_z Q ^ 2 * r2_z Q ∧
      s_z Q ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s_z Q * r1_z Q ^ 2 -
          (Real.sqrt 6 / 2) * s_z Q * r2_z Q ^ 2 + (3 / (2 * Real.sqrt 2)) * r1_z Q ^ 2 * r2_z Q ≤
        Real.sqrt (3 / 2) * rho_z Q * frobNormSq Q ∧
      (0 < rho_z Q → trCube Q < Real.sqrt (3 / 2) * rho_z Q * frobNormSq Q) ∧
      (rho_z Q = 0 → trCube Q = 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : Mat3, IsTracelessSymm Q ∧ 0 < rho_z Q ∧ 0 < frobNormSq Q ∧
      Real.sqrt (3 / 2) - ε < trCube Q / (rho_z Q * frobNormSq Q)) ∧
    (∀ (P : ℝ), 0 < P → ∀ (F1D : Periodic1DQField P),
      ∃ F3D : PeriodicQField (lattice1D P),
        (∀ t : T3, F3D.Q t = F1D.Q (fun _ => t 2)) ∧
        fTilde L₁ L₂ L₃ q₀ a b c F3D = fTilde1D L₁ L₂ L₃ q₀ a b c F1D) ∧
    ((1 : ℝ) / 3 < (1 - gammaRatio L₁ L₂ L₃) * kappa q₀ L₁ b c ^ 2 + reducedTemp a b c q₀ L₁ →
      0 < theta1D (kappa q₀ L₁ b c) (reducedTemp a b c q₀ L₁) (gammaRatio L₁ L₂ L₃) ∧
      theta1D (kappa q₀ L₁ b c) (reducedTemp a b c q₀ L₁) (gammaRatio L₁ L₂ L₃) < 1 ∧
      ∀ (P : ℝ), 0 < P → ∀ (F1D : Periodic1DQField P),
        (0 ≤ reducedTemp a b c q₀ L₁ → 0 ≤ fTilde1D L₁ L₂ L₃ q₀ a b c F1D) ∧
        (reducedTemp a b c q₀ L₁ < 0 →
          -(reducedTemp a b c q₀ L₁ ^ 2) /
            (4 * theta1D (kappa q₀ L₁ b c) (reducedTemp a b c q₀ L₁) (gammaRatio L₁ L₂ L₃)) ≤
            fTilde1D L₁ L₂ L₃ q₀ a b c F1D)) := by
  refine ⟨fun Q hQ => ?_, trCube_sharp_supremum,
    fun P hP F1D => ⟨extend1DTo3D hP F1D, extend1DTo3D_Q hP F1D,
      fTilde_extend1DTo3D L₁ L₂ L₃ q₀ a b c hP F1D⟩, fun hwin => ?_⟩
  · have h5 := trCube_le_five_component Q hQ
    have hsp := spin2_cubic_rhosq_bound_strict (s_z Q) (r1_z Q) (r2_z Q) (Real.sqrt_nonneg _)
    dsimp only at hsp
    have hq2 : rho_z Q ^ 2 + r2_z Q ^ 2 = frobNormSq Q := by
      have hdecomp := frobNormSq_split_z Q hQ
      have hrho : rho_z Q ^ 2 = s_z Q ^ 2 + r1_z Q ^ 2 := Real.sq_sqrt (by positivity)
      linarith
    have hrho_def : Real.sqrt (s_z Q ^ 2 + r1_z Q ^ 2) = rho_z Q := rfl
    rw [hrho_def, hq2] at hsp
    exact ⟨h5, hsp.1, fun hρ => lt_of_le_of_lt h5 (hsp.2 hρ), trCube_zero_of_rho_zero Q hQ⟩
  · have hθ := theta1D_mem_Ioo hwin
    refine ⟨hθ.1, hθ.2, fun P hP F1D =>
      ⟨fun hd0 => fTilde1D_lower_bound_nonneg_d hq0 hb hc hP hcone hd0 (le_of_lt hwin) F1D,
       fun hd0 => fTilde1D_lower_bound_neg_d hq0 hb hc hP hcone hd0 hwin F1D⟩⟩

/-- **Theorem 2(b), exact properties, invariants, and regions of `O⁵` (`I432`) and `O⁸` (`I4₁32`, BP I) (eq. (3.7)):**
    For every coercive `(L₁, L₂, L₃)`, `q₀, b, c > 0`, and `a ∈ ℝ`:
    1. Both `Q_{O⁵}` and `Q_{O⁸}` are pointwise symmetric traceless (`S₀³`), divergence-free
       (`∇ · Q_G = 0`), and `-2 q₀` curl eigenfields (`∇ × Q_G = -2 q₀ Q_G`).
    2. Exact cell averages on `cubicLattice q₀`: `(12, 69/4, 1497/8)` for `O⁵` and
       `(12, 15/√2, 1347/8)` for `O⁸`, with `d_crit^{O⁵} = 529/17964` and `d_crit^{O⁸} = 50/4041`,
       `f̃_G(d) < 0 ↔ d < d_crit^G`, `f̃_G(d) ≤ cubicTrialEnergy` for all `A ≥ 0`, and realization
       of `cubicTrialEnergy` by a `PeriodicQField (cubicLattice q₀)` for every `A : ℝ`.
    3. Both `regionBP_O5 γ` and `regionBP_O8 γ` are open sets containing the explicit strip
       `κ ≥ 1 / √(3(1-γ)) ∧ 0 < d < d_crit^G`, as well as points with `d < 0` whenever
       `κ > 0` and `(1 - γ) κ² > 1/3`.
    4. Whenever `(κ, d) ∈ regionBP_O5 γ` (resp. `regionBP_O8 γ`), there is a `PeriodicQField`
       on `cubicLattice q₀` equal pointwise to `(b/c) A*(d) Q_G` whose dimensionless energy equals
       `f̃_G(d)`, is strictly negative (beating the isotropic liquid), and is strictly less than
       `f̃[F1D]` for every `P > 0` and `F1D : Periodic1DQField P`. -/
theorem theorem2_b_cubic_blue_phases
    (L₁ L₂ L₃ q₀ a b c : ℝ) (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c)
    (hcone : CoerciveCone L₁ L₂ L₃) :
    -- (1) Pointwise divergence-free and curl eigenfield identities for Q_O5 and Q_O8
    (∀ x : Vec3, IsTracelessSymm (Q_O5 q₀ x) ∧ IsTracelessSymm (Q_O8 q₀ x)) ∧
    (∀ x : Vec3, ∀ bIdx : Fin 3,
      (∑ i : Fin 3, partialDeriv3 i (fun y => Q_O5 q₀ y i bIdx) x) = 0 ∧
      (∑ i : Fin 3, partialDeriv3 i (fun y => Q_O8 q₀ y i bIdx) x) = 0) ∧
    (∀ x : Vec3, ∀ aIdx bIdx : Fin 3,
      curlAt (Q_O5 q₀) x aIdx bIdx = -2 * q₀ * Q_O5 q₀ x aIdx bIdx ∧
      curlAt (Q_O8 q₀) x aIdx bIdx = -2 * q₀ * Q_O8 q₀ x aIdx bIdx) ∧
    -- (2) Exact invariants and critical temperature thresholds
    ((∫ t : T3, frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I2_O5 ∧
     (∫ t : T3, trCube (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I3_O5 ∧
     (∫ t : T3, frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2) = I4_O5) ∧
    ((∫ t : T3, frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I2_O8 ∧
     (∫ t : T3, trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I3_O8 ∧
     (∫ t : T3, frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2) = I4_O8) ∧
    (∀ d : ℝ, (fTildeMinO5 d < 0 ↔ d < dCritO5) ∧ (fTildeMinO8 d < 0 ↔ d < dCritO8)) ∧
    (∀ d A : ℝ, 0 ≤ A →
      fTildeMinO5 d ≤ cubicTrialEnergy I2_O5 I3_O5 I4_O5 d A ∧
      fTildeMinO8 d ≤ cubicTrialEnergy I2_O8 I3_O8 I4_O8 d A) ∧
    (∀ A : ℝ,
      (∃ F : PeriodicQField (cubicLattice q₀),
        (∀ t : T3, F.Q t = ((b / c) * A) • Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ∧
        fTilde L₁ L₂ L₃ q₀ a b c F = cubicTrialEnergy I2_O5 I3_O5 I4_O5 (reducedTemp a b c q₀ L₁) A) ∧
      (∃ F : PeriodicQField (cubicLattice q₀),
        (∀ t : T3, F.Q t = ((b / c) * A) • Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ∧
        fTilde L₁ L₂ L₃ q₀ a b c F = cubicTrialEnergy I2_O8 I3_O8 I4_O8 (reducedTemp a b c q₀ L₁) A)) ∧
    -- (3) Openness, positive-d strip, and negative-d penetration of regionBP_O5 and regionBP_O8
    (IsOpen (regionBP_O5 (gammaRatio L₁ L₂ L₃)) ∧ IsOpen (regionBP_O8 (gammaRatio L₁ L₂ L₃))) ∧
    (∀ κ d : ℝ, 1 / Real.sqrt (3 * (1 - gammaRatio L₁ L₂ L₃)) ≤ κ → 0 < d → d < dCritO5 →
      (κ, d) ∈ regionBP_O5 (gammaRatio L₁ L₂ L₃)) ∧
    (∀ κ d : ℝ, 1 / Real.sqrt (3 * (1 - gammaRatio L₁ L₂ L₃)) ≤ κ → 0 < d → d < dCritO8 →
      (κ, d) ∈ regionBP_O8 (gammaRatio L₁ L₂ L₃)) ∧
    (∀ κ : ℝ, 0 < κ → (1 : ℝ) / 3 < (1 - gammaRatio L₁ L₂ L₃) * κ ^ 2 →
      (∃ d : ℝ, d < 0 ∧ (κ, d) ∈ regionBP_O5 (gammaRatio L₁ L₂ L₃)) ∧
      (∃ d : ℝ, d < 0 ∧ (κ, d) ∈ regionBP_O8 (gammaRatio L₁ L₂ L₃))) ∧
    -- (4) Strict supremacy of O⁵ and O⁸ over isotropic liquid and every 1D periodic state
    ((kappa q₀ L₁ b c, reducedTemp a b c q₀ L₁) ∈ regionBP_O5 (gammaRatio L₁ L₂ L₃) →
      ∃ F_O5 : PeriodicQField (cubicLattice q₀),
        (∀ t : T3, F_O5.Q t =
          ((b / c) * cubicBestAmp I2_O5 I3_O5 I4_O5 (reducedTemp a b c q₀ L₁)) •
            Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ∧
        fTilde L₁ L₂ L₃ q₀ a b c F_O5 = fTildeMinO5 (reducedTemp a b c q₀ L₁) ∧
        fTilde L₁ L₂ L₃ q₀ a b c F_O5 < 0 ∧
        ∀ (P : ℝ), 0 < P → ∀ (F1D : Periodic1DQField P),
          fTilde L₁ L₂ L₃ q₀ a b c F_O5 < fTilde1D L₁ L₂ L₃ q₀ a b c F1D) ∧
    ((kappa q₀ L₁ b c, reducedTemp a b c q₀ L₁) ∈ regionBP_O8 (gammaRatio L₁ L₂ L₃) →
      ∃ F_O8 : PeriodicQField (cubicLattice q₀),
        (∀ t : T3, F_O8.Q t =
          ((b / c) * cubicBestAmp I2_O8 I3_O8 I4_O8 (reducedTemp a b c q₀ L₁)) •
            Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ∧
        fTilde L₁ L₂ L₃ q₀ a b c F_O8 = fTildeMinO8 (reducedTemp a b c q₀ L₁) ∧
        fTilde L₁ L₂ L₃ q₀ a b c F_O8 < 0 ∧
        ∀ (P : ℝ), 0 < P → ∀ (F1D : Periodic1DQField P),
          fTilde L₁ L₂ L₃ q₀ a b c F_O8 < fTilde1D L₁ L₂ L₃ q₀ a b c F1D) := by
  have hdom := universal_m2_strict_dominance L₁ L₂ L₃ q₀ hq0 hcone
  have hγ_lt1 : gammaRatio L₁ L₂ L₃ < 1 := hdom.2.2.2.2
  refine ⟨fun x => ⟨Q_phi_isTracelessSymm phasesO5 q₀ x, Q_phi_isTracelessSymm phasesO8 q₀ x⟩,
    fun x bIdx => ?_, fun x aIdx bIdx => ?_,
    invariants_O5 hq0, invariants_O8 hq0,
    fun d => ⟨fTildeMinO5_lt_zero_iff d, fTildeMinO8_lt_zero_iff d⟩,
    fun d A hA => ⟨cubicTrialEnergy_ge_min I2_O5 I3_O5 I4_O5 d A
        (by unfold I2_O5; norm_num) (by unfold I3_O5; norm_num) (by unfold I4_O5; norm_num) hA,
      cubicTrialEnergy_ge_min I2_O8 I3_O8 I4_O8 d A
        (by unfold I2_O8; norm_num) (by unfold I3_O8; positivity) (by unfold I4_O8; norm_num) hA⟩,
    fun A => ⟨⟨trialO5Field hq0 b c A, trialO5Field_Q hq0 b c A, fTilde_trialO5 hq0 hb hc hcone.1 A⟩,
      ⟨trialO8Field hq0 b c A, trialO8Field_Q hq0 b c A, fTilde_trialO8 hq0 hb hc hcone.1 A⟩⟩,
    ⟨isOpen_regionBP_O5 (gammaRatio L₁ L₂ L₃), isOpen_regionBP_O8 (gammaRatio L₁ L₂ L₃)⟩,
    fun κ d hκ hd0 hdc => strip_subset_regionBP_O5 hγ_lt1 hκ hd0 hdc,
    fun κ d hκ hd0 hdc => strip_subset_regionBP_O8 hγ_lt1 hκ hd0 hdc,
    fun κ hκ hwin => by
      have h3pos : 0 < 3 * (1 - gammaRatio L₁ L₂ L₃) := by linarith
      have hsq_pos : 0 < Real.sqrt (3 * (1 - gammaRatio L₁ L₂ L₃)) := Real.sqrt_pos.mpr h3pos
      have hκ_gt : 1 / Real.sqrt (3 * (1 - gammaRatio L₁ L₂ L₃)) < κ := by
        rw [div_lt_iff₀ hsq_pos]
        have hsq : Real.sqrt (3 * (1 - gammaRatio L₁ L₂ L₃)) ^ 2 = 3 * (1 - gammaRatio L₁ L₂ L₃) :=
          Real.sq_sqrt (le_of_lt h3pos)
        have h1lt : 1 < (κ * Real.sqrt (3 * (1 - gammaRatio L₁ L₂ L₃))) ^ 2 := by
          rw [mul_pow, hsq]; nlinarith
        nlinarith [mul_pos hκ hsq_pos, h1lt]
      exact ⟨exists_neg_d_in_regionBP_O5 hγ_lt1 hκ_gt,
        exists_neg_d_in_regionBP_O8 hγ_lt1 hκ_gt⟩,
    fun hreg => ⟨trialO5Field hq0 b c (cubicBestAmp I2_O5 I3_O5 I4_O5 (reducedTemp a b c q₀ L₁)),
      trialO5Field_Q hq0 b c _, O5_beats_isotropic_and_1D hq0 hb hc hcone hreg⟩,
    fun hreg => ⟨trialO8Field hq0 b c (cubicBestAmp I2_O8 I3_O8 I4_O8 (reducedTemp a b c q₀ L₁)),
      trialO8Field_Q hq0 b c _, O8_beats_isotropic_and_1D hq0 hb hc hcone hreg⟩⟩
  · constructor
    · simp_rw [Q_O5, Q_phi_partialDeriv]; exact dQ_phi_div_zero phasesO5 q₀ x bIdx
    · simp_rw [Q_O8, Q_phi_partialDeriv]; exact dQ_phi_div_zero phasesO8 q₀ x bIdx
  · constructor
    · have hc := dQ_phi_curl_eq phasesO5 q₀ x aIdx bIdx
      fin_cases aIdx <;> simpa [curlAt, Q_O5, Q_phi_partialDeriv] using hc
    · have hc := dQ_phi_curl_eq phasesO8 q₀ x aIdx bIdx
      fin_cases aIdx <;> simpa [curlAt, Q_O8, Q_phi_partialDeriv] using hc

end CubicBluePhases.Paper
