-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases.Defs
public import CubicBluePhases.Paper.Statements
import CubicBluePhases.Algebra.HelicityDispersion
import CubicBluePhases.Algebra.CubicTrace1D
import CubicBluePhases.Analysis.PeriodicFourier
import CubicBluePhases.Analysis.SobolevEmbedding
import CubicBluePhases.CubicStates.BluePhases
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete Non-Vacuous Witnesses

Verifies that all hypotheses of Theorem 1 and Theorem 2 are simultaneously satisfiable on concrete,
non-degenerate physical parameters and non-zero periodic fields:
1. Coercive parameters `(L₁=1, L₂=0, L₃=0, q₀=1/2, b=1, c=1, a=101/100)` giving `γ = 1/4`, `κ = 1`,
   `d = 1/100 ∈ (0, 50/4041) ⊂ (0, 529/17964)`, which lies inside BOTH `regionBP_O5 (1/4)` and
   `regionBP_O8 (1/4)` (explicit non-zero `O⁵` and `O⁸` fields with strictly negative energy
   beating the isotropic liquid and every 1D periodic state, including a concrete non-zero 1D
   cholesteric helix!).
2. Concrete high-temperature isotropic minimality witness `(L₁=1, L₂=0, L₃=0, q₀=1/2, b=1, c=1, a=26/25)`
   giving `d = 1/25 > 1/27`, where `Q ≡ 0` is the unique minimizer.
-/

public section

open MeasureTheory Matrix
open scoped BigOperators

namespace CubicBluePhases.Witness

/-- Concrete coercive elastic parameters `(L₁, L₂, L₃) = (1, 0, 0)` with `γ = 1/4`. -/
theorem witness_coerciveCone : CoerciveCone 1 0 0 := by
  unfold CoerciveCone; norm_num

theorem witness_gammaRatio : gammaRatio 1 0 0 = 1 / 4 := by
  unfold gammaRatio; norm_num

theorem witness_kappa : kappa (1 / 2) 1 1 1 = 1 := by
  unfold kappa; norm_num

theorem witness_reducedTemp_BP : reducedTemp (101 / 100) 1 1 (1 / 2) 1 = 1 / 100 := by
  unfold reducedTemp; rw [witness_kappa]; norm_num

theorem witness_reducedTemp_iso : reducedTemp (26 / 25) 1 1 (1 / 2) 1 = 1 / 25 := by
  unfold reducedTemp; rw [witness_kappa]; norm_num

/-- Concrete point `(κ, d) = (1, 1/100)` lies inside BOTH `regionBP_O5 (1/4)` and `regionBP_O8 (1/4)`. -/
theorem witness_in_both_BP_regions :
    (kappa (1 / 2) 1 1 1, reducedTemp (101 / 100) 1 1 (1 / 2) 1) ∈ regionBP_O5 (gammaRatio 1 0 0) ∧
    (kappa (1 / 2) 1 1 1, reducedTemp (101 / 100) 1 1 (1 / 2) 1) ∈ regionBP_O8 (gammaRatio 1 0 0) := by
  rw [witness_kappa, witness_reducedTemp_BP, witness_gammaRatio]
  have hγ : (1 / 4 : ℝ) < 1 := by norm_num
  have hκ : 1 / Real.sqrt (3 * (1 - (1 / 4 : ℝ))) ≤ 1 := by
    have hpos : 0 < Real.sqrt (3 * (1 - (1 / 4 : ℝ))) := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hpos, one_mul]
    have h1 : (1 : ℝ) ≤ 3 * (1 - 1 / 4) := by norm_num
    simpa using Real.sqrt_le_sqrt h1
  exact ⟨strip_subset_regionBP_O5 hγ hκ (by norm_num) (by unfold dCritO5; norm_num),
    strip_subset_regionBP_O8 hγ hκ (by norm_num) (by unfold dCritO8; norm_num)⟩

/-- Non-zero 1D cholesteric helix of period `P = 2π` as a concrete `Periodic1DQField (2 * Real.pi)`:
    `Q(z) = diag(cos z, -cos z, 0) + (sin z) (e_x ⊗ e_y + e_y ⊗ e_x)`. -/
private noncomputable def helix1DMat (z : ℝ) : Mat3 :=
  !![Real.cos z, Real.sin z, 0;
     Real.sin z, -Real.cos z, 0;
     0, 0, 0]

private noncomputable def dHelix1DMat (z : ℝ) : Mat3 :=
  !![-Real.sin z, Real.cos z, 0;
     Real.cos z, Real.sin z, 0;
     0, 0, 0]

/-- Concrete non-zero 1D periodic cholesteric helix witness in `Periodic1DQField (2 * Real.pi)`. -/
noncomputable def witnessHelix1D : Periodic1DQField (2 * Real.pi) where
  Q := fun t => helix1DMat (2 * Real.pi * torus1Rep t)
  dQ := fun t => dHelix1DMat (2 * Real.pi * torus1Rep t)
  hS0 := fun t => by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [helix1DMat]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, helix1DMat]
  hWeak := by
    intro i j
    have hP : (0 : ℝ) < 2 * Real.pi := by positivity
    have hC1 : ContDiff ℝ 1 (fun z : ℝ => helix1DMat z i j) := by
      fin_cases i <;> fin_cases j <;> simp only [helix1DMat, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
      · exact contDiff_const
      · exact Real.contDiff_sin
      · exact Real.contDiff_cos.neg
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
    have hper : ∀ z : ℝ, helix1DMat (z + 2 * Real.pi) i j = helix1DMat z i j := by
      intro z
      fin_cases i <;> fin_cases j <;> simp [helix1DMat, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hder : ∀ z : ℝ, deriv (fun w : ℝ => helix1DMat w i j) z = dHelix1DMat z i j := by
      intro z
      fin_cases i <;> fin_cases j <;>
        simp [helix1DMat, dHelix1DMat, Real.deriv_cos, Real.deriv_sin, deriv_const]
    simpa [hder] using hasPeriodic1DWeakDeriv_of_contDiff hP hC1 hper

/-- Both concrete optimal cubic blue-phase fields `O⁵` and `O⁸` have strictly negative energy at
    `(κ, d) = (1, 1/100)` (`γ = 1/4`) and strictly beat the non-zero 1D cholesteric helix
    `witnessHelix1D` (whose energy is `≥ 0`). -/
theorem witness_BP_beats_helix1D :
    ∃ (F_O5 F_O8 : PeriodicQField (cubicLattice (1 / 2))),
      (∀ t : T3, F_O5.Q t =
        ((1 / 1) * cubicBestAmp I2_O5 I3_O5 I4_O5 (reducedTemp (101 / 100) 1 1 (1 / 2) 1)) •
          Q_O5 (1 / 2) ((cubicLattice (1 / 2)).mulVec (torusRep t))) ∧
      (∀ t : T3, F_O8.Q t =
        ((1 / 1) * cubicBestAmp I2_O8 I3_O8 I4_O8 (reducedTemp (101 / 100) 1 1 (1 / 2) 1)) •
          Q_O8 (1 / 2) ((cubicLattice (1 / 2)).mulVec (torusRep t))) ∧
      fTilde 1 0 0 (1 / 2) (101 / 100) 1 1 F_O5 < 0 ∧
      fTilde 1 0 0 (1 / 2) (101 / 100) 1 1 F_O8 < 0 ∧
      0 ≤ fTilde1D 1 0 0 (1 / 2) (101 / 100) 1 1 witnessHelix1D ∧
      fTilde 1 0 0 (1 / 2) (101 / 100) 1 1 F_O5 <
        fTilde1D 1 0 0 (1 / 2) (101 / 100) 1 1 witnessHelix1D ∧
      fTilde 1 0 0 (1 / 2) (101 / 100) 1 1 F_O8 <
        fTilde1D 1 0 0 (1 / 2) (101 / 100) 1 1 witnessHelix1D := by
  have hthm2b := Paper.theorem2_b_cubic_blue_phases 1 0 0 (1 / 2) (101 / 100) 1 1
    (by norm_num) (by norm_num) (by norm_num) witness_coerciveCone
  have hreg := witness_in_both_BP_regions
  obtain ⟨F_O5, hO5_Q, _, hO5_neg, hO5_beats⟩ := hthm2b.2.2.2.2.2.2.2.2.2.2.2.2.1 hreg.1
  obtain ⟨F_O8, hO8_Q, _, hO8_neg, hO8_beats⟩ := hthm2b.2.2.2.2.2.2.2.2.2.2.2.2.2 hreg.2
  have hthm2a := Paper.theorem2_a_cubic_trace_and_1D_bound 1 0 0 (1 / 2) (101 / 100) 1 1
    (by norm_num) (by norm_num) (by norm_num) witness_coerciveCone
  have hwin : (1 : ℝ) / 3 < (1 - gammaRatio 1 0 0) * kappa (1 / 2) 1 1 1 ^ 2 +
      reducedTemp (101 / 100) 1 1 (1 / 2) 1 := by
    rw [witness_gammaRatio, witness_kappa, witness_reducedTemp_BP]; norm_num
  have h1d_nn : 0 ≤ fTilde1D 1 0 0 (1 / 2) (101 / 100) 1 1 witnessHelix1D :=
    (hthm2a.2.2.2 hwin).2.2 (2 * Real.pi) (by positivity) witnessHelix1D |>.1
      (by rw [witness_reducedTemp_BP]; norm_num)
  exact ⟨F_O5, F_O8, hO5_Q, hO8_Q, hO5_neg, hO8_neg, h1d_nn,
    hO5_beats (2 * Real.pi) (by positivity) witnessHelix1D,
    hO8_beats (2 * Real.pi) (by positivity) witnessHelix1D⟩

/-- Concrete non-zero constant traceless symmetric 3D field `Q ≡ diag(1, -1, 0)` on `ℤ³`. -/
private def constNonzeroMat : Mat3 :=
  !![(1 : ℝ), 0, 0; 0, -1, 0; 0, 0, 0]

noncomputable def witnessConst3D : PeriodicQField (1 : Mat3) where
  Q := fun _ => constNonzeroMat
  dQ := fun _ _ => 0
  hS0 := fun _ => by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [constNonzeroMat]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, constNonzeroMat]
  hWeak := fun i j => by
    have hw := hasPeriodicWeakGrad_of_contDiff (A := (1 : Mat3)) (by simp)
      (contDiff_const : ContDiff ℝ 1 (fun _ : Vec3 => constNonzeroMat i j))
      (fun _ _ => rfl)
    have hpd : ∀ p x, partialDeriv3 p (fun _ : Vec3 => constNonzeroMat i j) x = 0 := fun p x => by
      simp [partialDeriv3]
    simpa [hpd] using hw

/-- Concrete non-vacuous witness of Theorem 1(b) isotropic unique minimality at `d = 1/25 > 1/27`
    for the non-zero periodic 3D field `witnessConst3D`. -/
theorem witness_isotropic_minimality :
    0 < fLdG 1 0 0 (1 / 2) (26 / 25) 1 1 witnessConst3D := by
  have hA : (1 : Mat3).det ≠ 0 := by simp
  have hthm1b := Paper.theorem1_b_global_lower_bound_and_isotropic 1 0 0 (1 / 2) (26 / 25) 1 1
    (by norm_num) (by norm_num) (by norm_num) witness_coerciveCone hA
  have hd : (1 : ℝ) / 27 < reducedTemp (26 / 25) 1 1 (1 / 2) 1 := by
    rw [witness_reducedTemp_iso]; norm_num
  have hiso := hthm1b.2.2 hd witnessConst3D
  refine lt_of_le_of_ne hiso.1 (Ne.symm fun hzero => ?_)
  have hae0 := hiso.2.mp hzero
  have hcontra : ∀ᵐ _t : T3, (1 : ℝ) = 0 := by
    filter_upwards [hae0] with t ht
    have h00 := congr_fun (congr_fun ht 0) 0
    simp [witnessConst3D, constNonzeroMat] at h00
  obtain ⟨_, h10⟩ := hcontra.exists
  norm_num at h10

end CubicBluePhases.Witness
