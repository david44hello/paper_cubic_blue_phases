-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases.Defs
public import CubicBluePhases.Algebra.HelicityDispersion
public import CubicBluePhases.Algebra.CubicTrace1D
public import CubicBluePhases.Analysis.PeriodicFourier
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Cubic Blue Phases `O⁵` (`I432`) and `O⁸` (`I4₁32`, BP I) — Theorem 2(b)

Proves from Mathlib using only Lean's three standard axioms:
1. The six `<110>` frames `(e₁^{(j)}, e₂^{(j)}, k̂_j)` are right-handed orthonormal triads.
2. For every phase vector `ϕ : Fin 6 → ℝ` and `q₀ > 0`, `Q_phi ϕ q₀` is pointwise in `S₀³`, `C¹`,
   periodic on `cubicLattice q₀ = (√2 π / q₀) I₃`, divergence-free (`∇ · Q_φ ≡ 0`), and a pure
   `-2 q₀` curl eigenfield (`∇ × Q_φ ≡ -2 q₀ Q_φ`).
3. Kernel-verified exact 12-mode integer arithmetic over `ℤ[√2, i]` (for `4 * Q_G`) computing the
   exact cell averages:
   - `O⁵` (`I432`): `I₂ = 12`, `I₃ = 69/4`, `I₄ = 1497/8`.
   - `O⁸` (`I4₁32`, BP I): `I₂ = 12`, `I₃ = 15/√2`, `I₄ = 1347/8`.
4. Exact scaled energies `f̃[(b/c) A Q_G] = (d/2) I₂ A² - (1/3) I₃ A³ + (1/4) I₄ A⁴` for both
   `O⁵` and `O⁸`, and Theorem 2(b) strict supremacy over the isotropic liquid and every 1D periodic
   state throughout the explicit open regions `regionBP_O5 γ` and `regionBP_O8 γ`.
-/

public section

open MeasureTheory Complex Matrix Set
open scoped BigOperators

namespace CubicBluePhases

/-! ### 1. Six `<110>` Orthonormal Frames and Pointwise Properties of `Q_phi` -/

/-- Integer wavevector `kInt6 j ∈ ℤ³` satisfying `kHat6 j = (1/√2) kInt6 j`. -/
def kInt6 : Fin 6 → (Fin 3 → ℤ)
  | ⟨0, _⟩ => ![1, 1, 0]
  | ⟨1, _⟩ => ![1, -1, 0]
  | ⟨2, _⟩ => ![0, 1, 1]
  | ⟨3, _⟩ => ![0, 1, -1]
  | ⟨4, _⟩ => ![1, 0, 1]
  | ⟨5, _⟩ => ![-1, 0, 1]

/-- All six `<110>` frames `(e1_6 j, e2_6 j, kHat6 j)` are right-handed orthonormal triads. -/
theorem isRHOrthonormalTriad_6 (j : Fin 6) :
    IsRHOrthonormalTriad (e1_6 j) (e2_6 j) (kHat6 j) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases j <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try ext i; fin_cases i) <;>
    (simp [vecNormSq, vecDot, vecCross, e1_6, e2_6, kHat6, Fin.sum_univ_three];
     first | done | (field_simp [hsq2_ne]; nlinarith [hsq2]))

/-- Cross-product identities `k̂ × e₁ = e₂` and `k̂ × e₂ = -e₁` for any RH orthonormal triad. -/
theorem rhTriad_cross_kHat {e₁ e₂ kHat : Vec3} (h : IsRHOrthonormalTriad e₁ e₂ kHat) :
    vecCross kHat e₁ = e₂ ∧ vecCross kHat e₂ = fun i => -e₁ i := by
  rcases h with ⟨h1, h2, h3, h12, h13, h23, hcr⟩
  have h1' : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    simpa [vecNormSq, vecDot, Fin.sum_univ_three, sq] using h1
  have h2' : e₂ 0 ^ 2 + e₂ 1 ^ 2 + e₂ 2 ^ 2 = 1 := by
    simpa [vecNormSq, vecDot, Fin.sum_univ_three, sq] using h2
  have h12' : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
    simpa [vecDot, Fin.sum_univ_three] using h12
  have hc0 : kHat 0 = e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 := (congr_fun hcr 0).symm
  have hc1 : kHat 1 = e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2 := (congr_fun hcr 1).symm
  have hc2 : kHat 2 = e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 := (congr_fun hcr 2).symm
  constructor
  · ext i; fin_cases i <;> simp only [vecCross, hc0, hc1, hc2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.mk_zero, Fin.mk_one]
    · linear_combination e₂ 0 * h1' - e₁ 0 * h12'
    · linear_combination e₂ 1 * h1' - e₁ 1 * h12'
    · change (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) * e₁ 1 - (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) * e₁ 0 = e₂ 2
      linear_combination e₂ 2 * h1' - e₁ 2 * h12'
  · ext i; fin_cases i <;> simp only [vecCross, hc0, hc1, hc2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.mk_zero, Fin.mk_one]
    · linear_combination -e₁ 0 * h2' + e₂ 0 * h12'
    · linear_combination -e₁ 1 * h2' + e₂ 1 * h12'
    · change (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) * e₂ 1 - (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) * e₂ 0 = -e₁ 2
      linear_combination -e₁ 2 * h2' + e₂ 2 * h12'

/-- Helper matrices `A_j = e₁⊗e₁ - e₂⊗e₂` and `B_j = e₁⊗e₂ + e₂⊗e₁`. -/
noncomputable def modeMatA (j : Fin 6) : Mat3 :=
  outerR (e1_6 j) (e1_6 j) - outerR (e2_6 j) (e2_6 j)

noncomputable def modeMatB (j : Fin 6) : Mat3 :=
  outerR (e1_6 j) (e2_6 j) + outerR (e2_6 j) (e1_6 j)

theorem Q_phi_isTracelessSymm (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (x : Vec3) :
    IsTracelessSymm (Q_phi ϕ q₀ x) := by
  unfold Q_phi
  constructor
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, outerR]
    refine Finset.sum_congr rfl fun j _ => by ring
  · simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases isRHOrthonormalTriad_6 j with ⟨h1, h2, _, h12, _, _, _⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, outerR,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htrA : (∑ i : Fin 3, e1_6 j i * e1_6 j i) - (∑ i : Fin 3, e2_6 j i * e2_6 j i) = 0 := by
      change vecNormSq (e1_6 j) - vecNormSq (e2_6 j) = 0; linarith
    have htrB : (∑ i : Fin 3, e1_6 j i * e2_6 j i) + (∑ i : Fin 3, e2_6 j i * e1_6 j i) = 0 := by
      have hsym : ∑ i : Fin 3, e2_6 j i * e1_6 j i = ∑ i : Fin 3, e1_6 j i * e2_6 j i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hsym]
      change vecDot (e1_6 j) (e2_6 j) + vecDot (e1_6 j) (e2_6 j) = 0
      linarith
    linear_combination Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * htrA +
      Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * htrB

theorem cubicLattice_det_ne_zero {q₀ : ℝ} (hq0 : 0 < q₀) : (cubicLattice q₀).det ≠ 0 := by
  unfold cubicLattice
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  positivity

theorem vecDot_kHat6_cubicLattice {q₀ : ℝ} (hq0 : 0 < q₀) (j : Fin 6) (y : Vec3) :
    2 * q₀ * vecDot (kHat6 j) ((cubicLattice q₀).mulVec y) =
      2 * Real.pi * ∑ i : Fin 3, (kInt6 j i : ℝ) * y i := by
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hlat : (cubicLattice q₀).mulVec y = fun i => (Real.sqrt 2 * Real.pi / q₀) * y i := by
    ext i
    simp [cubicLattice, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hlat]
  fin_cases j <;>
    (simp [vecDot, kHat6, kInt6, Fin.sum_univ_three];
     field_simp [ne_of_gt hq0, hsq2_ne])

theorem Q_phi_isLatticePeriodic {q₀ : ℝ} (hq0 : 0 < q₀) (ϕ : Fin 6 → ℝ) (a b : Fin 3) :
    IsLatticePeriodic (cubicLattice q₀) (fun x => Q_phi ϕ q₀ x a b) := by
  intro x m
  unfold Q_phi
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : 2 * q₀ * vecDot (kHat6 j) (x + (cubicLattice q₀).mulVec (fun l => (m l : ℝ))) + ϕ j =
      (2 * q₀ * vecDot (kHat6 j) x + ϕ j) +
      ((∑ i : Fin 3, kInt6 j i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
    have hadd : vecDot (kHat6 j) (x + (cubicLattice q₀).mulVec (fun l => (m l : ℝ))) =
        vecDot (kHat6 j) x + vecDot (kHat6 j) ((cubicLattice q₀).mulVec (fun l => (m l : ℝ))) := by
      simp [vecDot, mul_add, Finset.sum_add_distrib]
    rw [hadd, mul_add, vecDot_kHat6_cubicLattice hq0 j]
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Explicit classical partial derivative `∂_i (Q_φ)_{ab}(x)`. -/
noncomputable def dQ_phi (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (i : Fin 3) (x : Vec3) : Mat3 :=
  ∑ j : Fin 6,
    (2 * q₀ * kHat6 j i) •
      ((-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j)) • modeMatA j +
        Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) • modeMatB j)

private theorem Q_phi_entry_eq (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (a b : Fin 3) (x : Vec3) :
    Q_phi ϕ q₀ x a b =
      ∑ j : Fin 6, (Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j a b +
        Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j a b) := by
  unfold Q_phi modeMatA modeMatB
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

private noncomputable def modePhaseCLM (q₀ : ℝ) (j : Fin 6) : Vec3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => 2 * q₀ * vecDot (kHat6 j) x
      map_add' := fun x y => by simp [vecDot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }

private theorem modePhaseCLM_apply (q₀ : ℝ) (j : Fin 6) (x : Vec3) :
    modePhaseCLM q₀ j x = 2 * q₀ * vecDot (kHat6 j) x := rfl

theorem Q_phi_contDiff (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (a b : Fin 3) :
    ContDiff ℝ 1 (fun x : Vec3 => Q_phi ϕ q₀ x a b) := by
  have hfun : (fun x : Vec3 => Q_phi ϕ q₀ x a b) = fun x =>
      ∑ j : Fin 6, (Real.cos (modePhaseCLM q₀ j x + ϕ j) * modeMatA j a b +
        Real.sin (modePhaseCLM q₀ j x + ϕ j) * modeMatB j a b) := by
    ext x; simp only [modePhaseCLM_apply]; exact Q_phi_entry_eq ϕ q₀ a b x
  rw [hfun]
  refine ContDiff.sum fun j _ => ?_
  have harg : ContDiff ℝ 1 (fun x : Vec3 => modePhaseCLM q₀ j x + ϕ j) :=
    (modePhaseCLM q₀ j).contDiff.add contDiff_const
  exact ((Real.contDiff_cos.comp harg).mul contDiff_const).add
    ((Real.contDiff_sin.comp harg).mul contDiff_const)

theorem Q_phi_partialDeriv (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (i a b : Fin 3) (x : Vec3) :
    partialDeriv3 i (fun y => Q_phi ϕ q₀ y a b) x = dQ_phi ϕ q₀ i x a b := by
  have hfun : (fun y : Vec3 => Q_phi ϕ q₀ y a b) = fun y =>
      ∑ j : Fin 6, (Real.cos (modePhaseCLM q₀ j y + ϕ j) * modeMatA j a b +
        Real.sin (modePhaseCLM q₀ j y + ϕ j) * modeMatB j a b) := by
    ext y; simp only [modePhaseCLM_apply]; exact Q_phi_entry_eq ϕ q₀ a b y
  rw [hfun]
  have hterm : ∀ j : Fin 6,
      HasFDerivAt (fun y : Vec3 => Real.cos (modePhaseCLM q₀ j y + ϕ j) * modeMatA j a b +
          Real.sin (modePhaseCLM q₀ j y + ϕ j) * modeMatB j a b)
        ((-Real.sin (modePhaseCLM q₀ j x + ϕ j) * modeMatA j a b +
           Real.cos (modePhaseCLM q₀ j x + ϕ j) * modeMatB j a b) • modePhaseCLM q₀ j) x := by
    intro j
    have harg : HasFDerivAt (fun y : Vec3 => modePhaseCLM q₀ j y + ϕ j) (modePhaseCLM q₀ j) x :=
      (modePhaseCLM q₀ j).hasFDerivAt.add_const (ϕ j)
    have hcos : HasFDerivAt (fun y : Vec3 => Real.cos (modePhaseCLM q₀ j y + ϕ j))
        ((-Real.sin (modePhaseCLM q₀ j x + ϕ j)) • modePhaseCLM q₀ j) x := by
      have hc := (Real.hasDerivAt_cos (modePhaseCLM q₀ j x + ϕ j)).comp_hasFDerivAt x harg
      convert hc using 1
      ext v
      simp
    have hsin : HasFDerivAt (fun y : Vec3 => Real.sin (modePhaseCLM q₀ j y + ϕ j))
        ((Real.cos (modePhaseCLM q₀ j x + ϕ j)) • modePhaseCLM q₀ j) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (modePhaseCLM q₀ j x + ϕ j)).comp_hasFDerivAt x harg
    have h1 := hcos.mul_const (modeMatA j a b)
    have h2 := hsin.mul_const (modeMatB j a b)
    convert h1.add h2 using 1
    ext v
    simp [smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
  have hclm_sum : ∀ (s : Finset (Fin 6)) (L : Fin 6 → Vec3 →L[ℝ] ℝ) (v : Vec3),
      (∑ j ∈ s, L j) v = ∑ j ∈ s, L j v := by
    intro s L v
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  unfold partialDeriv3
  rw [hsum.fderiv, hclm_sum]
  simp only [dQ_phi, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsmul : ((-Real.sin (modePhaseCLM q₀ j x + ϕ j) * modeMatA j a b +
      Real.cos (modePhaseCLM q₀ j x + ϕ j) * modeMatB j a b) • modePhaseCLM q₀ j) (Pi.single i 1) =
      (-Real.sin (modePhaseCLM q₀ j x + ϕ j) * modeMatA j a b +
        Real.cos (modePhaseCLM q₀ j x + ϕ j) * modeMatB j a b) * modePhaseCLM q₀ j (Pi.single i 1) := rfl
  rw [hsmul]
  have hLi : modePhaseCLM q₀ j (Pi.single i 1) = 2 * q₀ * kHat6 j i := by
    simp [modePhaseCLM_apply, vecDot, Pi.single_apply]
  rw [hLi, modePhaseCLM_apply]
  ring

/-- Pointwise divergence-free identity: `∇ · Q_φ ≡ 0` for every phase vector `ϕ`. -/
theorem dQ_phi_div_zero (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (x : Vec3) (b : Fin 3) :
    ∑ i : Fin 3, dQ_phi ϕ q₀ i x i b = 0 := by
  unfold dQ_phi
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases isRHOrthonormalTriad_6 j with ⟨_, _, _, _, h13, h23, _⟩
  have hkA : ∑ i : Fin 3, kHat6 j i * modeMatA j i b = 0 := by
    simp only [modeMatA, Matrix.sub_apply, outerR, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin 3, kHat6 j i * (e1_6 j i * e1_6 j b) = vecDot (e1_6 j) (kHat6 j) * e1_6 j b := by
      unfold vecDot; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin 3, kHat6 j i * (e2_6 j i * e2_6 j b) = vecDot (e2_6 j) (kHat6 j) * e2_6 j b := by
      unfold vecDot; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, h13, h23]; ring
  have hkB : ∑ i : Fin 3, kHat6 j i * modeMatB j i b = 0 := by
    simp only [modeMatB, Matrix.add_apply, outerR, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin 3, kHat6 j i * (e1_6 j i * e2_6 j b) = vecDot (e1_6 j) (kHat6 j) * e2_6 j b := by
      unfold vecDot; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : Fin 3, kHat6 j i * (e2_6 j i * e1_6 j b) = vecDot (e2_6 j) (kHat6 j) * e1_6 j b := by
      unfold vecDot; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, h13, h23]; ring
  have hfac :
      ∑ i : Fin 3, 2 * q₀ * kHat6 j i *
        (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j i b +
         Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j i b) =
      2 * q₀ * (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) *
          (∑ i : Fin 3, kHat6 j i * modeMatA j i b) +
        Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) *
          (∑ i : Fin 3, kHat6 j i * modeMatB j i b)) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hfac, hkA, hkB]; ring

/-- Pointwise curl eigenfield identity: `(∇ × Q_φ)_{ab} = -2 q₀ (Q_φ)_{ab}` for every `ϕ`. -/
theorem dQ_phi_curl_eq (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (x : Vec3) (a b : Fin 3) :
    (match a with
      | ⟨0, _⟩ => dQ_phi ϕ q₀ 1 x 2 b - dQ_phi ϕ q₀ 2 x 1 b
      | ⟨1, _⟩ => dQ_phi ϕ q₀ 2 x 0 b - dQ_phi ϕ q₀ 0 x 2 b
      | ⟨2, _⟩ => dQ_phi ϕ q₀ 0 x 1 b - dQ_phi ϕ q₀ 1 x 0 b) =
    -2 * q₀ * Q_phi ϕ q₀ x a b := by
  have hstep : ∀ j : Fin 6,
      (match a with
        | ⟨0, _⟩ => kHat6 j 1 * modeMatA j 2 b - kHat6 j 2 * modeMatA j 1 b
        | ⟨1, _⟩ => kHat6 j 2 * modeMatA j 0 b - kHat6 j 0 * modeMatA j 2 b
        | ⟨2, _⟩ => kHat6 j 0 * modeMatA j 1 b - kHat6 j 1 * modeMatA j 0 b) = modeMatB j a b ∧
      (match a with
        | ⟨0, _⟩ => kHat6 j 1 * modeMatB j 2 b - kHat6 j 2 * modeMatB j 1 b
        | ⟨1, _⟩ => kHat6 j 2 * modeMatB j 0 b - kHat6 j 0 * modeMatB j 2 b
        | ⟨2, _⟩ => kHat6 j 0 * modeMatB j 1 b - kHat6 j 1 * modeMatB j 0 b) = -modeMatA j a b := by
    intro j
    have hcr := rhTriad_cross_kHat (isRHOrthonormalTriad_6 j)
    have h1 := congr_fun hcr.1 a
    have h2 := congr_fun hcr.2 a
    fin_cases a
    · simp only [vecCross, Matrix.cons_val_zero, Fin.mk_zero] at h1 h2
      change kHat6 j 1 * modeMatA j 2 b - kHat6 j 2 * modeMatA j 1 b = modeMatB j 0 b ∧
        kHat6 j 1 * modeMatB j 2 b - kHat6 j 2 * modeMatB j 1 b = -modeMatA j 0 b
      simp only [modeMatA, modeMatB, Matrix.sub_apply, Matrix.add_apply, outerR]
      constructor
      · linear_combination e1_6 j b * h1 - e2_6 j b * h2
      · linear_combination e2_6 j b * h1 + e1_6 j b * h2
    · simp only [vecCross, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one] at h1 h2
      change kHat6 j 2 * modeMatA j 0 b - kHat6 j 0 * modeMatA j 2 b = modeMatB j 1 b ∧
        kHat6 j 2 * modeMatB j 0 b - kHat6 j 0 * modeMatB j 2 b = -modeMatA j 1 b
      simp only [modeMatA, modeMatB, Matrix.sub_apply, Matrix.add_apply, outerR]
      constructor
      · linear_combination e1_6 j b * h1 - e2_6 j b * h2
      · linear_combination e2_6 j b * h1 + e1_6 j b * h2
    · have h1' : kHat6 j 0 * e1_6 j 1 - kHat6 j 1 * e1_6 j 0 = e2_6 j 2 := by
        simpa [vecCross] using h1
      have h2' : kHat6 j 0 * e2_6 j 1 - kHat6 j 1 * e2_6 j 0 = -e1_6 j 2 := by
        simpa [vecCross] using h2
      change kHat6 j 0 * modeMatA j 1 b - kHat6 j 1 * modeMatA j 0 b = modeMatB j 2 b ∧
        kHat6 j 0 * modeMatB j 1 b - kHat6 j 1 * modeMatB j 0 b = -modeMatA j 2 b
      simp only [modeMatA, modeMatB, Matrix.sub_apply, Matrix.add_apply, outerR]
      constructor
      · linear_combination e1_6 j b * h1' - e2_6 j b * h2'
      · linear_combination e2_6 j b * h1' + e1_6 j b * h2'
  have hmatch : ∀ j : Fin 6,
      (match a with
        | ⟨0, _⟩ => (2 * q₀ * kHat6 j 1) * (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j 2 b +
              Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j 2 b) -
            (2 * q₀ * kHat6 j 2) * (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j 1 b +
              Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j 1 b)
        | ⟨1, _⟩ => (2 * q₀ * kHat6 j 2) * (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j 0 b +
              Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j 0 b) -
            (2 * q₀ * kHat6 j 0) * (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j 2 b +
              Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j 2 b)
        | ⟨2, _⟩ => (2 * q₀ * kHat6 j 0) * (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j 1 b +
              Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j 1 b) -
            (2 * q₀ * kHat6 j 1) * (-Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j 0 b +
              Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j 0 b)) =
      -2 * q₀ * (Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatA j a b +
        Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) * modeMatB j a b) := by
    intro j
    obtain ⟨hA, hB⟩ := hstep j
    fin_cases a <;> simp only [] at hA hB ⊢ <;>
      linear_combination (-2 * q₀ * Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j)) * hA +
        (2 * q₀ * Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j)) * hB
  rw [Q_phi_entry_eq]
  fin_cases a <;>
    (simp only [dQ_phi, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, Finset.mul_sum];
     refine Finset.sum_congr rfl fun j _ => ?_;
     exact hmatch j)

/-! ### 2. Kernel-Verified 12-Mode Integer Arithmetic over `ℤ[√2, i]` (for `4 * Q_G`) -/

/-- Exact integer element `r0 + r2 √2 + i (i0 + i2 √2) ∈ ℤ[√2, i]`. -/
private structure ZSqrt2I where
  r0 : ℤ
  r2 : ℤ
  i0 : ℤ
  i2 : ℤ
  deriving DecidableEq, Repr

namespace ZSqrt2I

private def zero : ZSqrt2I := ⟨0, 0, 0, 0⟩
private def add (a b : ZSqrt2I) : ZSqrt2I := ⟨a.r0 + b.r0, a.r2 + b.r2, a.i0 + b.i0, a.i2 + b.i2⟩
private def neg (a : ZSqrt2I) : ZSqrt2I := ⟨-a.r0, -a.r2, -a.i0, -a.i2⟩
private def mul (a b : ZSqrt2I) : ZSqrt2I :=
  ⟨a.r0 * b.r0 + 2 * a.r2 * b.r2 - a.i0 * b.i0 - 2 * a.i2 * b.i2,
   a.r0 * b.r2 + a.r2 * b.r0 - a.i0 * b.i2 - a.i2 * b.i0,
   a.r0 * b.i0 + 2 * a.r2 * b.i2 + a.i0 * b.r0 + 2 * a.i2 * b.r2,
   a.r0 * b.i2 + a.r2 * b.i0 + a.i0 * b.r2 + a.i2 * b.r0⟩

private noncomputable def toComplex (z : ZSqrt2I) : ℂ :=
  (z.r0 : ℂ) + (z.r2 : ℂ) * (Real.sqrt 2 : ℂ) +
    Complex.I * ((z.i0 : ℂ) + (z.i2 : ℂ) * (Real.sqrt 2 : ℂ))

private theorem toComplex_zero : zero.toComplex = 0 := by simp [zero, toComplex]

private theorem toComplex_add (a b : ZSqrt2I) : (add a b).toComplex = a.toComplex + b.toComplex := by
  simp only [add, toComplex, Int.cast_add]; ring

private theorem toComplex_neg (a : ZSqrt2I) : (neg a).toComplex = -a.toComplex := by
  simp only [neg, toComplex, Int.cast_neg]; ring

private theorem toComplex_mul (a b : ZSqrt2I) : (mul a b).toComplex = a.toComplex * b.toComplex := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [mul, toComplex, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  ring_nf
  simp only [hI, h2]
  ring

end ZSqrt2I

private abbrev Freq3 := ℤ × ℤ × ℤ
private def freq3ToVec (k : Freq3) : Fin 3 → ℤ := ![k.1, k.2.1, k.2.2]
private def freq3Add (a b : Freq3) : Freq3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private theorem mFourier_add_freq (n₁ n₂ : Fin 3 → ℤ) (t : T3) :
    UnitAddTorus.mFourier n₁ t * UnitAddTorus.mFourier n₂ t =
      UnitAddTorus.mFourier (n₁ + n₂) t := by
  rw [UnitAddTorus.mFourier, UnitAddTorus.mFourier, UnitAddTorus.mFourier]
  simp only [ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AddCircle.fourier_add]

private theorem freq3ToVec_add (a b : Freq3) :
    freq3ToVec (freq3Add a b) = freq3ToVec a + freq3ToVec b := by
  ext i; fin_cases i <;> simp [freq3ToVec, freq3Add]

theorem integral_mFourier_eq_ite (n : Fin 3 → ℤ) :
    ∫ t : T3, UnitAddTorus.mFourier n t = if n = 0 then (1 : ℂ) else 0 := by
  have horth := UnitAddTorus.orthonormal_mFourier (d := Fin 3)
  rw [orthonormal_iff_ite] at horth
  have h0n := horth 0 n
  have hinner : @inner ℂ _ _ (UnitAddTorus.mFourierLp (d := Fin 3) 2 0)
      (UnitAddTorus.mFourierLp (d := Fin 3) 2 n) =
      ∫ t : T3, UnitAddTorus.mFourier n t := by
    rw [L2.inner_def]
    have hae : (fun t : T3 => inner ℂ (UnitAddTorus.mFourierLp (d := Fin 3) 2 0 t)
        (UnitAddTorus.mFourierLp (d := Fin 3) 2 n t)) =ᵐ[Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)]
        fun t : T3 => UnitAddTorus.mFourier n t := by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 (0 : Fin 3 → ℤ),
        UnitAddTorus.coeFn_mFourierLp 2 n] with t h0 hn
      rw [h0, hn, RCLike.inner_apply]
      have hm0 : UnitAddTorus.mFourier (0 : Fin 3 → ℤ) t = 1 := by
        simp [UnitAddTorus.mFourier]
      rw [hm0]
      simp
    rw [unitAddTorus_volume_eq_haar]
    exact integral_congr_ae hae
  rw [← hinner, h0n]
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : (0 : Fin 3 → ℤ) ≠ n := Ne.symm hn
    simp [hn, hne]

/-- Exact integer entries of `2 * modeMatA j a b` in `ℤ[√2, i]`. -/
private def mat2A_entry : Fin 6 → Fin 3 → Fin 3 → ZSqrt2I
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => ⟨-2, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => ⟨-2, 0, 0, 0⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨-2, 0, 0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨3, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨-2, 0, 0, 0⟩
  | ⟨3, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨3, _⟩, ⟨1, _⟩, ⟨2, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨3, _⟩, ⟨2, _⟩, ⟨1, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨3, _⟩, ⟨2, _⟩, ⟨2, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨4, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨4, _⟩, ⟨0, _⟩, ⟨2, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨4, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨2, 0, 0, 0⟩
  | ⟨4, _⟩, ⟨2, _⟩, ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨4, _⟩, ⟨2, _⟩, ⟨2, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨5, _⟩, ⟨0, _⟩, ⟨0, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨5, _⟩, ⟨0, _⟩, ⟨2, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨5, _⟩, ⟨1, _⟩, ⟨1, _⟩ => ⟨2, 0, 0, 0⟩
  | ⟨5, _⟩, ⟨2, _⟩, ⟨0, _⟩ => ⟨-1, 0, 0, 0⟩
  | ⟨5, _⟩, ⟨2, _⟩, ⟨2, _⟩ => ⟨-1, 0, 0, 0⟩
  | _, _, _ => ZSqrt2I.zero

/-- Exact integer-`√2` entries of `2 * modeMatB j a b` in `ℤ[√2, i]`. -/
private def mat2B_entry : Fin 6 → Fin 3 → Fin 3 → ZSqrt2I
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨3, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨3, _⟩, ⟨0, _⟩, ⟨2, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨3, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨3, _⟩, ⟨2, _⟩, ⟨0, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨4, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨4, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨4, _⟩, ⟨1, _⟩, ⟨2, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨4, _⟩, ⟨2, _⟩, ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨5, _⟩, ⟨0, _⟩, ⟨1, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨5, _⟩, ⟨1, _⟩, ⟨0, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨5, _⟩, ⟨1, _⟩, ⟨2, _⟩ => ⟨0, -1, 0, 0⟩
  | ⟨5, _⟩, ⟨2, _⟩, ⟨1, _⟩ => ⟨0, -1, 0, 0⟩
  | _, _, _ => ZSqrt2I.zero

private def kFreq6 : Fin 6 → Freq3
  | ⟨0, _⟩ => (1, 1, 0)
  | ⟨1, _⟩ => (1, -1, 0)
  | ⟨2, _⟩ => (0, 1, 1)
  | ⟨3, _⟩ => (0, 1, -1)
  | ⟨4, _⟩ => (1, 0, 1)
  | ⟨5, _⟩ => (-1, 0, 1)

private def phaseIdxO5 : Fin 6 → Fin 4 := ![0, 0, 0, 0, 0, 0]
private def phaseIdxO8 : Fin 6 → Fin 4 := ![0, 0, 0, 2, 1, 3]

/-- The 12 wavevectors `±kFreq6 j` indexed by `Fin 12` (`2j` = `+k`, `2j+1` = `-k`). -/
private def modeFreq (m : Fin 12) : Freq3 :=
  let k := kFreq6 ⟨m.val / 2, by omega⟩
  if m.val % 2 == 0 then k else (-k.1, -k.2.1, -k.2.2)

/-- Exact `3×3` matrix Fourier coefficient of `4 * Q_φ` at mode `m : Fin 12`. -/
private def modeMat4 (ph : Fin 6 → Fin 4) (m : Fin 12) (a b : Fin 3) : ZSqrt2I :=
  let j : Fin 6 := ⟨m.val / 2, by omega⟩
  let c2A := mat2A_entry j a b
  let c2B := mat2B_entry j a b
  let (ca, cb) := match ph j with
    | ⟨0, _⟩ => (c2A, c2B)
    | ⟨1, _⟩ => (c2B, ZSqrt2I.neg c2A)
    | ⟨2, _⟩ => (ZSqrt2I.neg c2A, ZSqrt2I.neg c2B)
    | ⟨3, _⟩ => (ZSqrt2I.neg c2B, c2A)
  if m.val % 2 == 0 then
    ZSqrt2I.add ca (ZSqrt2I.mul ⟨0, 0, -1, 0⟩ cb)
  else
    ZSqrt2I.add ca (ZSqrt2I.mul ⟨0, 0, 1, 0⟩ cb)

/-- Fixed-depth balanced sums (zero recursion in the Lean kernel!). -/
private def zSum3 (f : Fin 3 → ZSqrt2I) : ZSqrt2I :=
  ZSqrt2I.add (ZSqrt2I.add (f 0) (f 1)) (f 2)

private def zSum5 (f : Fin 5 → ZSqrt2I) : ZSqrt2I :=
  ZSqrt2I.add (ZSqrt2I.add (ZSqrt2I.add (f 0) (f 1)) (ZSqrt2I.add (f 2) (f 3))) (f 4)

private def zSum12 (f : Fin 12 → ZSqrt2I) : ZSqrt2I :=
  let s0 := ZSqrt2I.add (ZSqrt2I.add (f 0) (f 1)) (ZSqrt2I.add (f 2) (f 3))
  let s1 := ZSqrt2I.add (ZSqrt2I.add (f 4) (f 5)) (ZSqrt2I.add (f 6) (f 7))
  let s2 := ZSqrt2I.add (ZSqrt2I.add (f 8) (f 9)) (ZSqrt2I.add (f 10) (f 11))
  ZSqrt2I.add (ZSqrt2I.add s0 s1) s2

private def matTr2 (M₁ M₂ : Fin 3 → Fin 3 → ZSqrt2I) : ZSqrt2I :=
  zSum3 fun a => zSum3 fun b => ZSqrt2I.mul (M₁ a b) (M₂ b a)

private def matTr3 (M₁ M₂ M₃ : Fin 3 → Fin 3 → ZSqrt2I) : ZSqrt2I :=
  zSum3 fun a => zSum3 fun b => zSum3 fun c =>
    ZSqrt2I.mul (ZSqrt2I.mul (M₁ a b) (M₂ b c)) (M₃ c a)

private def freqSum2Zero (k₁ k₂ : Freq3) : Bool :=
  k₁.1 + k₂.1 == 0 && k₁.2.1 + k₂.2.1 == 0 && k₁.2.2 + k₂.2.2 == 0

private def freqSum3Zero (k₁ k₂ k₃ : Freq3) : Bool :=
  k₁.1 + k₂.1 + k₃.1 == 0 && k₁.2.1 + k₂.2.1 + k₃.2.1 == 0 && k₁.2.2 + k₂.2.2 + k₃.2.2 == 0

/-- Exact `16 * I₂` computed over 12 modes (12 nonzero hits). -/
private def calcI2 (ph : Fin 6 → Fin 4) : ZSqrt2I :=
  zSum12 fun m₁ => zSum12 fun m₂ =>
    if freqSum2Zero (modeFreq m₁) (modeFreq m₂) then
      matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂)
    else ZSqrt2I.zero

/-- Exact `64 * I₃` computed over 12 modes (only triangles `k₁ + k₂ + k₃ = 0` touch matrices!). -/
private def calcI3 (ph : Fin 6 → Fin 4) : ZSqrt2I :=
  zSum12 fun m₁ => zSum12 fun m₂ => zSum12 fun m₃ =>
    if freqSum3Zero (modeFreq m₁) (modeFreq m₂) (modeFreq m₃) then
      matTr3 (modeMat4 ph m₁) (modeMat4 ph m₂) (modeMat4 ph m₃)
    else ZSqrt2I.zero

/-- Constant-depth `5`-element tuple for indexing frequencies in `{-2, -1, 0, 1, 2}`. -/
private structure Vec5 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

private def Vec5.get {α : Type} (v : Vec5 α) : Fin 5 → α
  | ⟨0, _⟩ => v.v0
  | ⟨1, _⟩ => v.v1
  | ⟨2, _⟩ => v.v2
  | ⟨3, _⟩ => v.v3
  | ⟨4, _⟩ => v.v4

private def Vec5.modify {α : Type} (v : Vec5 α) (i : Fin 5) (f : α → α) : Vec5 α :=
  match i with
  | ⟨0, _⟩ => ⟨f v.v0, v.v1, v.v2, v.v3, v.v4⟩
  | ⟨1, _⟩ => ⟨v.v0, f v.v1, v.v2, v.v3, v.v4⟩
  | ⟨2, _⟩ => ⟨v.v0, v.v1, f v.v2, v.v3, v.v4⟩
  | ⟨3, _⟩ => ⟨v.v0, v.v1, v.v2, f v.v3, v.v4⟩
  | ⟨4, _⟩ => ⟨v.v0, v.v1, v.v2, v.v3, f v.v4⟩

private abbrev Box5 := Vec5 (Vec5 (Vec5 ZSqrt2I))

private def boxZero : Box5 :=
  let row : Vec5 ZSqrt2I := ⟨ZSqrt2I.zero, ZSqrt2I.zero, ZSqrt2I.zero, ZSqrt2I.zero, ZSqrt2I.zero⟩
  let plane : Vec5 (Vec5 ZSqrt2I) := ⟨row, row, row, row, row⟩
  ⟨plane, plane, plane, plane, plane⟩

private def boxGet (B : Box5) (i j l : Fin 5) : ZSqrt2I :=
  ((B.get i).get j).get l

private def boxAddAt (B : Box5) (i j l : Fin 5) (x : ZSqrt2I) : Box5 :=
  B.modify i fun p => p.modify j fun r => r.modify l fun y => ZSqrt2I.add y x

private def intToFin5 : ℤ → Fin 5
  | -2 => ⟨0, by decide⟩
  | -1 => ⟨1, by decide⟩
  | 0  => ⟨2, by decide⟩
  | 1  => ⟨3, by decide⟩
  | _  => ⟨4, by decide⟩

private def fin5ToInt : Fin 5 → ℤ
  | ⟨0, _⟩ => -2
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2

private def fin5Neg : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨0, by decide⟩

private def fin12Fold {α : Type} (f : Fin 12 → α → α) (acc : α) : α :=
  let a0 := f 0 acc
  let a1 := f 1 a0
  let a2 := f 2 a1
  let a3 := f 3 a2
  let a4 := f 4 a3
  let a5 := f 5 a4
  let a6 := f 6 a5
  let a7 := f 7 a6
  let a8 := f 8 a7
  let a9 := f 9 a8
  let a10 := f 10 a9
  f 11 a10

/-- Accumulate all `12 × 12 = 144` mode-pair traces of `16 * |Q_φ|²` into a `5×5×5` box. -/
private def normSqBox (ph : Fin 6 → Fin 4) : Box5 :=
  fin12Fold (fun m₁ acc =>
    fin12Fold (fun m₂ acc' =>
      let k := freq3Add (modeFreq m₁) (modeFreq m₂)
      let c := matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂)
      boxAddAt acc' (intToFin5 k.1) (intToFin5 k.2.1) (intToFin5 k.2.2) c) acc) boxZero

/-- Exact `256 * I₄` from the `5×5×5` box of `16 * |Q_φ|²` coefficients. -/
private def calcI4 (ph : Fin 6 → Fin 4) : ZSqrt2I :=
  let B := normSqBox ph
  zSum5 fun i => zSum5 fun j => zSum5 fun l =>
    ZSqrt2I.mul (boxGet B i j l) (boxGet B (fin5Neg i) (fin5Neg j) (fin5Neg l))

/-- Kernel-checked exact scaled invariants for `4 * Q_{O⁵}`:
    `16 * 12 = 192`, `64 * (69/4) = 1104`, `256 * (1497/8) = 47904`. -/
private theorem calcI2_O5 : calcI2 phaseIdxO5 = ⟨192, 0, 0, 0⟩ := by decide
private theorem calcI3_O5 : calcI3 phaseIdxO5 = ⟨1104, 0, 0, 0⟩ := by decide
private theorem calcI4_O5 : calcI4 phaseIdxO5 = ⟨47904, 0, 0, 0⟩ := by decide

/-- Kernel-checked exact scaled invariants for `4 * Q_{O⁸}`:
    `16 * 12 = 192`, `64 * (15/√2) = 480√2`, `256 * (1347/8) = 43104`. -/
private theorem calcI2_O8 : calcI2 phaseIdxO8 = ⟨192, 0, 0, 0⟩ := by decide
private theorem calcI3_O8 : calcI3 phaseIdxO8 = ⟨0, 480, 0, 0⟩ := by decide
private theorem calcI4_O8 : calcI4 phaseIdxO8 = ⟨43104, 0, 0, 0⟩ := by decide

/-! ### 3. Soundness Bridge from `calcI2 / calcI3 / calcI4` to Torus Integrals -/

private theorem zSum3_toComplex (f : Fin 3 → ZSqrt2I) :
    (zSum3 f).toComplex = ∑ i : Fin 3, (f i).toComplex := by
  simp only [zSum3, ZSqrt2I.toComplex_add, Fin.sum_univ_three]

private theorem zSum5_toComplex (f : Fin 5 → ZSqrt2I) :
    (zSum5 f).toComplex = ∑ i : Fin 5, (f i).toComplex := by
  simp only [zSum5, ZSqrt2I.toComplex_add, Fin.sum_univ_five]; ring

private theorem zSum12_toComplex (f : Fin 12 → ZSqrt2I) :
    (zSum12 f).toComplex = ∑ i : Fin 12, (f i).toComplex := by
  simp only [zSum12, ZSqrt2I.toComplex_add, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((((f 0).toComplex + (f 1).toComplex) + ((f 2).toComplex + (f 3).toComplex)) +
    (((f 4).toComplex + (f 5).toComplex) + ((f 6).toComplex + (f 7).toComplex))) +
    (((f 8).toComplex + (f 9).toComplex) + ((f 10).toComplex + (f 11).toComplex)) =
    (f 0).toComplex + ((f 1).toComplex + ((f 2).toComplex + ((f 3).toComplex + ((f 4).toComplex +
      ((f 5).toComplex + ((f 6).toComplex + ((f 7).toComplex + ((f 8).toComplex +
      ((f 9).toComplex + ((f 10).toComplex + (f 11).toComplex))))))))))
  ring

private theorem matTr2_toComplex (M₁ M₂ : Fin 3 → Fin 3 → ZSqrt2I) :
    (matTr2 M₁ M₂).toComplex = ∑ a : Fin 3, ∑ b : Fin 3, (M₁ a b).toComplex * (M₂ b a).toComplex := by
  simp only [matTr2, zSum3_toComplex, ZSqrt2I.toComplex_mul]

private theorem matTr3_toComplex (M₁ M₂ M₃ : Fin 3 → Fin 3 → ZSqrt2I) :
    (matTr3 M₁ M₂ M₃).toComplex =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (M₁ a b).toComplex * (M₂ b c).toComplex * (M₃ c a).toComplex := by
  simp only [matTr3, zSum3_toComplex, ZSqrt2I.toComplex_mul]

private theorem mat2A_entry_toComplex_aux (j : Fin 6) (a b : Fin 3) :
    (mat2A_entry j a b).toComplex = ((2 * modeMatA j a b : ℝ) : ℂ) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hreal : ∀ r : ℤ, ((⟨r, 0, 0, 0⟩ : ZSqrt2I).toComplex = ((2 * modeMatA j a b : ℝ) : ℂ)) ↔
      (r : ℝ) = 2 * modeMatA j a b := by
    intro r
    simp only [ZSqrt2I.toComplex, Int.cast_zero, zero_mul, add_zero, mul_zero]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  fin_cases j
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2A_entry, ZSqrt2I.zero, hreal];
       simp [modeMatA, outerR, e1_6, e2_6];
       first | done | (field_simp [hsq2_ne]; nlinarith [hsq2]))
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2A_entry, ZSqrt2I.zero, hreal];
       simp [modeMatA, outerR, e1_6, e2_6];
       first | done | (field_simp [hsq2_ne]; nlinarith [hsq2]))
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2A_entry, ZSqrt2I.zero, hreal];
       simp [modeMatA, outerR, e1_6, e2_6];
       first | done | (field_simp [hsq2_ne]; nlinarith [hsq2]))
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2A_entry, ZSqrt2I.zero, hreal];
       simp [modeMatA, outerR, e1_6, e2_6];
       first | done | (field_simp [hsq2_ne]; nlinarith [hsq2]))
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2A_entry, ZSqrt2I.zero, hreal];
       simp [modeMatA, outerR, e1_6, e2_6];
       first | done | (field_simp [hsq2_ne]; nlinarith [hsq2]))
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2A_entry, ZSqrt2I.zero, hreal];
       simp [modeMatA, outerR, e1_6, e2_6];
       first | done | (field_simp [hsq2_ne]; nlinarith [hsq2]))

private theorem mat2B_entry_toComplex_aux (j : Fin 6) (a b : Fin 3) :
    (mat2B_entry j a b).toComplex = ((2 * modeMatB j a b : ℝ) : ℂ) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq2_inv : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by field_simp [hsq2_ne]; nlinarith [hsq2]
  have hreal : ∀ r2 : ℤ, ((⟨0, r2, 0, 0⟩ : ZSqrt2I).toComplex = ((2 * modeMatB j a b : ℝ) : ℂ)) ↔
      (r2 : ℝ) * Real.sqrt 2 = 2 * modeMatB j a b := by
    intro r2
    simp only [ZSqrt2I.toComplex, Int.cast_zero, zero_mul, add_zero, zero_add, mul_zero]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  fin_cases j
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2B_entry, ZSqrt2I.zero, hreal]; simp [modeMatB, outerR, e1_6, e2_6, hsq2_inv])
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2B_entry, ZSqrt2I.zero, hreal]; simp [modeMatB, outerR, e1_6, e2_6, hsq2_inv])
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2B_entry, ZSqrt2I.zero, hreal]; simp [modeMatB, outerR, e1_6, e2_6, hsq2_inv])
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2B_entry, ZSqrt2I.zero, hreal]; simp [modeMatB, outerR, e1_6, e2_6, hsq2_inv])
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2B_entry, ZSqrt2I.zero, hreal]; simp [modeMatB, outerR, e1_6, e2_6, hsq2_inv])
  · fin_cases a <;> fin_cases b <;>
      (simp only [mat2B_entry, ZSqrt2I.zero, hreal]; simp [modeMatB, outerR, e1_6, e2_6, hsq2_inv])

private theorem mFourier_freq3_eq_cos_sin (k : Freq3) (t : T3) :
    let θ : ℝ := 2 * Real.pi * ∑ i : Fin 3, (freq3ToVec k i : ℝ) * torusRep t i
    UnitAddTorus.mFourier (freq3ToVec k) t = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) ∧
    UnitAddTorus.mFourier (freq3ToVec (-k.1, -k.2.1, -k.2.2)) t =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  dsimp only
  set θ : ℝ := 2 * Real.pi * ∑ i : Fin 3, (freq3ToVec k i : ℝ) * torusRep t i
  constructor
  · have hmk := mk_torusRep t
    conv_lhs => rw [← hmk]
    rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    simp only [AddCircle.fourier_coe_apply, ← Complex.exp_sum, Complex.ofReal_one, div_one]
    have hexp : ∑ i : Fin 3, 2 * ↑Real.pi * Complex.I * ↑(freq3ToVec k i) * ↑(torusRep t i) =
        (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
  · have hneg_vec : freq3ToVec (-k.1, -k.2.1, -k.2.2) = -freq3ToVec k := by
      ext i; fin_cases i <;> simp [freq3ToVec]
    rw [hneg_vec]
    have hmk := mk_torusRep t
    conv_lhs => rw [← hmk]
    rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    simp only [Pi.neg_apply, AddCircle.fourier_coe_apply, ← Complex.exp_sum, Complex.ofReal_one, div_one]
    have hexp : ∑ i : Fin 3, 2 * ↑Real.pi * Complex.I * ↑(-(freq3ToVec k i)) * ↑(torusRep t i) =
        (-θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring

private theorem mode_pair_eval (ph : Fin 6 → Fin 4) (j : Fin 6) (a b : Fin 3) (t : T3) :
    let m0 : Fin 12 := ⟨2 * j.val, by omega⟩
    let m1 : Fin 12 := ⟨2 * j.val + 1, by omega⟩
    (modeMat4 ph m0 a b).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m0)) t +
    (modeMat4 ph m1 a b).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m1)) t =
      4 * ((Real.cos (2 * Real.pi * ∑ i : Fin 3, (kInt6 j i : ℝ) * torusRep t i +
            ((ph j).val : ℝ) * (Real.pi / 2)) : ℂ) * (modeMatA j a b : ℂ) +
        (Real.sin (2 * Real.pi * ∑ i : Fin 3, (kInt6 j i : ℝ) * torusRep t i +
            ((ph j).val : ℝ) * (Real.pi / 2)) : ℂ) * (modeMatB j a b : ℂ)) := by
  dsimp only
  have hkf : freq3ToVec (kFreq6 j) = kInt6 j := by fin_cases j <;> ext i <;> fin_cases i <;> rfl
  have hm := mFourier_freq3_eq_cos_sin (kFreq6 j) t
  set θ : ℝ := 2 * Real.pi * ∑ i : Fin 3, (kInt6 j i : ℝ) * torusRep t i
  have hm0 : UnitAddTorus.mFourier (freq3ToVec (modeFreq ⟨2 * j.val, by omega⟩)) t =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    have hmod : modeFreq ⟨2 * j.val, by omega⟩ = kFreq6 j := by
      unfold modeFreq
      have hdiv : (⟨2 * j.val / 2, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
      have hrem : (2 * j.val) % 2 = 0 := by omega
      simp [hrem]
    rw [hmod]
    simpa only [hkf, θ] using hm.1
  have hm1 : UnitAddTorus.mFourier (freq3ToVec (modeFreq ⟨2 * j.val + 1, by omega⟩)) t =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have hmod : modeFreq ⟨2 * j.val + 1, by omega⟩ =
        (-(kFreq6 j).1, -(kFreq6 j).2.1, -(kFreq6 j).2.2) := by
      unfold modeFreq
      have hdiv : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
      have hrem : (2 * j.val + 1) % 2 = 1 := by omega
      simp [hdiv, hrem]
    rw [hmod]
    simpa only [hkf, θ] using hm.2
  rw [hm0, hm1]
  have hA : (mat2A_entry j a b).toComplex = 2 * (modeMatA j a b : ℂ) := by
    simpa [Complex.ofReal_mul] using mat2A_entry_toComplex_aux j a b
  have hB : (mat2B_entry j a b).toComplex = 2 * (modeMatB j a b : ℂ) := by
    simpa [Complex.ofReal_mul] using mat2B_entry_toComplex_aux j a b
  have hd0 : (⟨2 * j.val / 2, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
  have hd1 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
  have hr0 : (2 * j.val) % 2 = 0 := by omega
  have hr1 : (2 * j.val + 1) % 2 = 1 := by omega
  change (modeMat4 ph ⟨2 * j.val, by omega⟩ a b).toComplex * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) +
    (modeMat4 ph ⟨2 * j.val + 1, by omega⟩ a b).toComplex * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) =
    4 * ((Real.cos (θ + ((ph j).val : ℝ) * (Real.pi / 2)) : ℂ) * (modeMatA j a b : ℂ) +
      (Real.sin (θ + ((ph j).val : ℝ) * (Real.pi / 2)) : ℂ) * (modeMatB j a b : ℂ))
  unfold modeMat4
  simp only [hd0, hd1, hr0, hr1, beq_self_eq_true, ↓reduceIte,
    show (1 == 0) = false from rfl, Bool.false_eq_true]
  generalize hp : ph j = p
  fin_cases p
  · dsimp only
    simp only [Nat.cast_zero, zero_mul, add_zero,
      ZSqrt2I.toComplex_add, ZSqrt2I.toComplex_mul, hA, hB]
    simp only [ZSqrt2I.toComplex]; push_cast; ring_nf; simp [Complex.I_sq]
  · dsimp only
    simp only [Nat.cast_one, one_mul,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      ZSqrt2I.toComplex_add, ZSqrt2I.toComplex_mul, ZSqrt2I.toComplex_neg, hA, hB]
    simp only [ZSqrt2I.toComplex]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  · dsimp only
    simp only [Nat.cast_ofNat,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi,
      ZSqrt2I.toComplex_add, ZSqrt2I.toComplex_mul, ZSqrt2I.toComplex_neg, hA, hB]
    simp only [ZSqrt2I.toComplex]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  · dsimp only
    have h3pi : θ + ((3 : ℕ) : ℝ) * (Real.pi / 2) = (θ + Real.pi) + Real.pi / 2 := by
      push_cast; ring
    rw [h3pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi]
    simp only [ZSqrt2I.toComplex_add, ZSqrt2I.toComplex_mul, ZSqrt2I.toComplex_neg, hA, hB]
    simp only [ZSqrt2I.toComplex]; push_cast; ring_nf; simp [Complex.I_sq]

private theorem fin12_sum_pairs (f : Fin 12 → ℂ) :
    ∑ m : Fin 12, f m =
      ∑ j : Fin 6, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) =
    (f 0 + f 1) + ((f 2 + f 3) + ((f 4 + f 5) + ((f 6 + f 7) + ((f 8 + f 9) + (f 10 + f 11)))))
  ring

private theorem sum12_modeMat4_eq {q₀ : ℝ} (hq0 : 0 < q₀) (ph : Fin 6 → Fin 4) (ϕ : Fin 6 → ℝ)
    (hph : ∀ j : Fin 6, ϕ j = (ph j).val * (Real.pi / 2)) (a b : Fin 3) (t : T3) :
    (∑ m : Fin 12, (modeMat4 ph m a b).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m)) t) =
      (4 * Q_phi ϕ q₀ ((cubicLattice q₀).mulVec (torusRep t)) a b : ℂ) := by
  rw [fin12_sum_pairs]
  simp_rw [mode_pair_eval ph _ a b t]
  rw [Q_phi_entry_eq]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecDot_kHat6_cubicLattice hq0 j, hph j]

private theorem modeFreq_sum_in_box (m₁ m₂ : Fin 12) :
    let k := freq3Add (modeFreq m₁) (modeFreq m₂)
    fin5ToInt (intToFin5 k.1) = k.1 ∧
    fin5ToInt (intToFin5 k.2.1) = k.2.1 ∧
    fin5ToInt (intToFin5 k.2.2) = k.2.2 := by
  revert m₁ m₂; decide

private theorem boxGet_boxZero (i j l : Fin 5) : boxGet boxZero i j l = ZSqrt2I.zero := by
  revert i j l; decide

private theorem Vec5.get_modify {α : Type} (v : Vec5 α) (i₀ i : Fin 5) (f : α → α) :
    (v.modify i₀ f).get i = if i = i₀ then f (v.get i) else v.get i := by
  fin_cases i₀ <;> fin_cases i <;> rfl

private theorem boxGet_boxAddAt (B : Box5) (i₀ j₀ l₀ i j l : Fin 5) (x : ZSqrt2I) :
    boxGet (boxAddAt B i₀ j₀ l₀ x) i j l =
      if i = i₀ ∧ j = j₀ ∧ l = l₀ then ZSqrt2I.add (boxGet B i j l) x else boxGet B i j l := by
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> by_cases hl : l = l₀ <;>
    simp [boxGet, boxAddAt, Vec5.get_modify, hi, hj, hl]

private noncomputable def evalBox5 (B : Box5) (t : T3) : ℂ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ l : Fin 5,
    (boxGet B i j l).toComplex * UnitAddTorus.mFourier ![fin5ToInt i, fin5ToInt j, fin5ToInt l] t

private theorem evalBox5_boxZero (t : T3) : evalBox5 boxZero t = 0 := by
  unfold evalBox5
  simp [boxGet_boxZero, ZSqrt2I.toComplex_zero]

private theorem evalBox5_boxAddAt (B : Box5) (i₀ j₀ l₀ : Fin 5) (x : ZSqrt2I) (t : T3) :
    evalBox5 (boxAddAt B i₀ j₀ l₀ x) t =
      evalBox5 B t + x.toComplex * UnitAddTorus.mFourier ![fin5ToInt i₀, fin5ToInt j₀, fin5ToInt l₀] t := by
  unfold evalBox5
  have hterm : ∀ i j l : Fin 5,
      (boxGet (boxAddAt B i₀ j₀ l₀ x) i j l).toComplex *
        UnitAddTorus.mFourier ![fin5ToInt i, fin5ToInt j, fin5ToInt l] t =
      (boxGet B i j l).toComplex *
        UnitAddTorus.mFourier ![fin5ToInt i, fin5ToInt j, fin5ToInt l] t +
      if i = i₀ ∧ j = j₀ ∧ l = l₀ then
        x.toComplex * UnitAddTorus.mFourier ![fin5ToInt i₀, fin5ToInt j₀, fin5ToInt l₀] t
      else 0 := by
    intro i j l
    rw [boxGet_boxAddAt]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [ZSqrt2I.toComplex_add]; ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  set v : ℂ := x.toComplex * UnitAddTorus.mFourier ![fin5ToInt i₀, fin5ToInt j₀, fin5ToInt l₀] t
  have hnest : ∀ i j l : Fin 5,
      (if i = i₀ ∧ j = j₀ ∧ l = l₀ then v else 0) =
      if i = i₀ then (if j = j₀ then (if l = l₀ then v else 0) else 0) else 0 := by
    intro i j l
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> by_cases hl : l = l₀ <;> simp [hi, hj, hl]
  simp_rw [hnest]
  simp

private theorem evalBox5_fin12Fold (f : Fin 12 → Box5 → Box5) (g : Fin 12 → ℂ) (t : T3)
    (hf : ∀ m B, evalBox5 (f m B) t = evalBox5 B t + g m) (B₀ : Box5) :
    evalBox5 (fin12Fold f B₀) t = evalBox5 B₀ t + ∑ m : Fin 12, g m := by
  unfold fin12Fold
  simp only [hf, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (((((((((((evalBox5 B₀ t + g 0) + g 1) + g 2) + g 3) + g 4) + g 5) + g 6) + g 7) + g 8) + g 9) + g 10) + g 11 =
    evalBox5 B₀ t + (g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + (g 10 + g 11)))))))))))
  ring

private theorem evalBox5_normSqBox (ph : Fin 6 → Fin 4) (t : T3) :
    evalBox5 (normSqBox ph) t =
      ∑ m₁ : Fin 12, ∑ m₂ : Fin 12,
        (matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂)).toComplex *
          UnitAddTorus.mFourier (freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂))) t := by
  have hstep : ∀ (m₁ m₂ : Fin 12) (B : Box5),
      evalBox5 (boxAddAt B (intToFin5 (freq3Add (modeFreq m₁) (modeFreq m₂)).1)
          (intToFin5 (freq3Add (modeFreq m₁) (modeFreq m₂)).2.1)
          (intToFin5 (freq3Add (modeFreq m₁) (modeFreq m₂)).2.2)
          (matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂))) t =
      evalBox5 B t +
        (matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂)).toComplex *
          UnitAddTorus.mFourier (freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂))) t := by
    intro m₁ m₂ B
    rw [evalBox5_boxAddAt]
    have hvec : ![fin5ToInt (intToFin5 (freq3Add (modeFreq m₁) (modeFreq m₂)).1),
        fin5ToInt (intToFin5 (freq3Add (modeFreq m₁) (modeFreq m₂)).2.1),
        fin5ToInt (intToFin5 (freq3Add (modeFreq m₁) (modeFreq m₂)).2.2)] =
        freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂)) := by
      obtain ⟨h0, h1, h2⟩ := modeFreq_sum_in_box m₁ m₂
      ext i; fin_cases i <;> simp [freq3ToVec, h0, h1, h2]
    rw [hvec]
  unfold normSqBox
  have houter := evalBox5_fin12Fold
    (f := fun m₁ acc => fin12Fold (fun m₂ acc' =>
      let k := freq3Add (modeFreq m₁) (modeFreq m₂)
      let c := matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂)
      boxAddAt acc' (intToFin5 k.1) (intToFin5 k.2.1) (intToFin5 k.2.2) c) acc)
    (g := fun m₁ => ∑ m₂ : Fin 12,
      (matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂)).toComplex *
        UnitAddTorus.mFourier (freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂))) t)
    t (fun m₁ B => evalBox5_fin12Fold _ _ t (hstep m₁) B) boxZero
  rw [houter, evalBox5_boxZero, zero_add]

private theorem fin5_sum_eq_zero_iff (i₁ j₁ l₁ i₂ j₂ l₂ : Fin 5) :
    (![fin5ToInt i₁, fin5ToInt j₁, fin5ToInt l₁] +
      ![fin5ToInt i₂, fin5ToInt j₂, fin5ToInt l₂] = (0 : Fin 3 → ℤ)) ↔
    (i₂ = fin5Neg i₁ ∧ j₂ = fin5Neg j₁ ∧ l₂ = fin5Neg l₁) := by
  have h1 : ∀ a b : Fin 5, fin5ToInt a + fin5ToInt b = 0 ↔ b = fin5Neg a := by
    intro a b; revert a b; decide
  constructor
  · intro h
    refine ⟨(h1 i₁ i₂).mp ?_, (h1 j₁ j₂).mp ?_, (h1 l₁ l₂).mp ?_⟩
    · simpa using congr_fun h 0
    · simpa using congr_fun h 1
    · simpa using congr_fun h 2
  · rintro ⟨rfl, rfl, rfl⟩
    ext k; fin_cases k
    · simpa using (h1 i₁ (fin5Neg i₁)).mpr rfl
    · simpa using (h1 j₁ (fin5Neg j₁)).mpr rfl
    · simpa using (h1 l₁ (fin5Neg l₁)).mpr rfl

/-- Generic bridge from `calcI2 / calcI3 / calcI4` to real torus integrals of `|Q|²`, `tr(Q³)`, `|Q|⁴`. -/
private theorem integrals_from_modes {Q : T3 → Mat3} (ph : Fin 6 → Fin 4)
    (hQ : ∀ a b t, (∑ m : Fin 12, (modeMat4 ph m a b).toComplex *
      UnitAddTorus.mFourier (freq3ToVec (modeFreq m)) t) = (4 * Q t a b : ℂ)) :
    ((16 * ∫ t : T3, frobNormSq (Q t) : ℝ) : ℂ) = (calcI2 ph).toComplex ∧
    ((64 * ∫ t : T3, trCube (Q t) : ℝ) : ℂ) = (calcI3 ph).toComplex ∧
    ((256 * ∫ t : T3, frobNormSq (Q t) ^ 2 : ℝ) : ℂ) = (calcI4 ph).toComplex := by
  have hQcont : ∀ a b : Fin 3, Continuous (fun t : T3 => Q t a b) := by
    intro a b
    have hc : Continuous (fun t : T3 => (4 * Q t a b : ℂ)) := by
      simp_rw [← hQ a b]
      have hterm : ∀ m : Fin 12, Continuous (fun t : T3 =>
          (modeMat4 ph m a b).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m)) t) :=
        fun m => continuous_const.mul (UnitAddTorus.mFourier _).continuous
      fun_prop
    have h4 : Continuous (fun t : T3 => 4 * Q t a b) := by
      have := Complex.continuous_re.comp hc
      simpa [Function.comp_def] using this
    have : (fun t : T3 => Q t a b) = fun t => (1 / 4 : ℝ) * (4 * Q t a b) := by ext t; ring
    rw [this]; exact continuous_const.mul h4
  have hint_const_mF : ∀ (c : ℂ) (n : Fin 3 → ℤ),
      Integrable (fun t : T3 => c * UnitAddTorus.mFourier n t) volume := fun c n =>
    (continuous_const.mul (UnitAddTorus.mFourier n).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_, ?_⟩
  · -- I₂
    have hcont : Continuous (fun t : T3 => frobNormSq (Q t)) := by
      have heq : (fun t : T3 => frobNormSq (Q t)) = fun t => ∑ i : Fin 3, ∑ j : Fin 3, Q t i j * Q t j i := by
        ext t; simp [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [heq]; fun_prop
    rw [Complex.ofReal_mul]
    change (16 : ℂ) * Complex.ofRealCLM (∫ t : T3, frobNormSq (Q t)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change (16 : ℂ) * (∫ t : T3, (frobNormSq (Q t) : ℂ)) = _
    rw [← integral_const_mul]
    have hfun : (fun t : T3 => (16 : ℂ) * (frobNormSq (Q t) : ℂ)) =
        fun t => ∑ m₁ : Fin 12, ∑ m₂ : Fin 12,
          (matTr2 (modeMat4 ph m₁) (modeMat4 ph m₂)).toComplex *
            UnitAddTorus.mFourier (freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂))) t := by
      ext t
      have h1 : (16 : ℂ) * (frobNormSq (Q t) : ℂ) =
          ∑ a : Fin 3, ∑ b : Fin 3, (4 * Q t a b : ℂ) * (4 * Q t b a : ℂ) := by
        unfold frobNormSq
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      simp_rw [← hQ, Finset.sum_mul, Finset.mul_sum]
      calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ m₁ : Fin 12, ∑ m₂ : Fin 12,
            ((modeMat4 ph m₁ a b).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m₁)) t) *
            ((modeMat4 ph m₂ b a).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m₂)) t)
          = ∑ m₁ : Fin 12, ∑ m₂ : Fin 12, ∑ a : Fin 3, ∑ b : Fin 3,
              ((modeMat4 ph m₁ a b).toComplex * (modeMat4 ph m₂ b a).toComplex) *
                UnitAddTorus.mFourier (freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂))) t := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m₁; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m₁; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m₁; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [freq3ToVec_add, ← mFourier_add_freq]; ring
        _ = _ := by
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
            rw [matTr2_toComplex, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
    rw [hfun, integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hint_const_mF _ _]
    rw [calcI2, zSum12_toComplex]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [integral_finsetSum _ fun m₂ _ => hint_const_mF _ _, zSum12_toComplex]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [integral_const_mul, integral_mFourier_eq_ite]
    have hiff : freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂)) = 0 ↔
        freqSum2Zero (modeFreq m₁) (modeFreq m₂) = true := by
      simp only [freqSum2Zero, Bool.and_eq_true, beq_iff_eq, freq3ToVec, freq3Add]
      constructor
      · intro h
        exact ⟨⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩,
          by simpa using congr_fun h 2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        ext i; fin_cases i <;> simpa using ‹_›
    by_cases hc : freqSum2Zero (modeFreq m₁) (modeFreq m₂) = true
    · simp [hc, hiff.mpr hc]
    · have hne : freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂)) ≠ 0 := fun h => hc (hiff.mp h)
      simp [hc, hne, ZSqrt2I.toComplex_zero]
  · -- I₃
    have hcont : Continuous (fun t : T3 => trCube (Q t)) := by
      unfold trCube; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
    rw [Complex.ofReal_mul]
    change (64 : ℂ) * Complex.ofRealCLM (∫ t : T3, trCube (Q t)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change (64 : ℂ) * (∫ t : T3, (trCube (Q t) : ℂ)) = _
    rw [← integral_const_mul]
    have hfun : (fun t : T3 => (64 : ℂ) * (trCube (Q t) : ℂ)) =
        fun t => ∑ m₁ : Fin 12, ∑ m₂ : Fin 12, ∑ m₃ : Fin 12,
          (matTr3 (modeMat4 ph m₁) (modeMat4 ph m₂) (modeMat4 ph m₃)).toComplex *
            UnitAddTorus.mFourier (freq3ToVec (freq3Add (freq3Add (modeFreq m₁) (modeFreq m₂)) (modeFreq m₃))) t := by
      ext t
      have h1 : (64 : ℂ) * (trCube (Q t) : ℂ) =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            (4 * Q t a b : ℂ) * (4 * Q t b c : ℂ) * (4 * Q t c a : ℂ) := by
        unfold trCube
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      rw [h1]
      simp_rw [← hQ, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      have hswap : ∀ (F : Fin 3 → Fin 3 → Fin 3 → Fin 12 → Fin 12 → Fin 12 → ℂ),
          (∑ a, ∑ b, ∑ c, ∑ m₁, ∑ m₂, ∑ m₃, F a b c m₁ m₂ m₃) =
          ∑ m₁, ∑ m₂, ∑ m₃, ∑ a, ∑ b, ∑ c, F a b c m₁ m₂ m₃ := by
        intro F
        trans (∑ m₁, ∑ a, ∑ b, ∑ c, ∑ m₂, ∑ m₃, F a b c m₁ m₂ m₃)
        · rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; arg 2; ext c; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun m₁ _ => ?_
          trans (∑ m₂, ∑ a, ∑ b, ∑ c, ∑ m₃, F a b c m₁ m₂ m₃)
          · conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun m₂ _ => ?_
            conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      rw [hswap]
      conv_lhs => arg 2; ext m₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
        Finset.sum_congr rfl fun m₃ _ => ?_
      rw [matTr3_toComplex, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [freq3ToVec_add, freq3ToVec_add, ← mFourier_add_freq, ← mFourier_add_freq]; ring
    rw [hfun, integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ =>
      integrable_finsetSum _ fun m₃ _ => hint_const_mF _ _]
    rw [calcI3, zSum12_toComplex]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [integral_finsetSum _ fun m₂ _ => integrable_finsetSum _ fun m₃ _ => hint_const_mF _ _,
      zSum12_toComplex]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [integral_finsetSum _ fun m₃ _ => hint_const_mF _ _, zSum12_toComplex]
    refine Finset.sum_congr rfl fun m₃ _ => ?_
    rw [integral_const_mul, integral_mFourier_eq_ite]
    have hiff : freq3ToVec (freq3Add (freq3Add (modeFreq m₁) (modeFreq m₂)) (modeFreq m₃)) = 0 ↔
        freqSum3Zero (modeFreq m₁) (modeFreq m₂) (modeFreq m₃) = true := by
      simp only [freqSum3Zero, Bool.and_eq_true, beq_iff_eq, freq3ToVec, freq3Add]
      constructor
      · intro h
        exact ⟨⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩,
          by simpa using congr_fun h 2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩
        ext i; fin_cases i <;> simpa using ‹_›
    by_cases hc : freqSum3Zero (modeFreq m₁) (modeFreq m₂) (modeFreq m₃) = true
    · simp [hc, hiff.mpr hc]
    · have hne : freq3ToVec (freq3Add (freq3Add (modeFreq m₁) (modeFreq m₂)) (modeFreq m₃)) ≠ 0 :=
        fun h => hc (hiff.mp h)
      simp [hc, hne, ZSqrt2I.toComplex_zero]
  · -- I₄
    have hcont : Continuous (fun t : T3 => frobNormSq (Q t) ^ 2) := by
      have hc : Continuous (fun t : T3 => frobNormSq (Q t)) := by
        have heq : (fun t : T3 => frobNormSq (Q t)) = fun t => ∑ i : Fin 3, ∑ j : Fin 3, Q t i j * Q t j i := by
          ext t; simp [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [heq]; fun_prop
      exact hc.pow 2
    rw [Complex.ofReal_mul]
    change (256 : ℂ) * Complex.ofRealCLM (∫ t : T3, frobNormSq (Q t) ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change (256 : ℂ) * (∫ t : T3, ((frobNormSq (Q t) ^ 2 : ℝ) : ℂ)) = _
    rw [← integral_const_mul]
    have hN_eq : ∀ t : T3, (16 : ℂ) * (frobNormSq (Q t) : ℂ) = evalBox5 (normSqBox ph) t := by
      intro t
      rw [evalBox5_normSqBox]
      have h1 : (16 : ℂ) * (frobNormSq (Q t) : ℂ) =
          ∑ a : Fin 3, ∑ b : Fin 3, (4 * Q t a b : ℂ) * (4 * Q t b a : ℂ) := by
        unfold frobNormSq
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      simp_rw [← hQ, Finset.sum_mul, Finset.mul_sum]
      calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ m₁ : Fin 12, ∑ m₂ : Fin 12,
            ((modeMat4 ph m₁ a b).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m₁)) t) *
            ((modeMat4 ph m₂ b a).toComplex * UnitAddTorus.mFourier (freq3ToVec (modeFreq m₂)) t)
          = ∑ m₁ : Fin 12, ∑ m₂ : Fin 12, ∑ a : Fin 3, ∑ b : Fin 3,
              ((modeMat4 ph m₁ a b).toComplex * (modeMat4 ph m₂ b a).toComplex) *
                UnitAddTorus.mFourier (freq3ToVec (freq3Add (modeFreq m₁) (modeFreq m₂))) t := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m₁; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m₁; arg 2; ext b; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m₁; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [freq3ToVec_add, ← mFourier_add_freq]; ring
        _ = _ := by
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
            rw [matTr2_toComplex, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
    set B := normSqBox ph
    have hsq_eq : (fun t : T3 => (256 : ℂ) * ((frobNormSq (Q t) ^ 2 : ℝ) : ℂ)) =
        fun t => ∑ i₁ : Fin 5, ∑ j₁ : Fin 5, ∑ l₁ : Fin 5,
          ∑ i₂ : Fin 5, ∑ j₂ : Fin 5, ∑ l₂ : Fin 5,
            ((boxGet B i₁ j₁ l₁).toComplex * (boxGet B i₂ j₂ l₂).toComplex) *
              UnitAddTorus.mFourier (![fin5ToInt i₁, fin5ToInt j₁, fin5ToInt l₁] +
                ![fin5ToInt i₂, fin5ToInt j₂, fin5ToInt l₂]) t := by
      ext t
      have h256 : (256 : ℂ) * ((frobNormSq (Q t) ^ 2 : ℝ) : ℂ) =
          ((16 : ℂ) * (frobNormSq (Q t) : ℂ)) * ((16 : ℂ) * (frobNormSq (Q t) : ℂ)) := by
        push_cast; ring
      rw [h256, hN_eq t]
      unfold evalBox5
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun l₂ _ => ?_
      rw [← mFourier_add_freq]; ring
    rw [hsq_eq,
      integral_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun j₁ _ =>
        integrable_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun i₂ _ =>
        integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun l₂ _ => hint_const_mF _ _]
    rw [calcI4]
    change ∑ i₁ : Fin 5, ∫ t : T3, _ = (zSum5 fun i₁ => zSum5 fun j₁ => zSum5 fun l₁ =>
      ZSqrt2I.mul (boxGet B i₁ j₁ l₁) (boxGet B (fin5Neg i₁) (fin5Neg j₁) (fin5Neg l₁))).toComplex
    simp only [zSum5_toComplex, ZSqrt2I.toComplex_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun l₁ _ =>
      integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
      integrable_finsetSum _ fun l₂ _ => hint_const_mF _ _]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum _ fun l₁ _ => integrable_finsetSum _ fun i₂ _ =>
      integrable_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun l₂ _ => hint_const_mF _ _]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [integral_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
      integrable_finsetSum _ fun l₂ _ => hint_const_mF _ _]
    have hinner : ∀ i₂ : Fin 5,
        (∫ t : T3, ∑ j₂ : Fin 5, ∑ l₂ : Fin 5,
          ((boxGet B i₁ j₁ l₁).toComplex * (boxGet B i₂ j₂ l₂).toComplex) *
            UnitAddTorus.mFourier (![fin5ToInt i₁, fin5ToInt j₁, fin5ToInt l₁] +
              ![fin5ToInt i₂, fin5ToInt j₂, fin5ToInt l₂]) t) =
        if i₂ = fin5Neg i₁ then
          (boxGet B i₁ j₁ l₁).toComplex * (boxGet B (fin5Neg i₁) (fin5Neg j₁) (fin5Neg l₁)).toComplex
        else 0 := by
      intro i₂
      rw [integral_finsetSum _ fun j₂ _ => integrable_finsetSum _ fun l₂ _ => hint_const_mF _ _]
      have hinner2 : ∀ j₂ : Fin 5,
          (∫ t : T3, ∑ l₂ : Fin 5,
            ((boxGet B i₁ j₁ l₁).toComplex * (boxGet B i₂ j₂ l₂).toComplex) *
              UnitAddTorus.mFourier (![fin5ToInt i₁, fin5ToInt j₁, fin5ToInt l₁] +
                ![fin5ToInt i₂, fin5ToInt j₂, fin5ToInt l₂]) t) =
          if i₂ = fin5Neg i₁ ∧ j₂ = fin5Neg j₁ then
            (boxGet B i₁ j₁ l₁).toComplex * (boxGet B (fin5Neg i₁) (fin5Neg j₁) (fin5Neg l₁)).toComplex
          else 0 := by
        intro j₂
        rw [integral_finsetSum _ fun l₂ _ => hint_const_mF _ _]
        have hinner3 : ∀ l₂ : Fin 5,
            (∫ t : T3, ((boxGet B i₁ j₁ l₁).toComplex * (boxGet B i₂ j₂ l₂).toComplex) *
              UnitAddTorus.mFourier (![fin5ToInt i₁, fin5ToInt j₁, fin5ToInt l₁] +
                ![fin5ToInt i₂, fin5ToInt j₂, fin5ToInt l₂]) t) =
            if i₂ = fin5Neg i₁ ∧ j₂ = fin5Neg j₁ ∧ l₂ = fin5Neg l₁ then
              (boxGet B i₁ j₁ l₁).toComplex * (boxGet B (fin5Neg i₁) (fin5Neg j₁) (fin5Neg l₁)).toComplex
            else 0 := by
          intro l₂
          rw [integral_const_mul, integral_mFourier_eq_ite]
          by_cases hcond : i₂ = fin5Neg i₁ ∧ j₂ = fin5Neg j₁ ∧ l₂ = fin5Neg l₁
          · rcases hcond with ⟨rfl, rfl, rfl⟩
            have hz := (fin5_sum_eq_zero_iff i₁ j₁ l₁ (fin5Neg i₁) (fin5Neg j₁) (fin5Neg l₁)).mpr ⟨rfl, rfl, rfl⟩
            simp [hz]
          · have hnz : ![fin5ToInt i₁, fin5ToInt j₁, fin5ToInt l₁] +
                ![fin5ToInt i₂, fin5ToInt j₂, fin5ToInt l₂] ≠ 0 :=
              fun h => hcond ((fin5_sum_eq_zero_iff i₁ j₁ l₁ i₂ j₂ l₂).mp h)
            simp only [hnz, ↓reduceIte, mul_zero, hcond]
        simp_rw [hinner3]
        by_cases h12 : i₂ = fin5Neg i₁ ∧ j₂ = fin5Neg j₁
        · simp [h12]
        · have hz : ∀ l₂ : Fin 5,
              (if i₂ = fin5Neg i₁ ∧ j₂ = fin5Neg j₁ ∧ l₂ = fin5Neg l₁ then
                (boxGet B i₁ j₁ l₁).toComplex * (boxGet B (fin5Neg i₁) (fin5Neg j₁) (fin5Neg l₁)).toComplex
              else 0) = 0 := fun l₂ => by
            have hfalse : ¬(i₂ = fin5Neg i₁ ∧ j₂ = fin5Neg j₁ ∧ l₂ = fin5Neg l₁) :=
              fun h => h12 ⟨h.1, h.2.1⟩
            simp only [hfalse, ↓reduceIte]
          simp [h12, hz]
      simp_rw [hinner2]
      by_cases h1 : i₂ = fin5Neg i₁
      · simp [h1]
      · simp [h1]
    simp_rw [hinner]
    simp

theorem invariants_O5 {q₀ : ℝ} (hq0 : 0 < q₀) :
    (∫ t : T3, frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I2_O5 ∧
    (∫ t : T3, trCube (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I3_O5 ∧
    (∫ t : T3, frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2) = I4_O5 := by
  have h := integrals_from_modes phaseIdxO5 (Q := fun t => Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))
    (fun a b t => sum12_modeMat4_eq hq0 phaseIdxO5 phasesO5 (fun j => by fin_cases j <;> simp [phaseIdxO5, phasesO5]) a b t)
  rw [calcI2_O5, calcI3_O5, calcI4_O5] at h
  rcases h with ⟨h2, h3, h4⟩
  refine ⟨?_, ?_, ?_⟩
  · have := congr_arg Complex.re h2
    simp only [Complex.ofReal_re, ZSqrt2I.toComplex, Int.cast_zero, Int.cast_ofNat,
      zero_mul, add_zero, mul_zero, Complex.re_ofNat] at this
    rw [I2_O5]; linarith
  · have := congr_arg Complex.re h3
    simp only [Complex.ofReal_re, ZSqrt2I.toComplex, Int.cast_zero, Int.cast_ofNat,
      zero_mul, add_zero, mul_zero, Complex.re_ofNat] at this
    rw [I3_O5]; linarith
  · have := congr_arg Complex.re h4
    simp only [Complex.ofReal_re, ZSqrt2I.toComplex, Int.cast_zero, Int.cast_ofNat,
      zero_mul, add_zero, mul_zero, Complex.re_ofNat] at this
    rw [I4_O5]; linarith

theorem invariants_O8 {q₀ : ℝ} (hq0 : 0 < q₀) :
    (∫ t : T3, frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I2_O8 ∧
    (∫ t : T3, trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) = I3_O8 ∧
    (∫ t : T3, frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2) = I4_O8 := by
  have h := integrals_from_modes phaseIdxO8 (Q := fun t => Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))
    (fun a b t => sum12_modeMat4_eq hq0 phaseIdxO8 phasesO8 (fun j => by
      fin_cases j <;> (simp [phaseIdxO8, phasesO8]; first | done | ring)) a b t)
  rw [calcI2_O8, calcI3_O8, calcI4_O8] at h
  rcases h with ⟨h2, h3, h4⟩
  refine ⟨?_, ?_, ?_⟩
  · have := congr_arg Complex.re h2
    simp only [Complex.ofReal_re, ZSqrt2I.toComplex, Int.cast_zero, Int.cast_ofNat,
      zero_mul, add_zero, mul_zero, Complex.re_ofNat] at this
    rw [I2_O8]; linarith
  · have hre := congr_arg Complex.re h3
    have hre' : 64 * ∫ t : T3, trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) =
        480 * Real.sqrt 2 := by
      simpa [ZSqrt2I.toComplex] using hre
    rw [I3_O8]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [eq_div_iff hsq2_ne]
    have h64 : 64 * ((∫ t : T3, trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) * Real.sqrt 2) =
        480 * Real.sqrt 2 ^ 2 := by linear_combination Real.sqrt 2 * hre'
    rw [hsq2] at h64
    linarith
  · have := congr_arg Complex.re h4
    simp only [Complex.ofReal_re, ZSqrt2I.toComplex, Int.cast_zero, Int.cast_ofNat,
      zero_mul, add_zero, mul_zero, Complex.re_ofNat] at this
    rw [I4_O8]; linarith

/-! ### 4. Trial `PeriodicQField` Construction, Exact Energy, and Theorem 2(b) Supremacy -/

/-- Build a scaled `PeriodicQField (cubicLattice q₀)` for `s • Q_φ` with any `ϕ : Fin 6 → ℝ`. -/
noncomputable def trialPhiField {q₀ : ℝ} (hq0 : 0 < q₀) (ϕ : Fin 6 → ℝ) (s : ℝ) :
    PeriodicQField (cubicLattice q₀) where
  Q := fun t => s • Q_phi ϕ q₀ ((cubicLattice q₀).mulVec (torusRep t))
  dQ := fun i t => s • dQ_phi ϕ q₀ i ((cubicLattice q₀).mulVec (torusRep t))
  hS0 := fun t => by
    have h := Q_phi_isTracelessSymm ϕ q₀ ((cubicLattice q₀).mulVec (torusRep t))
    exact ⟨by simp [Matrix.transpose_smul, h.1], by simp [Matrix.trace_smul, h.2]⟩
  hWeak := by
    intro a b
    have hC1 : ContDiff ℝ 1 (fun x : Vec3 => s * Q_phi ϕ q₀ x a b) :=
      contDiff_const.mul (Q_phi_contDiff ϕ q₀ a b)
    have hper : IsLatticePeriodic (cubicLattice q₀) (fun x => s * Q_phi ϕ q₀ x a b) := by
      intro x m; simp [Q_phi_isLatticePeriodic hq0 ϕ a b x m]
    have hw := hasPeriodicWeakGrad_of_contDiff (cubicLattice_det_ne_zero hq0) hC1 hper
    have hpd : ∀ i x, partialDeriv3 i (fun y => s * Q_phi ϕ q₀ y a b) x =
        s * dQ_phi ϕ q₀ i x a b := by
      intro i x
      have hf := ((Q_phi_contDiff ϕ q₀ a b).differentiable one_ne_zero x).hasFDerivAt
      have hsm := hf.const_mul s
      unfold partialDeriv3
      rw [hsm.fderiv]
      change s * partialDeriv3 i (fun y => Q_phi ϕ q₀ y a b) x = _
      rw [Q_phi_partialDeriv]
    simpa only [Matrix.smul_apply, smul_eq_mul, hpd] using hw

/-- Trial field `(b / c) * A • Q_{O⁵}` on `cubicLattice q₀`. -/
noncomputable def trialO5Field {q₀ : ℝ} (hq0 : 0 < q₀) (b c A : ℝ) :
    PeriodicQField (cubicLattice q₀) :=
  trialPhiField hq0 phasesO5 ((b / c) * A)

/-- Trial field `(b / c) * A • Q_{O⁸}` on `cubicLattice q₀`. -/
noncomputable def trialO8Field {q₀ : ℝ} (hq0 : 0 < q₀) (b c A : ℝ) :
    PeriodicQField (cubicLattice q₀) :=
  trialPhiField hq0 phasesO8 ((b / c) * A)

theorem trialO5Field_Q {q₀ : ℝ} (hq0 : 0 < q₀) (b c A : ℝ) (t : T3) :
    (trialO5Field hq0 b c A).Q t = ((b / c) * A) • Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)) := by
  rfl

theorem trialO8Field_Q {q₀ : ℝ} (hq0 : 0 < q₀) (b c A : ℝ) (t : T3) :
    (trialO8Field hq0 b c A).Q t = ((b / c) * A) • Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)) := by
  rfl

theorem sum_sq_curlQ_eq (dQ : Fin 3 → T3 → Mat3) (t : T3) :
    (∑ i : Fin 3, ∑ j : Fin 3, curlQ dQ t i j ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, dQ i t j k ^ 2) -
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, dQ i t j k * dQ j t i k) := by
  unfold curlQ
  simp only [Fin.sum_univ_three]
  ring

/-- Exact cell-averaged gradient energy of `trialPhiField hq0 ϕ s` is `-2 L₁ q₀² s² ∫ |Q_φ|²`
    for ALL elastic constants `(L₁, L₂, L₃)` (independent of `L₂` and `L₃`!). -/
theorem integral_fGrad_trialPhiField (L₁ L₂ L₃ : ℝ) {q₀ : ℝ} (hq0 : 0 < q₀)
    (ϕ : Fin 6 → ℝ) (s : ℝ) :
    ∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ (trialPhiField hq0 ϕ s).Q (trialPhiField hq0 ϕ s).dQ t =
      -2 * L₁ * q₀ ^ 2 * s ^ 2 *
        ∫ t : T3, frobNormSq (Q_phi ϕ q₀ ((cubicLattice q₀).mulVec (torusRep t))) := by
  set F := trialPhiField hq0 ϕ s
  have hdiv0 : ∀ t j, divQ F.dQ t j = 0 := by
    intro t j
    unfold divQ
    simp only [F, trialPhiField, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      dQ_phi_div_zero, mul_zero]
  have hcurl : ∀ t, curlQ F.dQ t = (-2 * q₀) • F.Q t := by
    intro t; ext a b
    unfold curlQ
    simp only [F, trialPhiField, Matrix.smul_apply, smul_eq_mul]
    have hc := dQ_phi_curl_eq ϕ q₀ ((cubicLattice q₀).mulVec (torusRep t)) a b
    fin_cases a <;> (simp only [] at hc ⊢; linear_combination s * hc)
  have hL3 : ∫ t : T3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k * F.dQ j t i k = 0 := by
    rw [periodic_L3_ibp (cubicLattice_det_ne_zero hq0) F]
    simp [hdiv0]
  have hQ2 : ∀ j k : Fin 3, MemLp (fun t => F.Q t j k) 2 volume := fun j k => (F.hWeak j k).1
  have hdQ2 : ∀ i j k : Fin 3, MemLp (fun t => F.dQ i t j k) 2 volume :=
    fun i j k => (F.hWeak j k).2.1 i
  have h1_int : Integrable (fun t => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k ^ 2) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => by
        have hsq : (fun t => F.dQ i t j k ^ 2) = (fun t => F.dQ i t j k) * (fun t => F.dQ i t j k) := by
          ext t; simp [sq]
        rw [hsq]; exact (hdQ2 i j k).integrable_mul (hdQ2 i j k)
  have h3_int : Integrable (fun t => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      F.dQ i t j k * F.dQ j t i k) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hdQ2 i j k).integrable_mul (hdQ2 j i k)
  have hnorm_int : Integrable (fun t : T3 => frobNormSq (F.Q t)) volume := by
    have : (fun t : T3 => frobNormSq (F.Q t)) = fun t => ∑ j : Fin 3, ∑ k : Fin 3, F.Q t j k ^ 2 := by
      ext t; exact frobNormSq_eq_sum_sq (F.Q t) (F.hS0 t).1
    rw [this]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => by
      have hsq : (fun t => F.Q t j k ^ 2) = (fun t => F.Q t j k) * (fun t => F.Q t j k) := by
        ext t; simp [sq]
      rw [hsq]; exact (hQ2 j k).integrable_mul (hQ2 j k)
  have hgrad_sq : ∫ t : T3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k ^ 2 =
      4 * q₀ ^ 2 * ∫ t : T3, frobNormSq (F.Q t) := by
    have hpt : ∀ t : T3,
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k ^ 2) -
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k * F.dQ j t i k) =
        4 * q₀ ^ 2 * frobNormSq (F.Q t) := by
      intro t
      rw [← sum_sq_curlQ_eq F.dQ t, hcurl t, frobNormSq_eq_sum_sq (F.Q t) (F.hS0 t).1]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      ring
    have hsub := integral_sub h1_int h3_int
    simp_rw [hpt] at hsub
    rw [hL3, sub_zero, integral_const_mul] at hsub
    exact hsub.symm
  have hcurl_inner : ∀ t : T3, frobInner (F.Q t) (curlQ F.dQ t) = -2 * q₀ * frobNormSq (F.Q t) := by
    intro t
    rw [hcurl t]
    unfold frobInner frobNormSq
    simp [Matrix.trace_smul]
  have h2_zero : ∀ t : T3, (∑ j : Fin 3, divQ F.dQ t j ^ 2) = 0 := fun t => by simp [hdiv0]
  unfold fGradDensity
  simp_rw [h2_zero, hcurl_inner]
  have h4_int : Integrable (fun t : T3 => 2 * q₀ * L₁ * (-2 * q₀ * frobNormSq (F.Q t))) volume :=
    (hnorm_int.const_mul _).const_mul _
  have h12_int : Integrable (fun t : T3 => L₁ / 2 * ∑ i, ∑ j, ∑ k, F.dQ i t j k ^ 2 + L₂ / 2 * (0 : ℝ)) volume :=
    (h1_int.const_mul _).add (integrable_const _)
  have h123_int : Integrable (fun t : T3 =>
      (L₁ / 2 * ∑ i, ∑ j, ∑ k, F.dQ i t j k ^ 2 + L₂ / 2 * (0 : ℝ)) +
        L₃ / 2 * ∑ i, ∑ j, ∑ k, F.dQ i t j k * F.dQ j t i k) volume :=
    h12_int.add (h3_int.const_mul _)
  rw [integral_add h123_int h4_int, integral_add h12_int (h3_int.const_mul _),
    integral_add (h1_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hgrad_sq, hL3]
  simp only [mul_zero, integral_zero, add_zero]
  have hscale_norm : (fun t : T3 => frobNormSq (F.Q t)) =
      fun t => s ^ 2 * frobNormSq (Q_phi ϕ q₀ ((cubicLattice q₀).mulVec (torusRep t))) := by
    ext t; unfold frobNormSq; simp [F, trialPhiField, Matrix.trace_smul]; ring
  rw [hscale_norm, integral_const_mul]
  ring

/-- Exact dimensionless energy `f̃[(b/c) A Q_O5] = cubicTrialEnergy I2_O5 I3_O5 I4_O5 d A`. -/
theorem fTilde_trialO5 {L₁ L₂ L₃ q₀ a b c : ℝ} (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c)
    (hL1 : 0 < L₁) (A : ℝ) :
    fTilde L₁ L₂ L₃ q₀ a b c (trialO5Field hq0 b c A) =
      cubicTrialEnergy I2_O5 I3_O5 I4_O5 (reducedTemp a b c q₀ L₁) A := by
  set F := trialO5Field hq0 b c A
  set s := (b / c) * A
  have hinv := invariants_O5 hq0
  have hgrad := integral_fGrad_trialPhiField L₁ L₂ L₃ hq0 phasesO5 s
  have hQcont : ∀ j k : Fin 3, Continuous (fun t : T3 => Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)) j k) :=
    fun j k => continuous_liftPeriodic3 (Q_phi_contDiff phasesO5 q₀ j k).continuous
      (Q_phi_isLatticePeriodic hq0 phasesO5 j k)
  have hfn_cont : Continuous (fun t : T3 => frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) := by
    unfold frobNormSq; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
  have htr_cont : Continuous (fun t : T3 => trCube (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) := by
    unfold trCube; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
  have hfn_int : Integrable (fun t : T3 => frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) volume :=
    hfn_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htr_int : Integrable (fun t : T3 => trCube (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) volume :=
    htr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn4_int : Integrable (fun t : T3 => frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2) volume :=
    (hfn_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbulk_eq : (fun t : T3 => fBulkDensity a b c (F.Q t)) =
      fun t => (a / 2 * s ^ 2) * frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) -
        (b / 3 * s ^ 3) * trCube (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) +
        (c / 4 * s ^ 4) * frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2 := by
    ext t
    unfold fBulkDensity frobNormSq trCube
    simp [F, trialO5Field, trialPhiField, Q_O5, s, Matrix.trace_smul]
    ring
  have hsub_int : Integrable (fun t : T3 =>
      (a / 2 * s ^ 2) * frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) -
      (b / 3 * s ^ 3) * trCube (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) volume :=
    (hfn_int.const_mul _).sub (htr_int.const_mul _)
  have hbulk_int : Integrable (fun t : T3 => fBulkDensity a b c (F.Q t)) volume := by
    rw [hbulk_eq]
    exact hsub_int.add (hfn4_int.const_mul _)
  unfold fTilde fLdG
  rw [integral_add (integrable_fGradDensity L₁ L₂ L₃ q₀ F) hbulk_int]
  change (c ^ 3 / b ^ 4) * ((∫ t, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t) +
    ∫ t, fBulkDensity a b c (F.Q t)) = _
  have hgrad' : ∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t =
      -2 * L₁ * q₀ ^ 2 * s ^ 2 *
        ∫ t : T3, frobNormSq (Q_O5 q₀ ((cubicLattice q₀).mulVec (torusRep t))) := by
    simpa only [F, trialO5Field, s, Q_O5] using hgrad
  rw [hgrad', hbulk_eq,
    integral_add hsub_int (hfn4_int.const_mul _),
    integral_sub (hfn_int.const_mul _) (htr_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hinv.1, hinv.2.1, hinv.2.2]
  have hκ2 : (kappa q₀ L₁ b c) ^ 2 = 4 * q₀ ^ 2 * L₁ * c / b ^ 2 := by
    unfold kappa; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  unfold cubicTrialEnergy reducedTemp
  rw [hκ2]
  dsimp [s]
  field_simp [ne_of_gt hb, ne_of_gt hc]
  ring

/-- Exact dimensionless energy `f̃[(b/c) A Q_O8] = cubicTrialEnergy I2_O8 I3_O8 I4_O8 d A`. -/
theorem fTilde_trialO8 {L₁ L₂ L₃ q₀ a b c : ℝ} (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c)
    (hL1 : 0 < L₁) (A : ℝ) :
    fTilde L₁ L₂ L₃ q₀ a b c (trialO8Field hq0 b c A) =
      cubicTrialEnergy I2_O8 I3_O8 I4_O8 (reducedTemp a b c q₀ L₁) A := by
  set F := trialO8Field hq0 b c A
  set s := (b / c) * A
  have hinv := invariants_O8 hq0
  have hgrad := integral_fGrad_trialPhiField L₁ L₂ L₃ hq0 phasesO8 s
  have hQcont : ∀ j k : Fin 3, Continuous (fun t : T3 => Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)) j k) :=
    fun j k => continuous_liftPeriodic3 (Q_phi_contDiff phasesO8 q₀ j k).continuous
      (Q_phi_isLatticePeriodic hq0 phasesO8 j k)
  have hfn_cont : Continuous (fun t : T3 => frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) := by
    unfold frobNormSq; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
  have htr_cont : Continuous (fun t : T3 => trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) := by
    unfold trCube; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
  have hfn_int : Integrable (fun t : T3 => frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) volume :=
    hfn_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htr_int : Integrable (fun t : T3 => trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) volume :=
    htr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn4_int : Integrable (fun t : T3 => frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2) volume :=
    (hfn_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbulk_eq : (fun t : T3 => fBulkDensity a b c (F.Q t)) =
      fun t => (a / 2 * s ^ 2) * frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) -
        (b / 3 * s ^ 3) * trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) +
        (c / 4 * s ^ 4) * frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) ^ 2 := by
    ext t
    unfold fBulkDensity frobNormSq trCube
    simp [F, trialO8Field, trialPhiField, Q_O8, s, Matrix.trace_smul]
    ring
  have hsub_int : Integrable (fun t : T3 =>
      (a / 2 * s ^ 2) * frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) -
      (b / 3 * s ^ 3) * trCube (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t)))) volume :=
    (hfn_int.const_mul _).sub (htr_int.const_mul _)
  have hbulk_int : Integrable (fun t : T3 => fBulkDensity a b c (F.Q t)) volume := by
    rw [hbulk_eq]
    exact hsub_int.add (hfn4_int.const_mul _)
  unfold fTilde fLdG
  rw [integral_add (integrable_fGradDensity L₁ L₂ L₃ q₀ F) hbulk_int]
  change (c ^ 3 / b ^ 4) * ((∫ t, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t) +
    ∫ t, fBulkDensity a b c (F.Q t)) = _
  have hgrad' : ∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t =
      -2 * L₁ * q₀ ^ 2 * s ^ 2 *
        ∫ t : T3, frobNormSq (Q_O8 q₀ ((cubicLattice q₀).mulVec (torusRep t))) := by
    simpa only [F, trialO8Field, s, Q_O8] using hgrad
  rw [hgrad', hbulk_eq,
    integral_add hsub_int (hfn4_int.const_mul _),
    integral_sub (hfn_int.const_mul _) (htr_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hinv.1, hinv.2.1, hinv.2.2]
  have hκ2 : (kappa q₀ L₁ b c) ^ 2 = 4 * q₀ ^ 2 * L₁ * c / b ^ 2 := by
    unfold kappa; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  unfold cubicTrialEnergy reducedTemp
  rw [hκ2]
  dsimp [s]
  field_simp [ne_of_gt hb, ne_of_gt hc]
  ring

/-- Theorem 2(b) supremacy for `O⁵` (`I432`): inside `regionBP_O5 γ`, the optimal `O⁵` trial field
    has strictly lower energy than the isotropic liquid (`0`) and than every 1D periodic state. -/
theorem O5_beats_isotropic_and_1D {L₁ L₂ L₃ q₀ a b c : ℝ}
    (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c) (hcone : CoerciveCone L₁ L₂ L₃)
    (hreg : (kappa q₀ L₁ b c, reducedTemp a b c q₀ L₁) ∈ regionBP_O5 (gammaRatio L₁ L₂ L₃)) :
    let A := cubicBestAmp I2_O5 I3_O5 I4_O5 (reducedTemp a b c q₀ L₁)
    let F_O5 := trialO5Field hq0 b c A
    fTilde L₁ L₂ L₃ q₀ a b c F_O5 = fTildeMinO5 (reducedTemp a b c q₀ L₁) ∧
    fTilde L₁ L₂ L₃ q₀ a b c F_O5 < 0 ∧
    ∀ (P : ℝ), 0 < P → ∀ (F1D : Periodic1DQField P),
      fTilde L₁ L₂ L₃ q₀ a b c F_O5 < fTilde1D L₁ L₂ L₃ q₀ a b c F1D := by
  rcases hreg with ⟨_, hwin, hdcrit, hlt⟩
  set d := reducedTemp a b c q₀ L₁
  set κ := kappa q₀ L₁ b c
  set γ := gammaRatio L₁ L₂ L₃
  dsimp only
  have heq : fTilde L₁ L₂ L₃ q₀ a b c (trialO5Field hq0 b c (cubicBestAmp I2_O5 I3_O5 I4_O5 d)) =
      fTildeMinO5 d := fTilde_trialO5 hq0 hb hc hcone.1 _
  have hneg : fTildeMinO5 d < 0 := (fTildeMinO5_lt_zero_iff d).mpr hdcrit
  refine ⟨heq, heq ▸ hneg, fun P hP F1D => ?_⟩
  rw [heq]
  by_cases hd0 : 0 ≤ d
  · have h1d := fTilde1D_lower_bound_nonneg_d hq0 hb hc hP hcone hd0 (le_of_lt hwin) F1D
    linarith
  · push Not at hd0
    have h1d := fTilde1D_lower_bound_neg_d hq0 hb hc hP hcone hd0 hwin F1D
    have hmax : max (0 : ℝ) (-d) = -d := max_eq_right (by linarith)
    rw [hmax, neg_sq] at hlt
    linarith

/-- Theorem 2(b) supremacy for `O⁸` (`I4₁32`, BP I): inside `regionBP_O8 γ`, the optimal `O⁸` trial
    field has strictly lower energy than the isotropic liquid (`0`) and than every 1D periodic state. -/
theorem O8_beats_isotropic_and_1D {L₁ L₂ L₃ q₀ a b c : ℝ}
    (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c) (hcone : CoerciveCone L₁ L₂ L₃)
    (hreg : (kappa q₀ L₁ b c, reducedTemp a b c q₀ L₁) ∈ regionBP_O8 (gammaRatio L₁ L₂ L₃)) :
    let A := cubicBestAmp I2_O8 I3_O8 I4_O8 (reducedTemp a b c q₀ L₁)
    let F_O8 := trialO8Field hq0 b c A
    fTilde L₁ L₂ L₃ q₀ a b c F_O8 = fTildeMinO8 (reducedTemp a b c q₀ L₁) ∧
    fTilde L₁ L₂ L₃ q₀ a b c F_O8 < 0 ∧
    ∀ (P : ℝ), 0 < P → ∀ (F1D : Periodic1DQField P),
      fTilde L₁ L₂ L₃ q₀ a b c F_O8 < fTilde1D L₁ L₂ L₃ q₀ a b c F1D := by
  rcases hreg with ⟨_, hwin, hdcrit, hlt⟩
  set d := reducedTemp a b c q₀ L₁
  set κ := kappa q₀ L₁ b c
  set γ := gammaRatio L₁ L₂ L₃
  dsimp only
  have heq : fTilde L₁ L₂ L₃ q₀ a b c (trialO8Field hq0 b c (cubicBestAmp I2_O8 I3_O8 I4_O8 d)) =
      fTildeMinO8 d := fTilde_trialO8 hq0 hb hc hcone.1 _
  have hneg : fTildeMinO8 d < 0 := (fTildeMinO8_lt_zero_iff d).mpr hdcrit
  refine ⟨heq, heq ▸ hneg, fun P hP F1D => ?_⟩
  rw [heq]
  by_cases hd0 : 0 ≤ d
  · have h1d := fTilde1D_lower_bound_nonneg_d hq0 hb hc hP hcone hd0 (le_of_lt hwin) F1D
    linarith
  · push Not at hd0
    have h1d := fTilde1D_lower_bound_neg_d hq0 hb hc hP hcone hd0 hwin F1D
    have hmax : max (0 : ℝ) (-d) = -d := max_eq_right (by linarith)
    rw [hmax, neg_sq] at hlt
    linarith

end CubicBluePhases
