-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases.Defs
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Algebraic Core of Theorem 1: Dispersion Branches, Cubic Trace Bound, Quartic Floor, and Spin-2 Basis

Proves:
1. Exact continuous minima of all five helicity dispersion branches `μ_m(k)` over `k ≥ 0`,
   strict `m = +2` dominance across the coercive cone `L₁ > 0, L₂ + L₃ > -(3/2) L₁`,
   `γ ∈ (0, 1)`, coercivity-wall degeneracy at `L₂ + L₃ = -(3/2) L₁` (`k = 4 q₀`),
   and the fixed-`k` crossing remark.
2. Exact sharp traceless cubic bound `6 (tr Q³)² ≤ (tr Q²)³` and `tr Q³ ≤ |Q|³ / √6`
   for every actual symmetric traceless `3 × 3` real matrix `Q ∈ S₀³`, via Mathlib's
   `Matrix.IsHermitian.spectral_theorem`.
3. General quartic minimization `cubicTrialEnergy I₂ I₃ I₄ d A ≥ cubicMinEnergy I₂ I₃ I₄ d`
   for all `A ≥ 0`, strict negativity criterion `d < 2 I₃² / (9 I₂ I₄)`, continuity of
   `cubicMinEnergy`, and the isotropic stability boundary `a > 4 L₁ q₀² + b² / (27 c) ↔ d > 1/27`.
4. Complex `3 × 3` spin-2 helicity basis orthonormality, completeness on `S₀³ ⊗ ℂ`,
   and modewise gradient quadratic form diagonalization for any right-handed orthonormal triad.
-/

public section

open Complex Matrix
open scoped BigOperators

namespace CubicBluePhases

/-! ### 1. Dispersion Branches and `m = +2` Dominance -/

theorem dispersion_m2_min (L₁ q₀ k : ℝ) (hL1 : 0 < L₁) :
    -2 * L₁ * q₀ ^ 2 ≤ muPlus2 L₁ q₀ k ∧ muPlus2 L₁ q₀ (2 * q₀) = -2 * L₁ * q₀ ^ 2 := by
  unfold muPlus2
  constructor
  · have h : (L₁ / 2) * k ^ 2 - 2 * q₀ * L₁ * k - (-2 * L₁ * q₀ ^ 2) =
        (L₁ / 2) * (k - 2 * q₀) ^ 2 := by ring
    nlinarith [sq_nonneg (k - 2 * q₀)]
  · ring

theorem dispersion_m1_min (L₁ L₂ L₃ q₀ k : ℝ) (hcone : CoerciveCone L₁ L₂ L₃) :
    -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) ≤ muPlus1 L₁ L₂ L₃ q₀ k ∧
    muPlus1 L₁ L₂ L₃ q₀ (q₀ * L₁ / (L₁ + (L₂ + L₃) / 2)) =
      -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) := by
  unfold muPlus1
  rcases hcone with ⟨hL1, hL23⟩
  set S := L₁ + (L₂ + L₃) / 2
  have hpos : 0 < S := by dsimp [S]; linarith
  constructor
  · have hsq : 0 ≤ (S / 2) * (k - q₀ * L₁ / S) ^ 2 := by positivity
    have hid :
        (S / 2) * k ^ 2 - q₀ * L₁ * k - (-(L₁ ^ 2 * q₀ ^ 2) / (2 * S)) =
        (S / 2) * (k - q₀ * L₁ / S) ^ 2 := by
      field_simp [ne_of_gt hpos]
      ring
    linarith
  · field_simp [ne_of_gt hpos]
    ring

theorem dispersion_m0_min (L₁ L₂ L₃ k : ℝ) (hcone : CoerciveCone L₁ L₂ L₃) :
    0 ≤ muZero L₁ L₂ L₃ k ∧ muZero L₁ L₂ L₃ 0 = 0 := by
  unfold muZero
  rcases hcone with ⟨hL1, hL23⟩
  constructor
  · have hpos : 0 < L₁ + (2 / 3 : ℝ) * (L₂ + L₃) := by linarith
    positivity
  · ring

theorem dispersion_mNeg1_min (L₁ L₂ L₃ q₀ k : ℝ) (hcone : CoerciveCone L₁ L₂ L₃)
    (hq0 : 0 < q₀) (hk : 0 ≤ k) :
    0 ≤ muMinus1 L₁ L₂ L₃ q₀ k ∧ muMinus1 L₁ L₂ L₃ q₀ 0 = 0 := by
  unfold muMinus1
  rcases hcone with ⟨hL1, hL23⟩
  constructor
  · have hpos : 0 < L₁ + (L₂ + L₃) / 2 := by linarith
    positivity
  · ring

theorem dispersion_mNeg2_min (L₁ q₀ k : ℝ) (hL1 : 0 < L₁) (hq0 : 0 < q₀) (hk : 0 ≤ k) :
    0 ≤ muMinus2 L₁ q₀ k ∧ muMinus2 L₁ q₀ 0 = 0 := by
  unfold muMinus2
  constructor
  · positivity
  · ring

theorem universal_m2_strict_dominance (L₁ L₂ L₃ q₀ : ℝ)
    (hq0 : 0 < q₀) (hcone : CoerciveCone L₁ L₂ L₃) :
    -2 * L₁ * q₀ ^ 2 < -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) ∧
    -(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) < 0 ∧
    (-(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2))) / (-2 * L₁ * q₀ ^ 2) =
      gammaRatio L₁ L₂ L₃ ∧
    0 < gammaRatio L₁ L₂ L₃ ∧
    gammaRatio L₁ L₂ L₃ < 1 := by
  rcases hcone with ⟨hL1, hL23⟩
  have hpos : 0 < L₁ + (L₂ + L₃) / 2 := by linarith
  have h4pos : 0 < 4 * (L₁ + (L₂ + L₃) / 2) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith : 0 < 2 * (L₁ + (L₂ + L₃) / 2))]
    have hdiff : -(L₁ ^ 2 * q₀ ^ 2) - (-2 * L₁ * q₀ ^ 2 * (2 * (L₁ + (L₂ + L₃) / 2))) =
        L₁ * q₀ ^ 2 * (3 * L₁ + 2 * (L₂ + L₃)) := by ring
    have hpos_d : 0 < L₁ * q₀ ^ 2 * (3 * L₁ + 2 * (L₂ + L₃)) := by
      have : 0 < 3 * L₁ + 2 * (L₂ + L₃) := by linarith
      positivity
    linarith
  · exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hL1, sq_pos_of_pos hq0]) (by linarith)
  · unfold gammaRatio
    field_simp [ne_of_gt hL1, ne_of_gt hq0, ne_of_gt hpos]
    ring
  · unfold gammaRatio; positivity
  · unfold gammaRatio
    rw [div_lt_one h4pos]
    linarith

theorem m1_wall_degeneracy (L₁ L₂ L₃ q₀ : ℝ)
    (hL1 : 0 < L₁) (hq0 : 0 < q₀) (hS : -2 * L₁ < L₂ + L₃) :
    (-(L₁ ^ 2 * q₀ ^ 2) / (2 * (L₁ + (L₂ + L₃) / 2)) = -2 * L₁ * q₀ ^ 2 ↔
      L₂ + L₃ = -(3 / 2 : ℝ) * L₁) ∧
    (L₂ + L₃ = -(3 / 2 : ℝ) * L₁ →
      muPlus1 L₁ L₂ L₃ q₀ (4 * q₀) = -2 * L₁ * q₀ ^ 2 ∧
      ∀ k : ℝ, -2 * L₁ * q₀ ^ 2 ≤ muPlus1 L₁ L₂ L₃ q₀ k) := by
  have hpos : 0 < L₁ + (L₂ + L₃) / 2 := by linarith
  constructor
  · constructor
    · intro h
      have h1 : -(L₁ ^ 2 * q₀ ^ 2) = -2 * L₁ * q₀ ^ 2 * (2 * (L₁ + (L₂ + L₃) / 2)) := by
        rwa [div_eq_iff (by linarith : (2 * (L₁ + (L₂ + L₃) / 2)) ≠ 0)] at h
      have h2 : L₁ * q₀ ^ 2 * (3 * L₁ + 2 * (L₂ + L₃)) = 0 := by linarith
      have h3 : 3 * L₁ + 2 * (L₂ + L₃) = 0 := by
        rcases mul_eq_zero.mp h2 with h0 | h0
        · exfalso
          have : 0 < L₁ * q₀ ^ 2 := by positivity
          linarith
        · exact h0
      linarith
    · intro h
      rw [h]
      field_simp [ne_of_gt hL1]
      ring
  · intro h
    unfold muPlus1
    rw [h]
    constructor
    · ring
    · intro k
      have hid : ((L₁ + -(3 / 2 : ℝ) * L₁ / 2) / 2) * k ^ 2 - q₀ * L₁ * k - (-2 * L₁ * q₀ ^ 2) =
          (L₁ / 8) * (k - 4 * q₀) ^ 2 := by ring
      nlinarith [sq_nonneg (k - 4 * q₀)]

theorem fixed_k_crossing (L₁ L₂ L₃ q₀ k : ℝ)
    (hL1 : 0 < L₁) (hq0 : 0 < q₀) (hneg : L₂ + L₃ < 0)
    (hk : 4 * q₀ * L₁ / |L₂ + L₃| < k) :
    muPlus1 L₁ L₂ L₃ q₀ k < muPlus2 L₁ q₀ k := by
  unfold muPlus1 muPlus2
  have habs : |L₂ + L₃| = -(L₂ + L₃) := abs_of_neg hneg
  have hpos : 0 < -(L₂ + L₃) := by linarith
  rw [habs, div_lt_iff₀ hpos] at hk
  have hkpos : 0 < k := by
    have : 0 < 4 * q₀ * L₁ := by positivity
    nlinarith
  have hdiff : ((L₁ / 2) * k ^ 2 - 2 * q₀ * L₁ * k) -
      (((L₁ + (L₂ + L₃) / 2) / 2) * k ^ 2 - q₀ * L₁ * k) =
      (k / 4) * (k * (-(L₂ + L₃)) - 4 * q₀ * L₁) := by ring
  have hprod : 0 < (k / 4) * (k * (-(L₂ + L₃)) - 4 * q₀ * L₁) := by nlinarith
  linarith

theorem muBranch_ge_m2_min (L₁ L₂ L₃ q₀ : ℝ) (hcone : CoerciveCone L₁ L₂ L₃) (hq0 : 0 < q₀)
    (m : HelicityMode) (k : ℝ) (hk : 0 ≤ k) :
    -2 * L₁ * q₀ ^ 2 ≤ muBranch L₁ L₂ L₃ q₀ m k := by
  have hdom := universal_m2_strict_dominance L₁ L₂ L₃ q₀ hq0 hcone
  cases m with
  | neg2 =>
    dsimp [muBranch]
    have h := (dispersion_mNeg2_min L₁ q₀ k hcone.1 hq0 hk).1
    linarith [hdom.1, hdom.2.1]
  | neg1 =>
    dsimp [muBranch]
    have h := (dispersion_mNeg1_min L₁ L₂ L₃ q₀ k hcone hq0 hk).1
    linarith [hdom.1, hdom.2.1]
  | zero =>
    dsimp [muBranch]
    have h := (dispersion_m0_min L₁ L₂ L₃ k hcone).1
    linarith [hdom.1, hdom.2.1]
  | pos1 =>
    dsimp [muBranch]
    have h := (dispersion_m1_min L₁ L₂ L₃ q₀ k hcone).1
    linarith [hdom.1]
  | pos2 =>
    dsimp [muBranch]
    exact (dispersion_m2_min L₁ q₀ k hcone.1).1

/-! ### 2. Real Symmetric `3 × 3` Traceless Cubic Bound via Spectral Theorem -/

theorem traceless_cubic_sharp_bound (l1 l2 l3 : ℝ) (htr : l1 + l2 + l3 = 0) :
    6 * (l1 ^ 3 + l2 ^ 3 + l3 ^ 3) ^ 2 ≤ (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) ^ 3 := by
  have hl3 : l3 = -(l1 + l2) := by linarith
  subst hl3
  have hdiff :
      (l1 ^ 2 + l2 ^ 2 + (-(l1 + l2)) ^ 2) ^ 3 -
      6 * (l1 ^ 3 + l2 ^ 3 + (-(l1 + l2)) ^ 3) ^ 2 =
      2 * (l1 - l2) ^ 2 * (2 * l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 := by
    ring
  have hnn : 0 ≤ 2 * (l1 - l2) ^ 2 * (2 * l1 + l2) ^ 2 * (l1 + 2 * l2) ^ 2 := by positivity
  linarith

theorem frobNormSq_eq_sum_sq (Q : Mat3) (hsym : Q.transpose = Q) :
    frobNormSq Q = ∑ i : Fin 3, ∑ j : Fin 3, Q i j ^ 2 := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : Q j i = Q i j := by
    have := congr_fun (congr_fun hsym i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji, sq]

theorem frobNormSq_nonneg (Q : Mat3) (hsym : Q.transpose = Q) : 0 ≤ frobNormSq Q := by
  rw [frobNormSq_eq_sum_sq Q hsym]
  positivity

theorem mat3_traceless_cubic_bound (Q : Mat3) (hQ : IsTracelessSymm Q) :
    6 * trCube Q ^ 2 ≤ frobNormSq Q ^ 3 := by
  have hH : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hQ.1
  let U : Mat3 := hH.eigenvectorUnitary
  let D : Mat3 := Matrix.diagonal hH.eigenvalues
  have hspec : Q = U * D * star U := by
    have h := hH.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply] using h
  have hUstarU : star U * U = 1 := by
    simp [U]
  have hQ2 : Q * Q = U * (D * D) * star U := by
    rw [hspec]
    calc (U * D * star U) * (U * D * star U)
        = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUstarU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hQ3 : Q * Q * Q = U * (D * D * D) * star U := by
    rw [hQ2, hspec]
    calc (U * (D * D) * star U) * (U * D * star U)
        = U * (D * D) * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D * D) * star U := by rw [hUstarU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr_conj : ∀ M : Mat3, (U * M * star U).trace = M.trace := fun M => by
    rw [Matrix.trace_mul_cycle, hUstarU, Matrix.one_mul]
  have htr1 : ∑ i : Fin 3, hH.eigenvalues i = 0 := by
    have h1 : Q.trace = D.trace := by rw [hspec, htr_conj]
    rw [hQ.2, Matrix.trace_diagonal] at h1
    exact h1.symm
  have htr2 : frobNormSq Q = ∑ i : Fin 3, hH.eigenvalues i ^ 2 := by
    unfold frobNormSq
    rw [hQ2, htr_conj, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htr3 : trCube Q = ∑ i : Fin 3, hH.eigenvalues i ^ 3 := by
    unfold trCube
    rw [hQ3, htr_conj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [htr2, htr3]
  simp only [Fin.sum_univ_three] at htr1 ⊢
  exact traceless_cubic_sharp_bound (hH.eigenvalues 0) (hH.eigenvalues 1) (hH.eigenvalues 2) htr1

theorem mat3_trCube_le (Q : Mat3) (hQ : IsTracelessSymm Q) :
    trCube Q ≤ frobNorm Q ^ 3 / Real.sqrt 6 := by
  have hnn : 0 ≤ frobNormSq Q := frobNormSq_nonneg Q hQ.1
  have hsq6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hfn : frobNorm Q ^ 2 = frobNormSq Q := Real.sq_sqrt hnn
  have hfn_nn : 0 ≤ frobNorm Q := Real.sqrt_nonneg _
  have hbound : (Real.sqrt 6 * trCube Q) ^ 2 ≤ (frobNorm Q ^ 3) ^ 2 := by
    calc (Real.sqrt 6 * trCube Q) ^ 2 = 6 * trCube Q ^ 2 := by rw [mul_pow, hsq6]
      _ ≤ frobNormSq Q ^ 3 := mat3_traceless_cubic_bound Q hQ
      _ = (frobNorm Q ^ 2) ^ 3 := by rw [hfn]
      _ = (frobNorm Q ^ 3) ^ 2 := by ring
  have habs : Real.sqrt 6 * trCube Q ≤ frobNorm Q ^ 3 := by
    nlinarith [sq_nonneg (frobNorm Q ^ 3 - Real.sqrt 6 * trCube Q), pow_nonneg hfn_nn 3]
  exact (le_div_iff₀' hsq6_pos).mpr habs

/-! ### 3. General Quartic Optimization & Isotropic Global Stability -/

theorem cubicBestAmp_nonneg (I₂ I₃ I₄ d : ℝ) (_hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hI₄ : 0 < I₄) :
    0 ≤ cubicBestAmp I₂ I₃ I₄ d := by
  unfold cubicBestAmp
  split_ifs
  · have : 0 ≤ Real.sqrt (I₃ ^ 2 - 4 * d * I₂ * I₄) := Real.sqrt_nonneg _
    positivity
  · exact le_rfl

theorem cubicTrialEnergy_ge_min (I₂ I₃ I₄ d A : ℝ)
    (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hI₄ : 0 < I₄) (hA : 0 ≤ A) :
    cubicMinEnergy I₂ I₃ I₄ d ≤ cubicTrialEnergy I₂ I₃ I₄ d A := by
  unfold cubicMinEnergy cubicBestAmp cubicTrialEnergy
  split_ifs with hd
  · set D := I₃ ^ 2 - 4 * d * I₂ * I₄
    have hD_ge : (I₃ / 3) ^ 2 ≤ D := by
      have h1 : 4 * d * I₂ * I₄ ≤ 8 / 9 * I₃ ^ 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 9 * I₂ * I₄)).mp hd
        linarith
      dsimp [D]; linarith
    have hD_nn : 0 ≤ D := le_trans (sq_nonneg _) hD_ge
    have hsqrt_ge : I₃ / 3 ≤ Real.sqrt D := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ I₃ / 3)]
      exact Real.sqrt_le_sqrt hD_ge
    set r := (I₃ + Real.sqrt D) / (2 * I₄)
    have hr_ge : 2 * I₃ / (3 * I₄) ≤ r := by
      dsimp [r]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
    have hquad : I₄ * r ^ 2 - I₃ * r + d * I₂ = 0 := by
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
      have h1 : I₄ * ((I₃ + Real.sqrt D) / (2 * I₄)) ^ 2 - I₃ * ((I₃ + Real.sqrt D) / (2 * I₄)) +
          d * I₂ = (Real.sqrt D ^ 2 - (I₃ ^ 2 - 4 * d * I₂ * I₄)) / (4 * I₄) := by
        field_simp [ne_of_gt hI₄]; ring
      dsimp [r]
      rw [h1, hsq]
      dsimp [D]; ring
    have hdI2 : d * I₂ = I₃ * r - I₄ * r ^ 2 := by linarith
    have hfactor :
        ((d / 2) * I₂ * A ^ 2 - (1 / 3 : ℝ) * I₃ * A ^ 3 + (1 / 4 : ℝ) * I₄ * A ^ 4) -
        ((d / 2) * I₂ * r ^ 2 - (1 / 3 : ℝ) * I₃ * r ^ 3 + (1 / 4 : ℝ) * I₄ * r ^ 4) =
        (I₄ / 4) * (A - r) ^ 2 *
          (A ^ 2 + 2 * (r - 2 * I₃ / (3 * I₄)) * A + r * (r - 2 * I₃ / (3 * I₄))) := by
      have h1 : (d / 2) * I₂ * A ^ 2 = (1 / 2) * (d * I₂) * A ^ 2 := by ring
      have h2 : (d / 2) * I₂ * r ^ 2 = (1 / 2) * (d * I₂) * r ^ 2 := by ring
      rw [h1, h2, hdI2]
      field_simp [ne_of_gt hI₄]
      ring
    have hinner : 0 ≤ A ^ 2 + 2 * (r - 2 * I₃ / (3 * I₄)) * A + r * (r - 2 * I₃ / (3 * I₄)) := by
      have hrsub : 0 ≤ r - 2 * I₃ / (3 * I₄) := by linarith
      nlinarith [sq_nonneg A]
    have hprod : 0 ≤ (I₄ / 4) * (A - r) ^ 2 *
        (A ^ 2 + 2 * (r - 2 * I₃ / (3 * I₄)) * A + r * (r - 2 * I₃ / (3 * I₄))) := by
      positivity
    linarith
  · push Not at hd
    have hgt : 2 * I₃ ^ 2 < 9 * I₂ * I₄ * d := by
      have := (div_lt_iff₀ (by positivity : 0 < 9 * I₂ * I₄)).mp hd
      linarith
    have hid :
        (d / 2) * I₂ * A ^ 2 - (1 / 3 : ℝ) * I₃ * A ^ 3 + (1 / 4 : ℝ) * I₄ * A ^ 4 -
        ((d / 2) * I₂ * 0 ^ 2 - (1 / 3 : ℝ) * I₃ * 0 ^ 3 + (1 / 4 : ℝ) * I₄ * 0 ^ 4) =
        A ^ 2 * ((I₄ / 4) * (A - 2 * I₃ / (3 * I₄)) ^ 2 +
          (9 * I₂ * I₄ * d - 2 * I₃ ^ 2) / (18 * I₄)) := by
      field_simp [ne_of_gt hI₄]
      ring
    have hpos_inner : 0 ≤ (I₄ / 4) * (A - 2 * I₃ / (3 * I₄)) ^ 2 +
        (9 * I₂ * I₄ * d - 2 * I₃ ^ 2) / (18 * I₄) := by
      have t1 : 0 ≤ (I₄ / 4) * (A - 2 * I₃ / (3 * I₄)) ^ 2 := by positivity
      have t2 : 0 ≤ (9 * I₂ * I₄ * d - 2 * I₃ ^ 2) / (18 * I₄) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hnn : 0 ≤ A ^ 2 * ((I₄ / 4) * (A - 2 * I₃ / (3 * I₄)) ^ 2 +
        (9 * I₂ * I₄ * d - 2 * I₃ ^ 2) / (18 * I₄)) := by positivity
    linarith

theorem cubicMinEnergy_lt_zero_iff (I₂ I₃ I₄ d : ℝ)
    (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hI₄ : 0 < I₄) :
    cubicMinEnergy I₂ I₃ I₄ d < 0 ↔ d < 2 * I₃ ^ 2 / (9 * I₂ * I₄) := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hle : cubicMinEnergy I₂ I₃ I₄ d ≤ 0 := by
      simpa [cubicTrialEnergy] using cubicTrialEnergy_ge_min I₂ I₃ I₄ d 0 hI₂ hI₃ hI₄ le_rfl
    have hge0 : 0 ≤ cubicMinEnergy I₂ I₃ I₄ d := by
      unfold cubicMinEnergy cubicBestAmp cubicTrialEnergy
      split_ifs with hd
      · have heq : d = 2 * I₃ ^ 2 / (9 * I₂ * I₄) := le_antisymm hd hge
        rw [heq]
        have hD : I₃ ^ 2 - 4 * (2 * I₃ ^ 2 / (9 * I₂ * I₄)) * I₂ * I₄ = (I₃ / 3) ^ 2 := by
          field_simp [ne_of_gt hI₂, ne_of_gt hI₄]; ring
        rw [hD, Real.sqrt_sq (by positivity)]
        field_simp [ne_of_gt hI₂, ne_of_gt hI₄]
        ring_nf; exact le_rfl
      · ring_nf; exact le_rfl
    linarith
  · intro hd
    have hle := cubicTrialEnergy_ge_min I₂ I₃ I₄ d (2 * I₃ / (3 * I₄)) hI₂ hI₃ hI₄ (by positivity)
    have hval : cubicTrialEnergy I₂ I₃ I₄ d (2 * I₃ / (3 * I₄)) =
        (2 * I₂ * I₃ ^ 2 / (9 * I₄ ^ 2)) * (d - 2 * I₃ ^ 2 / (9 * I₂ * I₄)) := by
      unfold cubicTrialEnergy
      field_simp [ne_of_gt hI₂, ne_of_gt hI₄]
      ring
    have hneg : cubicTrialEnergy I₂ I₃ I₄ d (2 * I₃ / (3 * I₄)) < 0 := by
      rw [hval]
      have hpos : 0 < 2 * I₂ * I₃ ^ 2 / (9 * I₄ ^ 2) := by positivity
      nlinarith
    linarith

theorem continuous_cubicMinEnergy (I₂ I₃ I₄ : ℝ) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hI₄ : 0 < I₄) :
    Continuous (cubicMinEnergy I₂ I₃ I₄) := by
  let d₀ := 2 * I₃ ^ 2 / (9 * I₂ * I₄)
  let f₁ : ℝ → ℝ := fun d =>
    cubicTrialEnergy I₂ I₃ I₄ d ((I₃ + Real.sqrt (I₃ ^ 2 - 4 * d * I₂ * I₄)) / (2 * I₄))
  let f₂ : ℝ → ℝ := fun _ => 0
  have heq : cubicMinEnergy I₂ I₃ I₄ = fun d => if d ≤ d₀ then f₁ d else f₂ d := by
    ext d
    unfold cubicMinEnergy cubicBestAmp cubicTrialEnergy
    split_ifs <;> simp [f₁, f₂, cubicTrialEnergy]
  rw [heq]
  have hf1 : Continuous f₁ := by
    unfold f₁ cubicTrialEnergy
    fun_prop
  have hf2 : Continuous f₂ := continuous_const
  have hmatch : ∀ d, d = d₀ → f₁ d = f₂ d := by
    intro d hd
    subst hd
    dsimp [f₁, f₂, d₀, cubicTrialEnergy]
    have hD : I₃ ^ 2 - 4 * (2 * I₃ ^ 2 / (9 * I₂ * I₄)) * I₂ * I₄ = (I₃ / 3) ^ 2 := by
      field_simp [ne_of_gt hI₂, ne_of_gt hI₄]; ring
    rw [hD, Real.sqrt_sq (by positivity)]
    field_simp [ne_of_gt hI₂, ne_of_gt hI₄]
    ring
  exact Continuous.if_le hf1 hf2 continuous_id continuous_const hmatch

theorem reducedTemp_gt_inv27_iff (a b c q₀ L₁ : ℝ) (hL1 : 0 < L₁) (hb : 0 < b) (hc : 0 < c) :
    4 * L₁ * q₀ ^ 2 + b ^ 2 / (27 * c) < a ↔ (1 / 27 : ℝ) < reducedTemp a b c q₀ L₁ := by
  unfold reducedTemp kappa
  have hsq : Real.sqrt (L₁ * c) ^ 2 = L₁ * c := Real.sq_sqrt (by positivity)
  have hkap : (2 * q₀ * Real.sqrt (L₁ * c) / b) ^ 2 = 4 * q₀ ^ 2 * L₁ * c / b ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hsq]; ring
  rw [hkap]
  constructor
  · intro h
    have h1 : b ^ 2 / 27 < c * (a - 4 * L₁ * q₀ ^ 2) := by
      have := (div_lt_iff₀ (by positivity : 0 < 27 * c)).mp (by linarith : b ^ 2 / (27 * c) < a - 4 * L₁ * q₀ ^ 2)
      linarith
    have h2 : (1 / 27 : ℝ) * b ^ 2 < a * c - 4 * q₀ ^ 2 * L₁ * c := by linarith
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    have h3 : (1 / 27 : ℝ) < (a * c - 4 * q₀ ^ 2 * L₁ * c) / b ^ 2 := (lt_div_iff₀ hb2).mpr h2
    linarith [show a * c / b ^ 2 - 4 * q₀ ^ 2 * L₁ * c / b ^ 2 =
        (a * c - 4 * q₀ ^ 2 * L₁ * c) / b ^ 2 by ring]
  · intro h
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    have h1 : (1 / 27 : ℝ) * b ^ 2 < a * c - 4 * q₀ ^ 2 * L₁ * c := by
      have h0 : (1 / 27 : ℝ) < (a * c - 4 * q₀ ^ 2 * L₁ * c) / b ^ 2 := by
        linarith [show a * c / b ^ 2 - 4 * q₀ ^ 2 * L₁ * c / b ^ 2 =
            (a * c - 4 * q₀ ^ 2 * L₁ * c) / b ^ 2 by ring]
      exact (lt_div_iff₀ hb2).mp h0
    have h2 : b ^ 2 / (27 * c) < a - 4 * L₁ * q₀ ^ 2 := by
      rw [div_lt_iff₀ (by positivity : 0 < 27 * c)]
      linarith
    linarith

theorem isotropic_stability_boundary (a L₁ q₀ b c q : ℝ)
    (hc : 0 < c) (hq : 0 < q) (ha : 4 * L₁ * q₀ ^ 2 + b ^ 2 / (27 * c) < a) :
    ((a - 4 * L₁ * q₀ ^ 2) / 2) * q ^ 2 - (b / (3 * Real.sqrt 6)) * q ^ 3 + (c / 4) * q ^ 4 > 0 := by
  set a_eff := a - 4 * L₁ * q₀ ^ 2
  have ha_eff : b ^ 2 / (27 * c) < a_eff := by dsimp [a_eff]; linarith
  have hdisc : b ^ 2 < 27 * c * a_eff := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 27 * c)).mp ha_eff
    linarith
  have hsq6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6_2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hquad_pos :
      a_eff / 2 - (b / (3 * Real.sqrt 6)) * q + (c / 4) * q ^ 2 > 0 := by
    have hcomp :
        a_eff / 2 - (b / (3 * Real.sqrt 6)) * q + (c / 4) * q ^ 2 =
        (c / 4) * (q - 2 * b / (3 * Real.sqrt 6 * c)) ^ 2 +
        (27 * c * a_eff - b ^ 2) / (54 * c) := by
      field_simp [ne_of_gt hc, ne_of_gt hsq6_pos]
      nlinarith [hsq6_2]
    rw [hcomp]
    have hterm1 : 0 ≤ (c / 4) * (q - 2 * b / (3 * Real.sqrt 6 * c)) ^ 2 := by positivity
    have hterm2 : 0 < (27 * c * a_eff - b ^ 2) / (54 * c) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hfac :
      (a_eff / 2) * q ^ 2 - (b / (3 * Real.sqrt 6)) * q ^ 3 + (c / 4) * q ^ 4 =
      q ^ 2 * (a_eff / 2 - (b / (3 * Real.sqrt 6)) * q + (c / 4) * q ^ 2) := by
    ring
  rw [hfac]
  exact mul_pos (sq_pos_of_pos hq) hquad_pos

/-! ### 4. Complex Spin-2 Helicity Diagonalization for Arbitrary Right-Handed Triads -/

/-- Complex curl action `(i k × Q)_{ij} = ε_{ipq} (i k_p) Q_{qj}`. -/
@[expose] def cCurlAction (kVec : Vec3) (Qh : CMat3) : CMat3 :=
  fun i j =>
    match i with
    | ⟨0, _⟩ => Complex.I * (kVec 1 : ℂ) * Qh 2 j - Complex.I * (kVec 2 : ℂ) * Qh 1 j
    | ⟨1, _⟩ => Complex.I * (kVec 2 : ℂ) * Qh 0 j - Complex.I * (kVec 0 : ℂ) * Qh 2 j
    | ⟨2, _⟩ => Complex.I * (kVec 0 : ℂ) * Qh 1 j - Complex.I * (kVec 1 : ℂ) * Qh 0 j

/-- Complex divergence vector `(k · Q)_j = ∑_i k_i Q_{ij}`. -/
@[expose] def cDivVec (kVec : Vec3) (Qh : CMat3) (j : Fin 3) : ℂ :=
  ∑ i : Fin 3, (kVec i : ℂ) * Qh i j

/-- Rotation matrix `R` with columns `e₁, e₂, e₃`. -/
def triadMatrix (e₁ e₂ e₃ : Vec3) : Mat3 :=
  fun i j => match j with
    | ⟨0, _⟩ => e₁ i
    | ⟨1, _⟩ => e₂ i
    | ⟨2, _⟩ => e₃ i

/-- Complex lift of a real `3 × 3` matrix. -/
def matOfReal (R : Mat3) : CMat3 :=
  fun i j => (R i j : ℂ)

private lemma triadMatrix_transpose_mul_self (e₁ e₂ e₃ : Vec3)
    (h : IsRHOrthonormalTriad e₁ e₂ e₃) :
    (triadMatrix e₁ e₂ e₃).transpose * triadMatrix e₁ e₂ e₃ = 1 := by
  rcases h with ⟨h1, h2, h3, h12, h13, h23, _⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triadMatrix, Matrix.mul_apply, Fin.sum_univ_three, vecNormSq, vecDot] at h1 h2 h3 h12 h13 h23 ⊢ <;>
    linarith

private lemma triadMatrix_mul_transpose (e₁ e₂ e₃ : Vec3)
    (h : IsRHOrthonormalTriad e₁ e₂ e₃) :
    triadMatrix e₁ e₂ e₃ * (triadMatrix e₁ e₂ e₃).transpose = 1 :=
  mul_eq_one_comm.mp (triadMatrix_transpose_mul_self e₁ e₂ e₃ h)

private lemma triadMatrix_det (e₁ e₂ e₃ : Vec3) (h : IsRHOrthonormalTriad e₁ e₂ e₃) :
    (triadMatrix e₁ e₂ e₃).det = 1 := by
  rcases h with ⟨_, _, h3, _, _, _, hcr⟩
  have hc0 : e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 = e₃ 0 := by
    simpa [vecCross] using congr_fun hcr 0
  have hc1 : e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2 = e₃ 1 := by
    simpa [vecCross] using congr_fun hcr 1
  have hc2 : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = e₃ 2 := by
    simpa [vecCross] using congr_fun hcr 2
  rw [Matrix.det_fin_three]
  simp only [triadMatrix, vecNormSq, vecDot, Fin.sum_univ_three] at h3 ⊢
  linear_combination h3 + e₃ 0 * hc0 + e₃ 1 * hc1 + e₃ 2 * hc2

private lemma triad_cross_cyclic (e₁ e₂ e₃ : Vec3) (h : IsRHOrthonormalTriad e₁ e₂ e₃) :
    vecCross e₂ e₃ = e₁ ∧ vecCross e₃ e₁ = e₂ := by
  rcases h with ⟨h1, h2, h3, h12, h13, h23, hcr⟩
  have h1' : e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2 = 1 := by
    simpa [vecNormSq, vecDot, Fin.sum_univ_three] using h1
  have h2' : e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1 + e₂ 2 * e₂ 2 = 1 := by
    simpa [vecNormSq, vecDot, Fin.sum_univ_three] using h2
  have h12' : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2 = 0 := by
    simpa [vecDot, Fin.sum_univ_three] using h12
  have hc0 : e₃ 0 = e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1 := (congr_fun hcr 0).symm
  have hc1 : e₃ 1 = e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2 := (congr_fun hcr 1).symm
  have hc2 : e₃ 2 = e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 := (congr_fun hcr 2).symm
  constructor
  · ext i; fin_cases i <;> simp [vecCross, hc0, hc1, hc2]
    · linear_combination e₁ 0 * h2' - e₂ 0 * h12'
    · linear_combination e₁ 1 * h2' - e₂ 1 * h12'
    · linear_combination e₁ 2 * h2' - e₂ 2 * h12'
  · ext i; fin_cases i <;> simp [vecCross, hc0, hc1, hc2]
    · linear_combination e₂ 0 * h1' - e₁ 0 * h12'
    · linear_combination e₂ 1 * h1' - e₁ 1 * h12'
    · linear_combination e₂ 2 * h1' - e₁ 2 * h12'

private lemma matOfReal_mul (A B : Mat3) :
    matOfReal (A * B) = matOfReal A * matOfReal B := by
  ext i j
  simp [matOfReal, Matrix.mul_apply]

private lemma matOfReal_one : matOfReal (1 : Mat3) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matOfReal, Matrix.one_apply, h]

private lemma matOfReal_conjTranspose (R : Mat3) :
    (matOfReal R).conjTranspose = matOfReal R.transpose := by
  ext i j
  simp [matOfReal]

private lemma cfrobInner_conj_ortho (R : Mat3) (hR : R.transpose * R = 1) (A B : CMat3) :
    cfrobInner (matOfReal R * A * matOfReal R.transpose)
               (matOfReal R * B * matOfReal R.transpose) = cfrobInner A B := by
  unfold cfrobInner
  have hRT : matOfReal R.transpose * matOfReal R = 1 := by
    rw [← matOfReal_mul, hR, matOfReal_one]
  have hconj : (matOfReal R * A * matOfReal R.transpose).conjTranspose =
      matOfReal R * A.conjTranspose * matOfReal R.transpose := by
    simp only [Matrix.conjTranspose_mul, matOfReal_conjTranspose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [hconj]
  calc ((matOfReal R * A.conjTranspose * matOfReal R.transpose) *
          (matOfReal R * B * matOfReal R.transpose)).trace
      = (matOfReal R * A.conjTranspose * (matOfReal R.transpose * matOfReal R) * B *
          matOfReal R.transpose).trace := by simp only [Matrix.mul_assoc]
    _ = (matOfReal R * (A.conjTranspose * B) * matOfReal R.transpose).trace := by
          rw [hRT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = ((matOfReal R.transpose * matOfReal R) * (A.conjTranspose * B)).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (A.conjTranspose * B).trace := by rw [hRT, Matrix.one_mul]

private lemma cfrobNormSq_eq_re_cfrobInner (A : CMat3) :
    cfrobNormSq A = (cfrobInner A A).re := by
  unfold cfrobNormSq cfrobInner
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : ((starRingEnd ℂ) (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa using h.symm

private lemma cfrobNormSq_conj_ortho (R : Mat3) (hR : R.transpose * R = 1) (A : CMat3) :
    cfrobNormSq (matOfReal R * A * matOfReal R.transpose) = cfrobNormSq A := by
  rw [cfrobNormSq_eq_re_cfrobInner, cfrobNormSq_eq_re_cfrobInner, cfrobInner_conj_ortho R hR]

/-- Standard basis right-handed triad `(ê_x, ê_y, ê_z)`. -/
def stdE1 : Vec3 := ![1, 0, 0]
def stdE2 : Vec3 := ![0, 1, 0]
def stdE3 : Vec3 := ![0, 0, 1]

private lemma spin2Basis_eq_conj (e₁ e₂ e₃ : Vec3) (h : IsRHOrthonormalTriad e₁ e₂ e₃)
    (m : HelicityMode) :
    spin2Basis e₁ e₂ e₃ m =
      matOfReal (triadMatrix e₁ e₂ e₃) * spin2Basis stdE1 stdE2 stdE3 m *
      matOfReal (triadMatrix e₁ e₂ e₃).transpose := by
  have hRRT : matOfReal (triadMatrix e₁ e₂ e₃) * matOfReal (triadMatrix e₁ e₂ e₃).transpose = 1 := by
    rw [← matOfReal_mul, triadMatrix_mul_transpose e₁ e₂ e₃ h, matOfReal_one]
  cases m with
  | zero =>
    ext i j
    have h1 := congr_fun (congr_fun hRRT i) j
    simp [matOfReal, triadMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h1
    simp [spin2Basis, outerC, stdE3, matOfReal, triadMatrix,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    linear_combination ((Real.sqrt 6 : ℂ)⁻¹) * h1
  | pos1 =>
    ext i j
    simp [spin2Basis, outerC, ePlus, stdE1, stdE2, stdE3, matOfReal, triadMatrix,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  | neg1 =>
    ext i j
    simp [spin2Basis, outerC, eMinus, stdE1, stdE2, stdE3, matOfReal, triadMatrix,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  | pos2 =>
    ext i j
    simp [spin2Basis, outerC, ePlus, stdE1, stdE2, matOfReal, triadMatrix,
      Matrix.mul_apply, Fin.sum_univ_three]; ring
  | neg2 =>
    ext i j
    simp [spin2Basis, outerC, eMinus, stdE1, stdE2, matOfReal, triadMatrix,
      Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Exact modewise helicity quadratic form identity for ANY right-handed orthonormal triad
    `(e₁, e₂, k̂)`, any `k : ℝ`, and any complex symmetric traceless `3 × 3` matrix `Q̂`. -/
theorem helicity_mode_quadratic_identity
    (L₁ L₂ L₃ q₀ k : ℝ) (e₁ e₂ kHat : Vec3)
    (htriad : IsRHOrthonormalTriad e₁ e₂ kHat)
    (Qh : CMat3) (hsym : Qh.transpose = Qh) (htr : Qh.trace = 0) :
    (L₁ / 2) * k ^ 2 * cfrobNormSq Qh +
    ((L₂ + L₃) / 2) * (∑ j : Fin 3, ‖cDivVec (fun i => k * kHat i) Qh j‖ ^ 2) +
    2 * q₀ * L₁ * (cfrobInner Qh (cCurlAction (fun i => k * kHat i) Qh)).re =
    (allHelicityModes.map fun m =>
      muBranch L₁ L₂ L₃ q₀ m k *
        cfrobNormSq (helicityComponent e₁ e₂ kHat m Qh)).sum := by
  -- Rotate into the standard frame via B = Rᵀ Q̂ R
  set R := triadMatrix e₁ e₂ kHat
  have hRTR : R.transpose * R = 1 := triadMatrix_transpose_mul_self e₁ e₂ kHat htriad
  have hRRT : R * R.transpose = 1 := triadMatrix_mul_transpose e₁ e₂ kHat htriad
  have hRT_C : matOfReal R.transpose * matOfReal R = 1 := by
    rw [← matOfReal_mul, hRTR, matOfReal_one]
  have hRR_C : matOfReal R * matOfReal R.transpose = 1 := by
    rw [← matOfReal_mul, hRRT, matOfReal_one]
  set B : CMat3 := matOfReal R.transpose * Qh * matOfReal R
  have hQh_eq : Qh = matOfReal R * B * matOfReal R.transpose := by
    dsimp [B]
    calc Qh = 1 * Qh * 1 := by simp
      _ = (matOfReal R * matOfReal R.transpose) * Qh * (matOfReal R * matOfReal R.transpose) := by
            rw [hRR_C]
      _ = matOfReal R * (matOfReal R.transpose * Qh * matOfReal R) * matOfReal R.transpose := by
            simp only [Matrix.mul_assoc]
  have hBsym : B.transpose = B := by
    dsimp [B]
    simp only [Matrix.transpose_mul, hsym, Matrix.mul_assoc]
    have h1 : (matOfReal R).transpose = matOfReal R.transpose := rfl
    have h2 : (matOfReal R.transpose).transpose = matOfReal R := by
      ext i j; rfl
    rw [h1, h2]
  have hBtr : B.trace = 0 := by
    dsimp [B]
    rw [Matrix.trace_mul_cycle, hRR_C, Matrix.one_mul, htr]
  -- 1. Frobenius norm invariance
  have hnorm_eq : cfrobNormSq Qh = cfrobNormSq B := by
    rw [hQh_eq, cfrobNormSq_conj_ortho R hRTR]
  -- 2. Helicity component norms invariance
  have hcomp_eq : ∀ m : HelicityMode,
      cfrobNormSq (helicityComponent e₁ e₂ kHat m Qh) =
      cfrobNormSq (helicityComponent stdE1 stdE2 stdE3 m B) := by
    intro m
    unfold helicityComponent
    dsimp only
    rw [spin2Basis_eq_conj e₁ e₂ kHat htriad m.neg, hQh_eq]
    change cfrobNormSq (cfrobInner (matOfReal R * spin2Basis stdE1 stdE2 stdE3 m.neg * matOfReal R.transpose)
        (matOfReal R * B * matOfReal R.transpose) •
        (matOfReal R * spin2Basis stdE1 stdE2 stdE3 m.neg * matOfReal R.transpose)) = _
    rw [cfrobInner_conj_ortho R hRTR]
    have hsmul :
        cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg) B •
          (matOfReal R * spin2Basis stdE1 stdE2 stdE3 m.neg * matOfReal R.transpose) =
        matOfReal R *
          (cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg) B •
            spin2Basis stdE1 stdE2 stdE3 m.neg) *
        matOfReal R.transpose := by
      simp
    rw [hsmul, cfrobNormSq_conj_ortho R hRTR]
  -- 3. Divergence norm invariance: ∑_j ‖(k k̂ · Q̂)_j‖² = k² (‖B 2 0‖² + ‖B 2 1‖² + ‖B 2 2‖²)
  have hdiv_eq :
      ∑ j : Fin 3, ‖cDivVec (fun i => k * kHat i) Qh j‖ ^ 2 =
      k ^ 2 * (‖B 2 0‖ ^ 2 + ‖B 2 1‖ ^ 2 + ‖B 2 2‖ ^ 2) := by
    -- Express cDivVec in terms of row 2 of B * Rᵀ
    have hvec : ∀ j : Fin 3,
        cDivVec (fun i => k * kHat i) Qh j =
          (k : ℂ) * ∑ l : Fin 3, B 2 l * (R j l : ℂ) := by
      intro j
      unfold cDivVec
      have h1 : ∀ i : Fin 3, (kHat i : ℂ) = matOfReal R.transpose 2 i := fun i => rfl
      calc ∑ i : Fin 3, ((k * kHat i : ℝ) : ℂ) * Qh i j
          = (k : ℂ) * ∑ i : Fin 3, matOfReal R.transpose 2 i * Qh i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Complex.ofReal_mul, h1 i, mul_assoc]
        _ = (k : ℂ) * (matOfReal R.transpose * Qh) 2 j := by rfl
        _ = (k : ℂ) * (B * matOfReal R.transpose) 2 j := by
              have hB' : B * matOfReal R.transpose = matOfReal R.transpose * Qh := by
                dsimp [B]; rw [Matrix.mul_assoc, hRR_C, Matrix.mul_one]
              rw [hB']
        _ = (k : ℂ) * ∑ l : Fin 3, B 2 l * (R j l : ℂ) := by
              rfl
    have hsum_re :
        ∑ j : Fin 3, ‖cDivVec (fun i => k * kHat i) Qh j‖ ^ 2 =
        (∑ j : Fin 3, (starRingEnd ℂ) (cDivVec (fun i => k * kHat i) Qh j) *
          cDivVec (fun i => k * kHat i) Qh j).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsum_re]
    have halg :
        ∑ j : Fin 3, (starRingEnd ℂ) (cDivVec (fun i => k * kHat i) Qh j) *
          cDivVec (fun i => k * kHat i) Qh j =
        ((k ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (B 2 0) * B 2 0 +
          (starRingEnd ℂ) (B 2 1) * B 2 1 + (starRingEnd ℂ) (B 2 2) * B 2 2) := by
      simp_rw [hvec]
      have hortho : ∀ l₁ l₂ : Fin 3,
          ∑ j : Fin 3, (R j l₁ : ℂ) * (R j l₂ : ℂ) = if l₁ = l₂ then 1 else 0 := by
        intro l₁ l₂
        have h := congr_fun (congr_fun hRT_C l₁) l₂
        simpa [matOfReal, Matrix.mul_apply, Matrix.one_apply] using h
      have h00 := hortho 0 0; have h11 := hortho 1 1; have h22 := hortho 2 2
      have h01 := hortho 0 1; have h02 := hortho 0 2; have h12 := hortho 1 2
      simp only [Fin.sum_univ_three, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h00 h11 h22 h01 h02 h12 ⊢
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.ofReal_pow]
      linear_combination
        (k : ℂ) ^ 2 * ((starRingEnd ℂ) (B 2 0) * B 2 0) * h00 +
        (k : ℂ) ^ 2 * ((starRingEnd ℂ) (B 2 1) * B 2 1) * h11 +
        (k : ℂ) ^ 2 * ((starRingEnd ℂ) (B 2 2) * B 2 2) * h22 +
        (k : ℂ) ^ 2 * ((starRingEnd ℂ) (B 2 0) * B 2 1 + (starRingEnd ℂ) (B 2 1) * B 2 0) * h01 +
        (k : ℂ) ^ 2 * ((starRingEnd ℂ) (B 2 0) * B 2 2 + (starRingEnd ℂ) (B 2 2) * B 2 0) * h02 +
        (k : ℂ) ^ 2 * ((starRingEnd ℂ) (B 2 1) * B 2 2 + (starRingEnd ℂ) (B 2 2) * B 2 1) * h12
    rw [halg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    simp only [Complex.add_re]
    have hnorm : ∀ z : ℂ, ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hnorm, hnorm, hnorm]
  -- 4. Curl inner product invariance: (Q̂* : (i k k̂ × Q̂)).re = (B* : (i k ê_z × B)).re
  have hcurl_eq :
      (cfrobInner Qh (cCurlAction (fun i => k * kHat i) Qh)).re =
      (cfrobInner B (cCurlAction (fun i => k * stdE3 i) B)).re := by
    -- Show cCurlAction (k k̂) Qh = R * cCurlAction (k ê_z) B * Rᵀ
    have hcurl_conj :
        cCurlAction (fun i => k * kHat i) Qh =
          matOfReal R * cCurlAction (fun i => k * stdE3 i) B * matOfReal R.transpose := by
      have hcyc := triad_cross_cyclic e₁ e₂ kHat htriad
      -- Cross product with kHat in the R-basis: kHat × (R v) = R (e_z × v)
      have hcross_R : ∀ (v : CVec3) (i : Fin 3),
          (match i with
            | ⟨0, _⟩ => (kHat 1 : ℂ) * (∑ l : Fin 3, (R 2 l : ℂ) * v l) -
                        (kHat 2 : ℂ) * (∑ l : Fin 3, (R 1 l : ℂ) * v l)
            | ⟨1, _⟩ => (kHat 2 : ℂ) * (∑ l : Fin 3, (R 0 l : ℂ) * v l) -
                        (kHat 0 : ℂ) * (∑ l : Fin 3, (R 2 l : ℂ) * v l)
            | ⟨2, _⟩ => (kHat 0 : ℂ) * (∑ l : Fin 3, (R 1 l : ℂ) * v l) -
                        (kHat 1 : ℂ) * (∑ l : Fin 3, (R 0 l : ℂ) * v l)) =
          (R i 1 : ℂ) * v 0 - (R i 0 : ℂ) * v 1 := by
        intro v i
        have hc31 : ∀ p : Fin 3, vecCross kHat e₁ p = e₂ p := fun p => congr_fun hcyc.2 p
        have hc23 : ∀ p : Fin 3, vecCross e₂ kHat p = e₁ p := fun p => congr_fun hcyc.1 p
        have h0 := hc31 0; have h1 := hc31 1; have h2 := hc31 2
        have g0 := hc23 0; have g1 := hc23 1; have g2 := hc23 2
        simp [vecCross] at h0 h1 h2 g0 g1 g2
        have h0C : (kHat 1 * e₁ 2 - kHat 2 * e₁ 1 : ℂ) = e₂ 0 := by exact_mod_cast h0
        have h1C : (kHat 2 * e₁ 0 - kHat 0 * e₁ 2 : ℂ) = e₂ 1 := by exact_mod_cast h1
        have h2C : (kHat 0 * e₁ 1 - kHat 1 * e₁ 0 : ℂ) = e₂ 2 := by exact_mod_cast h2
        have g0C : (e₂ 1 * kHat 2 - e₂ 2 * kHat 1 : ℂ) = e₁ 0 := by exact_mod_cast g0
        have g1C : (e₂ 2 * kHat 0 - e₂ 0 * kHat 2 : ℂ) = e₁ 1 := by exact_mod_cast g1
        have g2C : (e₂ 0 * kHat 1 - e₂ 1 * kHat 0 : ℂ) = e₁ 2 := by exact_mod_cast g2
        fin_cases i <;> simp only [Fin.sum_univ_three, Fin.isValue, Fin.mk_zero, Fin.mk_one,
          R, triadMatrix]
        · linear_combination v 0 * h0C - v 1 * g0C
        · linear_combination v 0 * h1C - v 1 * g1C
        · change (kHat 0 : ℂ) * _ - (kHat 1 : ℂ) * _ = (e₂ 2 : ℂ) * v 0 - (e₁ 2 : ℂ) * v 1
          linear_combination v 0 * h2C - v 1 * g2C
      -- Wait: simplify using exact component match!
      ext i j
      let colB : Fin 3 → ℂ := fun l => (B * matOfReal R.transpose) l j
      have hQh_col : ∀ p : Fin 3, Qh p j = ∑ l : Fin 3, (R p l : ℂ) * colB l := by
        intro p
        have h1 : Qh = matOfReal R * (B * matOfReal R.transpose) := by
          rw [hQh_eq, Matrix.mul_assoc]
        rw [h1]
        rfl
      have hcr := hcross_R colB i
      have hlhs : cCurlAction (fun p => k * kHat p) Qh i j =
          Complex.I * (k : ℂ) * ((R i 1 : ℂ) * colB 0 - (R i 0 : ℂ) * colB 1) := by
        fin_cases i <;>
          (simp only [cCurlAction, hQh_col, Complex.ofReal_mul];
           simp only [Fin.mk_zero, Fin.mk_one] at hcr ⊢;
           linear_combination Complex.I * (k : ℂ) * hcr)
      rw [hlhs]
      simp only [Matrix.mul_apply, matOfReal, cCurlAction, stdE3, Fin.sum_univ_three, colB,
        Matrix.transpose_apply]
      norm_num
      ring
    rw [hcurl_conj, hQh_eq, cfrobInner_conj_ortho R hRTR]
  -- 5. Now close the standard-basis identity by pure algebra!
  rw [hnorm_eq, hdiv_eq, hcurl_eq]
  simp_rw [hcomp_eq]
  -- Express B in its 5 independent complex entries:
  have hB10 : B 1 0 = B 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hBsym 0) 1
  have hB20 : B 2 0 = B 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hBsym 0) 2
  have hB21 : B 2 1 = B 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hBsym 1) 2
  have hB22 : B 2 2 = -(B 0 0 + B 1 1) := by
    have h := hBtr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    linear_combination h
  -- Rewrite all norms in terms of complex re/im parts and close with ring!
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
  have h2C4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [h2C]; norm_num
  have h6C : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by exact_mod_cast hsq6
  have hcomp_norm : ∀ m : HelicityMode,
      cfrobNormSq (helicityComponent stdE1 stdE2 stdE3 m B) =
      ‖cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg) B‖ ^ 2 := by
    intro m
    unfold helicityComponent
    rw [cfrobNormSq_eq_re_cfrobInner]
    have hunit : cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg)
        (spin2Basis stdE1 stdE2 stdE3 m.neg) = 1 := by
      cases m with
      | zero =>
        simp [HelicityMode.neg, cfrobInner, spin2Basis, outerC, stdE3,
          Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply]
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hsq6_pos)]
        ring_nf; rw [h6C]
      | neg2 | neg1 | pos1 | pos2 =>
        simp [HelicityMode.neg, cfrobInner, spin2Basis, outerC, ePlus, eMinus, stdE1, stdE2, stdE3,
          Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply]
        field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos)]
        ring_nf
        simp only [Complex.I_sq, h2C4]
        norm_num
    have hsm : cfrobInner (cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg) B •
          spin2Basis stdE1 stdE2 stdE3 m.neg)
        (cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg) B •
          spin2Basis stdE1 stdE2 stdE3 m.neg) =
        (starRingEnd ℂ) (cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg) B) *
          cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg) B *
          cfrobInner (spin2Basis stdE1 stdE2 stdE3 m.neg)
            (spin2Basis stdE1 stdE2 stdE3 m.neg) := by
      unfold cfrobInner
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, star_def]
      ring
    rw [hsm, hunit, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [allHelicityModes, List.map, List.sum_cons, List.sum_nil, add_zero, hcomp_norm]
  -- Evaluate each of the 5 inner products explicitly in terms of B's entries
  set a0 := B 0 0; set a1 := B 1 1; set b01 := B 0 1; set b02 := B 0 2; set b12 := B 1 2
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hc0 : cfrobInner (spin2Basis stdE1 stdE2 stdE3 .zero) B =
      (-a0 - a1 + 2 * B 2 2) / (Real.sqrt 6 : ℂ) := by
    simp [cfrobInner, spin2Basis, outerC, stdE3, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.mul_apply, a0, a1]
    ring
  have hcp1 : cfrobInner (spin2Basis stdE1 stdE2 stdE3 .pos1) B =
      (b02 - Complex.I * b12) := by
    simp [cfrobInner, spin2Basis, outerC, ePlus, stdE1, stdE2, stdE3, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.mul_apply, hB20, hB21, b02, b12]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos)]
    ring_nf; rw [h2C]
  have hcm1 : cfrobInner (spin2Basis stdE1 stdE2 stdE3 .neg1) B =
      (b02 + Complex.I * b12) := by
    simp [cfrobInner, spin2Basis, outerC, eMinus, stdE1, stdE2, stdE3, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.mul_apply, hB20, hB21, b02, b12]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos)]
    ring_nf; rw [h2C]
  have hcp2 : cfrobInner (spin2Basis stdE1 stdE2 stdE3 .pos2) B =
      ((a0 - a1) / 2 - Complex.I * b01) := by
    simp [cfrobInner, spin2Basis, outerC, ePlus, stdE1, stdE2, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.mul_apply, hB10, a0, a1, b01]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos)]
    ring_nf; rw [Complex.I_sq, h2C]; ring
  have hcm2 : cfrobInner (spin2Basis stdE1 stdE2 stdE3 .neg2) B =
      ((a0 - a1) / 2 + Complex.I * b01) := by
    simp [cfrobInner, spin2Basis, outerC, eMinus, stdE1, stdE2, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.mul_apply, hB10, a0, a1, b01]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hsq2_pos)]
    ring_nf; rw [Complex.I_sq, h2C]; ring
  -- Evaluate curl inner product in standard frame
  have hcurl_std :
      (cfrobInner B (cCurlAction (fun i => k * stdE3 i) B)).re =
      2 * k * ((a0.re - a1.re) * b01.im - (a0.im - a1.im) * b01.re +
               b02.re * b12.im - b02.im * b12.re) := by
    simp [cfrobInner, cCurlAction, stdE3, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.mul_apply, hB10, a0, a1, b01, b02, b12]
    ring
  -- Simplify all pieces into real arithmetic
  simp only [HelicityMode.neg, hc0, hcp1, hcm1, hcp2, hcm2, hcurl_std, muBranch, muMinus2,
    muMinus1, muZero, muPlus1, muPlus2]
  unfold cfrobNormSq
  simp only [Fin.sum_univ_three, hB10, hB20, hB21, hB22, a0, a1, b01, b02, b12]
  have hdiv6 : ‖(-a0 - a1 + 2 * -(a0 + a1)) / (Real.sqrt 6 : ℂ)‖ ^ 2 =
      (3 / 2 : ℝ) * ((a0.re + a1.re) ^ 2 + (a0.im + a1.im) ^ 2) := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsq6_pos), hsq6,
      hnorm_sq]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hdiv6]
  simp only [hnorm_sq, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.div_ofNat_im]
  ring

end CubicBluePhases
