-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases.Defs
public import CubicBluePhases.Algebra.HelicityDispersion
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Algebraic Core of Theorem 2: Sharp `S₀³` Cubic Trace Bound, 1D Cholesteric Lower Bound, and `O⁵`/`O⁸` Supremacy Windows

Proves:
1. Exact axis-`ê_z` orthogonal decomposition `Q = Q₀ + Q₁ + Q₂` for every `Q ∈ S₀³`
   and exact cubic trace upper bound `tr(Q³) ≤ s³/√6 + (√6/4) s r₁² - (√6/2) s r₂² + (3/(2√2)) r₁² r₂`.
2. Sharp inequality `tr(Q³) ≤ √(3/2) ρ |Q|²` (vanishing at `ρ = 0`, strict for `ρ > 0`,
   and sharp supremum `√(3/2)` approached as `r₁ = 0, r₂ = 1, s ↑ 0⁻`).
3. Zero-truncation 1D cholesteric pointwise lower bounds for both `d ≥ 0` (`≥ 0`) and `d < 0`
   (`≥ -d² / (4 θ)`).
4. Exact critical temperatures `d_crit^{O⁵} = 529 / 17964`, `d_crit^{O⁸} = 50 / 4041`,
   openness of `R_BP^{O⁵}` and `R_BP^{O⁸}`, containment of the strip
   `κ ≥ 1 / √(3(1 - γ))`, `0 < d < d_crit^G`, and existence of negative-`d` supremacy points.
-/

public section

open Matrix
open scoped BigOperators

namespace CubicBluePhases

/-! ### 1. Axis-`ê_z` Orthogonal Decomposition and Exact Cubic Trace Inequality -/

theorem s_z_eq (Q : Mat3) (htr : Q.trace = 0) :
    s_z Q = Real.sqrt (3 / 2) * Q 2 2 := by
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq32 : Real.sqrt (3 / 2) = Real.sqrt 6 / 2 := by
    rw [show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  rw [hsq32]
  unfold s_z frobInner M0_z
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.diagonal_apply] at htr ⊢
  field_simp [ne_of_gt hsq6_pos]
  rw [hsq6]
  linarith

theorem axis_z_splitting_sum (Q : Mat3) (hQ : IsTracelessSymm Q) :
    Q0_z Q + Q1_z Q + Q2_z Q = Q := by
  have htr : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hQ.2
  have hs := s_z_eq Q hQ.2
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq32 : Real.sqrt (3 / 2) = Real.sqrt 6 / 2 := by
    rw [show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q0_z, Q1_z, Q2_z, M0_z, hs, hsq32] <;>
    field_simp [ne_of_gt hsq6_pos] <;>
    nlinarith [hsq6, htr]

theorem frobNormSq_Q1_z (Q : Mat3) (hsym : Q.transpose = Q) :
    frobNormSq (Q1_z Q) = 2 * (Q 0 2 ^ 2 + Q 1 2 ^ 2) := by
  have h20 : Q 2 0 = Q 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 2
  have h21 : Q 2 1 = Q 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 1) 2
  unfold frobNormSq Q1_z
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, h20, h21]
  ring

theorem frobNormSq_Q2_z (Q : Mat3) (hsym : Q.transpose = Q) :
    frobNormSq (Q2_z Q) = ((Q 0 0 - Q 1 1) ^ 2) / 2 + 2 * Q 0 1 ^ 2 := by
  have h10 : Q 1 0 = Q 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
  unfold frobNormSq Q2_z
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, h10]
  ring

theorem frobNormSq_split_z (Q : Mat3) (hQ : IsTracelessSymm Q) :
    frobNormSq Q = s_z Q ^ 2 + r1_z Q ^ 2 + r2_z Q ^ 2 := by
  have htr : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hQ.2
  have h10 : Q 1 0 = Q 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 0) 1
  have h20 : Q 2 0 = Q 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 0) 2
  have h21 : Q 2 1 = Q 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 1) 2
  have hr1 : r1_z Q ^ 2 = 2 * (Q 0 2 ^ 2 + Q 1 2 ^ 2) := by
    unfold r1_z frobNorm
    rw [frobNormSq_Q1_z Q hQ.1, Real.sq_sqrt (by positivity)]
  have hr2 : r2_z Q ^ 2 = ((Q 0 0 - Q 1 1) ^ 2) / 2 + 2 * Q 0 1 ^ 2 := by
    unfold r2_z frobNorm
    rw [frobNormSq_Q2_z Q hQ.1, Real.sq_sqrt (by positivity)]
  have hs : s_z Q ^ 2 = (3 / 2 : ℝ) * Q 2 2 ^ 2 := by
    rw [s_z_eq Q hQ.2, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [frobNormSq_eq_sum_sq Q hQ.1, hs, hr1, hr2]
  simp only [Fin.sum_univ_three, h10, h20, h21]
  linear_combination (Q 0 0 + Q 1 1 - Q 2 2) / 2 * htr

theorem frobNorm_eq_sqrt_rho_r2 (Q : Mat3) (hQ : IsTracelessSymm Q) :
    frobNorm Q = Real.sqrt (rho_z Q ^ 2 + r2_z Q ^ 2) := by
  unfold frobNorm rho_z
  rw [frobNormSq_split_z Q hQ, Real.sq_sqrt (by positivity)]

theorem trCube_le_five_component (Q : Mat3) (hQ : IsTracelessSymm Q) :
    trCube Q ≤
      s_z Q ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s_z Q * r1_z Q ^ 2 -
      (Real.sqrt 6 / 2) * s_z Q * r2_z Q ^ 2 +
      (3 / (2 * Real.sqrt 2)) * r1_z Q ^ 2 * r2_z Q := by
  have htr : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hQ.2
  have h10 : Q 1 0 = Q 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 0) 1
  have h20 : Q 2 0 = Q 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 0) 2
  have h21 : Q 2 1 = Q 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 1) 2
  set s := s_z Q
  set r₁ := r1_z Q
  set r₂ := r2_z Q
  set d := (Q 0 0 - Q 1 1) / 2
  set q01 := Q 0 1
  set q02 := Q 0 2
  set q12 := Q 1 2
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq32 : Real.sqrt (3 / 2) = Real.sqrt 6 / 2 := by
    rw [show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  have hs_val : s = (Real.sqrt 6 / 2) * Q 2 2 := by
    rw [← hsq32]; exact s_z_eq Q hQ.2
  have hQ22 : Q 2 2 = 2 * s / Real.sqrt 6 := by
    rw [hs_val]; field_simp [ne_of_gt hsq6_pos]
  have hQ00 : Q 0 0 = -s / Real.sqrt 6 + d := by
    have hsum : Q 0 0 + Q 1 1 = -(2 * s / Real.sqrt 6) := by linarith
    have hneg : -(2 * s / Real.sqrt 6) = 2 * (-s / Real.sqrt 6) := by ring
    dsimp [d]; linarith
  have hQ11 : Q 1 1 = -s / Real.sqrt 6 - d := by
    have hsum : Q 0 0 + Q 1 1 = -(2 * s / Real.sqrt 6) := by linarith
    have hneg : -(2 * s / Real.sqrt 6) = 2 * (-s / Real.sqrt 6) := by ring
    dsimp [d]; linarith
  have hr1sq : r₁ ^ 2 = 2 * (q02 ^ 2 + q12 ^ 2) := by
    unfold r₁ r1_z frobNorm
    rw [frobNormSq_Q1_z Q hQ.1, Real.sq_sqrt (by positivity)]
  have hr2sq : r₂ ^ 2 = 2 * (d ^ 2 + q01 ^ 2) := by
    unfold r₂ r2_z frobNorm
    rw [frobNormSq_Q2_z Q hQ.1, Real.sq_sqrt (by positivity)]
    dsimp [d]; ring
  have hr2_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  -- Exact trace expansion in (s, d, q01, q02, q12)
  have hexp : trCube Q =
      s ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s * r₁ ^ 2 -
      (Real.sqrt 6 / 2) * s * r₂ ^ 2 +
      3 * (d * (q02 ^ 2 - q12 ^ 2) + 2 * q01 * q02 * q12) := by
    unfold trCube
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, h10, h20, h21]
    rw [hQ00, hQ11, hQ22, hr1sq, hr2sq]
    field_simp [ne_of_gt hsq6_pos]
    have hsq6_3 : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by
      calc Real.sqrt 6 ^ 3 = Real.sqrt 6 ^ 2 * Real.sqrt 6 := by ring
        _ = 6 * Real.sqrt 6 := by rw [hsq6]
    have hsq6_4 : Real.sqrt 6 ^ 4 = 36 := by
      calc Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 := by ring
        _ = 36 := by rw [hsq6]; norm_num
    ring_nf
    rw [hsq6_4, hsq6_3, hsq6]
    ring
  rw [hexp]
  -- Cauchy-Schwarz: 3 * (d*(q02² - q12²) + 2*q01*q02*q12) ≤ (3 / (2√2)) * r₁² * r₂
  have hcs : d * (q02 ^ 2 - q12 ^ 2) + 2 * q01 * q02 * q12 ≤
      (1 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂ := by
    have hsq_le : (d * (q02 ^ 2 - q12 ^ 2) + 2 * q01 * q02 * q12) ^ 2 ≤
        ((1 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂) ^ 2 := by
      have hrhs : ((1 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂) ^ 2 =
          (d ^ 2 + q01 ^ 2) * (q02 ^ 2 + q12 ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, one_pow, mul_pow, hsq2, hr1sq, hr2sq]
        ring
      rw [hrhs]
      have hid : (d ^ 2 + q01 ^ 2) * (q02 ^ 2 + q12 ^ 2) ^ 2 -
          (d * (q02 ^ 2 - q12 ^ 2) + 2 * q01 * q02 * q12) ^ 2 =
          (2 * d * q02 * q12 - q01 * (q02 ^ 2 - q12 ^ 2)) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * d * q02 * q12 - q01 * (q02 ^ 2 - q12 ^ 2))]
    have hrhs_nn : 0 ≤ (1 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂ := by positivity
    nlinarith [sq_nonneg ((1 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂ -
      (d * (q02 ^ 2 - q12 ^ 2) + 2 * q01 * q02 * q12))]
  have hmul : 3 * (1 / (2 * Real.sqrt 2) * r₁ ^ 2 * r₂) = 3 / (2 * Real.sqrt 2) * r₁ ^ 2 * r₂ := by ring
  linarith

/-- Exact 4-line quartic discriminant identity and non-positivity on `c ∈ [-1, 1]`. -/
theorem discriminant_quartic_negative (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    (3 / 4 : ℝ) * (1 - c ^ 2) ^ 2 - (2 / 3 : ℝ) * (1 + c) * (c ^ 3 - 3 * c + 6) =
      ((1 + c) / 12) * (c ^ 3 - 9 * c ^ 2 + 15 * c - 39) ∧
    ((1 + c) / 12) * (c ^ 3 - 9 * c ^ 2 + 15 * c - 39) ≤ 0 := by
  constructor
  · ring
  · have hc_sq : c ^ 2 ≤ 1 := by nlinarith
    have hc_cube : c ^ 3 ≤ 1 := by nlinarith
    have hneg : c ^ 3 - 9 * c ^ 2 + 15 * c - 39 ≤ -23 := by nlinarith [sq_nonneg c]
    have hfac : 0 ≤ (1 + c) / 12 := by linarith
    nlinarith

/-- Sharp spin-2 cubic trace bound (with strict inequality whenever `ρ > 0`). -/
theorem spin2_cubic_rhosq_bound_strict (s r₁ r₂ : ℝ) (_hr2 : 0 ≤ r₂) :
    let ρ := Real.sqrt (s ^ 2 + r₁ ^ 2)
    s ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s * r₁ ^ 2 -
      (Real.sqrt 6 / 2) * s * r₂ ^ 2 + (3 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂ ≤
      Real.sqrt (3 / 2) * ρ * (ρ ^ 2 + r₂ ^ 2) ∧
    (0 < ρ →
      s ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s * r₁ ^ 2 -
        (Real.sqrt 6 / 2) * s * r₂ ^ 2 + (3 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂ <
        Real.sqrt (3 / 2) * ρ * (ρ ^ 2 + r₂ ^ 2)) := by
  intro ρ
  have hmain : 0 < ρ →
      s ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s * r₁ ^ 2 -
        (Real.sqrt 6 / 2) * s * r₂ ^ 2 + (3 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂ <
        Real.sqrt (3 / 2) * ρ * (ρ ^ 2 + r₂ ^ 2) := by
    intro hρ_pos
    have hρ2 : ρ ^ 2 = s ^ 2 + r₁ ^ 2 := Real.sq_sqrt (by positivity)
    set c := s / ρ
    set t := r₂ / ρ
    have hs_eq : s = ρ * c := by dsimp [c]; field_simp [ne_of_gt hρ_pos]
    have hr2_eq : r₂ = ρ * t := by dsimp [t]; field_simp [ne_of_gt hρ_pos]
    have hr1_sq : r₁ ^ 2 = ρ ^ 2 * (1 - c ^ 2) := by
      have : s ^ 2 = ρ ^ 2 * c ^ 2 := by rw [hs_eq]; ring
      nlinarith
    have hc_sq : c ^ 2 ≤ 1 := by
      have : 0 ≤ ρ ^ 2 * (1 - c ^ 2) := by rw [← hr1_sq]; exact sq_nonneg r₁
      nlinarith [sq_pos_of_pos hρ_pos]
    have hc1 : -1 ≤ c := by nlinarith
    have hc2 : c ≤ 1 := by nlinarith
    have hPc_pos : 0 < (1 + c) * t ^ 2 - (Real.sqrt 3 / 2) * (1 - c ^ 2) * t +
        (c ^ 3 - 3 * c + 6) / 6 := by
      by_cases hcm1 : c = -1
      · rw [hcm1]; norm_num
      · have h1pc : 0 < 1 + c := lt_of_le_of_ne (by linarith) (by intro h; apply hcm1; linarith)
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hdisc_eq := (discriminant_quartic_negative c hc1 hc2).1
        have hc_cube : c ^ 3 ≤ 1 := by nlinarith
        have hneg : c ^ 3 - 9 * c ^ 2 + 15 * c - 39 ≤ -23 := by nlinarith [sq_nonneg c]
        have hdisc_lt : (3 / 4 : ℝ) * (1 - c ^ 2) ^ 2 -
            (2 / 3 : ℝ) * (1 + c) * (c ^ 3 - 3 * c + 6) < 0 := by
          rw [hdisc_eq]; nlinarith
        have hcomp :
            4 * (1 + c) * ((1 + c) * t ^ 2 - (Real.sqrt 3 / 2) * (1 - c ^ 2) * t +
              (c ^ 3 - 3 * c + 6) / 6) =
            (2 * (1 + c) * t - (Real.sqrt 3 / 2) * (1 - c ^ 2)) ^ 2 -
            ((3 / 4 : ℝ) * (1 - c ^ 2) ^ 2 - (2 / 3 : ℝ) * (1 + c) * (c ^ 3 - 3 * c + 6)) := by
          nlinarith [hsq3]
        have h4pos : 0 < 4 * (1 + c) := by linarith
        nlinarith [sq_nonneg (2 * (1 + c) * t - (Real.sqrt 3 / 2) * (1 - c ^ 2)), hcomp, hdisc_lt]
    have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hsq6_split : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsq32 : Real.sqrt (3 / 2) = Real.sqrt 6 / 2 := by
      have h1 : (3 / 2 : ℝ) = 6 / 4 := by norm_num
      rw [h1, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hscale : 0 < (Real.sqrt 6 / 2) * ρ ^ 3 *
        ((1 + c) * t ^ 2 - (Real.sqrt 3 / 2) * (1 - c ^ 2) * t + (c ^ 3 - 3 * c + 6) / 6) := by
      positivity
    have hdiff_eq :
        Real.sqrt (3 / 2) * ρ * (ρ ^ 2 + r₂ ^ 2) -
        (s ^ 3 / Real.sqrt 6 + (Real.sqrt 6 / 4) * s * r₁ ^ 2 -
          (Real.sqrt 6 / 2) * s * r₂ ^ 2 + (3 / (2 * Real.sqrt 2)) * r₁ ^ 2 * r₂) =
        (Real.sqrt 6 / 2) * ρ ^ 3 *
          ((1 + c) * t ^ 2 - (Real.sqrt 3 / 2) * (1 - c ^ 2) * t + (c ^ 3 - 3 * c + 6) / 6) := by
      rw [hsq32, hs_eq, hr2_eq, hr1_sq]
      field_simp [ne_of_gt hsq2_pos, ne_of_gt hsq6_pos]
      rw [hsq6_split]
      ring_nf
      have hsq2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
        calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
          _ = 2 * Real.sqrt 2 := by rw [hsq2]
      have hsq3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
        calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [hsq3]
      rw [hsq2_3, hsq3_3, hsq3]
      ring
    linarith
  refine ⟨?_, hmain⟩
  by_cases hρ0 : ρ = 0
  · have hsum0 : s ^ 2 + r₁ ^ 2 = 0 := by
      have hsq : ρ ^ 2 = s ^ 2 + r₁ ^ 2 := Real.sq_sqrt (by positivity)
      rw [hρ0] at hsq; linarith
    have hs0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg r₁]
    have hr10 : r₁ = 0 := by nlinarith [sq_nonneg s, sq_nonneg r₁]
    subst hs0 hr10
    simp [ρ]
  · exact le_of_lt (hmain (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ0)))

theorem trCube_zero_of_rho_zero (Q : Mat3) (hQ : IsTracelessSymm Q) (hρ : rho_z Q = 0) :
    trCube Q = 0 := by
  have hsum : s_z Q ^ 2 + r1_z Q ^ 2 = 0 := by
    have hsq : rho_z Q ^ 2 = s_z Q ^ 2 + r1_z Q ^ 2 := Real.sq_sqrt (by positivity)
    rw [hρ] at hsq; linarith
  have hs0 : s_z Q = 0 := by nlinarith [sq_nonneg (s_z Q), sq_nonneg (r1_z Q)]
  have hr10 : r1_z Q = 0 := by nlinarith [sq_nonneg (s_z Q), sq_nonneg (r1_z Q)]
  have hQ22 : Q 2 2 = 0 := by
    have h := s_z_eq Q hQ.2
    rw [hs0] at h
    have hpos : (0 : ℝ) < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hq02 : Q 0 2 = 0 ∧ Q 1 2 = 0 := by
    have h1 : r1_z Q ^ 2 = 2 * (Q 0 2 ^ 2 + Q 1 2 ^ 2) := by
      unfold r1_z frobNorm; rw [frobNormSq_Q1_z Q hQ.1, Real.sq_sqrt (by positivity)]
    rw [hr10] at h1
    constructor <;> nlinarith [sq_nonneg (Q 0 2), sq_nonneg (Q 1 2)]
  have htr : Q 0 0 + Q 1 1 = 0 := by
    have h := hQ.2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    linarith
  have h10 : Q 1 0 = Q 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQ.1 0) 1
  have h20 : Q 2 0 = 0 := by
    have := congr_fun (congr_fun hQ.1 0) 2
    simp only [Matrix.transpose_apply] at this; linarith [hq02.1]
  have h21 : Q 2 1 = 0 := by
    have := congr_fun (congr_fun hQ.1 1) 2
    simp only [Matrix.transpose_apply] at this; linarith [hq02.2]
  unfold trCube
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, h10, h20, h21, hQ22, hq02.1, hq02.2]
  have hQ11 : Q 1 1 = -Q 0 0 := by linarith
  rw [hQ11]; ring

theorem trCube_sharp_supremum (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : Mat3, IsTracelessSymm Q ∧ 0 < rho_z Q ∧ 0 < frobNormSq Q ∧
      Real.sqrt (3 / 2) - ε < trCube Q / (rho_z Q * frobNormSq Q) := by
  -- Witness: r₁ = 0, r₂ = 1, s = -δ with small δ > 0
  set δ := min (1 / 2 : ℝ) (ε / (4 * Real.sqrt (3 / 2)))
  have hsq32_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq32 : Real.sqrt (3 / 2) = Real.sqrt 6 / 2 := by
    rw [show (3 / 2 : ℝ) = 6 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / (4 * Real.sqrt (3 / 2)) := min_le_right _ _
  let Q : Mat3 := Matrix.diagonal ![δ / Real.sqrt 6 + 1 / Real.sqrt 2,
    δ / Real.sqrt 6 - 1 / Real.sqrt 2, -2 * δ / Real.sqrt 6]
  have hS0 : IsTracelessSymm Q := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    · rw [Matrix.trace_diagonal]; simp [Fin.sum_univ_three]; ring
  have hs : s_z Q = -δ := by
    rw [s_z_eq Q hS0.2, hsq32]
    simp only [Q, Matrix.diagonal_apply_eq, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [ne_of_gt hsq6_pos]
  have hr1 : r1_z Q = 0 := by
    unfold r1_z frobNorm
    rw [frobNormSq_Q1_z Q hS0.1]
    simp [Q]
  have hρ : rho_z Q = δ := by
    unfold rho_z
    rw [hs, hr1, zero_pow two_ne_zero, add_zero, neg_sq, Real.sqrt_sq (le_of_lt hδ_pos)]
  have hfn : frobNormSq Q = δ ^ 2 + 1 := by
    rw [frobNormSq_eq_sum_sq Q hS0.1]
    simp only [Q, Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, ite_true,
      Fin.reduceEq, ite_false, zero_pow two_ne_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [ne_of_gt hsq2_pos, ne_of_gt hsq6_pos]
    ring_nf; rw [hsq2, hsq6]; ring
  have htr3 : trCube Q = (Real.sqrt 6 / 2) * δ - δ ^ 3 / Real.sqrt 6 := by
    unfold trCube
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hsq2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
        _ = 2 * Real.sqrt 2 := by rw [hsq2]
    have hsq6_4 : Real.sqrt 6 ^ 4 = 36 := by
      calc Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 := by ring
        _ = 36 := by rw [hsq6]; norm_num
    field_simp [ne_of_gt hsq2_pos, ne_of_gt hsq6_pos]
    ring_nf; rw [hsq6_4, hsq2_3, hsq6]; ring
  refine ⟨Q, hS0, by rw [hρ]; exact hδ_pos, by rw [hfn]; positivity, ?_⟩
  rw [hρ, hfn, htr3, hsq32]
  have hden : 0 < δ * (δ ^ 2 + 1) := by positivity
  rw [lt_div_iff₀ hden]
  have hdiff : (Real.sqrt 6 / 2 * δ - δ ^ 3 / Real.sqrt 6) -
      (Real.sqrt 6 / 2 - ε) * (δ * (δ ^ 2 + 1)) =
      δ * (ε * (δ ^ 2 + 1) - (2 / 3 : ℝ) * Real.sqrt 6 * δ ^ 2) := by
    field_simp [ne_of_gt hsq6_pos]
    ring_nf; rw [hsq6]; ring
  have hinner : (2 / 3 : ℝ) * Real.sqrt 6 * δ ^ 2 < ε * (δ ^ 2 + 1) := by
    have h1 : 4 * (Real.sqrt 6 / 2) * δ ≤ ε := by
      have := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt (3 / 2))).mp hδ_le2
      rw [hsq32] at this; linarith
    have h2 : δ ^ 2 ≤ (1 / 2) * δ := by nlinarith
    nlinarith [sq_nonneg δ]
  nlinarith

/-! ### 2. Pointwise 1D Cholesteric Lower Bounds -/

theorem cholesteric_1d_lower_bound_nonneg_d
    (κ d γ s r₁ r₂ : ℝ)
    (hγ0 : 0 ≤ γ) (hd : 0 ≤ d) (hwin : (1 / 3 : ℝ) ≤ (1 - γ) * κ ^ 2 + d) :
    let ρ := Real.sqrt (s ^ 2 + r₁ ^ 2)
    let q2 := s ^ 2 + r₁ ^ 2 + r₂ ^ 2
    0 ≤ ((κ ^ 2 + d) / 2) * s ^ 2 + (((1 - γ) * κ ^ 2 + d) / 2) * r₁ ^ 2 + (d / 2) * r₂ ^ 2 -
      (1 / Real.sqrt 6) * ρ * q2 + (1 / 4) * q2 ^ 2 := by
  intro ρ q2
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hρ2 : ρ ^ 2 = s ^ 2 + r₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hamgm : (1 / Real.sqrt 6) * ρ * q2 ≤ (1 / 6 : ℝ) * ρ ^ 2 + (1 / 4 : ℝ) * q2 ^ 2 := by
    have hsq : (ρ / Real.sqrt 6 - q2 / 2) ^ 2 ≥ 0 := sq_nonneg _
    have h1 : (ρ / Real.sqrt 6) ^ 2 = (1 / 6 : ℝ) * ρ ^ 2 := by
      field_simp [ne_of_gt hsq6_pos]; nlinarith [hsq6]
    have h2 : (ρ / Real.sqrt 6 - q2 / 2) ^ 2 =
        (ρ / Real.sqrt 6) ^ 2 - (1 / Real.sqrt 6) * ρ * q2 + (1 / 4 : ℝ) * q2 ^ 2 := by ring
    linarith
  have hks : (1 - γ) * κ ^ 2 + d ≤ κ ^ 2 + d := by nlinarith [sq_nonneg κ]
  have hs_term : (1 / 6 : ℝ) * s ^ 2 ≤ ((κ ^ 2 + d) / 2) * s ^ 2 := by
    nlinarith [sq_nonneg s]
  have hr1_term : (1 / 6 : ℝ) * r₁ ^ 2 ≤ (((1 - γ) * κ ^ 2 + d) / 2) * r₁ ^ 2 := by
    nlinarith [sq_nonneg r₁]
  have hr2_term : 0 ≤ (d / 2) * r₂ ^ 2 := by positivity
  linarith [hρ2]

theorem cholesteric_1d_lower_bound_neg_d
    (κ d γ s r₁ r₂ : ℝ)
    (hγ0 : 0 ≤ γ) (hwin : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 + d) :
    let ρ := Real.sqrt (s ^ 2 + r₁ ^ 2)
    let q2 := s ^ 2 + r₁ ^ 2 + r₂ ^ 2
    let θ := theta1D κ d γ;
    (-d ^ 2 / (4 * θ)) ≤
      ((κ ^ 2 + d) / 2) * s ^ 2 + (((1 - γ) * κ ^ 2 + d) / 2) * r₁ ^ 2 + (d / 2) * r₂ ^ 2 -
        (1 / Real.sqrt 6) * ρ * q2 + (1 / 4) * q2 ^ 2 := by
  intro ρ q2 θ
  set M := (1 - γ) * κ ^ 2 + d
  have hM_pos : 0 < M := by linarith
  set α := 1 / (3 * M)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]; rw [div_lt_one (by linarith)]; linarith
  have hθ_eq : θ = 1 - α := rfl
  have hθ_pos : 0 < θ := by linarith
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt (le_of_lt hα_pos)
  have hρ2 : ρ ^ 2 = s ^ 2 + r₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hamgm : (1 / Real.sqrt 6) * ρ * q2 ≤ (M / 2) * ρ ^ 2 + (α / 4) * q2 ^ 2 := by
    have hsq : (ρ / (Real.sqrt 6 * Real.sqrt α) - (Real.sqrt α / 2) * q2) ^ 2 ≥ 0 := sq_nonneg _
    have h1 : (ρ / (Real.sqrt 6 * Real.sqrt α)) ^ 2 = (M / 2) * ρ ^ 2 := by
      rw [div_pow, mul_pow, hsq6, hsqα]
      dsimp [α]
      field_simp [ne_of_gt hM_pos]
      ring
    have h2 : ((Real.sqrt α / 2) * q2) ^ 2 = (α / 4) * q2 ^ 2 := by
      have : (Real.sqrt α / 2) ^ 2 = α / 4 := by rw [div_pow, hsqα]; norm_num
      nlinarith
    have h3 : 2 * (ρ / (Real.sqrt 6 * Real.sqrt α)) * ((Real.sqrt α / 2) * q2) =
        (1 / Real.sqrt 6) * ρ * q2 := by
      field_simp [ne_of_gt hsq6_pos, ne_of_gt hsqα_pos]
    have hexp :
        (ρ / (Real.sqrt 6 * Real.sqrt α) - (Real.sqrt α / 2) * q2) ^ 2 =
        (ρ / (Real.sqrt 6 * Real.sqrt α)) ^ 2 -
        2 * (ρ / (Real.sqrt 6 * Real.sqrt α)) * ((Real.sqrt α / 2) * q2) +
        ((Real.sqrt α / 2) * q2) ^ 2 := by ring
    linarith
  have hks : M ≤ κ ^ 2 + d := by dsimp [M]; nlinarith [sq_nonneg κ]
  have hr2_le_q2 : r₂ ^ 2 ≤ q2 := by dsimp [q2]; nlinarith [sq_nonneg s, sq_nonneg r₁]
  have hq2_sq : r₂ ^ 4 ≤ q2 ^ 2 := by
    have hr2_nn : 0 ≤ r₂ ^ 2 := sq_nonneg r₂
    nlinarith
  have hcomp_r2 : -d ^ 2 / (4 * θ) ≤ (d / 2) * r₂ ^ 2 + (θ / 4) * r₂ ^ 4 := by
    have hsq : (θ / 4) * (r₂ ^ 2 + d / θ) ^ 2 ≥ 0 := by positivity
    have hid : (d / 2) * r₂ ^ 2 + (θ / 4) * r₂ ^ 4 - (-d ^ 2 / (4 * θ)) =
        (θ / 4) * (r₂ ^ 2 + d / θ) ^ 2 := by
      field_simp [ne_of_gt hθ_pos]
      ring
    linarith
  have hrest : 0 ≤ ((κ ^ 2 + d) / 2 - M / 2) * s ^ 2 := by nlinarith [sq_nonneg s]
  nlinarith [hρ2, hθ_eq, hq2_sq, hamgm, hcomp_r2, hrest]

/-! ### 3. `O⁵` and `O⁸` Critical Thresholds and Open Supremacy Regions -/

theorem dCritO5_eq : 2 * I3_O5 ^ 2 / (9 * I2_O5 * I4_O5) = dCritO5 := by
  unfold I2_O5 I3_O5 I4_O5 dCritO5; norm_num

theorem dCritO8_eq : 2 * I3_O8 ^ 2 / (9 * I2_O8 * I4_O8) = dCritO8 := by
  unfold I2_O8 I3_O8 I4_O8 dCritO8
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hsq2]; norm_num

theorem fTildeMinO5_lt_zero_iff (d : ℝ) : fTildeMinO5 d < 0 ↔ d < dCritO5 := by
  unfold fTildeMinO5
  rw [cubicMinEnergy_lt_zero_iff I2_O5 I3_O5 I4_O5 d (by unfold I2_O5; norm_num)
    (by unfold I3_O5; norm_num) (by unfold I4_O5; norm_num), dCritO5_eq]

theorem fTildeMinO8_lt_zero_iff (d : ℝ) : fTildeMinO8 d < 0 ↔ d < dCritO8 := by
  unfold fTildeMinO8
  have hI3 : 0 < I3_O8 := by unfold I3_O8; positivity
  rw [cubicMinEnergy_lt_zero_iff I2_O8 I3_O8 I4_O8 d (by unfold I2_O8; norm_num)
    hI3 (by unfold I4_O8; norm_num), dCritO8_eq]

theorem theta1D_mem_Ioo {κ d γ : ℝ} (hwin : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 + d) :
    0 < theta1D κ d γ ∧ theta1D κ d γ < 1 := by
  unfold theta1D
  have hden : 1 < 3 * ((1 - γ) * κ ^ 2 + d) := by linarith
  have h1 : 1 / (3 * ((1 - γ) * κ ^ 2 + d)) < 1 := (div_lt_one (by linarith)).mpr hden
  have h2 : 0 < 1 / (3 * ((1 - γ) * κ ^ 2 + d)) := by positivity
  constructor <;> linarith

theorem isOpen_regionBP_O5 (γ : ℝ) : IsOpen (regionBP_O5 γ) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hθ : 0 < theta1D p.1 p.2 γ := (theta1D_mem_Ioo hp2).1
  have hden_ne : 4 * theta1D p.1 p.2 γ ≠ 0 := by linarith
  have hM : 3 * ((1 - γ) * p.1 ^ 2 + p.2) ≠ 0 := by linarith
  have hcont_f : ContinuousAt (fun q : ℝ × ℝ => fTildeMinO5 q.2) p :=
    ((continuous_cubicMinEnergy I2_O5 I3_O5 I4_O5 (by unfold I2_O5; norm_num)
      (by unfold I3_O5; norm_num) (by unfold I4_O5; norm_num)).comp continuous_snd).continuousAt
  have hden_cont : ContinuousAt (fun q : ℝ × ℝ => 4 * theta1D q.1 q.2 γ) p := by
    unfold theta1D
    exact ContinuousAt.mul continuousAt_const
      (continuousAt_const.sub (continuousAt_const.div (by fun_prop) hM))
  have hnum_cont : ContinuousAt (fun q : ℝ × ℝ => -(max 0 (-q.2)) ^ 2) p := by fun_prop
  have hcont_rhs : ContinuousAt (fun q : ℝ × ℝ => -(max 0 (-q.2)) ^ 2 / (4 * theta1D q.1 q.2 γ)) p :=
    hnum_cont.div hden_cont hden_ne
  have hev1 : ∀ᶠ q : ℝ × ℝ in nhds p, 0 < q.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hp1
  have hev2 : ∀ᶠ q : ℝ × ℝ in nhds p, (1 / 3 : ℝ) < (1 - γ) * q.1 ^ 2 + q.2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp2
  have hev3 : ∀ᶠ q : ℝ × ℝ in nhds p, q.2 < dCritO5 :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds hp3
  have hev4 : ∀ᶠ q : ℝ × ℝ in nhds p,
      fTildeMinO5 q.2 < -(max 0 (-q.2)) ^ 2 / (4 * theta1D q.1 q.2 γ) :=
    hcont_f.eventually_lt hcont_rhs hp4
  filter_upwards [hev1, hev2, hev3, hev4] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem isOpen_regionBP_O8 (γ : ℝ) : IsOpen (regionBP_O8 γ) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  have hθ : 0 < theta1D p.1 p.2 γ := (theta1D_mem_Ioo hp2).1
  have hden_ne : 4 * theta1D p.1 p.2 γ ≠ 0 := by linarith
  have hM : 3 * ((1 - γ) * p.1 ^ 2 + p.2) ≠ 0 := by linarith
  have hcont_f : ContinuousAt (fun q : ℝ × ℝ => fTildeMinO8 q.2) p :=
    ((continuous_cubicMinEnergy I2_O8 I3_O8 I4_O8 (by unfold I2_O8; norm_num)
      (by unfold I3_O8; positivity) (by unfold I4_O8; norm_num)).comp continuous_snd).continuousAt
  have hden_cont : ContinuousAt (fun q : ℝ × ℝ => 4 * theta1D q.1 q.2 γ) p := by
    unfold theta1D
    exact ContinuousAt.mul continuousAt_const
      (continuousAt_const.sub (continuousAt_const.div (by fun_prop) hM))
  have hnum_cont : ContinuousAt (fun q : ℝ × ℝ => -(max 0 (-q.2)) ^ 2) p := by fun_prop
  have hcont_rhs : ContinuousAt (fun q : ℝ × ℝ => -(max 0 (-q.2)) ^ 2 / (4 * theta1D q.1 q.2 γ)) p :=
    hnum_cont.div hden_cont hden_ne
  have hev1 : ∀ᶠ q : ℝ × ℝ in nhds p, 0 < q.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hp1
  have hev2 : ∀ᶠ q : ℝ × ℝ in nhds p, (1 / 3 : ℝ) < (1 - γ) * q.1 ^ 2 + q.2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hp2
  have hev3 : ∀ᶠ q : ℝ × ℝ in nhds p, q.2 < dCritO8 :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds hp3
  have hev4 : ∀ᶠ q : ℝ × ℝ in nhds p,
      fTildeMinO8 q.2 < -(max 0 (-q.2)) ^ 2 / (4 * theta1D q.1 q.2 γ) :=
    hcont_f.eventually_lt hcont_rhs hp4
  filter_upwards [hev1, hev2, hev3, hev4] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem strip_subset_regionBP_O5 {γ κ d : ℝ} (hγ1 : γ < 1)
    (hκ : 1 / Real.sqrt (3 * (1 - γ)) ≤ κ) (hd0 : 0 < d) (hd : d < dCritO5) :
    (κ, d) ∈ regionBP_O5 γ := by
  have h1g : 0 < 1 - γ := by linarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hκ2 : 1 / (3 * (1 - γ)) ≤ κ ^ 2 := by
    have h1 : (1 / Real.sqrt (3 * (1 - γ))) ^ 2 ≤ κ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hκ 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
  have hwin : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 + d := by
    have : (1 / 3 : ℝ) ≤ (1 - γ) * κ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hκ2 (le_of_lt h1g)
      rwa [show (1 - γ) * (1 / (3 * (1 - γ))) = 1 / 3 by field_simp [ne_of_gt h1g]] at this
    linarith
  refine ⟨hκ_pos, hwin, hd, ?_⟩
  rw [max_eq_left (by linarith : -d ≤ 0), zero_pow two_ne_zero, neg_zero, zero_div]
  exact (fTildeMinO5_lt_zero_iff d).mpr hd

theorem strip_subset_regionBP_O8 {γ κ d : ℝ} (hγ1 : γ < 1)
    (hκ : 1 / Real.sqrt (3 * (1 - γ)) ≤ κ) (hd0 : 0 < d) (hd : d < dCritO8) :
    (κ, d) ∈ regionBP_O8 γ := by
  have h1g : 0 < 1 - γ := by linarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hκ2 : 1 / (3 * (1 - γ)) ≤ κ ^ 2 := by
    have h1 : (1 / Real.sqrt (3 * (1 - γ))) ^ 2 ≤ κ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hκ 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
  have hwin : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 + d := by
    have : (1 / 3 : ℝ) ≤ (1 - γ) * κ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hκ2 (le_of_lt h1g)
      rwa [show (1 - γ) * (1 / (3 * (1 - γ))) = 1 / 3 by field_simp [ne_of_gt h1g]] at this
    linarith
  refine ⟨hκ_pos, hwin, hd, ?_⟩
  rw [max_eq_left (by linarith : -d ≤ 0), zero_pow two_ne_zero, neg_zero, zero_div]
  exact (fTildeMinO8_lt_zero_iff d).mpr hd

theorem exists_neg_d_in_regionBP_O5 {γ κ : ℝ} (hγ1 : γ < 1)
    (hκ : 1 / Real.sqrt (3 * (1 - γ)) < κ) :
    ∃ d < 0, (κ, d) ∈ regionBP_O5 γ := by
  have h1g : 0 < 1 - γ := by linarith
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ
  have hκ2 : 1 / (3 * (1 - γ)) < κ ^ 2 := by
    have h1 : (1 / Real.sqrt (3 * (1 - γ))) ^ 2 < κ ^ 2 :=
      pow_lt_pow_left₀ hκ (by positivity) two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
  have hwin0 : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 + 0 := by
    have : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 := by
      have := mul_lt_mul_of_pos_left hκ2 h1g
      rwa [show (1 - γ) * (1 / (3 * (1 - γ))) = 1 / 3 by field_simp [ne_of_gt h1g]] at this
    linarith
  have h0_mem : (κ, (0 : ℝ)) ∈ regionBP_O5 γ := by
    refine ⟨hκ_pos, hwin0, by unfold dCritO5; norm_num, ?_⟩
    simp [(fTildeMinO5_lt_zero_iff 0).mpr (by unfold dCritO5; norm_num)]
  have hopen := (isOpen_regionBP_O5 γ).preimage (Continuous.prodMk_right κ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  refine ⟨-(r / 2), by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith : 0 < r / 2)]
  linarith

theorem exists_neg_d_in_regionBP_O8 {γ κ : ℝ} (hγ1 : γ < 1)
    (hκ : 1 / Real.sqrt (3 * (1 - γ)) < κ) :
    ∃ d < 0, (κ, d) ∈ regionBP_O8 γ := by
  have h1g : 0 < 1 - γ := by linarith
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ
  have hκ2 : 1 / (3 * (1 - γ)) < κ ^ 2 := by
    have h1 : (1 / Real.sqrt (3 * (1 - γ))) ^ 2 < κ ^ 2 :=
      pow_lt_pow_left₀ hκ (by positivity) two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
  have hwin0 : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 + 0 := by
    have : (1 / 3 : ℝ) < (1 - γ) * κ ^ 2 := by
      have := mul_lt_mul_of_pos_left hκ2 h1g
      rwa [show (1 - γ) * (1 / (3 * (1 - γ))) = 1 / 3 by field_simp [ne_of_gt h1g]] at this
    linarith
  have h0_mem : (κ, (0 : ℝ)) ∈ regionBP_O8 γ := by
    refine ⟨hκ_pos, hwin0, by unfold dCritO8; norm_num, ?_⟩
    simp [(fTildeMinO8_lt_zero_iff 0).mpr (by unfold dCritO8; norm_num)]
  have hopen := (isOpen_regionBP_O8 γ).preimage (Continuous.prodMk_right κ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  refine ⟨-(r / 2), by linarith, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith : 0 < r / 2)]
  linarith

end CubicBluePhases
