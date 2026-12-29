-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases.Defs
public import CubicBluePhases.Algebra.HelicityDispersion
public import CubicBluePhases.Analysis.PeriodicFourier
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# 3D Periodic Sobolev Embedding `H¹_per(𝕋³) ↪ L⁴(𝕋³)` and Theorem 1(b)

Proves from Mathlib using only Lean's three standard axioms:
1. Elementary Cauchy--Schwarz and 3D Loomis--Whitney inequality on `T3 = (ℝ / ℤ)³`.
2. Smooth periodic `L⁶` / `L⁴` Sobolev bound for `C¹` `ℤ³`-periodic functions via 1D FTC on `f⁴`
   and 3D Loomis--Whitney (no fractional exponents or interpolation needed).
3. `memLp_four_of_periodicH1`: every `u ∈ H¹_per(𝕋³)` on any non-degenerate lattice `Λ = A ℤ³`
   belongs to `L⁴(𝕋³)` (via rectangular Fourier partial sums, `L²` convergence, a.e. convergent
   subsequence, and Fatou's lemma).
4. `integrable_fBulkDensity`: the quartic bulk Landau--de Gennes density `f_B(Q)` is integrable for
   every `F : PeriodicQField A` (`A.det ≠ 0`).
5. Theorem 1(b): the global periodic lower bound `fLdG_lower_bound` (eq. (3.4)), existence of the
   attained minimum over `q ≥ 0`, and unique isotropic minimality `isotropic_unique_minimizer` for
   `d > 1/27` (`a > 4 L₁ q₀² + b² / (27 c)`).
-/

public section

open MeasureTheory Complex Matrix Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate

namespace CubicBluePhases

local instance instIsProbabilityMeasureUnitAddCircleVolume' :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [unitAddCircle_volume_eq_haar]
  infer_instance

/-! ### 1. Cauchy--Schwarz and 1D Periodic `L⁴` Fundamental-Theorem Bound -/

/-- Elementary Cauchy--Schwarz inequality `(∫ f g)² ≤ (∫ f²)(∫ g²)` for `f, g ∈ L²`. -/
theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hf2 : Integrable (fun x => f x ^ 2) μ := by
    have : (fun x => f x ^ 2) = f * f := by ext x; simp [sq]
    rw [this]; exact hf.integrable_mul hf
  have hg2 : Integrable (fun x => g x ^ 2) μ := by
    have : (fun x => g x ^ 2) = g * g := by ext x; simp [sq]
    rw [this]; exact hg.integrable_mul hg
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2) * (f x ^ 2) + (2 * t) * (f x * g x) + g x ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x => (t ^ 2) * (f x ^ 2) + (2 * t) * (f x * g x)) μ :=
      (hf2.const_mul _).add (hfg.const_mul _)
    rw [hexp, integral_add h12 hg2, integral_add (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add] at h1
      have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hB]
      linarith
    rw [hA0, hB0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- Square-root form of Cauchy--Schwarz for non-negative `L²` functions. -/
theorem integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hsqrt_f : MemLp (fun x => Real.sqrt (f x)) 2 μ)
    (hsqrt_g : MemLp (fun x => Real.sqrt (g x)) 2 μ) :
    ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ ≤
      Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, g x ∂μ) := by
  have hcs := integral_mul_sq_le hsqrt_f hsqrt_g
  have hsqf : (fun x => Real.sqrt (f x) ^ 2) = f := by ext x; exact Real.sq_sqrt (hf_nn x)
  have hsqg : (fun x => Real.sqrt (g x) ^ 2) = g := by ext x; exact Real.sq_sqrt (hg_nn x)
  rw [hsqf, hsqg] at hcs
  have hIf : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf_nn
  rw [← Real.sqrt_mul hIf]
  exact Real.le_sqrt_of_sq_le hcs

/-- 1D periodic Sobolev bound for `h⁴`: for any `C¹` function `h : ℝ → ℝ` and `r ∈ [0, 1]`,
    `h(r)⁴ ≤ ∫₀¹ h(s)⁴ ds + 4 ∫₀¹ |h(s)|³ |h'(s)| ds`. -/
theorem periodic1_pow4_le {h : ℝ → ℝ} (hC1 : ContDiff ℝ 1 h)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    h r ^ 4 ≤ (∫ s in (0 : ℝ)..1, h s ^ 4) +
      4 * ∫ s in (0 : ℝ)..1, |h s| ^ 3 * |deriv h s| := by
  have hcont : Continuous h := hC1.continuous
  have hcont_d : Continuous (deriv h) := hC1.continuous_deriv le_rfl
  have hdiff : ∀ x : ℝ, HasDerivAt (fun τ => h τ ^ 4) (4 * h x ^ 3 * deriv h x) x := by
    intro x
    have hx := (hC1.differentiable one_ne_zero x).hasDerivAt
    have h4 := hx.pow 4
    convert h4 using 1
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1,
      h r ^ 4 ≤ h s ^ 4 + 4 * ∫ τ in (0 : ℝ)..1, |h τ| ^ 3 * |deriv h τ| := by
    intro s hs
    have hftc : ∫ τ in s..r, 4 * h τ ^ 3 * deriv h τ = h r ^ 4 - h s ^ 4 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x)
        (((continuous_const.mul (hcont.pow 3)).mul hcont_d).intervalIntegrable s r)
    have habs : |h r ^ 4 - h s ^ 4| ≤ ∫ τ in (0 : ℝ)..1, |4 * h τ ^ 3 * deriv h τ| := by
      rw [← hftc]
      have h1 : |∫ τ in s..r, 4 * h τ ^ 3 * deriv h τ| ≤
          ∫ τ in min s r..max s r, |4 * h τ ^ 3 * deriv h τ| := by
        rcases le_total s r with hsr | hrs
        · rw [min_eq_left hsr, max_eq_right hsr]
          exact intervalIntegral.abs_integral_le_integral_abs hsr
        · rw [min_eq_right hrs, max_eq_left hrs, intervalIntegral.integral_symm, abs_neg]
          exact intervalIntegral.abs_integral_le_integral_abs hrs
      have hcont_abs : Continuous (fun τ => |4 * h τ ^ 3 * deriv h τ|) :=
        ((continuous_const.mul (hcont.pow 3)).mul hcont_d).abs
      have h2 : ∫ τ in min s r..max s r, |4 * h τ ^ 3 * deriv h τ| ≤
          ∫ τ in (0 : ℝ)..1, |4 * h τ ^ 3 * deriv h τ| := by
        rw [intervalIntegral.integral_of_le min_le_max,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_mono_set hcont_abs.integrableOn_Ioc
          (Eventually.of_forall fun _ => abs_nonneg _) ?_
        filter_upwards with τ hτ
        exact ⟨lt_of_le_of_lt (le_min hs.1 hr.1) hτ.1, le_trans hτ.2 (max_le hs.2 hr.2)⟩
      exact le_trans h1 h2
    have hrew : ∫ τ in (0 : ℝ)..1, |4 * h τ ^ 3 * deriv h τ| =
        4 * ∫ τ in (0 : ℝ)..1, |h τ| ^ 3 * |deriv h τ| := by
      have hf : (fun τ => |4 * h τ ^ 3 * deriv h τ|) = fun τ => 4 * (|h τ| ^ 3 * |deriv h τ|) := by
        ext τ
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow, mul_assoc]
      rw [hf, intervalIntegral.integral_const_mul]
    rw [hrew] at habs
    linarith [(abs_le.mp habs).2]
  have hint_const : IntervalIntegrable (fun _ : ℝ => h r ^ 4) volume 0 1 :=
    intervalIntegrable_const
  have hint_h4 : IntervalIntegrable (fun s : ℝ => h s ^ 4) volume 0 1 :=
    (hcont.pow 4).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ => h s ^ 4 + 4 * ∫ τ in (0 : ℝ)..1, |h τ| ^ 3 * |deriv h τ|) volume 0 1 :=
    hint_h4.add intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint_const hint_rhs hstep
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_add hint_h4 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  exact hmono

/-! ### 2. 3D Loomis--Whitney Inequality on `T3` -/

/-- Continuity of parametric integrals over `UnitAddCircle` with compact first-countable parameter space. -/
theorem continuous_parametric_integral_circle {β : Type*} [TopologicalSpace β]
    [CompactSpace β] [FirstCountableTopology β] {f : β × UnitAddCircle → ℝ}
    (hf : Continuous f) :
    Continuous (fun x : β => ∫ y : UnitAddCircle, f (x, y)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine MeasureTheory.continuous_of_dominated
    (bound := fun _ : UnitAddCircle => C) ?_ ?_ (integrable_const C) ?_
  · intro x
    exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun y => hC (x, y) (Set.mem_univ _)
  · exact Eventually.of_forall fun y => hf.comp (continuous_id.prodMk continuous_const)

/-- Measure-preserving equivalence `T3 ≃ UnitAddCircle × (UnitAddCircle × UnitAddCircle)`. -/
noncomputable def equivT3Triple :
    T3 ≃ᵐ UnitAddCircle × (UnitAddCircle × UnitAddCircle) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl UnitAddCircle)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => UnitAddCircle) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl UnitAddCircle)
          (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle))))

theorem measurePreserving_equivT3Triple :
    MeasurePreserving equivT3Triple (volume : Measure T3) volume := by
  unfold equivT3Triple
  have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => UnitAddCircle) 0
  have h3 := MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
  have h23 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => UnitAddCircle) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl UnitAddCircle)
          (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle))) volume volume :=
    ((MeasurePreserving.id volume).prod h3).comp h2
  exact ((MeasurePreserving.id volume).prod h23).comp h1

theorem equivT3Triple_symm_apply (x y z : UnitAddCircle) :
    equivT3Triple.symm (x, (y, z)) = ![x, y, z] := by
  apply equivT3Triple.injective
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

/-- Express an integral over `T3` as an iterated integral over `UnitAddCircle³`. -/
theorem integral_T3_eq_iterated {g : T3 → ℝ} (hg : Continuous g) :
    ∫ t : T3, g t =
      ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, ∫ z : UnitAddCircle, g ![x, y, z] := by
  have hint : Integrable g volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← measurePreserving_equivT3Triple.symm.integral_comp']
  have hint1 : Integrable (fun p : UnitAddCircle × (UnitAddCircle × UnitAddCircle) =>
      g (equivT3Triple.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_equivT3Triple.symm.integrable_comp_emb
      equivT3Triple.symm.measurableEmbedding).mpr hint
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hcont_yz : Continuous (fun p : UnitAddCircle × UnitAddCircle => g ![x, p.1, p.2]) := by
    refine hg.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  have heq : (fun p : UnitAddCircle × UnitAddCircle => g (equivT3Triple.symm (x, p))) =
      fun p => g ![x, p.1, p.2] := by
    ext ⟨y, z⟩; rw [equivT3Triple_symm_apply]
  rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod]
  rw [← Measure.volume_eq_prod]
  exact hcont_yz.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- 3D Loomis--Whitney inequality on `UnitAddCircle³`:
    `(∫ x y z, √a(y,z) √b(x,z) √c(x,y))² ≤ (∫ y z, a(y,z)) (∫ x z, b(x,z)) (∫ x y, c(x,y))`. -/
theorem loomis_whitney_triple
    {a b c : UnitAddCircle × UnitAddCircle → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (ha_nn : ∀ p, 0 ≤ a p) (hb_nn : ∀ p, 0 ≤ b p) (hc_nn : ∀ p, 0 ≤ c p) :
    (∫ x : UnitAddCircle, ∫ y : UnitAddCircle, ∫ z : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) ^ 2 ≤
      (∫ y : UnitAddCircle, ∫ z : UnitAddCircle, a (y, z)) *
      (∫ x : UnitAddCircle, ∫ z : UnitAddCircle, b (x, z)) *
      (∫ x : UnitAddCircle, ∫ y : UnitAddCircle, c (x, y)) := by
  let A_z : UnitAddCircle → ℝ := fun z => ∫ y : UnitAddCircle, a (y, z)
  let B_z : UnitAddCircle → ℝ := fun z => ∫ x : UnitAddCircle, b (x, z)
  let C_x : UnitAddCircle → ℝ := fun x => ∫ y : UnitAddCircle, c (x, y)
  have hAz_cont : Continuous A_z :=
    continuous_parametric_integral_circle (f := fun p : UnitAddCircle × UnitAddCircle => a (p.2, p.1))
      (ha_cont.comp (continuous_snd.prodMk continuous_fst))
  have hBz_cont : Continuous B_z :=
    continuous_parametric_integral_circle (f := fun p : UnitAddCircle × UnitAddCircle => b (p.2, p.1))
      (hb_cont.comp (continuous_snd.prodMk continuous_fst))
  have hCx_cont : Continuous C_x := continuous_parametric_integral_circle hc_cont
  have hAz_nn : ∀ z, 0 ≤ A_z z := fun z => integral_nonneg fun y => ha_nn (y, z)
  have hBz_nn : ∀ z, 0 ≤ B_z z := fun z => integral_nonneg fun x => hb_nn (x, z)
  have hCx_nn : ∀ x, 0 ≤ C_x x := fun x => integral_nonneg fun y => hc_nn (x, y)
  have hswap1 : ∀ x : UnitAddCircle,
      (∫ y : UnitAddCircle, ∫ z : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) =
      ∫ z : UnitAddCircle, ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y)) := by
    intro x
    apply MeasureTheory.integral_integral_swap
    rw [← Measure.volume_eq_prod]
    have hc : Continuous (fun p : UnitAddCircle × UnitAddCircle =>
        Real.sqrt (a (p.1, p.2)) * Real.sqrt (b (x, p.2)) * Real.sqrt (c (x, p.1))) :=
      (((ha_cont.comp continuous_id).sqrt).mul
        ((hb_cont.comp (continuous_const.prodMk continuous_snd)).sqrt)).mul
        ((hc_cont.comp (continuous_const.prodMk continuous_fst)).sqrt)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner_xz_cont : Continuous (fun p : UnitAddCircle × UnitAddCircle =>
      ∫ y : UnitAddCircle, Real.sqrt (a (y, p.2)) * Real.sqrt (b (p.1, p.2)) * Real.sqrt (c (p.1, y))) :=
    continuous_parametric_integral_circle
      (f := fun q : (UnitAddCircle × UnitAddCircle) × UnitAddCircle =>
        Real.sqrt (a (q.2, q.1.2)) * Real.sqrt (b (q.1.1, q.1.2)) * Real.sqrt (c (q.1.1, q.2)))
      ((((ha_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).sqrt).mul
        ((hb_cont.comp continuous_fst).sqrt)).mul
        ((hc_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sqrt))
  have hswap2 :
      (∫ x : UnitAddCircle, ∫ z : UnitAddCircle, ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) =
      ∫ z : UnitAddCircle, ∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y)) := by
    apply MeasureTheory.integral_integral_swap
    rw [← Measure.volume_eq_prod]
    exact hinner_xz_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hstep_y : ∀ x z : UnitAddCircle,
      (∫ y : UnitAddCircle, Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) ≤
        Real.sqrt (A_z z) * (Real.sqrt (b (x, z)) * Real.sqrt (C_x x)) := by
    intro x z
    have hrew : (fun y : UnitAddCircle => Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) =
        fun y => Real.sqrt (b (x, z)) * (Real.sqrt (a (y, z)) * Real.sqrt (c (x, y))) := by
      ext y; ring
    rw [hrew, integral_const_mul]
    have hca : Continuous (fun y : UnitAddCircle => a (y, z)) := ha_cont.comp (continuous_id.prodMk continuous_const)
    have hcc : Continuous (fun y : UnitAddCircle => c (x, y)) := hc_cont.comp (continuous_const.prodMk continuous_id)
    have hcs := integral_sqrt_mul_sqrt_le (μ := volume) (fun y => ha_nn (y, z)) (fun y => hc_nn (x, y))
      (hca.sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcc.sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hmul := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg (b (x, z)))
    linarith
  have hstep_x : ∀ z : UnitAddCircle,
      (∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) ≤
        Real.sqrt (∫ x : UnitAddCircle, C_x x) * (Real.sqrt (A_z z) * Real.sqrt (B_z z)) := by
    intro z
    have hintL : Integrable (fun x : UnitAddCircle => ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) volume :=
      (hinner_xz_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintR : Integrable (fun x : UnitAddCircle =>
        Real.sqrt (A_z z) * (Real.sqrt (b (x, z)) * Real.sqrt (C_x x))) volume :=
      (continuous_const.mul
        (((hb_cont.comp (continuous_id.prodMk continuous_const)).sqrt).mul hCx_cont.sqrt)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono hintL hintR (fun x => hstep_y x z)
    rw [integral_const_mul] at hmono
    have hcb : Continuous (fun x : UnitAddCircle => b (x, z)) := hb_cont.comp (continuous_id.prodMk continuous_const)
    have hcs := integral_sqrt_mul_sqrt_le (μ := volume) (fun x => hb_nn (x, z)) hCx_nn
      (hcb.sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hCx_cont.sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hmul := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg (A_z z))
    linarith
  have hstep_z :
      (∫ z : UnitAddCircle, ∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) ≤
        Real.sqrt (∫ x : UnitAddCircle, C_x x) *
          (Real.sqrt (∫ z : UnitAddCircle, A_z z) * Real.sqrt (∫ z : UnitAddCircle, B_z z)) := by
    have hcontL : Continuous (fun z : UnitAddCircle => ∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) :=
      continuous_parametric_integral_circle
        (f := fun p : UnitAddCircle × UnitAddCircle =>
          ∫ y : UnitAddCircle, Real.sqrt (a (y, p.1)) * Real.sqrt (b (p.2, p.1)) * Real.sqrt (c (p.2, y)))
        (hinner_xz_cont.comp (continuous_snd.prodMk continuous_fst))
    have hintL : Integrable (fun z : UnitAddCircle => ∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
        Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) volume :=
      hcontL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hintR : Integrable (fun z : UnitAddCircle =>
        Real.sqrt (∫ x : UnitAddCircle, C_x x) * (Real.sqrt (A_z z) * Real.sqrt (B_z z))) volume :=
      (continuous_const.mul (hAz_cont.sqrt.mul hBz_cont.sqrt)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono hintL hintR hstep_x
    rw [integral_const_mul] at hmono
    have hcs := integral_sqrt_mul_sqrt_le (μ := volume) hAz_nn hBz_nn
      (hAz_cont.sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hBz_cont.sqrt.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hmul := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg (∫ x : UnitAddCircle, C_x x))
    linarith
  have hA_eq : (∫ z : UnitAddCircle, A_z z) = ∫ y : UnitAddCircle, ∫ z : UnitAddCircle, a (y, z) := by
    apply MeasureTheory.integral_integral_swap
    rw [← Measure.volume_eq_prod]
    exact (ha_cont.comp (continuous_snd.prodMk continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hB_eq : (∫ z : UnitAddCircle, B_z z) = ∫ x : UnitAddCircle, ∫ z : UnitAddCircle, b (x, z) := by
    apply MeasureTheory.integral_integral_swap
    rw [← Measure.volume_eq_prod]
    exact (hb_cont.comp (continuous_snd.prodMk continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_nn : 0 ≤ ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, ∫ z : UnitAddCircle,
      Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y)) :=
    integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  simp_rw [hswap1] at hI_nn ⊢
  rw [hswap2] at hI_nn ⊢
  have hI_le : (∫ z : UnitAddCircle, ∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
      Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) ≤
      Real.sqrt (∫ y : UnitAddCircle, ∫ z : UnitAddCircle, a (y, z)) *
      Real.sqrt (∫ x : UnitAddCircle, ∫ z : UnitAddCircle, b (x, z)) *
      Real.sqrt (∫ x : UnitAddCircle, ∫ y : UnitAddCircle, c (x, y)) := by
    rw [hA_eq, hB_eq] at hstep_z
    linarith
  have hsq := mul_self_le_mul_self hI_nn hI_le
  have hAnn : 0 ≤ ∫ y : UnitAddCircle, ∫ z : UnitAddCircle, a (y, z) :=
    integral_nonneg fun _ => integral_nonneg fun _ => ha_nn _
  have hBnn : 0 ≤ ∫ x : UnitAddCircle, ∫ z : UnitAddCircle, b (x, z) :=
    integral_nonneg fun _ => integral_nonneg fun _ => hb_nn _
  have hCnn : 0 ≤ ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, c (x, y) :=
    integral_nonneg fun _ => integral_nonneg fun _ => hc_nn _
  calc (∫ z : UnitAddCircle, ∫ x : UnitAddCircle, ∫ y : UnitAddCircle,
          Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) ^ 2
      ≤ (Real.sqrt (∫ y, ∫ z, a (y, z)) * Real.sqrt (∫ x, ∫ z, b (x, z)) *
          Real.sqrt (∫ x, ∫ y, c (x, y))) ^ 2 := by simpa [sq] using hsq
    _ = (Real.sqrt (∫ y, ∫ z, a (y, z)) ^ 2) * (Real.sqrt (∫ x, ∫ z, b (x, z)) ^ 2) *
          (Real.sqrt (∫ x, ∫ y, c (x, y)) ^ 2) := by ring
    _ = _ := by rw [Real.sq_sqrt hAnn, Real.sq_sqrt hBnn, Real.sq_sqrt hCnn]

/-! ### 3. Smooth Periodic `L⁶` / `L⁴` Sobolev Bound on `T3` -/

private theorem partialDeriv3_isLatticePeriodic_id {f : Vec3 → ℝ}
    (hC1 : ContDiff ℝ 1 f) (hper : IsLatticePeriodic (1 : Mat3) f) (j : Fin 3) :
    IsLatticePeriodic (1 : Mat3) (partialDeriv3 j f) := by
  intro y m
  have hshift : (fun z : Vec3 => f (z + fun l => (m l : ℝ))) = f := by
    ext z; simpa [Matrix.one_mulVec] using hper z m
  have hfd : fderiv ℝ (fun z : Vec3 => f (z + fun l => (m l : ℝ))) y =
      fderiv ℝ f (y + fun l => (m l : ℝ)) := by
    have hd : DifferentiableAt ℝ f (y + fun l => (m l : ℝ)) := hC1.differentiable one_ne_zero _
    have htr : HasFDerivAt (fun z : Vec3 => z + fun l => (m l : ℝ)) (ContinuousLinearMap.id ℝ Vec3) y :=
      (hasFDerivAt_id y).add_const _
    simpa [Function.comp_def] using (hd.hasFDerivAt.comp y htr).fderiv
  have h1 : fderiv ℝ f (y + fun l => (m l : ℝ)) = fderiv ℝ f y := by
    simpa [hshift] using hfd.symm
  simp only [partialDeriv3, Matrix.one_mulVec, h1]

private theorem continuous_partialDeriv3 {f : Vec3 → ℝ} (hC1 : ContDiff ℝ 1 f) (j : Fin 3) :
    Continuous (partialDeriv3 j f) := by
  let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Vec3)
  exact ev.continuous.comp (hC1.continuous_fderiv one_ne_zero)

private theorem hasDerivAt_insertNth_vec3 (j : Fin 3) (u : Fin 2 → ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ => j.insertNth s u) (Pi.single j (1 : ℝ) : Vec3) r := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s : ℝ => j.insertNth s u)
      (ContinuousLinearMap.pi fun l =>
        ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single j (1 : ℝ) : Vec3) l)) r := by
    rw [hasFDerivAt_pi]
    intro l
    by_cases hlj : l = j
    · subst hlj
      simpa [Pi.single_eq_same] using (hasDerivAt_id' r).hasFDerivAt
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
      simpa [Pi.single_eq_of_ne (Fin.succAbove_ne j k)] using (hasDerivAt_const r (u k)).hasFDerivAt
  convert hpi using 1
  ext t
  simp [ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply]

private theorem slice_pow4_bound {f : Vec3 → ℝ}
    (hC1 : ContDiff ℝ 1 f) (hper : IsLatticePeriodic (1 : Mat3) f) (j : Fin 3) (t : T3) :
    f (torusRep t) ^ 4 ≤
      ∫ s : UnitAddCircle,
        (f (torusRep (Function.update t j s)) ^ 4 +
          4 * |f (torusRep (Function.update t j s))| ^ 3 *
            |partialDeriv3 j f (torusRep (Function.update t j s))|) := by
  let y0 : Vec3 := torusRep t
  let u : Fin 2 → ℝ := fun k => y0 (j.succAbove k)
  let γ : ℝ → Vec3 := fun r => j.insertNth r u
  let h : ℝ → ℝ := fun r => f (γ r)
  have hγ_C1 : ContDiff ℝ 1 γ := by
    rw [contDiff_pi]
    intro l
    by_cases hlj : l = j
    · subst hlj
      have : (fun r : ℝ => γ r l) = id := by ext r; simp [γ]
      rw [this]; exact contDiff_id
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
      have : (fun r : ℝ => γ r (j.succAbove k)) = fun _ => u k := by ext r; simp [γ]
      rw [this]; exact contDiff_const
  have hh_C1 : ContDiff ℝ 1 h := hC1.comp hγ_C1
  have hderiv_h : ∀ r : ℝ, deriv h r = partialDeriv3 j f (γ r) := by
    intro r
    have hd := (hC1.differentiable one_ne_zero (γ r)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_insertNth_vec3 j u r)
    exact hd.deriv
  have hy0_eq : γ (y0 j) = y0 := by
    ext l
    by_cases hlj : l = j
    · subst hlj; simp [γ]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj; simp [γ, u]
  have hy0_mem : y0 j ∈ Icc (0 : ℝ) 1 := by
    have hm := torusRep_mem_Ioc t j
    exact ⟨le_of_lt hm.1, hm.2⟩
  have h1d := periodic1_pow4_le hh_C1 (y0 j) hy0_mem
  have hval : h (y0 j) = f (torusRep t) := by simp [h, hy0_eq, y0]
  rw [hval] at h1d
  have hupd_eq : ∀ r : ℝ, f (torusRep (Function.update t j (r : UnitAddCircle))) = h r ∧
      partialDeriv3 j f (torusRep (Function.update t j (r : UnitAddCircle))) = deriv h r := by
    intro r
    have hmk : Function.update t j (r : UnitAddCircle) = fun l => (γ r l : UnitAddCircle) := by
      ext l
      by_cases hlj : l = j
      · subst hlj; simp [γ]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
        simp only [Function.update_of_ne (Fin.succAbove_ne j k), γ, Fin.insertNth_apply_succAbove, u]
        exact (congr_fun (mk_torusRep t) (j.succAbove k)).symm
    rw [hmk]
    constructor
    · simpa [h, Matrix.one_mulVec] using lift_eq_of_isLatticePeriodic hper (γ r)
    · rw [hderiv_h]
      simpa [Matrix.one_mulVec] using
        lift_eq_of_isLatticePeriodic (partialDeriv3_isLatticePeriodic_id hC1 hper j) (γ r)
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have hG_eq : (fun r : ℝ =>
      f (torusRep (Function.update t j (r : UnitAddCircle))) ^ 4 +
        4 * |f (torusRep (Function.update t j (r : UnitAddCircle)))| ^ 3 *
          |partialDeriv3 j f (torusRep (Function.update t j (r : UnitAddCircle)))|) =
      fun r => h r ^ 4 + 4 * (|h r| ^ 3 * |deriv h r|) := by
    ext r; simp only [(hupd_eq r).1, (hupd_eq r).2]; ring
  have hint1 : IntervalIntegrable (fun r : ℝ => h r ^ 4) volume 0 1 :=
    (hh_C1.continuous.pow 4).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun r : ℝ => 4 * (|h r| ^ 3 * |deriv h r|)) volume 0 1 :=
    (continuous_const.mul ((hh_C1.continuous.abs.pow 3).mul (hh_C1.continuous_deriv le_rfl).abs)).intervalIntegrable 0 1
  rw [hG_eq, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  exact h1d

/-- Three Fubini rewritings identifying the face-projected integrals with 3D torus integrals. -/
private theorem face_integrals_eq_T3 {G : Fin 3 → T3 → ℝ} (hG_cont : ∀ j : Fin 3, Continuous (G j)) :
    (∫ y : UnitAddCircle, ∫ z : UnitAddCircle, ∫ x : UnitAddCircle, G 0 ![x, y, z]) = ∫ t : T3, G 0 t ∧
    (∫ x : UnitAddCircle, ∫ z : UnitAddCircle, ∫ y : UnitAddCircle, G 1 ![x, y, z]) = ∫ t : T3, G 1 t ∧
    (∫ x : UnitAddCircle, ∫ y : UnitAddCircle, ∫ z : UnitAddCircle, G 2 ![x, y, z]) = ∫ t : T3, G 2 t := by
  refine ⟨?_, ?_, (integral_T3_eq_iterated (hG_cont 2)).symm⟩
  · rw [integral_T3_eq_iterated (hG_cont 0)]
    have hcont_xy : Continuous (fun p : UnitAddCircle × UnitAddCircle =>
        ∫ z : UnitAddCircle, G 0 ![p.1, p.2, z]) :=
      continuous_parametric_integral_circle
        (f := fun q : (UnitAddCircle × UnitAddCircle) × UnitAddCircle => G 0 ![q.1.1, q.1.2, q.2])
        ((hG_cont 0).comp (by
          rw [continuous_pi_iff]; intro i; fin_cases i
          · exact continuous_fst.comp continuous_fst
          · exact continuous_snd.comp continuous_fst
          · exact continuous_snd))
    have h1 : (∫ x : UnitAddCircle, ∫ y : UnitAddCircle, ∫ z : UnitAddCircle, G 0 ![x, y, z]) =
        ∫ y : UnitAddCircle, ∫ x : UnitAddCircle, ∫ z : UnitAddCircle, G 0 ![x, y, z] := by
      apply MeasureTheory.integral_integral_swap
      rw [← Measure.volume_eq_prod]
      exact hcont_xy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    symm
    apply MeasureTheory.integral_integral_swap
    rw [← Measure.volume_eq_prod]
    exact ((hG_cont 0).comp (by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_fst
      · exact continuous_const
      · exact continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rw [integral_T3_eq_iterated (hG_cont 1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    symm
    apply MeasureTheory.integral_integral_swap
    rw [← Measure.volume_eq_prod]
    exact ((hG_cont 1).comp (by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Abstract monotonicity wrapper avoiding `let`-unfolding inside `isDefEq`. -/
private theorem integral_le_loomis_rhs {H : T3 → ℝ} {a b c : UnitAddCircle × UnitAddCircle → ℝ}
    (hH_cont : Continuous H) (ha_cont : Continuous a) (hb_cont : Continuous b) (hc_cont : Continuous c)
    (hpt : ∀ x y z : UnitAddCircle, H ![x, y, z] ≤ Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) :
    ∫ t : T3, H t ≤ ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, ∫ z : UnitAddCircle,
      Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y)) := by
  let R : T3 → ℝ := fun t => Real.sqrt (a (t 1, t 2)) * Real.sqrt (b (t 0, t 2)) * Real.sqrt (c (t 0, t 1))
  have h0 : Continuous (fun t : T3 => t 0) := continuous_apply (0 : Fin 3)
  have h1 : Continuous (fun t : T3 => t 1) := continuous_apply (1 : Fin 3)
  have h2 : Continuous (fun t : T3 => t 2) := continuous_apply (2 : Fin 3)
  have hR_cont : Continuous R :=
    (((ha_cont.comp (h1.prodMk h2)).sqrt).mul
      ((hb_cont.comp (h0.prodMk h2)).sqrt)).mul
      ((hc_cont.comp (h0.prodMk h1)).sqrt)
  have hmono : ∫ t : T3, H t ≤ ∫ t : T3, R t := by
    refine integral_mono
      (hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hR_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun t => ?_
    have ht : ![t 0, t 1, t 2] = t := by ext i; fin_cases i <;> rfl
    have h6 := hpt (t 0) (t 1) (t 2)
    rw [ht] at h6
    exact h6
  rw [integral_T3_eq_iterated hR_cont] at hmono
  exact hmono

/-- Split out the Loomis--Whitney step `(∫ F⁶)² ≤ ∏_j (∫ G j)` to keep proofs fast. -/
private theorem sobolev_L6_sq_le_prod_G {f : Vec3 → ℝ}
    (hC1 : ContDiff ℝ 1 f) (hper : IsLatticePeriodic (1 : Mat3) f) :
    let F : T3 → ℝ := fun t => f (torusRep t)
    let G : Fin 3 → T3 → ℝ := fun j t =>
      F t ^ 4 + 4 * |F t| ^ 3 * |partialDeriv3 j f (torusRep t)|
    (∫ t : T3, F t ^ 6) ^ 2 ≤
      (∫ t : T3, G 0 t) * (∫ t : T3, G 1 t) * (∫ t : T3, G 2 t) := by
  dsimp only
  set F : T3 → ℝ := fun t => f (torusRep t)
  set dF : Fin 3 → T3 → ℝ := fun j t => partialDeriv3 j f (torusRep t)
  have hF_cont : Continuous F := by
    simpa [F, Matrix.one_mulVec] using continuous_liftPeriodic3 hC1.continuous hper
  have hdF_cont : ∀ j : Fin 3, Continuous (dF j) := fun j => by
    simpa [dF, Matrix.one_mulVec] using continuous_liftPeriodic3
      (continuous_partialDeriv3 hC1 j) (partialDeriv3_isLatticePeriodic_id hC1 hper j)
  let G : Fin 3 → T3 → ℝ := fun j t => F t ^ 4 + 4 * |F t| ^ 3 * |dF j t|
  have hG_cont : ∀ j : Fin 3, Continuous (G j) := fun j =>
    (hF_cont.pow 4).add ((continuous_const.mul (hF_cont.abs.pow 3)).mul (hdF_cont j).abs)
  have hG_nn : ∀ j t, 0 ≤ G j t := fun j t => by dsimp [G]; positivity
  let a : UnitAddCircle × UnitAddCircle → ℝ := fun p => ∫ x : UnitAddCircle, G 0 ![x, p.1, p.2]
  let b : UnitAddCircle × UnitAddCircle → ℝ := fun p => ∫ y : UnitAddCircle, G 1 ![p.1, y, p.2]
  let c : UnitAddCircle × UnitAddCircle → ℝ := fun p => ∫ z : UnitAddCircle, G 2 ![p.1, p.2, z]
  have ha_cont : Continuous a :=
    continuous_parametric_integral_circle
      (f := fun q : (UnitAddCircle × UnitAddCircle) × UnitAddCircle => G 0 ![q.2, q.1.1, q.1.2])
      ((hG_cont 0).comp (by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_snd
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst))
  have hb_cont : Continuous b :=
    continuous_parametric_integral_circle
      (f := fun q : (UnitAddCircle × UnitAddCircle) × UnitAddCircle => G 1 ![q.1.1, q.2, q.1.2])
      ((hG_cont 1).comp (by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd
        · exact continuous_snd.comp continuous_fst))
  have hc_cont : Continuous c :=
    continuous_parametric_integral_circle
      (f := fun q : (UnitAddCircle × UnitAddCircle) × UnitAddCircle => G 2 ![q.1.1, q.1.2, q.2])
      ((hG_cont 2).comp (by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst
        · exact continuous_snd))
  have ha_nn : ∀ p, 0 ≤ a p := fun p => integral_nonneg fun x => hG_nn 0 _
  have hb_nn : ∀ p, 0 ≤ b p := fun p => integral_nonneg fun y => hG_nn 1 _
  have hc_nn : ∀ p, 0 ≤ c p := fun p => integral_nonneg fun z => hG_nn 2 _
  have hpt_6 : ∀ x y z : UnitAddCircle,
      F ![x, y, z] ^ 6 ≤ Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y)) := by
    intro x y z
    have hpt_a : F ![x, y, z] ^ 4 ≤ a (y, z) := by
      have h := slice_pow4_bound hC1 hper 0 ![x, y, z]
      have heq : (fun s : UnitAddCircle => G 0 (Function.update ![x, y, z] 0 s)) =
          fun s => G 0 ![s, y, z] := by ext s; congr 1; ext i; fin_cases i <;> simp
      simpa [heq, a, G, F, dF] using h
    have hpt_b : F ![x, y, z] ^ 4 ≤ b (x, z) := by
      have h := slice_pow4_bound hC1 hper 1 ![x, y, z]
      have heq : (fun s : UnitAddCircle => G 1 (Function.update ![x, y, z] 1 s)) =
          fun s => G 1 ![x, s, z] := by ext s; congr 1; ext i; fin_cases i <;> simp
      simpa [heq, b, G, F, dF] using h
    have hpt_c : F ![x, y, z] ^ 4 ≤ c (x, y) := by
      have h := slice_pow4_bound hC1 hper 2 ![x, y, z]
      have heq : (fun s : UnitAddCircle => G 2 (Function.update ![x, y, z] 2 s)) =
          fun s => G 2 ![x, y, s] := by ext s; congr 1; ext i; fin_cases i <;> simp
      simpa [heq, c, G, F, dF] using h
    have hsq : F ![x, y, z] ^ 2 = Real.sqrt (F ![x, y, z] ^ 4) := by
      rw [show F ![x, y, z] ^ 4 = (F ![x, y, z] ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    have ha' : F ![x, y, z] ^ 2 ≤ Real.sqrt (a (y, z)) := hsq ▸ Real.sqrt_le_sqrt hpt_a
    have hb' : F ![x, y, z] ^ 2 ≤ Real.sqrt (b (x, z)) := hsq ▸ Real.sqrt_le_sqrt hpt_b
    have hc' : F ![x, y, z] ^ 2 ≤ Real.sqrt (c (x, y)) := hsq ▸ Real.sqrt_le_sqrt hpt_c
    have h12 : F ![x, y, z] ^ 2 * F ![x, y, z] ^ 2 ≤ Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) :=
      mul_le_mul ha' hb' (sq_nonneg _) (Real.sqrt_nonneg _)
    have h123 := mul_le_mul h12 hc' (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linarith [show F ![x, y, z] ^ 6 = F ![x, y, z] ^ 2 * F ![x, y, z] ^ 2 * F ![x, y, z] ^ 2 by ring]
  set I6 : ℝ := ∫ t : T3, F t ^ 6
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun t => by positivity
  have hI6_iter : I6 ≤ ∫ x : UnitAddCircle, ∫ y : UnitAddCircle, ∫ z : UnitAddCircle,
      Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y)) :=
    integral_le_loomis_rhs (hF_cont.pow 6) ha_cont hb_cont hc_cont hpt_6
  have hLW := loomis_whitney_triple ha_cont hb_cont hc_cont ha_nn hb_nn hc_nn
  have hfaces := face_integrals_eq_T3 hG_cont
  have hI6_sq_le := le_trans (by simpa [sq] using mul_self_le_mul_self hI6_nn hI6_iter) hLW
  have ha_eq : (∫ y : UnitAddCircle, ∫ z : UnitAddCircle, a (y, z)) = ∫ t : T3, G 0 t := hfaces.1
  have hb_eq : (∫ x : UnitAddCircle, ∫ z : UnitAddCircle, b (x, z)) = ∫ t : T3, G 1 t := hfaces.2.1
  have hc_eq : (∫ x : UnitAddCircle, ∫ y : UnitAddCircle, c (x, y)) = ∫ t : T3, G 2 t := hfaces.2.2
  rw [ha_eq, hb_eq, hc_eq] at hI6_sq_le
  simpa [sq] using hI6_sq_le

/-- Elementary `L⁶` and `L⁴` Sobolev bound for any `C¹` `ℤ³`-periodic function on `ℝ³`:
    `∫ F⁴ ≤ (√(∫ F²) + 4 √(∫ |∇F|²))⁴` (with zero fractional exponents). -/
theorem sobolev_L4_smooth_T3 {f : Vec3 → ℝ}
    (hC1 : ContDiff ℝ 1 f) (hper : IsLatticePeriodic (1 : Mat3) f) :
    let F : T3 → ℝ := fun t => f (torusRep t)
    let dF : Fin 3 → T3 → ℝ := fun j t => partialDeriv3 j f (torusRep t)
    ∫ t : T3, F t ^ 4 ≤
      (Real.sqrt (∫ t : T3, F t ^ 2) +
        4 * Real.sqrt (∫ t : T3, ∑ j : Fin 3, dF j t ^ 2)) ^ 4 := by
  dsimp only
  set F : T3 → ℝ := fun t => f (torusRep t)
  set dF : Fin 3 → T3 → ℝ := fun j t => partialDeriv3 j f (torusRep t)
  have hF_cont : Continuous F := by
    simpa [F, Matrix.one_mulVec] using continuous_liftPeriodic3 hC1.continuous hper
  have hdF_cont : ∀ j : Fin 3, Continuous (dF j) := fun j => by
    simpa [dF, Matrix.one_mulVec] using continuous_liftPeriodic3
      (continuous_partialDeriv3 hC1 j) (partialDeriv3_isLatticePeriodic_id hC1 hper j)
  let G : Fin 3 → T3 → ℝ := fun j t => F t ^ 4 + 4 * |F t| ^ 3 * |dF j t|
  have hG_nn : ∀ j t, 0 ≤ G j t := fun j t => by dsimp [G]; positivity
  set I6 : ℝ := ∫ t : T3, F t ^ 6
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun t => by positivity
  have hI6_sq_le : I6 ^ 2 ≤ (∫ t : T3, G 0 t) * (∫ t : T3, G 1 t) * (∫ t : T3, G 2 t) :=
    sobolev_L6_sq_le_prod_G hC1 hper
  set M : ℝ := Real.sqrt (∫ t : T3, F t ^ 2) +
    4 * Real.sqrt (∫ t : T3, ∑ j : Fin 3, dF j t ^ 2)
  have hM_nn : 0 ≤ M := by positivity
  have hF3_mem : MemLp (fun t : T3 => |F t| ^ 3) 2 volume :=
    (hF_cont.abs.pow 3).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFabs_mem : MemLp (fun t : T3 => |F t|) 2 volume :=
    hF_cont.abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF4_cs : (∫ t : T3, F t ^ 4) ≤ Real.sqrt I6 * Real.sqrt (∫ t : T3, F t ^ 2) := by
    have hcs := integral_mul_sq_le hF3_mem hFabs_mem
    have hprod : (fun t : T3 => |F t| ^ 3 * |F t|) = fun t => F t ^ 4 := by
      ext t; calc |F t| ^ 3 * |F t| = |F t| ^ 4 := by ring
        _ = (|F t| ^ 2) ^ 2 := by ring
        _ = (F t ^ 2) ^ 2 := by rw [sq_abs]
        _ = F t ^ 4 := by ring
    have hpow6 : (fun t : T3 => (|F t| ^ 3) ^ 2) = fun t => F t ^ 6 := by
      ext t; calc (|F t| ^ 3) ^ 2 = (|F t| ^ 2) ^ 3 := by ring
        _ = (F t ^ 2) ^ 3 := by rw [sq_abs]
        _ = F t ^ 6 := by ring
    have hpow2 : (fun t : T3 => |F t| ^ 2) = fun t => F t ^ 2 := by ext t; exact sq_abs _
    rw [hprod, hpow6, hpow2] at hcs
    rw [← Real.sqrt_mul hI6_nn]
    exact Real.le_sqrt_of_sq_le hcs
  have hG_bound : ∀ j : Fin 3, ∫ t : T3, G j t ≤ Real.sqrt I6 * M := by
    intro j
    have h1 : Integrable (fun t : T3 => F t ^ 4) volume :=
      (hF_cont.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun t : T3 => 4 * |F t| ^ 3 * |dF j t|) volume :=
      ((continuous_const.mul (hF_cont.abs.pow 3)).mul (hdF_cont j).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrew : (fun t : T3 => 4 * |F t| ^ 3 * |dF j t|) = fun t => 4 * (|F t| ^ 3 * |dF j t|) := by
      ext t; ring
    have hsplit : ∫ t : T3, G j t = (∫ t : T3, F t ^ 4) + 4 * ∫ t : T3, |F t| ^ 3 * |dF j t| := by
      dsimp only [G]; rw [integral_add h1 h2, hrew, integral_const_mul]
    rw [hsplit]
    have hdabs_mem : MemLp (fun t : T3 => |dF j t|) 2 volume :=
      (hdF_cont j).abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcs := integral_mul_sq_le hF3_mem hdabs_mem
    have hpow6 : (fun t : T3 => (|F t| ^ 3) ^ 2) = fun t => F t ^ 6 := by
      ext t; calc (|F t| ^ 3) ^ 2 = (|F t| ^ 2) ^ 3 := by ring
        _ = (F t ^ 2) ^ 3 := by rw [sq_abs]
        _ = F t ^ 6 := by ring
    have hpow2 : (fun t : T3 => |dF j t| ^ 2) = fun t => dF j t ^ 2 := by ext t; exact sq_abs _
    rw [hpow6, hpow2] at hcs
    have hd_cs : ∫ t : T3, |F t| ^ 3 * |dF j t| ≤
        Real.sqrt I6 * Real.sqrt (∫ t : T3, dF j t ^ 2) := by
      rw [← Real.sqrt_mul hI6_nn]
      exact Real.le_sqrt_of_sq_le hcs
    have hdj_le : ∫ t : T3, dF j t ^ 2 ≤ ∫ t : T3, ∑ k : Fin 3, dF k t ^ 2 := by
      refine integral_mono
        (((hdF_cont j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_finsetSum _ fun k _ =>
          ((hdF_cont k).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun t => Finset.single_le_sum (fun k _ => sq_nonneg (dF k t)) (Finset.mem_univ j)
    have hsq_le : Real.sqrt (∫ t : T3, dF j t ^ 2) ≤ Real.sqrt (∫ t : T3, ∑ k : Fin 3, dF k t ^ 2) :=
      Real.sqrt_le_sqrt hdj_le
    have hd_cs2 : ∫ t : T3, |F t| ^ 3 * |dF j t| ≤
        Real.sqrt I6 * Real.sqrt (∫ t : T3, ∑ k : Fin 3, dF k t ^ 2) :=
      le_trans hd_cs (mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _))
    dsimp only [M]
    nlinarith [hF4_cs, hd_cs2]
  have hG0_nn : 0 ≤ ∫ t : T3, G 0 t := integral_nonneg fun t => hG_nn 0 t
  have hG1_nn : 0 ≤ ∫ t : T3, G 1 t := integral_nonneg fun t => hG_nn 1 t
  have hG2_nn : 0 ≤ ∫ t : T3, G 2 t := integral_nonneg fun t => hG_nn 2 t
  have hprod_le : (∫ t : T3, G 0 t) * (∫ t : T3, G 1 t) * (∫ t : T3, G 2 t) ≤
      (Real.sqrt I6 * M) ^ 3 := by
    have h01 := mul_le_mul (hG_bound 0) (hG_bound 1) hG1_nn (mul_nonneg (Real.sqrt_nonneg _) hM_nn)
    have h012 := mul_le_mul h01 (hG_bound 2) hG2_nn (by positivity)
    linarith [show (Real.sqrt I6 * M) ^ 3 = (Real.sqrt I6 * M) * (Real.sqrt I6 * M) * (Real.sqrt I6 * M) by ring]
  have hI6_sq_bound : I6 ^ 2 ≤ (Real.sqrt I6 * M) ^ 3 := le_trans hI6_sq_le hprod_le
  have hI6_le : I6 ≤ M ^ 6 := by
    by_cases hI60 : I6 = 0
    · rw [hI60]; positivity
    · have hI6_pos : 0 < I6 := lt_of_le_of_ne hI6_nn (Ne.symm hI60)
      have hsq_both := mul_self_le_mul_self (sq_nonneg I6) hI6_sq_bound
      have hrhs : ((Real.sqrt I6 * M) ^ 3) * ((Real.sqrt I6 * M) ^ 3) = I6 ^ 3 * M ^ 6 := by
        calc ((Real.sqrt I6 * M) ^ 3) * ((Real.sqrt I6 * M) ^ 3)
            = (Real.sqrt I6 ^ 2) ^ 3 * M ^ 6 := by ring
          _ = I6 ^ 3 * M ^ 6 := by rw [Real.sq_sqrt hI6_nn]
      rw [hrhs] at hsq_both
      have hpow : I6 ^ 3 * I6 ≤ I6 ^ 3 * M ^ 6 := by linarith
      exact le_of_mul_le_mul_left hpow (pow_pos hI6_pos 3)
  have hsqrtI6 : Real.sqrt I6 ≤ M ^ 3 := by
    have h := Real.sqrt_le_sqrt hI6_le
    rwa [show M ^ 6 = (M ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hM_nn 3)] at h
  have hL2_le_M : Real.sqrt (∫ t : T3, F t ^ 2) ≤ M := by
    dsimp only [M]; linarith [Real.sqrt_nonneg (∫ t : T3, ∑ j : Fin 3, dF j t ^ 2)]
  calc ∫ t : T3, F t ^ 4
      ≤ Real.sqrt I6 * Real.sqrt (∫ t : T3, F t ^ 2) := hF4_cs
    _ ≤ M ^ 3 * M := mul_le_mul hsqrtI6 hL2_le_M (Real.sqrt_nonneg _) (pow_nonneg hM_nn 3)
    _ = M ^ 4 := by ring

/-! ### 4. 3D Periodic Sobolev Embedding `H¹_per(𝕋³) ↪ L⁴(𝕋³)` -/

/-- Rectangular Fourier box `[-N, N]³ ⊂ ℤ³`. -/
private def box3 (N : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ)

private theorem tendsto_box3_atTop : Tendsto box3 atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup fun n => max (n 0).natAbs (max (n 1).natAbs (n 2).natAbs), fun N hN => ?_⟩
  intro n hn
  simp only [box3, Fintype.mem_piFinset, Finset.mem_Icc]
  have hle : max (n 0).natAbs (max (n 1).natAbs (n 2).natAbs) ≤ N :=
    le_trans (Finset.le_sup (f := fun n : Fin 3 → ℤ => max (n 0).natAbs (max (n 1).natAbs (n 2).natAbs)) hn) hN
  intro j
  have hj : (n j).natAbs ≤ N := by
    fin_cases j
    · exact le_trans (le_max_left _ _) hle
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  have habs : |n j| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hj
  exact abs_le.mp habs

private noncomputable def fourierPhaseCLM (n : Fin 3 → ℤ) : Vec3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => 2 * Real.pi * ∑ l : Fin 3, (n l : ℝ) * y l
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring }

private theorem mFourier_eq_exp_phase (n : Fin 3 → ℤ) (t : T3) :
    UnitAddTorus.mFourier n t = Complex.exp (Complex.I * (fourierPhaseCLM n (torusRep t) : ℂ)) := by
  have hmk := mk_torusRep t
  conv_lhs => rw [← hmk]
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simp only [AddCircle.fourier_coe_apply, ← Complex.exp_sum, fourierPhaseCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by simp only [div_one]; ring

private theorem integral_mFourier_eq_ite' (n : Fin 3 → ℤ) :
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
      rw [hm0]; simp
    rw [unitAddTorus_volume_eq_haar]
    exact integral_congr_ae hae
  rw [← hinner, h0n]
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : (0 : Fin 3 → ℤ) ≠ n := Ne.symm hn
    simp [hn, hne]

private theorem integral_norm_sq_finset_mFourier (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    ∫ t : T3, ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n t‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have hcont_S : Continuous (fun t : T3 => ∑ n ∈ s, a n * UnitAddTorus.mFourier n t) := by
    fun_prop
  have hint_sq : Integrable (fun t : T3 => ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n t‖ ^ 2) volume :=
    (hcont_S.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner_eq : ∀ t : T3, (‖∑ n ∈ s, a n * UnitAddTorus.mFourier n t‖ ^ 2 : ℂ) =
      ∑ n₁ ∈ s, ∑ n₂ ∈ s, (conj (a n₁) * a n₂) * UnitAddTorus.mFourier (n₂ - n₁) t := by
    intro t
    have hnorm : (‖∑ n ∈ s, a n * UnitAddTorus.mFourier n t‖ ^ 2 : ℂ) =
        conj (∑ n ∈ s, a n * UnitAddTorus.mFourier n t) * (∑ n ∈ s, a n * UnitAddTorus.mFourier n t) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [hnorm, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have hconj_mF : conj (UnitAddTorus.mFourier n₁ t) = UnitAddTorus.mFourier (-n₁) t := by
      rw [UnitAddTorus.mFourier, UnitAddTorus.mFourier]
      simp only [ContinuousMap.coe_mk, map_prod, Pi.neg_apply]
      refine Finset.prod_congr rfl fun l _ => ?_
      simp
    rw [map_mul, hconj_mF]
    have hm : UnitAddTorus.mFourier (-n₁) t * UnitAddTorus.mFourier n₂ t =
        UnitAddTorus.mFourier (n₂ - n₁) t := by
      rw [UnitAddTorus.mFourier, UnitAddTorus.mFourier, UnitAddTorus.mFourier]
      simp only [ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.sub_apply, Pi.neg_apply]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← AddCircle.fourier_add, neg_add_eq_sub]
    calc conj (a n₁) * UnitAddTorus.mFourier (-n₁) t * (a n₂ * UnitAddTorus.mFourier n₂ t)
        = (conj (a n₁) * a n₂) * (UnitAddTorus.mFourier (-n₁) t * UnitAddTorus.mFourier n₂ t) := by ring
      _ = _ := by rw [hm]
  have hC : ((∫ t : T3, ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, (‖a n‖ ^ 2 : ℂ) := by
    change Complex.ofRealCLM (∫ t : T3, ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n t‖ ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_sq]
    change ∫ t : T3, ((‖∑ n ∈ s, a n * UnitAddTorus.mFourier n t‖ ^ 2 : ℝ) : ℂ) = _
    simp_rw [Complex.ofReal_pow, hinner_eq]
    have hint_term : ∀ n₁ n₂ : Fin 3 → ℤ,
        Integrable (fun t : T3 => (conj (a n₁) * a n₂) * UnitAddTorus.mFourier (n₂ - n₁) t) volume :=
      fun n₁ n₂ => (continuous_const.mul (UnitAddTorus.mFourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun n₁ _ => integrable_finsetSum _ fun n₂ _ => hint_term n₁ n₂]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [integral_finsetSum _ fun n₂ _ => hint_term n₁ n₂]
    have hterm : ∀ n₂ ∈ s,
        (∫ t : T3, (conj (a n₁) * a n₂) * UnitAddTorus.mFourier (n₂ - n₁) t) =
        if n₂ = n₁ then (‖a n₁‖ ^ 2 : ℂ) else 0 := by
      intro n₂ _
      rw [integral_const_mul, integral_mFourier_eq_ite']
      by_cases h12 : n₂ = n₁
      · subst h12
        simp only [sub_self, ↓reduceIte, mul_one]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      · have hne : n₂ - n₁ ≠ 0 := sub_ne_zero.mpr h12
        simp [h12, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hn₁]
  have hre := congr_arg Complex.re hC
  simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre

private noncomputable def trigPartialSum (c : (Fin 3 → ℤ) → ℂ) (N : ℕ) (y : Vec3) : ℝ :=
  (∑ n ∈ box3 N, c n * Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ))).re

private theorem trigPartialSum_contDiff (c : (Fin 3 → ℤ) → ℂ) (N : ℕ) :
    ContDiff ℝ 1 (trigPartialSum c N) := by
  unfold trigPartialSum
  have hC : ContDiff ℝ 1 (fun y : Vec3 => ∑ n ∈ box3 N, c n * Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ))) := by
    refine ContDiff.sum fun n _ => contDiff_const.mul ?_
    have harg : ContDiff ℝ 1 (fun y : Vec3 => Complex.I * (fourierPhaseCLM n y : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (fourierPhaseCLM n).contDiff)
    exact Complex.contDiff_exp.comp harg
  exact Complex.reCLM.contDiff.comp hC

private theorem trigPartialSum_periodic (c : (Fin 3 → ℤ) → ℂ) (N : ℕ) :
    IsLatticePeriodic (1 : Mat3) (trigPartialSum c N) := by
  intro y m
  simp only [trigPartialSum, Matrix.one_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have hadd : fourierPhaseCLM n (y + fun l => (m l : ℝ)) =
      fourierPhaseCLM n y + ((∑ l : Fin 3, n l * m l : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [fourierPhaseCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    push_cast; ring
  rw [hadd]
  have hexp : Complex.I * ((fourierPhaseCLM n y + ((∑ l : Fin 3, n l * m l : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      Complex.I * (fourierPhaseCLM n y : ℂ) + ((∑ l : Fin 3, n l * m l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem trigPartialSum_partialDeriv (c : (Fin 3 → ℤ) → ℂ) (N : ℕ) (j : Fin 3) (t : T3) :
    partialDeriv3 j (trigPartialSum c N) (torusRep t) =
      (∑ n ∈ box3 N, (Complex.I * ((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ) * c n) *
        UnitAddTorus.mFourier n t).re := by
  set y := torusRep t
  have hterm : ∀ n ∈ box3 N,
      HasFDerivAt (fun z : Vec3 => c n * Complex.exp (Complex.I * (fourierPhaseCLM n z : ℂ)))
        ((c n * Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ)) * Complex.I) •
          (Complex.ofRealCLM.comp (fourierPhaseCLM n))) y := by
    intro n _
    have harg : HasFDerivAt (fun z : Vec3 => Complex.I * (fourierPhaseCLM n z : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (fourierPhaseCLM n))) y := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp y (fourierPhaseCLM n).hasFDerivAt).const_mul Complex.I
    have hexp := (Complex.hasDerivAt_exp (Complex.I * (fourierPhaseCLM n y : ℂ))).comp_hasFDerivAt y harg
    have hmul : HasFDerivAt (fun z : Vec3 => c n * Complex.exp (Complex.I * (fourierPhaseCLM n z : ℂ)))
        (c n • (Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ)) •
          (Complex.I • (Complex.ofRealCLM.comp (fourierPhaseCLM n))))) y :=
      hexp.const_mul (c n)
    convert hmul using 1
    ext v
    change (c n * Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ)) * Complex.I) * (fourierPhaseCLM n v : ℂ) =
      c n * (Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ)) * (Complex.I * (fourierPhaseCLM n v : ℂ)))
    ring
  have hsum := HasFDerivAt.fun_sum hterm
  have hre := Complex.reCLM.hasFDerivAt.comp y hsum
  have hclm_sum : ∀ (s : Finset (Fin 3 → ℤ)) (L : (Fin 3 → ℤ) → Vec3 →L[ℝ] ℂ) (v : Vec3),
      (∑ n ∈ s, L n) v = ∑ n ∈ s, L n v := by
    intro s L v
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  have hfun : trigPartialSum c N =
      ⇑Complex.reCLM ∘ fun z : Vec3 => ∑ n ∈ box3 N, c n * Complex.exp (Complex.I * (fourierPhaseCLM n z : ℂ)) := rfl
  unfold partialDeriv3
  rw [hfun, hre.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  rw [hclm_sum, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsmul : (((c n * Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ)) * Complex.I) •
      (Complex.ofRealCLM.comp (fourierPhaseCLM n))) (Pi.single j (1 : ℝ))).re =
      ((c n * Complex.exp (Complex.I * (fourierPhaseCLM n y : ℂ)) * Complex.I) *
        (fourierPhaseCLM n (Pi.single j (1 : ℝ)) : ℂ)).re := rfl
  rw [hsmul]
  have hphase_e : fourierPhaseCLM n (Pi.single j (1 : ℝ)) = 2 * Real.pi * (n j : ℝ) := by
    simp [fourierPhaseCLM, Pi.single_apply]
  rw [hphase_e, mFourier_eq_exp_phase n t]
  congr 1; ring

private theorem tendsto_eLpNorm_trigPartialSum {u : T3 → ℝ} (hu : MemLp u 2 volume) :
    Tendsto (fun N => eLpNorm (fun t : T3 =>
      trigPartialSum (UnitAddTorus.mFourierCoeff (fun τ => (u τ : ℂ))) N (torusRep t) - u t) 2 volume)
      atTop (𝓝 0) := by
  set c : (Fin 3 → ℤ) → ℂ := UnitAddTorus.mFourierCoeff (fun τ => (u τ : ℂ))
  let μH : Measure T3 := Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  have hvol : (volume : Measure T3) = μH := unitAddTorus_volume_eq_haar
  have huC : MemLp (fun t : T3 => (u t : ℂ)) 2 μH := memLp_ofReal_haar hu
  set fLp := huC.toLp (fun t : T3 => (u t : ℂ))
  have hcoeff_eq : ∀ n : Fin 3 → ℤ, UnitAddTorus.mFourierCoeff fLp n = c n := by
    intro n
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [huC.coeFn_toLp] with t ht
    rw [ht]
  have hhasSum := UnitAddTorus.hasSum_mFourier_series_L2 fLp
  simp_rw [hcoeff_eq] at hhasSum
  have htend_Lp : Tendsto (fun N => ∑ n ∈ box3 N, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n)
      atTop (𝓝 fLp) :=
    hhasSum.comp tendsto_box3_atTop
  have htend_norm : Tendsto (fun N => ‖(∑ n ∈ box3 N, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - fLp‖)
      atTop (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp htend_Lp
  have htend_enn : Tendsto (fun N => ENNReal.ofReal
      ‖(∑ n ∈ box3 N, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - fLp‖) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp htend_norm
    simpa [Function.comp_def] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_enn
    (fun _ => bot_le) (fun N => ?_)
  let S_C : T3 → ℂ := fun t => ∑ n ∈ box3 N, c n * UnitAddTorus.mFourier n t
  have hae_S : (↑(∑ n ∈ box3 N, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) : T3 → ℂ) =ᵐ[μH] S_C := by
    have hgen : ∀ s : Finset (Fin 3 → ℤ),
        (↑(∑ n ∈ s, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) : T3 → ℂ) =ᵐ[μH]
          fun t => ∑ n ∈ s, c n * UnitAddTorus.mFourier n t := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 μH] with t ht
        exact ht
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (c a • UnitAddTorus.mFourierLp (d := Fin 3) 2 a)
            (∑ n ∈ s, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n),
          Lp.coeFn_smul (c a) (UnitAddTorus.mFourierLp (d := Fin 3) 2 a),
          UnitAddTorus.coeFn_mFourierLp 2 a, ih] with t hadd hsm hmF hs
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hmF, smul_eq_mul, hs, Finset.sum_cons]
    exact hgen (box3 N)
  have hae_sub : (↑((∑ n ∈ box3 N, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - fLp) : T3 → ℂ) =ᵐ[μH]
      fun t => S_C t - (u t : ℂ) := by
    filter_upwards [Lp.coeFn_sub (∑ n ∈ box3 N, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) fLp,
      hae_S, huC.coeFn_toLp] with t hsub hS hf
    rw [hsub, Pi.sub_apply, hS, hf]
  have hnorm_eq : ENNReal.ofReal ‖(∑ n ∈ box3 N, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - fLp‖ =
      eLpNorm (fun t => S_C t - (u t : ℂ)) 2 μH := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae hae_sub
  rw [hnorm_eq, hvol]
  have hmeas_diff : AEStronglyMeasurable (fun t : T3 => trigPartialSum c N (torusRep t) - u t) μH := by
    have hcN : Continuous (fun t : T3 => trigPartialSum c N (torusRep t)) := by
      simpa [Matrix.one_mulVec] using
        continuous_liftPeriodic3 (trigPartialSum_contDiff c N).continuous (trigPartialSum_periodic c N)
    exact hcN.aestronglyMeasurable.sub (hvol ▸ hu.aestronglyMeasurable)
  refine eLpNorm_mono_ae hmeas_diff ?_
  filter_upwards with t
  have hre : trigPartialSum c N (torusRep t) = (S_C t).re := by
    simp only [trigPartialSum, S_C, mFourier_eq_exp_phase]
  rw [Real.norm_eq_abs, hre, show (S_C t).re - u t = (S_C t - (u t : ℂ)).re by simp]
  exact Complex.abs_re_le_norm (S_C t - (u t : ℂ))

/-- Every `u ∈ H¹_per(𝕋³)` on any non-degenerate lattice `A` belongs to `L⁴(𝕋³)`. -/
theorem memLp_four_of_periodicH1 {A : Mat3} (hA : A.det ≠ 0)
    {u : T3 → ℝ} {g : Fin 3 → T3 → ℝ} (hW : HasPeriodicWeakGrad A u g) :
    MemLp u 4 volume := by
  set c : (Fin 3 → ℤ) → ℂ := UnitAddTorus.mFourierCoeff (fun t => (u t : ℂ))
  let h : Fin 3 → T3 → ℝ := fun j t => ∑ i : Fin 3, A i j * g i t
  have hh_mem : ∀ j : Fin 3, MemLp (h j) 2 volume := fun j =>
    memLp_finsetSum Finset.univ fun i _ => (hW.2.1 i).const_mul (A i j)
  have hh_coeff : ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      UnitAddTorus.mFourierCoeff (fun t => (h j t : ℂ)) n =
        Complex.I * ((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ) * c n := by
    intro j n
    rw [mFourierCoeff_eq_integral]
    have hfun : (fun t : T3 => UnitAddTorus.mFourier (-n) t • (h j t : ℂ)) =
        fun t => ∑ i : Fin 3, (A i j : ℂ) * (UnitAddTorus.mFourier (-n) t • (g i t : ℂ)) := by
      ext t; simp only [h, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfun, integral_finsetSum _ fun i _ => ?_]
    · have hterm : ∀ i : Fin 3,
          (∫ t : T3, (A i j : ℂ) * (UnitAddTorus.mFourier (-n) t • (g i t : ℂ))) =
          (A i j : ℂ) * UnitAddTorus.mFourierCoeff (fun t => (g i t : ℂ)) n := by
        intro i; rw [integral_const_mul, mFourierCoeff_eq_integral]
      simp_rw [hterm, mFourierCoeff_weakGrad hA hW]
      have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
      have hsum_k : ∑ i : Fin 3, A i j * dualWavevec A n i = 2 * Real.pi * (n j : ℝ) := by
        unfold dualWavevec
        have h1 : ∀ l : Fin 3, ∑ i : Fin 3, A⁻¹ l i * A i j = if l = j then 1 else 0 := by
          intro l
          have := congr_fun (congr_fun hinv l) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        calc ∑ i : Fin 3, A i j * (2 * Real.pi * ∑ l : Fin 3, A⁻¹ l i * (n l : ℝ))
            = 2 * Real.pi * ∑ l : Fin 3, (n l : ℝ) * (∑ i : Fin 3, A⁻¹ l i * A i j) := by
              simp only [Fin.sum_univ_three]; ring
          _ = 2 * Real.pi * (n j : ℝ) := by
              congr 1; simp_rw [h1]; simp
      calc ∑ i : Fin 3, (A i j : ℂ) * (Complex.I * (dualWavevec A n i : ℂ) * c n)
          = Complex.I * ((∑ i : Fin 3, A i j * dualWavevec A n i : ℝ) : ℂ) * c n := by
            push_cast; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = Complex.I * ((2 * Real.pi * (n j : ℝ) : ℝ) : ℂ) * c n := by rw [hsum_k]
    · have hgC : MemLp (fun t : T3 => (g i t : ℂ)) 2 volume := memLp_ofReal (hW.2.1 i)
      have hmF : MemLp (fun t : T3 => UnitAddTorus.mFourier (-n) t) 2 volume :=
        (UnitAddTorus.mFourier (-n)).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa [smul_eq_mul] using (hmF.integrable_mul hgC).const_mul (A i j : ℂ)
  set M₀ : ℝ := Real.sqrt (∫ t : T3, u t ^ 2) +
    4 * Real.sqrt (∫ t : T3, ∑ j : Fin 3, h j t ^ 2)
  let SN : ℕ → T3 → ℝ := fun N t => trigPartialSum c N (torusRep t)
  have hSN_cont : ∀ N, Continuous (SN N) := fun N => by
    simpa [SN, Matrix.one_mulVec] using
      continuous_liftPeriodic3 (trigPartialSum_contDiff c N).continuous (trigPartialSum_periodic c N)
  have hSN_L4_bound : ∀ N : ℕ, ∫ t : T3, SN N t ^ 4 ≤ M₀ ^ 4 := by
    intro N
    have hsob := sobolev_L4_smooth_T3 (trigPartialSum_contDiff c N) (trigPartialSum_periodic c N)
    let S_C : T3 → ℂ := fun t => ∑ n ∈ box3 N, c n * UnitAddTorus.mFourier n t
    have hcont_S : Continuous S_C := by dsimp only [S_C]; fun_prop
    have hL2_u : ∫ t : T3, SN N t ^ 2 ≤ ∫ t : T3, u t ^ 2 := by
      have hpt : ∀ t : T3, SN N t ^ 2 ≤ ‖S_C t‖ ^ 2 := by
        intro t
        have hre : SN N t = (S_C t).re := by simp only [SN, trigPartialSum, S_C, mFourier_eq_exp_phase]
        rw [hre]
        simpa [sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) (Complex.abs_re_le_norm (S_C t))
      have hintL : Integrable (fun t : T3 => SN N t ^ 2) volume :=
        ((hSN_cont N).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintR : Integrable (fun t : T3 => ‖S_C t‖ ^ 2) volume :=
        (hcont_S.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmono := integral_mono hintL hintR hpt
      have hparseval_S : ∫ t : T3, ‖S_C t‖ ^ 2 = ∑ n ∈ box3 N, ‖c n‖ ^ 2 :=
        integral_norm_sq_finset_mFourier (box3 N) c
      have htsum : ∑ n ∈ box3 N, ‖c n‖ ^ 2 ≤ ∫ t : T3, u t ^ 2 :=
        sum_le_hasSum (box3 N) (fun _ _ => sq_nonneg _) (hasSum_sq_mFourierCoeff_real hW.1)
      linarith
    have hL2_grad : (∫ t : T3, ∑ j : Fin 3, partialDeriv3 j (trigPartialSum c N) (torusRep t) ^ 2) ≤
        ∫ t : T3, ∑ j : Fin 3, h j t ^ 2 := by
      have hd_cont : ∀ j : Fin 3, Continuous (fun t : T3 => partialDeriv3 j (trigPartialSum c N) (torusRep t)) :=
        fun j => by
          simpa [Matrix.one_mulVec] using continuous_liftPeriodic3
            (continuous_partialDeriv3 (trigPartialSum_contDiff c N) j)
            (partialDeriv3_isLatticePeriodic_id (trigPartialSum_contDiff c N) (trigPartialSum_periodic c N) j)
      have hintL : ∀ j : Fin 3, Integrable (fun t : T3 => partialDeriv3 j (trigPartialSum c N) (torusRep t) ^ 2) volume :=
        fun j => ((hd_cont j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintR : ∀ j : Fin 3, Integrable (fun t : T3 => h j t ^ 2) volume := fun j => by
        have : (fun t => h j t ^ 2) = h j * h j := by ext t; simp [sq]
        rw [this]; exact (hh_mem j).integrable_mul (hh_mem j)
      rw [integral_finsetSum _ fun j _ => hintL j, integral_finsetSum _ fun j _ => hintR j]
      refine Finset.sum_le_sum fun j _ => ?_
      let D_C : T3 → ℂ := fun t =>
        ∑ n ∈ box3 N, UnitAddTorus.mFourierCoeff (fun τ => (h j τ : ℂ)) n * UnitAddTorus.mFourier n t
      have hcont_D : Continuous D_C := by dsimp only [D_C]; fun_prop
      have hpt : ∀ t : T3, partialDeriv3 j (trigPartialSum c N) (torusRep t) ^ 2 ≤ ‖D_C t‖ ^ 2 := by
        intro t
        have hdeq : partialDeriv3 j (trigPartialSum c N) (torusRep t) = (D_C t).re := by
          rw [trigPartialSum_partialDeriv]; dsimp only [D_C]; simp_rw [hh_coeff j]
        rw [hdeq]
        simpa [sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) (Complex.abs_re_le_norm (D_C t))
      have hintD : Integrable (fun t : T3 => ‖D_C t‖ ^ 2) volume :=
        (hcont_D.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hmono := integral_mono (hintL j) hintD hpt
      have hparseval_D : ∫ t : T3, ‖D_C t‖ ^ 2 =
          ∑ n ∈ box3 N, ‖UnitAddTorus.mFourierCoeff (fun τ => (h j τ : ℂ)) n‖ ^ 2 :=
        integral_norm_sq_finset_mFourier (box3 N) _
      have htsum : ∑ n ∈ box3 N, ‖UnitAddTorus.mFourierCoeff (fun τ => (h j τ : ℂ)) n‖ ^ 2 ≤
          ∫ t : T3, h j t ^ 2 :=
        sum_le_hasSum (box3 N) (fun _ _ => sq_nonneg _) (hasSum_sq_mFourierCoeff_real (hh_mem j))
      linarith
    have hM_le : Real.sqrt (∫ t : T3, SN N t ^ 2) +
        4 * Real.sqrt (∫ t : T3, ∑ j : Fin 3, partialDeriv3 j (trigPartialSum c N) (torusRep t) ^ 2) ≤ M₀ := by
      dsimp only [M₀]
      have h1 := Real.sqrt_le_sqrt hL2_u
      have h2 := Real.sqrt_le_sqrt hL2_grad
      linarith
    exact le_trans hsob (pow_le_pow_left₀ (by positivity) hM_le 4)
  have hTIM : TendstoInMeasure volume SN atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (tendsto_eLpNorm_trigPartialSum hW.1)
  obtain ⟨φ, _, hφ_ae⟩ := hTIM.exists_seq_tendsto_ae
  have hfatou : (∫⁻ t : T3, ENNReal.ofReal (u t ^ 4)) ≤ ENNReal.ofReal (M₀ ^ 4) := by
    have hliminf_eq : ∀ᵐ t : T3,
        ENNReal.ofReal (u t ^ 4) ≤ atTop.liminf (fun k => ENNReal.ofReal (SN (φ k) t ^ 4)) := by
      filter_upwards [hφ_ae] with t ht
      have ht4 : Tendsto (fun k => ENNReal.ofReal (SN (φ k) t ^ 4)) atTop (𝓝 (ENNReal.ofReal (u t ^ 4))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 4).tendsto _ |>.comp ht)
      rw [ht4.liminf_eq]
    have h1 : (∫⁻ t : T3, ENNReal.ofReal (u t ^ 4)) ≤
        ∫⁻ t : T3, atTop.liminf (fun k => ENNReal.ofReal (SN (φ k) t ^ 4)) :=
      lintegral_mono_ae hliminf_eq
    have h2 : (∫⁻ t : T3, atTop.liminf (fun k => ENNReal.ofReal (SN (φ k) t ^ 4))) ≤
        atTop.liminf (fun k => ∫⁻ t : T3, ENNReal.ofReal (SN (φ k) t ^ 4)) :=
      lintegral_liminf_le' fun k =>
        (ENNReal.continuous_ofReal.comp ((hSN_cont (φ k)).pow 4)).aemeasurable
    have h3 : ∀ k, (∫⁻ t : T3, ENNReal.ofReal (SN (φ k) t ^ 4)) ≤ ENNReal.ofReal (M₀ ^ 4) := by
      intro k
      have hint : Integrable (fun t : T3 => SN (φ k) t ^ 4) volume :=
        ((hSN_cont (φ k)).pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hSN_L4_bound (φ k))
    have h4 : atTop.liminf (fun k => ∫⁻ t : T3, ENNReal.ofReal (SN (φ k) t ^ 4)) ≤ ENNReal.ofReal (M₀ ^ 4) :=
      Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨k, hk⟩ := hb.exists
        exact le_trans hk (h3 k)
    exact le_trans (le_trans h1 h2) h4
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hW.1.aestronglyMeasurable]
  have heq : (fun t : T3 => ‖u t‖ₑ ^ (4 : ℝ≥0∞).toReal) = fun t => ENNReal.ofReal (u t ^ 4) := by
    ext t
    simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat]
    rw [← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1
    calc |u t| ^ 4 = (|u t| ^ 2) ^ 2 := by ring
      _ = (u t ^ 2) ^ 2 := by rw [sq_abs]
      _ = u t ^ 4 := by ring
  rw [heq]
  exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top

/-! ### 5. Integrability of Bulk Energy and Theorem 1(b) -/

/-- Every entry `Q_{ij}` of `F : PeriodicQField A` (`A.det ≠ 0`) lies in `L⁴(𝕋³)`. -/
theorem memLp_four_entry {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) (i j : Fin 3) :
    MemLp (fun t : T3 => F.Q t i j) 4 volume :=
  memLp_four_of_periodicH1 hA (F.hWeak i j)

/-- For every `F : PeriodicQField A` (`A.det ≠ 0`), `|Q|⁴ ∈ L¹(𝕋³)`. -/
theorem integrable_frobNormSq_sq {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) :
    Integrable (fun t : T3 => frobNormSq (F.Q t) ^ 2) volume := by
  have hmem2 : MemLp (fun t : T3 => frobNormSq (F.Q t)) 2 volume := by
    have heq : (fun t : T3 => frobNormSq (F.Q t)) =
        fun t => ∑ i : Fin 3, ∑ j : Fin 3, F.Q t i j ^ 2 := by
      ext t; exact frobNormSq_eq_sum_sq (F.Q t) (F.hS0 t).1
    rw [heq]
    refine memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun j _ => ?_
    have h4 := memLp_four_entry hA F i j
    have hm2 : AEStronglyMeasurable (fun t : T3 => F.Q t i j ^ 2) volume :=
      h4.aestronglyMeasurable.pow 2
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm2]
    have h4_lt : ∫⁻ t : T3, ‖F.Q t i j‖ₑ ^ (4 : ℝ≥0∞).toReal < ⊤ :=
      (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h4.aestronglyMeasurable).mp h4
    have heq4 : (fun t : T3 => ‖F.Q t i j ^ 2‖ₑ ^ (2 : ℝ≥0∞).toReal) =
        fun t => ‖F.Q t i j‖ₑ ^ (4 : ℝ≥0∞).toReal := by
      ext t
      simp only [ENNReal.toReal_ofNat, eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [heq4]
    exact h4_lt
  have : (fun t : T3 => frobNormSq (F.Q t) ^ 2) =
      (fun t => frobNormSq (F.Q t)) * (fun t => frobNormSq (F.Q t)) := by ext t; simp [sq]
  rw [this]; exact hmem2.integrable_mul hmem2

theorem integrable_frobNormSq {A : Mat3} (F : PeriodicQField A) :
    Integrable (fun t : T3 => frobNormSq (F.Q t)) volume := by
  have heq : (fun t : T3 => frobNormSq (F.Q t)) =
      fun t => ∑ i : Fin 3, ∑ j : Fin 3, F.Q t i j ^ 2 := by
    ext t; exact frobNormSq_eq_sum_sq (F.Q t) (F.hS0 t).1
  rw [heq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
    have h2 := (F.hWeak i j).1
    have : (fun t => F.Q t i j ^ 2) = (fun t => F.Q t i j) * (fun t => F.Q t i j) := by ext t; simp [sq]
    rw [this]; exact h2.integrable_mul h2

theorem integrable_trCube {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) :
    Integrable (fun t : T3 => trCube (F.Q t)) volume := by
  have hmeas : AEStronglyMeasurable (fun t : T3 => trCube (F.Q t)) volume := by
    unfold trCube
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ =>
      (F.hWeak i k).1.aestronglyMeasurable.mul (F.hWeak k j).1.aestronglyMeasurable).mul
      (F.hWeak j i).1.aestronglyMeasurable
  have hdom : Integrable (fun t : T3 => (1 + frobNormSq (F.Q t) ^ 2) / Real.sqrt 6) volume :=
    ((integrable_const (1 : ℝ)).add (integrable_frobNormSq_sq hA F)).div_const _
  refine hdom.mono' hmeas (Eventually.of_forall fun t => ?_)
  have hbd := mat3_traceless_cubic_bound (F.Q t) (F.hS0 t)
  set q := Real.sqrt (frobNormSq (F.Q t))
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = frobNormSq (F.Q t) := Real.sq_sqrt (frobNormSq_nonneg _ (F.hS0 t).1)
  have hq4 : q ^ 4 = frobNormSq (F.Q t) ^ 2 := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = frobNormSq (F.Q t) ^ 2 := by rw [hq2]
  have habs_le : |trCube (F.Q t)| ≤ q ^ 3 / Real.sqrt 6 := by
    have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : trCube (F.Q t) ^ 2 ≤ (q ^ 3 / Real.sqrt 6) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      have hq6 : (q ^ 3) ^ 2 = frobNormSq (F.Q t) ^ 3 := by
        calc (q ^ 3) ^ 2 = (q ^ 2) ^ 3 := by ring
          _ = frobNormSq (F.Q t) ^ 3 := by rw [hq2]
      linarith [hbd, hq6]
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hle
  have hpoly : q ^ 3 ≤ 1 + q ^ 4 := by
    nlinarith [sq_nonneg (q - 1), sq_nonneg (q ^ 2 - 1), hq_nn]
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.norm_eq_abs]
  calc |trCube (F.Q t)| ≤ q ^ 3 / Real.sqrt 6 := habs_le
    _ ≤ (1 + q ^ 4) / Real.sqrt 6 := div_le_div_of_nonneg_right hpoly (le_of_lt h6)
    _ = (1 + frobNormSq (F.Q t) ^ 2) / Real.sqrt 6 := by rw [hq4]

theorem integrable_fBulkDensity (a b c : ℝ) {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) :
    Integrable (fun t : T3 => fBulkDensity a b c (F.Q t)) volume := by
  unfold fBulkDensity
  exact (((integrable_frobNormSq F).const_mul _).sub
    ((integrable_trCube hA F).const_mul _)).add ((integrable_frobNormSq_sq hA F).const_mul _)

/-- Pointwise effective bulk polynomial `φ(q) = ((a - 4 L₁ q₀²)/2) q² - (b/(3√6)) q³ + (c/4) q⁴`. -/
@[expose] noncomputable def effBulkPoly (a L₁ q₀ b c q : ℝ) : ℝ :=
  ((a - 4 * L₁ * q₀ ^ 2) / 2) * q ^ 2 - (b / (3 * Real.sqrt 6)) * q ^ 3 + (c / 4) * q ^ 4

/-- Explicit minimizer `q_* ≥ 0` of `effBulkPoly a L₁ q₀ b c` over `q ≥ 0`. -/
noncomputable def effBulkMinArg (a L₁ q₀ b c : ℝ) : ℝ :=
  (b / c) * cubicBestAmp 1 (1 / Real.sqrt 6) 1 (reducedTemp a b c q₀ L₁)

theorem effBulkMinArg_nonneg {a L₁ q₀ b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    0 ≤ effBulkMinArg a L₁ q₀ b c := by
  unfold effBulkMinArg
  have h1 : (0 : ℝ) < 1 := by norm_num
  have h3 : 0 < 1 / Real.sqrt 6 := by positivity
  exact mul_nonneg (div_nonneg (le_of_lt hb) (le_of_lt hc))
    (cubicBestAmp_nonneg 1 (1 / Real.sqrt 6) 1 _ h1 h3 h1)

theorem effBulkPoly_ge_min {a L₁ q₀ b c q : ℝ} (hL1 : 0 < L₁) (hb : 0 < b) (hc : 0 < c)
    (hq : 0 ≤ q) :
    effBulkPoly a L₁ q₀ b c (effBulkMinArg a L₁ q₀ b c) ≤ effBulkPoly a L₁ q₀ b c q := by
  have hscale : ∀ x : ℝ, effBulkPoly a L₁ q₀ b c ((b / c) * x) =
      (b ^ 4 / c ^ 3) * cubicTrialEnergy 1 (1 / Real.sqrt 6) 1 (reducedTemp a b c q₀ L₁) x := by
    intro x
    have hκ2 : (kappa q₀ L₁ b c) ^ 2 = 4 * q₀ ^ 2 * L₁ * c / b ^ 2 := by
      unfold kappa; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    unfold effBulkPoly cubicTrialEnergy reducedTemp
    rw [hκ2]
    have h6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [ne_of_gt hb, ne_of_gt hc, h6]
  have hq_rew : q = (b / c) * ((c / b) * q) := by field_simp [ne_of_gt hb, ne_of_gt hc]
  rw [effBulkMinArg, hscale]
  conv_rhs => rw [hq_rew, hscale]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact cubicTrialEnergy_ge_min 1 (1 / Real.sqrt 6) 1 _ _ (by norm_num) (by positivity)
    (by norm_num) (by positivity)

/-- Theorem 1(b), eq. (3.4): global lower bound on `fLdG` for every periodic `Q ∈ H¹_per(𝕋³; S₀³)`
    on any non-degenerate lattice `A` (`A.det ≠ 0`). -/
theorem fLdG_lower_bound {L₁ L₂ L₃ q₀ a b c : ℝ} (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c)
    (hcone : CoerciveCone L₁ L₂ L₃) {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) :
    effBulkPoly a L₁ q₀ b c (effBulkMinArg a L₁ q₀ b c) ≤
      (∫ t : T3, effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t)))) ∧
    (∫ t : T3, effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t)))) ≤
      fLdG L₁ L₂ L₃ q₀ a b c F := by
  have hgrad := fGrad_lower_bound hq0 hcone hA F
  have hnorm_int := integrable_frobNormSq F
  have htr_int := integrable_trCube hA F
  have hsq_int := integrable_frobNormSq_sq hA F
  have hq3_int : Integrable (fun t : T3 => Real.sqrt (frobNormSq (F.Q t)) ^ 3) volume := by
    have hmeas : AEStronglyMeasurable (fun t : T3 => Real.sqrt (frobNormSq (F.Q t)) ^ 3) volume :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hnorm_int.aestronglyMeasurable).pow 3
    have hdom : Integrable (fun t : T3 => 1 + frobNormSq (F.Q t) ^ 2) volume :=
      (integrable_const (1 : ℝ)).add hsq_int
    refine hdom.mono' hmeas (Eventually.of_forall fun t => ?_)
    set q := Real.sqrt (frobNormSq (F.Q t))
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    have hq4 : q ^ 4 = frobNormSq (F.Q t) ^ 2 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = frobNormSq (F.Q t) ^ 2 := by rw [Real.sq_sqrt (frobNormSq_nonneg _ (F.hS0 t).1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq_nn 3)]
    nlinarith [sq_nonneg (q - 1), sq_nonneg (q ^ 2 - 1), hq_nn, hq4]
  have heff_int : Integrable (fun t : T3 => effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t)))) volume := by
    have heq : (fun t : T3 => effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t)))) =
        fun t => ((a - 4 * L₁ * q₀ ^ 2) / 2) * frobNormSq (F.Q t) -
          (b / (3 * Real.sqrt 6)) * Real.sqrt (frobNormSq (F.Q t)) ^ 3 +
          (c / 4) * frobNormSq (F.Q t) ^ 2 := by
      ext t; unfold effBulkPoly
      have hsq := Real.sq_sqrt (frobNormSq_nonneg (F.Q t) (F.hS0 t).1)
      rw [hsq, show Real.sqrt (frobNormSq (F.Q t)) ^ 4 = (Real.sqrt (frobNormSq (F.Q t)) ^ 2) ^ 2 by ring, hsq]
    rw [heq]
    exact ((hnorm_int.const_mul _).sub (hq3_int.const_mul _)).add (hsq_int.const_mul _)
  constructor
  · have hmono := integral_mono (integrable_const _) heff_int fun t =>
      effBulkPoly_ge_min (q := Real.sqrt (frobNormSq (F.Q t))) hcone.1 hb hc (Real.sqrt_nonneg _)
    have hvol1 : (volume : Measure T3) Set.univ = 1 := by
      rw [unitAddTorus_volume_eq_haar]; exact measure_univ
    simpa [integral_const, hvol1] using hmono
  · unfold fLdG
    rw [integral_add (integrable_fGradDensity L₁ L₂ L₃ q₀ F) (integrable_fBulkDensity a b c hA F)]
    have hbulk_eq : ∫ t : T3, fBulkDensity a b c (F.Q t) =
        (a / 2) * (∫ t : T3, frobNormSq (F.Q t)) -
        (b / 3) * (∫ t : T3, trCube (F.Q t)) +
        (c / 4) * (∫ t : T3, frobNormSq (F.Q t) ^ 2) := by
      unfold fBulkDensity
      have hsub_int : Integrable (fun t : T3 => a / 2 * frobNormSq (F.Q t) - b / 3 * trCube (F.Q t)) volume :=
        (hnorm_int.const_mul _).sub (htr_int.const_mul _)
      rw [integral_add hsub_int (hsq_int.const_mul _),
        integral_sub (hnorm_int.const_mul _) (htr_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    have htr_le : ∫ t : T3, trCube (F.Q t) ≤
        (1 / Real.sqrt 6) * ∫ t : T3, Real.sqrt (frobNormSq (F.Q t)) ^ 3 := by
      rw [← integral_const_mul]
      refine integral_mono htr_int (hq3_int.const_mul _) fun t => ?_
      have h := mat3_trCube_le (F.Q t) (F.hS0 t)
      unfold frobNorm at h
      linarith [show (1 / Real.sqrt 6) * Real.sqrt (frobNormSq (F.Q t)) ^ 3 =
        Real.sqrt (frobNormSq (F.Q t)) ^ 3 / Real.sqrt 6 by ring]
    have heff_eq : ∫ t : T3, effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t))) =
        ((a - 4 * L₁ * q₀ ^ 2) / 2) * (∫ t : T3, frobNormSq (F.Q t)) -
        (b / (3 * Real.sqrt 6)) * (∫ t : T3, Real.sqrt (frobNormSq (F.Q t)) ^ 3) +
        (c / 4) * (∫ t : T3, frobNormSq (F.Q t) ^ 2) := by
      have heq : (fun t : T3 => effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t)))) =
          fun t => ((a - 4 * L₁ * q₀ ^ 2) / 2) * frobNormSq (F.Q t) -
            (b / (3 * Real.sqrt 6)) * Real.sqrt (frobNormSq (F.Q t)) ^ 3 +
            (c / 4) * frobNormSq (F.Q t) ^ 2 := by
        ext t; unfold effBulkPoly
        have hsq := Real.sq_sqrt (frobNormSq_nonneg (F.Q t) (F.hS0 t).1)
        rw [hsq, show Real.sqrt (frobNormSq (F.Q t)) ^ 4 = (Real.sqrt (frobNormSq (F.Q t)) ^ 2) ^ 2 by ring, hsq]
      rw [heq]
      have hsub_int : Integrable (fun t : T3 => ((a - 4 * L₁ * q₀ ^ 2) / 2) * frobNormSq (F.Q t) -
          (b / (3 * Real.sqrt 6)) * Real.sqrt (frobNormSq (F.Q t)) ^ 3) volume :=
        (hnorm_int.const_mul _).sub (hq3_int.const_mul _)
      rw [integral_add hsub_int (hsq_int.const_mul _),
        integral_sub (hnorm_int.const_mul _) (hq3_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hbulk_eq, heff_eq]
    have hbmul := mul_le_mul_of_nonneg_left htr_le (div_nonneg (le_of_lt hb) (by norm_num : (0 : ℝ) ≤ 3))
    have hcoeff : b / 3 * (1 / Real.sqrt 6 * ∫ t : T3, Real.sqrt (frobNormSq (F.Q t)) ^ 3) =
        b / (3 * Real.sqrt 6) * ∫ t : T3, Real.sqrt (frobNormSq (F.Q t)) ^ 3 := by ring
    linarith

/-- Theorem 1(b), unique isotropic minimality: whenever `d > 1/27`
    (equivalently `a > 4 L₁ q₀² + b² / (27 c)`), every periodic `Q ∈ H¹_per(𝕋³; S₀³)` on any
    non-degenerate lattice `A` satisfies `fLdG[Q] ≥ 0`, with equality iff `Q = 0` a.e. -/
theorem isotropic_unique_minimizer {L₁ L₂ L₃ q₀ a b c : ℝ} (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c)
    (hcone : CoerciveCone L₁ L₂ L₃) (hd : (1 : ℝ) / 27 < reducedTemp a b c q₀ L₁)
    {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) :
    0 ≤ fLdG L₁ L₂ L₃ q₀ a b c F ∧
    (fLdG L₁ L₂ L₃ q₀ a b c F = 0 ↔ F.Q =ᵐ[volume] 0) := by
  have ha : 4 * L₁ * q₀ ^ 2 + b ^ 2 / (27 * c) < a :=
    (reducedTemp_gt_inv27_iff a b c q₀ L₁ hcone.1 hb hc).mpr hd
  have hmargin : 0 < (a - 4 * L₁ * q₀ ^ 2 - b ^ 2 / (27 * c)) / 2 := by linarith
  have hlb := (fLdG_lower_bound (a := a) hq0 hb hc hcone hA F).2
  have hnorm_int := integrable_frobNormSq F
  have hq3_int : Integrable (fun t : T3 => Real.sqrt (frobNormSq (F.Q t)) ^ 3) volume := by
    have hmeas : AEStronglyMeasurable (fun t : T3 => Real.sqrt (frobNormSq (F.Q t)) ^ 3) volume :=
      (Real.continuous_sqrt.comp_aestronglyMeasurable hnorm_int.aestronglyMeasurable).pow 3
    have hdom : Integrable (fun t : T3 => 1 + frobNormSq (F.Q t) ^ 2) volume :=
      (integrable_const (1 : ℝ)).add (integrable_frobNormSq_sq hA F)
    refine hdom.mono' hmeas (Eventually.of_forall fun t => ?_)
    set q := Real.sqrt (frobNormSq (F.Q t))
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    have hq4 : q ^ 4 = frobNormSq (F.Q t) ^ 2 := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = frobNormSq (F.Q t) ^ 2 := by rw [Real.sq_sqrt (frobNormSq_nonneg _ (F.hS0 t).1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq_nn 3)]
    nlinarith [sq_nonneg (q - 1), sq_nonneg (q ^ 2 - 1), hq_nn, hq4]
  have heff_int : Integrable (fun t : T3 => effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t)))) volume := by
    have heq : (fun t : T3 => effBulkPoly a L₁ q₀ b c (Real.sqrt (frobNormSq (F.Q t)))) =
        fun t => ((a - 4 * L₁ * q₀ ^ 2) / 2) * frobNormSq (F.Q t) -
          (b / (3 * Real.sqrt 6)) * Real.sqrt (frobNormSq (F.Q t)) ^ 3 +
          (c / 4) * frobNormSq (F.Q t) ^ 2 := by
      ext t; unfold effBulkPoly
      have hsq := Real.sq_sqrt (frobNormSq_nonneg (F.Q t) (F.hS0 t).1)
      rw [hsq, show Real.sqrt (frobNormSq (F.Q t)) ^ 4 = (Real.sqrt (frobNormSq (F.Q t)) ^ 2) ^ 2 by ring, hsq]
    rw [heq]
    exact ((hnorm_int.const_mul _).sub (hq3_int.const_mul _)).add ((integrable_frobNormSq_sq hA F).const_mul _)
  have hcoerc : ((a - 4 * L₁ * q₀ ^ 2 - b ^ 2 / (27 * c)) / 2) * (∫ t : T3, frobNormSq (F.Q t)) ≤
      fLdG L₁ L₂ L₃ q₀ a b c F := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono (hnorm_int.const_mul _) heff_int fun t => ?_) hlb
    set q := Real.sqrt (frobNormSq (F.Q t))
    have hq2 : q ^ 2 = frobNormSq (F.Q t) := Real.sq_sqrt (frobNormSq_nonneg _ (F.hS0 t).1)
    rw [← hq2]
    unfold effBulkPoly
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hsq6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hcomp : ((a - 4 * L₁ * q₀ ^ 2) / 2) * q ^ 2 - (b / (3 * Real.sqrt 6)) * q ^ 3 + (c / 4) * q ^ 4 =
        ((a - 4 * L₁ * q₀ ^ 2 - b ^ 2 / (27 * c)) / 2) * q ^ 2 +
          (c / 4) * (q ^ 2 - 2 * b / (3 * Real.sqrt 6 * c) * q) ^ 2 := by
      field_simp [ne_of_gt hc, hsq6_ne]
      ring_nf
      rw [hsq6]
      ring
    have hsq_nn : 0 ≤ (c / 4) * (q ^ 2 - 2 * b / (3 * Real.sqrt 6 * c) * q) ^ 2 := by positivity
    linarith
  have hnorm_nn : 0 ≤ ∫ t : T3, frobNormSq (F.Q t) :=
    integral_nonneg fun t => frobNormSq_nonneg (F.Q t) (F.hS0 t).1
  refine ⟨le_trans (mul_nonneg (le_of_lt hmargin) hnorm_nn) hcoerc, ?_⟩
  constructor
  · intro hzero
    have hle0 : ∫ t : T3, frobNormSq (F.Q t) ≤ 0 := by
      nlinarith [hcoerc, hzero, hmargin]
    have hI0 : ∫ t : T3, frobNormSq (F.Q t) = 0 := le_antisymm hle0 hnorm_nn
    have hae0 : (fun t : T3 => frobNormSq (F.Q t)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t => frobNormSq_nonneg (F.Q t) (F.hS0 t).1) hnorm_int).mp hI0
    filter_upwards [hae0] with t ht
    ext i j
    have hsum0 : ∑ a : Fin 3, ∑ b : Fin 3, F.Q t a b ^ 2 = 0 := by
      rw [← frobNormSq_eq_sum_sq (F.Q t) (F.hS0 t).1]; exact ht
    have hrow : ∑ b : Fin 3, F.Q t i b ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hsq0 : F.Q t i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hrow j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hsq0
  · intro hQ0
    have hdQ0 : ∀ i j k : Fin 3, (fun t : T3 => F.dQ i t j k) =ᵐ[volume] 0 := by
      intro i j k
      have hQjk0 : (fun t : T3 => F.Q t j k) =ᵐ[volume] 0 := by
        filter_upwards [hQ0] with t ht; simp [ht]
      have hcoeff_Q0 : ∀ n : Fin 3 → ℤ,
          UnitAddTorus.mFourierCoeff (fun t : T3 => (F.Q t j k : ℂ)) n = 0 := by
        intro n
        rw [mFourierCoeff_eq_integral]
        have hae : (fun t : T3 => UnitAddTorus.mFourier (-n) t • (F.Q t j k : ℂ)) =ᵐ[volume]
            fun _ => (0 : ℂ) := by
          filter_upwards [hQjk0] with t ht; simp [ht]
        rw [integral_congr_ae hae, integral_zero]
      have hcoeff_dQ0 : ∀ n : Fin 3 → ℤ,
          UnitAddTorus.mFourierCoeff (fun t : T3 => (F.dQ i t j k : ℂ)) n = 0 := by
        intro n
        rw [mFourierCoeff_weakGrad hA (F.hWeak j k) i n, hcoeff_Q0 n, mul_zero]
      have hI0 : ∫ t : T3, F.dQ i t j k ^ 2 = 0 := by
        have hhs := hasSum_sq_mFourierCoeff_real ((F.hWeak j k).2.1 i)
        have hzero_fn : (fun n : Fin 3 → ℤ =>
            ‖UnitAddTorus.mFourierCoeff (fun t : T3 => (F.dQ i t j k : ℂ)) n‖ ^ 2) = 0 := by
          ext n; simp [hcoeff_dQ0 n]
        rw [hzero_fn] at hhs
        exact hhs.unique hasSum_zero
      have hint_sq : Integrable (fun t : T3 => F.dQ i t j k ^ 2) volume := by
        have : (fun t => F.dQ i t j k ^ 2) = (fun t => F.dQ i t j k) * (fun t => F.dQ i t j k) := by
          ext t; simp [sq]
        rw [this]; exact ((F.hWeak j k).2.1 i).integrable_mul ((F.hWeak j k).2.1 i)
      have hae_sq := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hint_sq).mp hI0
      filter_upwards [hae_sq] with t ht
      exact sq_eq_zero_iff.mp ht
    have hgrad_dQ0 : ∀ᵐ t : T3, ∀ i j k : Fin 3, F.dQ i t j k = 0 := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
      exact hdQ0 i j k
    have hae_dens : (fun t : T3 => fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t + fBulkDensity a b c (F.Q t)) =ᵐ[volume]
        fun _ => (0 : ℝ) := by
      filter_upwards [hQ0, hgrad_dQ0] with t htQ htdQ
      have hdiv : ∀ j : Fin 3, divQ F.dQ t j = 0 := fun j => by simp [divQ, htdQ]
      have hcurl : curlQ F.dQ t = 0 := by ext a b; fin_cases a <;> simp [curlQ, htdQ]
      simp [fGradDensity, fBulkDensity, frobNormSq, frobInner, trCube, htQ, htdQ, hdiv, hcurl]
    unfold fLdG
    rw [integral_congr_ae hae_dens, integral_zero]

end CubicBluePhases
