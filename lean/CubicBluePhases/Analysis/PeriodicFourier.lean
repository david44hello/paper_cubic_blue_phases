-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubicBluePhases.Defs
public import CubicBluePhases.Algebra.HelicityDispersion
public import CubicBluePhases.Algebra.CubicTrace1D
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.PSeries

/-!
# Periodic Fourier Analysis, Integration by Parts, Helicity Parseval Diagonalization, and 1D States

Proves:
1. Agreement of `HasPeriodicWeakGrad` and `HasPeriodic1DWeakDeriv` with classical `C¹` periodic
   functions via Fubini and 1D FTC.
2. Exact Fourier differentiation `mFourierCoeff (∂_i u) n = i k_i(n) mFourierCoeff u n` in 3D and 1D.
3. Periodic `L₃` integration by parts `⟨∂_i Q_{jk} ∂_j Q_{ik}⟩ = ⟨|∇ · Q|²⟩`.
4. Full Theorem 1(a) Parseval helicity diagonalization (eq. (3.2)) and gradient lower bound
   `⟨f_grad(Q)⟩ ≥ -2 L₁ q₀² ⟨|Q|²⟩` on every non-degenerate 3-torus `ℝ³ / (A ℤ³)`.
5. 1D Sobolev embedding `H¹_per(ℝ / P ℤ) ↪ L∞ ⊂ L⁴`, exact 1D Parseval gradient lower bound,
   full Theorem 2(a) 1D cholesteric lower bound (eq. (3.6)), and canonical isometric embedding
   `extend1DTo3D : Periodic1DQField P → PeriodicQField (lattice1D P)`.
-/

public section

open MeasureTheory Complex Matrix Set
open scoped BigOperators ComplexConjugate

namespace CubicBluePhases

/-! ### 1. Torus Representatives, Periodic Lifting, and Dual Wavevectors -/

/-- The canonical measure `volume` on `UnitAddCircle` equals the normalized Haar measure
    `AddCircle.haarAddCircle` used internally by `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
theorem unitAddCircle_volume_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simpa using AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))

/-- `volume` on `UnitAddCircle` is a probability measure. -/
local instance instIsProbabilityMeasureUnitAddCircleVolume :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [unitAddCircle_volume_eq_haar]
  infer_instance

/-- On `UnitAddTorus d`, the product measure `volume` equals the product of `AddCircle.haarAddCircle`. -/
theorem unitAddTorus_volume_eq_haar {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)) =
      Measure.pi (fun _ : d => AddCircle.haarAddCircle) := by
  change Measure.pi (fun _ : d => (volume : Measure UnitAddCircle)) = _
  simp_rw [unitAddCircle_volume_eq_haar]

/-- Bridge expressing `UnitAddTorus.mFourierCoeff` as an integral with respect to `volume`. -/
theorem mFourierCoeff_eq_integral {d : Type*} [Fintype d]
    (f : UnitAddTorus d → ℂ) (n : d → ℤ) :
    UnitAddTorus.mFourierCoeff f n =
      ∫ t : UnitAddTorus d, UnitAddTorus.mFourier (-n) t • f t := by
  unfold UnitAddTorus.mFourierCoeff
  congr 1
  exact (unitAddTorus_volume_eq_haar (d := d)).symm

private lemma integrable_add' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun t => f t + g t) μ :=
  hf.add hg

private lemma integrable_mul' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => f t * g t) μ :=
  hf.integrable_mul hg

private lemma integrable_sq' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun t => f t ^ 2) μ := by
  simpa [sq] using integrable_mul' hf hf

private lemma integrable_mul_C' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => f t * g t) μ :=
  hf.integrable_mul hg

theorem torusRep_mem_Ioc (t : T3) (j : Fin 3) : torusRep t j ∈ Ioc (0 : ℝ) 1 := by
  simpa [torusRep] using
    (UnitAddTorus.measurableEquivPiIoc (b := fun _ : Fin 3 => (0 : ℝ)) t).property j

theorem torus1Rep_mem_Ioc (t : T1) : torus1Rep t ∈ Ioc (0 : ℝ) 1 := by
  simpa [torus1Rep] using
    (UnitAddTorus.measurableEquivPiIoc (b := fun _ : Fin 1 => (0 : ℝ)) t).property 0

theorem mk_torusRep (t : T3) : (fun j : Fin 3 => (torusRep t j : UnitAddCircle)) = t := by
  have h := (UnitAddTorus.measurableEquivPiIoc (b := fun _ : Fin 3 => (0 : ℝ))).symm_apply_apply t
  simp only [torusRep, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at h ⊢
  exact h

theorem mk_torus1Rep (t : T1) : (fun _ : Fin 1 => (torus1Rep t : UnitAddCircle)) = t := by
  have h := (UnitAddTorus.measurableEquivPiIoc (b := fun _ : Fin 1 => (0 : ℝ))).symm_apply_apply t
  ext i
  fin_cases i
  have h0 := congr_fun h 0
  simp only [torus1Rep, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at h0 ⊢
  exact h0

theorem torusRep_of_mem_Ioc {y : Vec3} (hy : ∀ j : Fin 3, y j ∈ Ioc (0 : ℝ) 1) :
    torusRep (fun j : Fin 3 => (y j : UnitAddCircle)) = y := by
  let ysub : {x : Fin 3 → ℝ // ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)} :=
    ⟨y, fun j => by simpa using hy j⟩
  have h := (UnitAddTorus.measurableEquivPiIoc (b := fun _ : Fin 3 => (0 : ℝ))).apply_symm_apply ysub
  ext j
  have hj := congr_fun (congr_arg Subtype.val h) j
  simpa [torusRep, ysub, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using hj

theorem torus1Rep_of_mem_Ioc {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    torus1Rep (fun _ : Fin 1 => (y : UnitAddCircle)) = y := by
  let ysub : {x : Fin 1 → ℝ // ∀ j, x j ∈ Ioc (0 : ℝ) (0 + 1)} :=
    ⟨fun _ => y, fun _ => by simpa using hy⟩
  have h := (UnitAddTorus.measurableEquivPiIoc (b := fun _ : Fin 1 => (0 : ℝ))).apply_symm_apply ysub
  have hj := congr_fun (congr_arg Subtype.val h) 0
  simpa [torus1Rep, ysub, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using hj

/-- Two real numbers with the same image in `UnitAddCircle` differ by an integer. -/
theorem exists_int_sub_of_coe_eq {x y : ℝ}
    (h : (x : UnitAddCircle) = (y : UnitAddCircle)) : ∃ m : ℤ, x = y + (m : ℝ) := by
  rw [QuotientAddGroup.eq] at h
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have : -x + y = (k : ℝ) := hk.symm
  push_cast
  linarith

theorem lift_eq_of_isLatticePeriodic {A : Mat3} {φ : Vec3 → ℝ} (hper : IsLatticePeriodic A φ)
    (y : Vec3) :
    φ (A.mulVec (torusRep (fun j => (y j : UnitAddCircle)))) = φ (A.mulVec y) := by
  have hdiff : ∀ j : Fin 3, ∃ m : ℤ,
      torusRep (fun j => (y j : UnitAddCircle)) j = y j + (m : ℝ) := by
    intro j
    apply exists_int_sub_of_coe_eq
    have h := congr_fun (mk_torusRep (fun j => (y j : UnitAddCircle))) j
    exact h
  choose m hm using hdiff
  have hvec : torusRep (fun j => (y j : UnitAddCircle)) = y + fun j => (m j : ℝ) := by
    ext j; exact hm j
  rw [hvec, Matrix.mulVec_add]
  exact hper (A.mulVec y) m

theorem lift1D_eq_of_periodic {P : ℝ} {φ : ℝ → ℝ} (hper : ∀ z : ℝ, φ (z + P) = φ z) (y : ℝ) :
    φ (P * torus1Rep (fun _ : Fin 1 => (y : UnitAddCircle))) = φ (P * y) := by
  have hperZ : ∀ (z : ℝ) (m : ℤ), φ (z + (m : ℝ) * P) = φ z := by
    intro z m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have : z + (((k : ℤ) + 1 : ℤ) : ℝ) * P = (z + ((k : ℤ) : ℝ) * P) + P := by push_cast; ring
      rw [this, hper, ih]
    | pred k ih =>
      have : z + ((-(k : ℤ) - 1 : ℤ) : ℝ) * P + P = z + ((-(k : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
      rw [← hper (z + ((-(k : ℤ) - 1 : ℤ) : ℝ) * P), this, ih]
  have hcoe : (torus1Rep (fun _ : Fin 1 => (y : UnitAddCircle)) : UnitAddCircle) =
      (y : UnitAddCircle) := by
    simpa using congr_fun (mk_torus1Rep (fun _ : Fin 1 => (y : UnitAddCircle))) 0
  obtain ⟨m, hm⟩ := exists_int_sub_of_coe_eq hcoe
  rw [hm, mul_add, mul_comm P (m : ℝ)]
  exact hperZ (P * y) m

theorem continuous_liftPeriodic3 {A : Mat3} {φ : Vec3 → ℝ}
    (hcont : Continuous φ) (hper : IsLatticePeriodic A φ) :
    Continuous (fun t : T3 => φ (A.mulVec (torusRep t))) := by
  let q : Vec3 → T3 := fun y j => (y j : UnitAddCircle)
  have hq_quot : Topology.IsQuotientMap q := by
    have h1 : ∀ j : Fin 3, IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
      fun _ => QuotientAddGroup.isOpenQuotientMap_mk
    have h2 : IsOpenQuotientMap q :=
      IsOpenQuotientMap.piMap (fun j => h1 j)
    exact h2.isQuotientMap
  rw [hq_quot.continuous_iff]
  have heq : ((fun t : T3 => φ (A.mulVec (torusRep t))) ∘ q) = fun y => φ (A.mulVec y) := by
    ext y; exact lift_eq_of_isLatticePeriodic hper y
  rw [heq]
  exact hcont.comp (Matrix.mulVecLin A).continuous_of_finiteDimensional

theorem continuous_liftPeriodic1 {P : ℝ} {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hper : ∀ z : ℝ, φ (z + P) = φ z) :
    Continuous (fun t : T1 => φ (P * torus1Rep t)) := by
  let q : (Fin 1 → ℝ) → T1 := fun y j => (y j : UnitAddCircle)
  have hq_quot : Topology.IsQuotientMap q :=
    (IsOpenQuotientMap.piMap (fun _ : Fin 1 =>
      QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap
  rw [hq_quot.continuous_iff]
  have heq : ((fun t : T1 => φ (P * torus1Rep t)) ∘ q) = fun y => φ (P * y 0) := by
    ext y
    change φ (P * torus1Rep (q y)) = φ (P * y 0)
    have hqeq : q y = fun _ : Fin 1 => (y 0 : UnitAddCircle) := by
      ext i; fin_cases i; rfl
    rw [hqeq]
    exact lift1D_eq_of_periodic hper (y 0)
  rw [heq]
  exact hcont.comp (continuous_const.mul (continuous_apply 0))

theorem vecDot_dualWavevec_mulVec {A : Mat3} (hA : A.det ≠ 0) (n : Fin 3 → ℤ) (y : Vec3) :
    vecDot (dualWavevec A n) (A.mulVec y) = 2 * Real.pi * ∑ j : Fin 3, (n j : ℝ) * y j := by
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  unfold vecDot dualWavevec
  simp only [Matrix.mulVec, dotProduct]
  have h1 : ∀ j l : Fin 3, ∑ i : Fin 3, A⁻¹ j i * A i l = if j = l then 1 else 0 := by
    intro j l
    have := congr_fun (congr_fun hinv j) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ i : Fin 3, (2 * Real.pi * ∑ j : Fin 3, A⁻¹ j i * (n j : ℝ)) * ∑ l : Fin 3, A i l * y l
      = 2 * Real.pi * ∑ j : Fin 3, ∑ l : Fin 3,
          (n j : ℝ) * y l * (∑ i : Fin 3, A⁻¹ j i * A i l) := by
        simp only [Fin.sum_univ_three]
        ring
    _ = 2 * Real.pi * ∑ j : Fin 3, (n j : ℝ) * y j := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [h1 j]
        simp

theorem dualWavevec_ne_zero {A : Mat3} (hA : A.det ≠ 0) {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    dualWavevec A n ≠ 0 := by
  intro hzero
  apply hn
  ext j
  have hdot := vecDot_dualWavevec_mulVec hA n (Pi.single j 1)
  rw [hzero] at hdot
  have hlhs : vecDot 0 (A.mulVec (Pi.single j 1)) = 0 := by simp [vecDot]
  rw [hlhs] at hdot
  have hrhs : ∑ l : Fin 3, (n l : ℝ) * (Pi.single j (1 : ℝ) : Vec3) l = (n j : ℝ) := by
    simp [Pi.single_apply]
  rw [hrhs] at hdot
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hnj : (n j : ℝ) = 0 := by
    rcases mul_eq_zero.mp hdot.symm with h | h
    · exact absurd h hpi
    · exact h
  exact_mod_cast hnj

theorem dualWavevec_zero (A : Mat3) : dualWavevec A 0 = 0 := by
  ext i
  simp [dualWavevec]

theorem vecNorm_pos_of_ne_zero {v : Vec3} (hv : v ≠ 0) : 0 < vecNorm v := by
  unfold vecNorm vecNormSq vecDot
  apply Real.sqrt_pos.mpr
  have hne : ∃ i : Fin 3, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hne
  have hsq : 0 < v i * v i := mul_self_pos.mpr hi
  have hle : v i * v i ≤ ∑ j : Fin 3, v j * v j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  linarith

theorem mFourier_eq_exp_dualWavevec {A : Mat3} (hA : A.det ≠ 0) (n : Fin 3 → ℤ) (t : T3) :
    UnitAddTorus.mFourier n t =
      Complex.exp (Complex.I * (vecDot (dualWavevec A n) (A.mulVec (torusRep t)) : ℂ)) := by
  have hmk := mk_torusRep t
  conv_lhs => rw [← hmk]
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simp only [AddCircle.fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  rw [vecDot_dualWavevec_mulVec hA n (torusRep t)]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [div_one]
  ring

theorem mFourier_neg_eq_cos_sub_sin {A : Mat3} (hA : A.det ≠ 0) (n : Fin 3 → ℤ) (t : T3) :
    UnitAddTorus.mFourier (-n) t =
      (Real.cos (vecDot (dualWavevec A n) (A.mulVec (torusRep t))) : ℂ) -
      Complex.I * (Real.sin (vecDot (dualWavevec A n) (A.mulVec (torusRep t))) : ℂ) := by
  rw [mFourier_eq_exp_dualWavevec hA (-n) t]
  have hneg : vecDot (dualWavevec A (-n)) (A.mulVec (torusRep t)) =
      -vecDot (dualWavevec A n) (A.mulVec (torusRep t)) := by
    rw [vecDot_dualWavevec_mulVec hA (-n), vecDot_dualWavevec_mulVec hA n]
    simp [Finset.sum_neg_distrib]
  rw [hneg]
  set θ := vecDot (dualWavevec A n) (A.mulVec (torusRep t))
  have hexp : Complex.I * ((-θ : ℝ) : ℂ) = (-θ : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  simp [Complex.cos_neg, Complex.sin_neg]
  ring

theorem mFourier1D_neg_eq_cos_sub_sin {P : ℝ} (hP : 0 < P) (n : Fin 1 → ℤ) (t : T1) :
    UnitAddTorus.mFourier (-n) t =
      (Real.cos ((2 * Real.pi * (n 0 : ℝ) / P) * (P * torus1Rep t)) : ℂ) -
      Complex.I * (Real.sin ((2 * Real.pi * (n 0 : ℝ) / P) * (P * torus1Rep t)) : ℂ) := by
  have hmk := mk_torus1Rep t
  conv_lhs => rw [← hmk]
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simp only [Fin.prod_univ_one, Pi.neg_apply, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
  set θ := (2 * Real.pi * (n 0 : ℝ) / P) * (P * torus1Rep t)
  have hθ : θ = 2 * Real.pi * (n 0 : ℝ) * torus1Rep t := by
    dsimp [θ]; field_simp [ne_of_gt hP]
  have hexp : (2 * ↑Real.pi * Complex.I * ↑(-n 0) * ↑(torus1Rep t) : ℂ) =
      (-θ : ℂ) * Complex.I := by
    rw [hθ]; push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  simp [Complex.cos_neg, Complex.sin_neg]
  ring

/-! ### 2. Agreement with Classical `C¹` Periodic Functions -/

/-- A `ℤ³`-periodic `C¹` function on `ℝ³` has zero integral of each coordinate partial derivative
    over `T3`. -/
theorem integral_partialDeriv_periodic_zero {h : Vec3 → ℝ}
    (hC1 : ContDiff ℝ 1 h)
    (hper : ∀ (y : Vec3) (m : Fin 3 → ℤ), h (y + fun j => (m j : ℝ)) = h y)
    (j : Fin 3) :
    ∫ t : T3, partialDeriv3 j h (torusRep t) = 0 := by
  -- Show the integrand is continuous on T3
  have hper_dj : IsLatticePeriodic (1 : Mat3) (partialDeriv3 j h) := by
    intro y m
    have hshift : (fun z : Vec3 => h (z + fun l => (m l : ℝ))) = h := by
      ext z; exact hper z m
    have hfd : fderiv ℝ (fun z : Vec3 => h (z + fun l => (m l : ℝ))) y =
        fderiv ℝ h (y + fun l => (m l : ℝ)) := by
      have hd : DifferentiableAt ℝ h (y + fun l => (m l : ℝ)) :=
        hC1.differentiable one_ne_zero _
      have htr : HasFDerivAt (fun z : Vec3 => z + fun l => (m l : ℝ)) (ContinuousLinearMap.id ℝ Vec3) y :=
        (hasFDerivAt_id y).add_const _
      have hc : HasFDerivAt (fun z : Vec3 => h (z + fun l => (m l : ℝ)))
          (fderiv ℝ h (y + fun l => (m l : ℝ))) y := by
        simpa [Function.comp_def] using hd.hasFDerivAt.comp y htr
      exact hc.fderiv
    have h1 : fderiv ℝ h (y + fun l => (m l : ℝ)) = fderiv ℝ h y := by
      simpa [hshift] using hfd.symm
    simp only [partialDeriv3, Matrix.one_mulVec, h1]
  have hcont_dj : Continuous (partialDeriv3 j h) := by
    unfold partialDeriv3
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
      (hC1.continuous_fderiv one_ne_zero)
  have hcont_lift : Continuous (fun t : T3 => partialDeriv3 j h (torusRep t)) := by
    simpa [Matrix.one_mulVec] using continuous_liftPeriodic3 hcont_dj hper_dj
  have hint : Integrable (fun t : T3 => partialDeriv3 j h (torusRep t)) volume :=
    hcont_lift.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Use Fubini via `measurePreserving_piFinSuccAbove` to integrate along coordinate `j` first
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) j
  rw [← hmp.symm.integral_comp']
  have hint_prod : Integrable (fun p : UnitAddCircle × (Fin 2 → UnitAddCircle) =>
      partialDeriv3 j h (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) j).symm p)))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ j).symm.measurableEmbedding).mpr hint
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_prod]
  -- For every fixed `u : Fin 2 → UnitAddCircle`, the inner 1D integral vanishes by FTC
  have hinner : ∀ u : Fin 2 → UnitAddCircle,
      ∫ s : UnitAddCircle,
        partialDeriv3 j h (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) j).symm (s, u))) = 0 := by
    intro u
    -- Express the integral over `UnitAddCircle` as an interval integral over `[0, 1]`
    rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    -- Lift `u` to `y_u : Fin 2 → ℝ`
    let yu : Fin 2 → ℝ := fun k => (AddCircle.equivIoc 1 0 (u k)).val
    let γ : ℝ → Vec3 := fun r => j.insertNth r yu
    have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (Pi.single j (1 : ℝ)) r := by
      intro r
      rw [hasDerivAt_iff_hasFDerivAt]
      have hpi : HasFDerivAt γ (ContinuousLinearMap.pi fun l =>
          ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single j (1 : ℝ) : Vec3) l)) r := by
        rw [hasFDerivAt_pi]
        intro l
        by_cases hlj : l = j
        · subst hlj
          simpa [γ, Pi.single_eq_same] using (hasDerivAt_id' r).hasFDerivAt
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
          simpa [γ, Pi.single_eq_of_ne (Fin.succAbove_ne j k)] using (hasDerivAt_const r (yu k)).hasFDerivAt
      convert hpi using 1
      ext t
      simp [ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply]
    have hcomp_deriv : ∀ r : ℝ, HasDerivAt (fun r => h (γ r)) (partialDeriv3 j h (γ r)) r := by
      intro r
      have hf : HasFDerivAt h (fderiv ℝ h (γ r)) (γ r) :=
        (hC1.differentiable one_ne_zero (γ r)).hasFDerivAt
      exact hf.comp_hasDerivAt r (hγ_deriv r)
    have hagree : ∀ r ∈ Ioc (0 : ℝ) 1,
        partialDeriv3 j h (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) j).symm ((r : UnitAddCircle), u))) =
        partialDeriv3 j h (γ r) := by
      intro r hr
      have hmk : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) j).symm ((r : UnitAddCircle), u) =
          fun l => (γ r l : UnitAddCircle) := by
        ext l
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
        by_cases hlj : l = j
        · subst hlj; simp [γ]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
          simp only [γ, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove, yu]
          exact ((AddCircle.equivIoc 1 0).symm_apply_apply (u k)).symm
      rw [hmk]
      simpa [Matrix.one_mulVec] using lift_eq_of_isLatticePeriodic hper_dj (γ r)
    have hcongr : ∫ r in (0 : ℝ)..1,
        partialDeriv3 j h (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) j).symm ((r : UnitAddCircle), u))) =
        ∫ r in (0 : ℝ)..1, partialDeriv3 j h (γ r) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with r hr
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      exact hagree r hr
    rw [hcongr]
    have hcont_γ : Continuous (fun r : ℝ => partialDeriv3 j h (γ r)) := by
      refine hcont_dj.comp ?_
      rw [continuous_pi_iff]
      intro l
      by_cases hlj : l = j
      · subst hlj; simp only [γ, Fin.insertNth_apply_same]; exact continuous_id
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
        simp only [γ, Fin.insertNth_apply_succAbove]; exact continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hcomp_deriv r)
      (hcont_γ.intervalIntegrable 0 1)]
    have hγ1 : γ 1 = γ 0 + fun l => ((Pi.single j (1 : ℤ) : Fin 3 → ℤ) l : ℝ) := by
      ext l
      by_cases hlj : l = j
      · subst hlj; simp [γ]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
        simp [γ]
    rw [hγ1, hper (γ 0) (Pi.single j 1), sub_self]
  simp_rw [hinner]
  simp

/-- Every classical `C¹` `Λ`-periodic function satisfies `HasPeriodicWeakGrad` with its classical
    partial derivatives. -/
theorem hasPeriodicWeakGrad_of_contDiff {A : Mat3} (hA : A.det ≠ 0) {φ : Vec3 → ℝ}
    (hC1 : ContDiff ℝ 1 φ) (hper : IsLatticePeriodic A φ) :
    HasPeriodicWeakGrad A (fun t => φ (A.mulVec (torusRep t)))
      (fun i t => partialDeriv3 i φ (A.mulVec (torusRep t))) := by
  have hper_d : ∀ i : Fin 3, IsLatticePeriodic A (partialDeriv3 i φ) := by
    intro i x m
    have hshift : (fun z : Vec3 => φ (z + A.mulVec (fun l => (m l : ℝ)))) = φ := by
      ext z; exact hper z m
    have hfd : fderiv ℝ (fun z : Vec3 => φ (z + A.mulVec (fun l => (m l : ℝ)))) x =
        fderiv ℝ φ (x + A.mulVec (fun l => (m l : ℝ))) := by
      have hd : DifferentiableAt ℝ φ (x + A.mulVec (fun l => (m l : ℝ))) :=
        hC1.differentiable one_ne_zero _
      have htr : HasFDerivAt (fun z : Vec3 => z + A.mulVec (fun l => (m l : ℝ)))
          (ContinuousLinearMap.id ℝ Vec3) x := (hasFDerivAt_id x).add_const _
      have hc : HasFDerivAt (fun z : Vec3 => φ (z + A.mulVec (fun l => (m l : ℝ))))
          (fderiv ℝ φ (x + A.mulVec (fun l => (m l : ℝ)))) x := by
        simpa [Function.comp_def] using hd.hasFDerivAt.comp x htr
      exact hc.fderiv
    have h1 : fderiv ℝ φ (x + A.mulVec (fun l => (m l : ℝ))) = fderiv ℝ φ x := by
      simpa [hshift] using hfd.symm
    simp [partialDeriv3, h1]
  have hcont_u : Continuous (fun t : T3 => φ (A.mulVec (torusRep t))) :=
    continuous_liftPeriodic3 hC1.continuous hper
  have hcont_g : ∀ i : Fin 3, Continuous (fun t : T3 => partialDeriv3 i φ (A.mulVec (torusRep t))) := by
    intro i
    have hci : Continuous (partialDeriv3 i φ) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp (hC1.continuous_fderiv one_ne_zero)
    exact continuous_liftPeriodic3 hci (hper_d i)
  refine ⟨hcont_u.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun i => (hcont_g i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    ?_⟩
  intro ψ hψC1 hψper
  have hψper_d : ∀ i : Fin 3, IsLatticePeriodic A (partialDeriv3 i ψ) := by
    intro i x m
    have hshift : (fun z : Vec3 => ψ (z + A.mulVec (fun l => (m l : ℝ)))) = ψ := by
      ext z; exact hψper z m
    have hfd : fderiv ℝ (fun z : Vec3 => ψ (z + A.mulVec (fun l => (m l : ℝ)))) x =
        fderiv ℝ ψ (x + A.mulVec (fun l => (m l : ℝ))) := by
      have hd : DifferentiableAt ℝ ψ (x + A.mulVec (fun l => (m l : ℝ))) :=
        hψC1.differentiable one_ne_zero _
      have htr : HasFDerivAt (fun z : Vec3 => z + A.mulVec (fun l => (m l : ℝ)))
          (ContinuousLinearMap.id ℝ Vec3) x := (hasFDerivAt_id x).add_const _
      have hc : HasFDerivAt (fun z : Vec3 => ψ (z + A.mulVec (fun l => (m l : ℝ))))
          (fderiv ℝ ψ (x + A.mulVec (fun l => (m l : ℝ)))) x := by
        simpa [Function.comp_def] using hd.hasFDerivAt.comp x htr
      exact hc.fderiv
    have h1 : fderiv ℝ ψ (x + A.mulVec (fun l => (m l : ℝ))) = fderiv ℝ ψ x := by
      simpa [hshift] using hfd.symm
    simp [partialDeriv3, h1]
  -- Define `h(y) = φ(A y) * ψ(A y)`, which is `C¹` and `ℤ³`-periodic
  let L : Vec3 →L[ℝ] Vec3 := (Matrix.mulVecLin A).toContinuousLinearMap
  let h : Vec3 → ℝ := fun y => φ (L y) * ψ (L y)
  have hC1_h : ContDiff ℝ 1 h :=
    (hC1.comp L.contDiff).mul (hψC1.comp L.contDiff)
  have hper_h : ∀ (y : Vec3) (m : Fin 3 → ℤ), h (y + fun l => (m l : ℝ)) = h y := by
    intro y m
    simp only [h, L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_add]
    rw [hper, hψper]
  -- Compute `partialDeriv3 j h y` by chain + product rule
  have hpd_h : ∀ (j : Fin 3) (y : Vec3),
      partialDeriv3 j h y =
        ∑ i : Fin 3, A i j *
          (partialDeriv3 i φ (A.mulVec y) * ψ (A.mulVec y) +
           φ (A.mulVec y) * partialDeriv3 i ψ (A.mulVec y)) := by
    intro j y
    have hf1 : HasFDerivAt (fun z => φ (L z)) ((fderiv ℝ φ (L y)).comp L) y :=
      ((hC1.differentiable one_ne_zero (L y)).hasFDerivAt).comp y L.hasFDerivAt
    have hf2 : HasFDerivAt (fun z => ψ (L z)) ((fderiv ℝ ψ (L y)).comp L) y :=
      ((hψC1.differentiable one_ne_zero (L y)).hasFDerivAt).comp y L.hasFDerivAt
    have hfh : HasFDerivAt h
        (φ (L y) • ((fderiv ℝ ψ (L y)).comp L) + ψ (L y) • ((fderiv ℝ φ (L y)).comp L)) y :=
      hf1.mul hf2
    unfold partialDeriv3
    rw [hfh.fderiv]
    change φ (L y) * (fderiv ℝ ψ (L y)) (L (Pi.single j 1)) +
        ψ (L y) * (fderiv ℝ φ (L y)) (L (Pi.single j 1)) = _
    have hLvec : L (Pi.single j (1 : ℝ)) = ∑ i : Fin 3, A i j • Pi.single i (1 : ℝ) := by
      ext k
      simp [L, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hLvec, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- Let `I i = ∫ t, (g_i t * ψ(A t) + u t * ∂_i ψ(A t))`
  let F : Fin 3 → T3 → ℝ := fun i t =>
    partialDeriv3 i φ (A.mulVec (torusRep t)) * ψ (A.mulVec (torusRep t)) +
    φ (A.mulVec (torusRep t)) * partialDeriv3 i ψ (A.mulVec (torusRep t))
  have hF_int : ∀ i : Fin 3, Integrable (F i) volume := by
    intro i
    have hcont_ψ := continuous_liftPeriodic3 hψC1.continuous hψper
    have hcont_dψ := continuous_liftPeriodic3
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp (hψC1.continuous_fderiv one_ne_zero))
      (hψper_d i)
    have hcontF : Continuous (F i) := ((hcont_g i).mul hcont_ψ).add (hcont_u.mul hcont_dψ)
    exact hcontF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_zero : ∀ j : Fin 3, ∑ i : Fin 3, A i j * (∫ t : T3, F i t) = 0 := by
    intro j
    have hz := integral_partialDeriv_periodic_zero hC1_h hper_h j
    simp_rw [hpd_h j] at hz
    rw [integral_finsetSum _ (fun i _ => (hF_int i).const_mul (A i j))] at hz
    simpa [integral_const_mul] using hz
  -- Multiply by `A⁻¹` to deduce `∫ t, F l t = 0` for every `l`
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  intro l
  have hFl_zero : ∫ t : T3, F l t = 0 := by
    have hcomb : ∑ j : Fin 3, A⁻¹ j l * (∑ i : Fin 3, A i j * (∫ t : T3, F i t)) = 0 := by
      simp [hsum_zero]
    have hre : ∑ j : Fin 3, A⁻¹ j l * (∑ i : Fin 3, A i j * (∫ t : T3, F i t)) =
        ∑ i : Fin 3, (∑ j : Fin 3, A i j * A⁻¹ j l) * (∫ t : T3, F i t) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hre] at hcomb
    have h1 : ∀ i : Fin 3, ∑ j : Fin 3, A i j * A⁻¹ j l = if i = l then 1 else 0 := by
      intro i
      have := congr_fun (congr_fun hinv i) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [h1] at hcomb
    simpa using hcomb
  have hterm1 : Integrable (fun t : T3 =>
      partialDeriv3 l φ (A.mulVec (torusRep t)) * ψ (A.mulVec (torusRep t))) volume :=
    ((hcont_g l).mul (continuous_liftPeriodic3 hψC1.continuous hψper)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm2 : Integrable (fun t : T3 =>
      φ (A.mulVec (torusRep t)) * partialDeriv3 l ψ (A.mulVec (torusRep t))) volume :=
    (hcont_u.mul (continuous_liftPeriodic3
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).continuous.comp (hψC1.continuous_fderiv one_ne_zero))
      (hψper_d l))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ t : T3, F l t =
      (∫ t : T3, partialDeriv3 l φ (A.mulVec (torusRep t)) * ψ (A.mulVec (torusRep t))) +
      (∫ t : T3, φ (A.mulVec (torusRep t)) * partialDeriv3 l ψ (A.mulVec (torusRep t))) :=
    integral_add hterm1 hterm2
  dsimp only
  linarith

/-- Every classical `C¹` `P`-periodic 1D function satisfies `HasPeriodic1DWeakDeriv` with its
    classical derivative. -/
theorem hasPeriodic1DWeakDeriv_of_contDiff {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hC1 : ContDiff ℝ 1 φ) (hper : ∀ z : ℝ, φ (z + P) = φ z) :
    HasPeriodic1DWeakDeriv P (fun t => φ (P * torus1Rep t))
      (fun t => deriv φ (P * torus1Rep t)) := by
  have hper_d : ∀ z : ℝ, deriv φ (z + P) = deriv φ z := by
    intro z
    have hshift : (fun w : ℝ => φ (w + P)) = φ := funext hper
    have hd : HasDerivAt (fun w : ℝ => φ (w + P)) (deriv φ (z + P)) z := by
      have hadd : HasDerivAt (fun w : ℝ => w + P) 1 z := (hasDerivAt_id' z).add_const P
      have hc := ((hC1.differentiable one_ne_zero (z + P)).hasDerivAt).comp z hadd
      simpa only [Function.comp_def, mul_one] using hc
    rw [hshift] at hd
    exact hd.deriv.symm
  have hcont_u := continuous_liftPeriodic1 hC1.continuous hper
  have hcont_g := continuous_liftPeriodic1 (hC1.continuous_deriv le_rfl) hper_d
  refine ⟨hcont_u.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hcont_g.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  intro ψ hψC1 hψper
  have hψper_d : ∀ z : ℝ, deriv ψ (z + P) = deriv ψ z := by
    intro z
    have hshift : (fun w : ℝ => ψ (w + P)) = ψ := funext hψper
    have hd : HasDerivAt (fun w : ℝ => ψ (w + P)) (deriv ψ (z + P)) z := by
      have hadd : HasDerivAt (fun w : ℝ => w + P) 1 z := (hasDerivAt_id' z).add_const P
      have hc := ((hψC1.differentiable one_ne_zero (z + P)).hasDerivAt).comp z hadd
      simpa only [Function.comp_def, mul_one] using hc
    rw [hshift] at hd
    exact hd.deriv.symm
  let F : T1 → ℝ := fun t =>
    deriv φ (P * torus1Rep t) * ψ (P * torus1Rep t) +
    φ (P * torus1Rep t) * deriv ψ (P * torus1Rep t)
  have hterm1 : Integrable (fun t : T1 => deriv φ (P * torus1Rep t) * ψ (P * torus1Rep t)) volume :=
    (hcont_g.mul (continuous_liftPeriodic1 hψC1.continuous hψper)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hterm2 : Integrable (fun t : T1 => φ (P * torus1Rep t) * deriv ψ (P * torus1Rep t)) volume :=
    (hcont_u.mul (continuous_liftPeriodic1 (hψC1.continuous_deriv le_rfl) hψper_d)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- Rewrite integral over `T1` as interval integral over `[0, 1]`
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hF_zero : ∫ t : T1, F t = 0 := by
    have hrew : ∫ t : T1, F t = ∫ s : UnitAddCircle, F (fun _ => s) := by
      rw [← hmp1.symm.integral_comp']
      rfl
    rw [hrew, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    let f : ℝ → ℝ := fun r => φ (P * r) * ψ (P * r)
    have hf_deriv : ∀ r : ℝ, HasDerivAt f (P * (deriv φ (P * r) * ψ (P * r) + φ (P * r) * deriv ψ (P * r))) r := by
      intro r
      have h1 : HasDerivAt (fun r => φ (P * r)) (deriv φ (P * r) * P) r := by
        have hc := ((hC1.differentiable one_ne_zero (P * r)).hasDerivAt).comp r
          ((hasDerivAt_id r).const_mul P)
        simpa only [Function.comp_def, mul_one] using hc
      have h2 : HasDerivAt (fun r => ψ (P * r)) (deriv ψ (P * r) * P) r := by
        have hc := ((hψC1.differentiable one_ne_zero (P * r)).hasDerivAt).comp r
          ((hasDerivAt_id r).const_mul P)
        simpa only [Function.comp_def, mul_one] using hc
      convert h1.mul h2 using 1
      ring
    have hcongr : ∫ r in (0 : ℝ)..1, F (fun _ => (r : UnitAddCircle)) =
        ∫ r in (0 : ℝ)..1, (deriv φ (P * r) * ψ (P * r) + φ (P * r) * deriv ψ (P * r)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with r hr
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      simp only [F, torus1Rep_of_mem_Ioc hr]
    rw [hcongr]
    have hmul : P * ∫ r in (0 : ℝ)..1, (deriv φ (P * r) * ψ (P * r) + φ (P * r) * deriv ψ (P * r)) = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      have hcont_int : Continuous (fun r : ℝ =>
          P * (deriv φ (P * r) * ψ (P * r) + φ (P * r) * deriv ψ (P * r))) := by
        have hlin : Continuous (fun r : ℝ => P * r) := continuous_const.mul continuous_id
        exact continuous_const.mul
          ((((hC1.continuous_deriv le_rfl).comp hlin).mul (hψC1.continuous.comp hlin)).add
           ((hC1.continuous.comp hlin).mul ((hψC1.continuous_deriv le_rfl).comp hlin)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hf_deriv r)
        (hcont_int.intervalIntegrable 0 1)]
      simp only [f, mul_one, mul_zero]
      have hp1 : φ P = φ 0 := by simpa using hper 0
      have hp2 : ψ P = ψ 0 := by simpa using hψper 0
      rw [hp1, hp2, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h (ne_of_gt hP)
    · exact h
  have hsplit : ∫ t : T1, F t =
      (∫ t : T1, deriv φ (P * torus1Rep t) * ψ (P * torus1Rep t)) +
      (∫ t : T1, φ (P * torus1Rep t) * deriv ψ (P * torus1Rep t)) :=
    integral_add hterm1 hterm2
  dsimp only
  linarith

/-! ### 3. Fourier Differentiation of Weak Gradients (3D and 1D) -/

theorem mFourierCoeff_weakGrad {A : Mat3} (hA : A.det ≠ 0) {u : T3 → ℝ} {g : Fin 3 → T3 → ℝ}
    (hweak : HasPeriodicWeakGrad A u g) (i : Fin 3) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t => (g i t : ℂ)) n =
      Complex.I * (dualWavevec A n i : ℂ) * UnitAddTorus.mFourierCoeff (fun t => (u t : ℂ)) n := by
  set k := dualWavevec A n
  let φc : Vec3 → ℝ := fun x => Real.cos (vecDot k x)
  let φs : Vec3 → ℝ := fun x => Real.sin (vecDot k x)
  let L : Vec3 →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap
    { toFun := fun x => vecDot k x
      map_add' := fun x y => by simp [vecDot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [vecDot, Finset.mul_sum, mul_left_comm] })
  have hL_eq : ∀ x, L x = vecDot k x := fun _ => rfl
  have hφc_C1 : ContDiff ℝ 1 φc := Real.contDiff_cos.comp L.contDiff
  have hφs_C1 : ContDiff ℝ 1 φs := Real.contDiff_sin.comp L.contDiff
  have hper_shift : ∀ (x : Vec3) (m : Fin 3 → ℤ),
      vecDot k (x + A.mulVec (fun j => (m j : ℝ))) =
        vecDot k x + ((∑ j : Fin 3, n j * m j : ℤ) : ℝ) * (2 * Real.pi) := by
    intro x m
    have hadd : vecDot k (x + A.mulVec (fun j => (m j : ℝ))) =
        vecDot k x + vecDot k (A.mulVec (fun j => (m j : ℝ))) := by
      simp [vecDot, mul_add, Finset.sum_add_distrib]
    rw [hadd, vecDot_dualWavevec_mulVec hA n]
    push_cast
    ring
  have hφc_per : IsLatticePeriodic A φc := by
    intro x m
    simp only [φc, hper_shift]
    exact Real.cos_add_int_mul_two_pi _ _
  have hφs_per : IsLatticePeriodic A φs := by
    intro x m
    simp only [φs, hper_shift]
    exact Real.sin_add_int_mul_two_pi _ _
  have hpd_c : ∀ x : Vec3, partialDeriv3 i φc x = -k i * Real.sin (vecDot k x) := by
    intro x
    have hf : HasFDerivAt φc ((-(Real.sin (L x))) • L) x := by
      have hcos : HasDerivAt Real.cos (-Real.sin (L x)) (L x) := Real.hasDerivAt_cos (L x)
      have hcomp : HasFDerivAt (Real.cos ∘ L) ((-Real.sin (L x)) • L) x :=
        hcos.comp_hasFDerivAt x L.hasFDerivAt
      exact hcomp
    unfold partialDeriv3
    rw [hf.fderiv]
    change (-Real.sin (L x)) * L (Pi.single i 1) = -k i * Real.sin (vecDot k x)
    have hLi : vecDot k (Pi.single i 1) = k i := by simp [vecDot, Pi.single_apply]
    simp only [hL_eq, hLi]; ring
  have hpd_s : ∀ x : Vec3, partialDeriv3 i φs x = k i * Real.cos (vecDot k x) := by
    intro x
    have hf : HasFDerivAt φs ((Real.cos (L x)) • L) x := by
      have hsin : HasDerivAt Real.sin (Real.cos (L x)) (L x) := Real.hasDerivAt_sin (L x)
      have hcomp := hsin.comp_hasFDerivAt x L.hasFDerivAt
      simpa only [Function.comp_def, hL_eq] using hcomp
    unfold partialDeriv3
    rw [hf.fderiv]
    change Real.cos (L x) * L (Pi.single i 1) = k i * Real.cos (vecDot k x)
    have hLi : vecDot k (Pi.single i 1) = k i := by simp [vecDot, Pi.single_apply]
    simp only [hL_eq, hLi]; ring
  have hibp_c := hweak.2.2 φc hφc_C1 hφc_per i
  have hibp_s := hweak.2.2 φs hφs_C1 hφs_per i
  simp_rw [hpd_c] at hibp_c
  simp_rw [hpd_s] at hibp_s
  have hgc : ∫ t : T3, g i t * Real.cos (vecDot k (A.mulVec (torusRep t))) =
      k i * ∫ t : T3, u t * Real.sin (vecDot k (A.mulVec (torusRep t))) := by
    have hr : (fun t : T3 => u t * (-k i * Real.sin (vecDot k (A.mulVec (torusRep t))))) =
        fun t => (-k i) * (u t * Real.sin (vecDot k (A.mulVec (torusRep t)))) := by ext t; ring
    rw [hr, integral_const_mul] at hibp_c
    dsimp only [φc] at hibp_c
    linarith
  have hgs : ∫ t : T3, g i t * Real.sin (vecDot k (A.mulVec (torusRep t))) =
      -k i * ∫ t : T3, u t * Real.cos (vecDot k (A.mulVec (torusRep t))) := by
    have hr : (fun t : T3 => u t * (k i * Real.cos (vecDot k (A.mulVec (torusRep t))))) =
        fun t => k i * (u t * Real.cos (vecDot k (A.mulVec (torusRep t)))) := by ext t; ring
    rw [hr, integral_const_mul] at hibp_s
    dsimp only [φs] at hibp_s
    linarith
  -- Split `mFourierCoeff` into real and imaginary parts
  have hsplit : ∀ (v : T3 → ℝ), MemLp v 2 volume →
      UnitAddTorus.mFourierCoeff (fun t => (v t : ℂ)) n =
        ((∫ t : T3, v t * Real.cos (vecDot k (A.mulVec (torusRep t))) : ℝ) : ℂ) -
        Complex.I * ((∫ t : T3, v t * Real.sin (vecDot k (A.mulVec (torusRep t))) : ℝ) : ℂ) := by
    intro v hv
    rw [mFourierCoeff_eq_integral]
    have hcos_mem : MemLp (fun t : T3 => Real.cos (vecDot k (A.mulVec (torusRep t)))) 2 volume :=
      (continuous_liftPeriodic3 hφc_C1.continuous hφc_per).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsin_mem : MemLp (fun t : T3 => Real.sin (vecDot k (A.mulVec (torusRep t)))) 2 volume :=
      (continuous_liftPeriodic3 hφs_C1.continuous hφs_per).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_c : Integrable (fun t : T3 => v t * Real.cos (vecDot k (A.mulVec (torusRep t)))) volume :=
      integrable_mul' hv hcos_mem
    have hint_s : Integrable (fun t : T3 => v t * Real.sin (vecDot k (A.mulVec (torusRep t)))) volume :=
      integrable_mul' hv hsin_mem
    have hint_cC : Integrable (fun t : T3 => ((v t * Real.cos (vecDot k (A.mulVec (torusRep t))) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_c
    have hint_sC : Integrable (fun t : T3 => ((v t * Real.sin (vecDot k (A.mulVec (torusRep t))) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_s
    have hfun : (fun t : T3 => UnitAddTorus.mFourier (-n) t • (v t : ℂ)) =
        fun t => ((v t * Real.cos (vecDot k (A.mulVec (torusRep t))) : ℝ) : ℂ) -
          Complex.I * ((v t * Real.sin (vecDot k (A.mulVec (torusRep t))) : ℝ) : ℂ) := by
      ext t
      rw [smul_eq_mul, mFourier_neg_eq_cos_sub_sin hA n t]
      push_cast; ring
    rw [hfun, integral_sub hint_cC (hint_sC.const_mul Complex.I), integral_const_mul]
    have h1 := Complex.ofRealCLM.integral_comp_comm hint_c
    have h2 := Complex.ofRealCLM.integral_comp_comm hint_s
    simp only [Complex.ofRealCLM_apply] at h1 h2
    rw [h1, h2]
  rw [hsplit (g i) (hweak.2.1 i), hsplit u hweak.1, hgc, hgs]
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem mFourierCoeff_weakDeriv1D {P : ℝ} (hP : 0 < P) {u g : T1 → ℝ}
    (hweak : HasPeriodic1DWeakDeriv P u g) (n : Fin 1 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t => (g t : ℂ)) n =
      Complex.I * ((2 * Real.pi * (n 0 : ℝ) / P : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff (fun t => (u t : ℂ)) n := by
  set k : ℝ := 2 * Real.pi * (n 0 : ℝ) / P
  let φc : ℝ → ℝ := fun z => Real.cos (k * z)
  let φs : ℝ → ℝ := fun z => Real.sin (k * z)
  have hφc_C1 : ContDiff ℝ 1 φc := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hφs_C1 : ContDiff ℝ 1 φs := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hkP : k * P = (n 0 : ℝ) * (2 * Real.pi) := by
    dsimp [k]; field_simp [ne_of_gt hP]
  have hφc_per : ∀ z : ℝ, φc (z + P) = φc z := by
    intro z; simp only [φc, mul_add, hkP]; exact Real.cos_add_int_mul_two_pi _ _
  have hφs_per : ∀ z : ℝ, φs (z + P) = φs z := by
    intro z; simp only [φs, mul_add, hkP]; exact Real.sin_add_int_mul_two_pi _ _
  have hdc : ∀ z : ℝ, deriv φc z = -k * Real.sin (k * z) := by
    intro z
    have h := (Real.hasDerivAt_cos (k * z)).comp z ((hasDerivAt_id z).const_mul k)
    have h' : HasDerivAt φc (-k * Real.sin (k * z)) z := by
      have heq : (-Real.sin (k * z)) * (k * 1) = -k * Real.sin (k * z) := by ring
      rw [← heq]
      exact h
    exact h'.deriv
  have hds : ∀ z : ℝ, deriv φs z = k * Real.cos (k * z) := by
    intro z
    have h := (Real.hasDerivAt_sin (k * z)).comp z ((hasDerivAt_id z).const_mul k)
    have h' : HasDerivAt φs (k * Real.cos (k * z)) z := by
      have heq : (Real.cos (k * z)) * (k * 1) = k * Real.cos (k * z) := by ring
      rw [← heq]
      exact h
    exact h'.deriv
  have hibp_c := hweak.2.2 φc hφc_C1 hφc_per
  have hibp_s := hweak.2.2 φs hφs_C1 hφs_per
  simp_rw [hdc] at hibp_c
  simp_rw [hds] at hibp_s
  have hgc : ∫ t : T1, g t * Real.cos (k * (P * torus1Rep t)) =
      k * ∫ t : T1, u t * Real.sin (k * (P * torus1Rep t)) := by
    have hr : (fun t : T1 => u t * (-k * Real.sin (k * (P * torus1Rep t)))) =
        fun t => (-k) * (u t * Real.sin (k * (P * torus1Rep t))) := by ext t; ring
    rw [hr, integral_const_mul] at hibp_c
    dsimp only [φc] at hibp_c
    linarith
  have hgs : ∫ t : T1, g t * Real.sin (k * (P * torus1Rep t)) =
      -k * ∫ t : T1, u t * Real.cos (k * (P * torus1Rep t)) := by
    have hr : (fun t : T1 => u t * (k * Real.cos (k * (P * torus1Rep t)))) =
        fun t => k * (u t * Real.cos (k * (P * torus1Rep t))) := by ext t; ring
    rw [hr, integral_const_mul] at hibp_s
    dsimp only [φs] at hibp_s
    linarith
  have hsplit : ∀ (v : T1 → ℝ), MemLp v 2 volume →
      UnitAddTorus.mFourierCoeff (fun t => (v t : ℂ)) n =
        ((∫ t : T1, v t * Real.cos (k * (P * torus1Rep t)) : ℝ) : ℂ) -
        Complex.I * ((∫ t : T1, v t * Real.sin (k * (P * torus1Rep t)) : ℝ) : ℂ) := by
    intro v hv
    rw [mFourierCoeff_eq_integral]
    have hcos_mem : MemLp (fun t : T1 => Real.cos (k * (P * torus1Rep t))) 2 volume :=
      (continuous_liftPeriodic1 hφc_C1.continuous hφc_per).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsin_mem : MemLp (fun t : T1 => Real.sin (k * (P * torus1Rep t))) 2 volume :=
      (continuous_liftPeriodic1 hφs_C1.continuous hφs_per).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_c : Integrable (fun t : T1 => v t * Real.cos (k * (P * torus1Rep t))) volume :=
      integrable_mul' hv hcos_mem
    have hint_s : Integrable (fun t : T1 => v t * Real.sin (k * (P * torus1Rep t))) volume :=
      integrable_mul' hv hsin_mem
    have hint_cC : Integrable (fun t : T1 => ((v t * Real.cos (k * (P * torus1Rep t)) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_c
    have hint_sC : Integrable (fun t : T1 => ((v t * Real.sin (k * (P * torus1Rep t)) : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hint_s
    have hfun : (fun t : T1 => UnitAddTorus.mFourier (-n) t • (v t : ℂ)) =
        fun t => ((v t * Real.cos (k * (P * torus1Rep t)) : ℝ) : ℂ) -
          Complex.I * ((v t * Real.sin (k * (P * torus1Rep t)) : ℝ) : ℂ) := by
      ext t
      rw [smul_eq_mul, mFourier1D_neg_eq_cos_sub_sin hP n t]
      change ((Real.cos (k * (P * torus1Rep t)) : ℂ) -
        Complex.I * (Real.sin (k * (P * torus1Rep t)) : ℂ)) * (v t : ℂ) = _
      push_cast; ring
    rw [hfun, integral_sub hint_cC (hint_sC.const_mul Complex.I), integral_const_mul]
    have h1 := Complex.ofRealCLM.integral_comp_comm hint_c
    have h2 := Complex.ofRealCLM.integral_comp_comm hint_s
    simp only [Complex.ofRealCLM_apply] at h1 h2
    rw [h1, h2]
  rw [hsplit g hweak.2.1, hsplit u hweak.1, hgc, hgs]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-! ### 4. Real Parseval Identities on `UnitAddTorus d` -/

section RealParseval

variable {d : Type*} [Fintype d]

theorem memLp_ofReal {u : UnitAddTorus d → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun t => (u t : ℂ)) 2 volume :=
  Complex.ofRealCLM.comp_memLp' hu

theorem memLp_ofReal_haar {u : UnitAddTorus d → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun t => (u t : ℂ)) 2
      (Measure.pi (fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) := by
  rw [← unitAddTorus_volume_eq_haar]
  exact memLp_ofReal hu

theorem mFourierCoeff_toLp_ofReal {u : UnitAddTorus d → ℝ} (hu : MemLp u 2 volume) (n : d → ℤ) :
    UnitAddTorus.mFourierCoeff ((memLp_ofReal_haar hu).toLp _) n =
      UnitAddTorus.mFourierCoeff (fun t => (u t : ℂ)) n := by
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [(memLp_ofReal_haar hu).coeFn_toLp] with t ht
  rw [ht]

theorem hasSum_mul_mFourierCoeff_real {u v : UnitAddTorus d → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    HasSum (fun n : d → ℤ =>
      (conj (UnitAddTorus.mFourierCoeff (fun t => (u t : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun t => (v t : ℂ)) n).re)
      (∫ t : UnitAddTorus d, u t * v t) := by
  let uL := (memLp_ofReal_haar hu).toLp _
  let vL := (memLp_ofReal_haar hv).toLp _
  have hC := UnitAddTorus.hasSum_prod_mFourierCoeff uL vL
  have hre := Complex.reCLM.hasSum hC
  simp only [Complex.reCLM_apply] at hre
  have hint_eq : (∫ t : UnitAddTorus d, conj (uL t) * vL t ∂(Measure.pi (fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))).re =
      ∫ t : UnitAddTorus d, u t * v t := by
    have hae : (fun t => conj (uL t) * vL t) =ᵐ[Measure.pi (fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))]
        fun t => ((u t * v t : ℝ) : ℂ) := by
      filter_upwards [(memLp_ofReal_haar hu).coeFn_toLp, (memLp_ofReal_haar hv).coeFn_toLp] with t h1 h2
      rw [h1, h2, Complex.conj_ofReal]
      push_cast; rfl
    rw [integral_congr_ae hae, ← unitAddTorus_volume_eq_haar]
    have hint_uv : Integrable (fun t : UnitAddTorus d => u t * v t) volume := integrable_mul' hu hv
    have hcom := Complex.ofRealCLM.integral_comp_comm hint_uv
    simp only [Complex.ofRealCLM_apply] at hcom
    rw [hcom, Complex.ofReal_re]
  have hre' : HasSum (fun n : d → ℤ =>
      (conj (UnitAddTorus.mFourierCoeff uL n) * UnitAddTorus.mFourierCoeff vL n).re)
      (∫ t : UnitAddTorus d, u t * v t) := by
    have hmeas : (∫ t : UnitAddTorus d, conj (uL t) * vL t ∂(Measure.pi fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
        ∫ t : UnitAddTorus d, conj (uL t) * vL t := by
      congr 1
      exact (unitAddTorus_volume_eq_haar (d := d)).symm
    have hre_c : HasSum (fun n : d → ℤ =>
        (conj (UnitAddTorus.mFourierCoeff uL n) * UnitAddTorus.mFourierCoeff vL n).re)
        ((∫ t : UnitAddTorus d, conj (uL t) * vL t ∂(Measure.pi fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))).re) := by
      convert hre using 1
    rw [hint_eq] at hre_c
    exact hre_c
  refine hre'.congr_fun fun n => ?_
  dsimp only [uL, vL]
  rw [mFourierCoeff_toLp_ofReal hu n, mFourierCoeff_toLp_ofReal hv n]

theorem hasSum_sq_mFourierCoeff_real {u : UnitAddTorus d → ℝ} (hu : MemLp u 2 volume) :
    HasSum (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff (fun t => (u t : ℂ)) n‖ ^ 2)
      (∫ t : UnitAddTorus d, u t ^ 2) := by
  have h := hasSum_mul_mFourierCoeff_real hu hu
  have h' : HasSum (fun n : d → ℤ => ‖UnitAddTorus.mFourierCoeff (fun t => (u t : ℂ)) n‖ ^ 2)
      (∫ t : UnitAddTorus d, u t * u t) := by
    refine h.congr_fun fun n => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simpa [sq] using h'

end RealParseval

/-! ### 5. Integrability of `fGradDensity`, `L₃` IBP, and Theorem 1(a) Parseval Diagonalization -/

theorem integrable_fGradDensity (L₁ L₂ L₃ q₀ : ℝ) {A : Mat3} (F : PeriodicQField A) :
    Integrable (fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ) volume := by
  unfold fGradDensity divQ frobInner
  have hQ2 : ∀ j k : Fin 3, MemLp (fun t => F.Q t j k) 2 volume := fun j k => (F.hWeak j k).1
  have hdQ2 : ∀ i j k : Fin 3, MemLp (fun t => F.dQ i t j k) 2 volume :=
    fun i j k => (F.hWeak j k).2.1 i
  have h1 : Integrable (fun t => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k ^ 2) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_sq' (hdQ2 i j k)
  have hdiv2 : ∀ j : Fin 3, MemLp (fun t => ∑ i : Fin 3, F.dQ i t i j) 2 volume :=
    fun j => memLp_finsetSum Finset.univ fun i _ => hdQ2 i i j
  have h2 : Integrable (fun t => ∑ j : Fin 3, (∑ i : Fin 3, F.dQ i t i j) ^ 2) volume :=
    integrable_finsetSum _ fun j _ => integrable_sq' (hdiv2 j)
  have h3 : Integrable (fun t => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      F.dQ i t j k * F.dQ j t i k) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_mul' (hdQ2 i j k) (hdQ2 j i k)
  have hcurl2 : ∀ p q : Fin 3, MemLp (fun t => curlQ F.dQ t p q) 2 volume := by
    intro p q
    fin_cases p
    · exact (hdQ2 1 2 q).sub (hdQ2 2 1 q)
    · exact (hdQ2 2 0 q).sub (hdQ2 0 2 q)
    · exact (hdQ2 0 1 q).sub (hdQ2 1 0 q)
  have h4 : Integrable (fun t => Matrix.trace (F.Q t * curlQ F.dQ t)) volume := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ =>
      integrable_mul' (hQ2 i p) (hcurl2 p i)
  exact integrable_add' (integrable_add' (integrable_add' (h1.const_mul _) (h2.const_mul _)) (h3.const_mul _)) (h4.const_mul _)

/-- Periodic `L₃` integration by parts: `⟨∂_i Q_{jk} ∂_j Q_{ik}⟩ = ⟨|∇ · Q|²⟩`. -/
theorem periodic_L3_ibp {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) :
    ∫ t : T3, (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k * F.dQ j t i k) =
      ∫ t : T3, (∑ k : Fin 3, divQ F.dQ t k ^ 2) := by
  have hdQ2 : ∀ i j k : Fin 3, MemLp (fun t => F.dQ i t j k) 2 volume :=
    fun i j k => (F.hWeak j k).2.1 i
  have hdiv2 : ∀ k : Fin 3, MemLp (fun t => divQ F.dQ t k) 2 volume :=
    fun k => memLp_finsetSum Finset.univ fun i _ => hdQ2 i i k
  -- LHS HasSum
  have hlhs_sum : HasSum (fun n : Fin 3 → ℤ =>
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (conj (UnitAddTorus.mFourierCoeff (fun t => (F.dQ i t j k : ℂ)) n) *
          UnitAddTorus.mFourierCoeff (fun t => (F.dQ j t i k : ℂ)) n).re)
      (∫ t : T3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k * F.dQ j t i k) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_mul' (hdQ2 i j k) (hdQ2 j i k)]
    refine hasSum_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_mul' (hdQ2 i j k) (hdQ2 j i k)]
    refine hasSum_sum fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_mul' (hdQ2 i j k) (hdQ2 j i k)]
    exact hasSum_sum fun k _ => hasSum_mul_mFourierCoeff_real (hdQ2 i j k) (hdQ2 j i k)
  -- RHS HasSum
  have hrhs_sum : HasSum (fun n : Fin 3 → ℤ =>
      ∑ k : Fin 3, ‖UnitAddTorus.mFourierCoeff (fun t => (divQ F.dQ t k : ℂ)) n‖ ^ 2)
      (∫ t : T3, ∑ k : Fin 3, divQ F.dQ t k ^ 2) := by
    rw [integral_finsetSum _ fun k _ => integrable_sq' (hdiv2 k)]
    exact hasSum_sum fun k _ => hasSum_sq_mFourierCoeff_real (hdiv2 k)
  -- Compare mode-by-mode using Fourier differentiation
  have hmode : ∀ n : Fin 3 → ℤ,
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (conj (UnitAddTorus.mFourierCoeff (fun t => (F.dQ i t j k : ℂ)) n) *
          UnitAddTorus.mFourierCoeff (fun t => (F.dQ j t i k : ℂ)) n).re) =
      (∑ k : Fin 3, ‖UnitAddTorus.mFourierCoeff (fun t => (divQ F.dQ t k : ℂ)) n‖ ^ 2) := by
    intro n
    have hdiv_fc : ∀ k : Fin 3,
        UnitAddTorus.mFourierCoeff (fun t => (divQ F.dQ t k : ℂ)) n =
          ∑ i : Fin 3, Complex.I * (dualWavevec A n i : ℂ) * fieldFourierCoeff F n i k := by
      intro k
      rw [mFourierCoeff_eq_integral]
      unfold divQ
      have hfun : (fun t : T3 => UnitAddTorus.mFourier (-n) t • ((∑ i : Fin 3, F.dQ i t i k : ℝ) : ℂ)) =
          fun t => ∑ i : Fin 3, UnitAddTorus.mFourier (-n) t • (F.dQ i t i k : ℂ) := by
        ext t; simp [smul_eq_mul, Finset.mul_sum]
      rw [hfun, integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mFourierCoeff_eq_integral]
        exact mFourierCoeff_weakGrad hA (F.hWeak i k) i n
      · intro i _
        have hmf : MemLp (fun t : T3 => UnitAddTorus.mFourier (-n) t) 2 volume :=
          (UnitAddTorus.mFourier (-n)).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (hdQ2 i i k))
    have hd_fc : ∀ i j k : Fin 3,
        UnitAddTorus.mFourierCoeff (fun t => (F.dQ i t j k : ℂ)) n =
          Complex.I * (dualWavevec A n i : ℂ) * fieldFourierCoeff F n j k :=
      fun i j k => mFourierCoeff_weakGrad hA (F.hWeak j k) i n
    have hsym_fc : ∀ j k : Fin 3, fieldFourierCoeff F n j k = fieldFourierCoeff F n k j := by
      intro j k
      unfold fieldFourierCoeff UnitAddTorus.mFourierCoeff
      congr 1; ext t
      have h := congr_fun (congr_fun (F.hS0 t).1 k) j
      simpa [Matrix.transpose_apply] using congr_arg (fun r : ℝ => UnitAddTorus.mFourier (-n) t • (r : ℂ)) h
    simp_rw [hd_fc, hdiv_fc]
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = (conj z * z).re := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hnorm_sq]
    trans ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3,
      (conj (Complex.I * (dualWavevec A n i : ℂ) * fieldFourierCoeff F n j k) *
        (Complex.I * (dualWavevec A n j : ℂ) * fieldFourierCoeff F n i k)).re
    · simp only [Fin.sum_univ_three]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
  exact hlhs_sum.unique (hrhs_sum.congr_fun fun n => hmode n)

/-- Existence of a right-handed orthonormal triad `(e₁, e₂, kHat)` for any unit vector `kHat`. -/
theorem exists_rhOrthonormalTriad (kHat : Vec3) (hk : vecNormSq kHat = 1) :
    ∃ e₁ e₂ : Vec3, IsRHOrthonormalTriad e₁ e₂ kHat := by
  have hk_eq : kHat 0 ^ 2 + kHat 1 ^ 2 + kHat 2 ^ 2 = 1 := by
    simpa [vecNormSq, vecDot, Fin.sum_univ_three, sq] using hk
  by_cases hxy : kHat 0 ^ 2 + kHat 1 ^ 2 = 0
  · have hx0 : kHat 0 = 0 := by nlinarith [sq_nonneg (kHat 0), sq_nonneg (kHat 1)]
    have hy0 : kHat 1 = 0 := by nlinarith [sq_nonneg (kHat 0), sq_nonneg (kHat 1)]
    have hz2 : kHat 2 ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hz2 with hz1 | hz1
    · refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
      refine ⟨by simp [vecNormSq, vecDot, Fin.sum_univ_three],
        by simp [vecNormSq, vecDot, Fin.sum_univ_three], hk,
        by simp [vecDot, Fin.sum_univ_three],
        by simp [vecDot, Fin.sum_univ_three, hx0],
        by simp [vecDot, Fin.sum_univ_three, hy0], ?_⟩
      ext i; fin_cases i <;> simp [vecCross, hx0, hy0, hz1]
    · refine ⟨![1, 0, 0], ![0, -1, 0], ?_⟩
      refine ⟨by simp [vecNormSq, vecDot, Fin.sum_univ_three],
        by simp [vecNormSq, vecDot, Fin.sum_univ_three], hk,
        by simp [vecDot, Fin.sum_univ_three],
        by simp [vecDot, Fin.sum_univ_three, hx0],
        by simp [vecDot, Fin.sum_univ_three, hy0], ?_⟩
      ext i; fin_cases i <;> simp [vecCross, hx0, hy0, hz1]
  · have hxy_pos : 0 < kHat 0 ^ 2 + kHat 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    set r := Real.sqrt (kHat 0 ^ 2 + kHat 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
    have hr_sq : r ^ 2 = kHat 0 ^ 2 + kHat 1 ^ 2 := Real.sq_sqrt (le_of_lt hxy_pos)
    let e₁ : Vec3 := ![-kHat 1 / r, kHat 0 / r, 0]
    let e₂ : Vec3 := ![-kHat 0 * kHat 2 / r, -kHat 1 * kHat 2 / r, r]
    refine ⟨e₁, e₂, ?_⟩
    refine ⟨?_, ?_, hk, ?_, ?_, ?_, ?_⟩
    · simp only [vecNormSq, vecDot, Fin.sum_univ_three, e₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hr_pos]
      nlinarith [hr_sq]
    · simp only [vecNormSq, vecDot, Fin.sum_univ_three, e₂, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hr_pos]
      nlinarith [hr_sq, hk_eq]
    · simp only [vecDot, Fin.sum_univ_three, e₁, e₂, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hr_pos]
      ring
    · simp only [vecDot, Fin.sum_univ_three, e₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hr_pos]
      ring
    · simp only [vecDot, Fin.sum_univ_three, e₂, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [ne_of_gt hr_pos]
      linear_combination kHat 2 * hr_sq
    · ext i
      fin_cases i
      · simp only [Fin.mk_zero, vecCross, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp [ne_of_gt hr_pos]
        ring
      · simp only [Fin.mk_one, vecCross, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp [ne_of_gt hr_pos]
        ring
      · change vecCross e₁ e₂ 2 = kHat 2
        simp only [vecCross, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [ne_of_gt hr_pos]
        linear_combination -kHat 2 * hr_sq

/-- Each Fourier coefficient `fieldFourierCoeff F n` of a symmetric traceless field is complex
    symmetric and traceless. -/
theorem fieldFourierCoeff_symm_trace {A : Mat3} (F : PeriodicQField A) (n : Fin 3 → ℤ) :
    (fieldFourierCoeff F n).transpose = fieldFourierCoeff F n ∧
      (fieldFourierCoeff F n).trace = 0 := by
  constructor
  · ext j k
    simp only [Matrix.transpose_apply, fieldFourierCoeff, UnitAddTorus.mFourierCoeff]
    congr 1; ext t
    have h := congr_fun (congr_fun (F.hS0 t).1 j) k
    simpa [Matrix.transpose_apply] using congr_arg (fun r : ℝ => UnitAddTorus.mFourier (-n) t • (r : ℂ)) h
  · simp only [Matrix.trace, Matrix.diag, fieldFourierCoeff, mFourierCoeff_eq_integral]
    rw [← integral_finsetSum]
    · have h0 : (fun t : T3 => ∑ i : Fin 3, UnitAddTorus.mFourier (-n) t • (F.Q t i i : ℂ)) =
          fun _ => (0 : ℂ) := by
        ext t
        simp only [smul_eq_mul, ← Finset.mul_sum]
        have htr : ∑ i : Fin 3, F.Q t i i = 0 := (F.hS0 t).2
        have htrC : (∑ i : Fin 3, (F.Q t i i : ℂ)) = 0 := by exact_mod_cast htr
        rw [htrC, mul_zero]
      rw [h0, integral_zero]
    · intro i _
      have hmf : MemLp (fun t : T3 => UnitAddTorus.mFourier (-n) t) 2 volume :=
        (UnitAddTorus.mFourier (-n)).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (F.hWeak i i).1)

/-- Total squared Frobenius norm of the 5 helicity components equals `cfrobNormSq Qh`. -/
theorem sum_helicityComponent_cfrobNormSq {e₁ e₂ kHat : Vec3}
    (htriad : IsRHOrthonormalTriad e₁ e₂ kHat) {Qh : CMat3}
    (hsym : Qh.transpose = Qh) (htr : Qh.trace = 0) :
    (allHelicityModes.map fun m =>
      cfrobNormSq (helicityComponent e₁ e₂ kHat m Qh)).sum = cfrobNormSq Qh := by
  have hid := helicity_mode_quadratic_identity 2 0 0 0 1 e₁ e₂ kHat htriad Qh hsym htr
  simp only [muBranch, muMinus2, muMinus1, muZero, muPlus1, muPlus2, allHelicityModes,
    List.map, List.sum_cons, List.sum_nil] at hid ⊢
  linarith

/-- Theorem 1(a) Parseval helicity diagonalization (eq. (3.2)):
    for any choice of right-handed orthonormal triads `(e₁ n, e₂ n, k̂(n))` for `n ≠ 0`,
    the cell-averaged gradient energy equals the `ℤ³ \ {0}` sum of `μ_m(|k(n)|) |Q̂_m(n)|²`. -/
theorem fGrad_parseval_helicity (L₁ L₂ L₃ q₀ : ℝ) {A : Mat3} (hA : A.det ≠ 0)
    (F : PeriodicQField A)
    (e₁ e₂ : (Fin 3 → ℤ) → Vec3)
    (htriad : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      IsRHOrthonormalTriad (e₁ n) (e₂ n) (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i)) :
    HasSum (fun n : Fin 3 → ℤ =>
      if n = 0 then 0
      else
        (allHelicityModes.map fun m =>
          muBranch L₁ L₂ L₃ q₀ m (vecNorm (dualWavevec A n)) *
            cfrobNormSq (helicityComponent (e₁ n) (e₂ n)
              (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i) m
              (fieldFourierCoeff F n))).sum)
      (∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t) := by
  have hQ2 : ∀ j k : Fin 3, MemLp (fun t => F.Q t j k) 2 volume := fun j k => (F.hWeak j k).1
  have hdQ2 : ∀ i j k : Fin 3, MemLp (fun t => F.dQ i t j k) 2 volume :=
    fun i j k => (F.hWeak j k).2.1 i
  have hdiv2 : ∀ j : Fin 3, MemLp (fun t => divQ F.dQ t j) 2 volume :=
    fun j => memLp_finsetSum Finset.univ fun i _ => hdQ2 i i j
  have hcurl2 : ∀ p q : Fin 3, MemLp (fun t => curlQ F.dQ t p q) 2 volume := by
    intro p q; fin_cases p
    · exact (hdQ2 1 2 q).sub (hdQ2 2 1 q)
    · exact (hdQ2 2 0 q).sub (hdQ2 0 2 q)
    · exact (hdQ2 0 1 q).sub (hdQ2 1 0 q)
  -- Split `∫ fGradDensity` into its 4 pieces and combine `L₂` + `L₃` using `periodic_L3_ibp`
  have h1_int : Integrable (fun t => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k ^ 2) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_sq' (hdQ2 i j k)
  have h2_int : Integrable (fun t => ∑ j : Fin 3, divQ F.dQ t j ^ 2) volume :=
    integrable_finsetSum _ fun j _ => integrable_sq' (hdiv2 j)
  have h3_int : Integrable (fun t => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      F.dQ i t j k * F.dQ j t i k) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_mul' (hdQ2 i j k) (hdQ2 j i k)
  have h4_int : Integrable (fun t => frobInner (F.Q t) (curlQ F.dQ t)) volume := by
    unfold frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ =>
      integrable_mul' (hQ2 i p) (hcurl2 p i)
  have hsplit : ∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t =
      (L₁ / 2) * (∫ t, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k ^ 2) +
      ((L₂ + L₃) / 2) * (∫ t, ∑ j : Fin 3, divQ F.dQ t j ^ 2) +
      (2 * q₀ * L₁) * (∫ t, frobInner (F.Q t) (curlQ F.dQ t)) := by
    unfold fGradDensity
    rw [integral_add (integrable_add' (integrable_add' (h1_int.const_mul _) (h2_int.const_mul _)) (h3_int.const_mul _))
          (h4_int.const_mul _),
      integral_add (integrable_add' (h1_int.const_mul _) (h2_int.const_mul _)) (h3_int.const_mul _),
      integral_add (h1_int.const_mul _) (h2_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      periodic_L3_ibp hA F]
    ring
  -- Build Parseval HasSum for each of the 3 pieces
  have hs1 : HasSum (fun n : Fin 3 → ℤ =>
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        ‖UnitAddTorus.mFourierCoeff (fun t => (F.dQ i t j k : ℂ)) n‖ ^ 2)
      (∫ t, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ i t j k ^ 2) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_sq' (hdQ2 i j k)]
    refine hasSum_sum fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_sq' (hdQ2 i j k)]
    refine hasSum_sum fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_sq' (hdQ2 i j k)]
    exact hasSum_sum fun k _ => hasSum_sq_mFourierCoeff_real (hdQ2 i j k)
  have hs2 : HasSum (fun n : Fin 3 → ℤ =>
      ∑ j : Fin 3, ‖UnitAddTorus.mFourierCoeff (fun t => (divQ F.dQ t j : ℂ)) n‖ ^ 2)
      (∫ t, ∑ j : Fin 3, divQ F.dQ t j ^ 2) := by
    rw [integral_finsetSum _ fun j _ => integrable_sq' (hdiv2 j)]
    exact hasSum_sum fun j _ => hasSum_sq_mFourierCoeff_real (hdiv2 j)
  have hs4 : HasSum (fun n : Fin 3 → ℤ =>
      ∑ i : Fin 3, ∑ p : Fin 3,
        (conj (UnitAddTorus.mFourierCoeff (fun t => (F.Q t i p : ℂ)) n) *
          UnitAddTorus.mFourierCoeff (fun t => (curlQ F.dQ t p i : ℂ)) n).re)
      (∫ t, frobInner (F.Q t) (curlQ F.dQ t)) := by
    unfold frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun p _ =>
      integrable_mul' (hQ2 i p) (hcurl2 p i)]
    refine hasSum_sum fun i _ => ?_
    rw [integral_finsetSum _ fun p _ => integrable_mul' (hQ2 i p) (hcurl2 p i)]
    exact hasSum_sum fun p _ => hasSum_mul_mFourierCoeff_real (hQ2 i p) (hcurl2 p i)
  have htot := ((hs1.mul_left (L₁ / 2)).add (hs2.mul_left ((L₂ + L₃) / 2))).add
    (hs4.mul_left (2 * q₀ * L₁))
  rw [← hsplit] at htot
  refine htot.congr_fun fun n => ?_
  -- Express Fourier coefficients of `dQ`, `divQ`, `curlQ` via `fieldFourierCoeff F n`
  set k := dualWavevec A n
  set Qh := fieldFourierCoeff F n
  have hd_fc : ∀ i j l : Fin 3,
      UnitAddTorus.mFourierCoeff (fun t => (F.dQ i t j l : ℂ)) n =
        Complex.I * (k i : ℂ) * Qh j l :=
    fun i j l => mFourierCoeff_weakGrad hA (F.hWeak j l) i n
  have hdiv_fc : ∀ j : Fin 3,
      UnitAddTorus.mFourierCoeff (fun t => (divQ F.dQ t j : ℂ)) n =
        Complex.I * ∑ i : Fin 3, (k i : ℂ) * Qh i j := by
    intro j
    rw [mFourierCoeff_eq_integral]
    unfold divQ
    have hfun : (fun t : T3 => UnitAddTorus.mFourier (-n) t • ((∑ i : Fin 3, F.dQ i t i j : ℝ) : ℂ)) =
        fun t => ∑ i : Fin 3, UnitAddTorus.mFourier (-n) t • (F.dQ i t i j : ℂ) := by
      ext t; simp [smul_eq_mul, Finset.mul_sum]
    rw [hfun, integral_finsetSum]
    · simp_rw [show ∀ i : Fin 3, ∫ t : T3, UnitAddTorus.mFourier (-n) t • (F.dQ i t i j : ℂ) =
          Complex.I * (k i : ℂ) * Qh i j from fun i => by rw [← mFourierCoeff_eq_integral]; exact hd_fc i i j]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · intro i _
      have hmf : MemLp (fun t : T3 => UnitAddTorus.mFourier (-n) t) 2 volume :=
        (UnitAddTorus.mFourier (-n)).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (hdQ2 i i j))
  have hcurl_fc : ∀ p q : Fin 3,
      UnitAddTorus.mFourierCoeff (fun t => (curlQ F.dQ t p q : ℂ)) n =
        cCurlAction k Qh p q := by
    intro p q
    have hmf : MemLp (fun t : T3 => UnitAddTorus.mFourier (-n) t) 2 volume :=
      (UnitAddTorus.mFourier (-n)).continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : ∀ i₁ j₁ i₂ j₂ : Fin 3,
        UnitAddTorus.mFourierCoeff (fun t => ((F.dQ i₁ t j₁ q - F.dQ i₂ t j₂ q : ℝ) : ℂ)) n =
          Complex.I * (k i₁ : ℂ) * Qh j₁ q - Complex.I * (k i₂ : ℂ) * Qh j₂ q := by
      intro i₁ j₁ i₂ j₂
      rw [mFourierCoeff_eq_integral]
      have hfun : (fun t : T3 => UnitAddTorus.mFourier (-n) t • ((F.dQ i₁ t j₁ q - F.dQ i₂ t j₂ q : ℝ) : ℂ)) =
          fun t => UnitAddTorus.mFourier (-n) t • (F.dQ i₁ t j₁ q : ℂ) -
            UnitAddTorus.mFourier (-n) t • (F.dQ i₂ t j₂ q : ℂ) := by
        ext t; simp [smul_eq_mul, mul_sub]
      rw [hfun, integral_sub
        (by simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (hdQ2 i₁ j₁ q)))
        (by simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (hdQ2 i₂ j₂ q)))]
      rw [← mFourierCoeff_eq_integral, ← mFourierCoeff_eq_integral]
      exact congrArg₂ (· - ·) (hd_fc i₁ j₁ q) (hd_fc i₂ j₂ q)
    fin_cases p <;> simp only [curlQ, cCurlAction, hsub]
  have h1_eq : ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      ‖UnitAddTorus.mFourierCoeff (fun t => (F.dQ i t j l : ℂ)) n‖ ^ 2 =
      vecNormSq k * cfrobNormSq Qh := by
    simp_rw [hd_fc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    unfold vecNormSq vecDot cfrobNormSq
    simp only [Fin.sum_univ_three]
    ring
  have h2_eq : ∑ j : Fin 3, ‖UnitAddTorus.mFourierCoeff (fun t => (divQ F.dQ t j : ℂ)) n‖ ^ 2 =
      ∑ j : Fin 3, ‖cDivVec k Qh j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdiv_fc j, norm_mul, Complex.norm_I, one_mul]
    rfl
  have h4_eq : ∑ i : Fin 3, ∑ p : Fin 3,
      (conj (UnitAddTorus.mFourierCoeff (fun t => (F.Q t i p : ℂ)) n) *
        UnitAddTorus.mFourierCoeff (fun t => (curlQ F.dQ t p i : ℂ)) n).re =
      (cfrobInner Qh (cCurlAction k Qh)).re := by
    have hsym := (fieldFourierCoeff_symm_trace F n).1
    have hQh_sym : ∀ i p : Fin 3, Qh p i = Qh i p := fun i p => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym i) p
    simp_rw [hcurl_fc]
    unfold cfrobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, star_def]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hQh_sym i p]
    rfl
  rw [h1_eq, h2_eq, h4_eq]
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := dualWavevec_zero A
    simp only [ite_true, hk0, vecNormSq, vecDot, cDivVec, cCurlAction, cfrobInner, Matrix.trace,
      Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, Pi.zero_apply, Complex.ofReal_zero,
      zero_mul, mul_zero, sub_self, Finset.sum_const_zero, norm_zero, zero_pow two_ne_zero,
      Complex.zero_re, add_zero]
  · simp only [hn, ite_false]
    have hk_ne : k ≠ 0 := dualWavevec_ne_zero hA hn
    have hknorm_pos : 0 < vecNorm k := vecNorm_pos_of_ne_zero hk_ne
    have hknorm_sq : vecNorm k ^ 2 = vecNormSq k :=
      Real.sq_sqrt (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (k i))
    have hk_scale : (fun i => vecNorm k * ((vecNorm k)⁻¹ * k i)) = k := by
      ext i; field_simp [ne_of_gt hknorm_pos]
    have hst := fieldFourierCoeff_symm_trace F n
    have hid := helicity_mode_quadratic_identity L₁ L₂ L₃ q₀ (vecNorm k) (e₁ n) (e₂ n)
      (fun i => (vecNorm k)⁻¹ * k i) (htriad n hn) Qh hst.1 hst.2
    rw [hk_scale, hknorm_sq] at hid
    rw [← hid]; ring

/-- Theorem 1(a) / Step 1.3 gradient lower bound:
    `∫ f_grad(Q) ≥ -2 L₁ q₀² ∫ |Q|²` for every `F : PeriodicQField A` (`A.det ≠ 0`)
    in the coercive cone with `q₀ > 0`. -/
theorem fGrad_lower_bound {L₁ L₂ L₃ q₀ : ℝ} (hq0 : 0 < q₀) (hcone : CoerciveCone L₁ L₂ L₃)
    {A : Mat3} (hA : A.det ≠ 0) (F : PeriodicQField A) :
    -2 * L₁ * q₀ ^ 2 * (∫ t : T3, frobNormSq (F.Q t)) ≤
      ∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t := by
  have hkHat_unit : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      vecNormSq (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i) = 1 := by
    intro n hn
    have hpos : 0 < vecNorm (dualWavevec A n) := vecNorm_pos_of_ne_zero (dualWavevec_ne_zero hA hn)
    have hsq : vecNorm (dualWavevec A n) ^ 2 = vecNormSq (dualWavevec A n) :=
      Real.sq_sqrt (by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    unfold vecNormSq vecDot at hsq ⊢
    simp only [Fin.sum_univ_three] at hsq ⊢
    field_simp [ne_of_gt hpos]
    linarith
  choose e₁ e₂ htriad using fun n (hn : n ≠ 0) => exists_rhOrthonormalTriad _ (hkHat_unit n hn)
  let e₁' : (Fin 3 → ℤ) → Vec3 := fun n => if h : n ≠ 0 then e₁ n h else 0
  let e₂' : (Fin 3 → ℤ) → Vec3 := fun n => if h : n ≠ 0 then e₂ n h else 0
  have htriad' : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      IsRHOrthonormalTriad (e₁' n) (e₂' n)
        (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i) := by
    intro n hn
    have h1 : e₁' n = e₁ n hn := by dsimp [e₁']; exact dite_eq_left_of_eq_true (eq_true hn)
    have h2 : e₂' n = e₂ n hn := by dsimp [e₂']; exact dite_eq_left_of_eq_true (eq_true hn)
    rw [h1, h2]
    exact htriad n hn
  have hgrad := fGrad_parseval_helicity L₁ L₂ L₃ q₀ hA F e₁' e₂' htriad'
  have hQ2 : ∀ j k : Fin 3, MemLp (fun t => F.Q t j k) 2 volume := fun j k => (F.hWeak j k).1
  have hnorm_eq : (fun t : T3 => frobNormSq (F.Q t)) =
      fun t => ∑ j : Fin 3, ∑ k : Fin 3, F.Q t j k ^ 2 := by
    ext t; exact frobNormSq_eq_sum_sq (F.Q t) (F.hS0 t).1
  have hnorm_sum : HasSum (fun n : Fin 3 → ℤ => cfrobNormSq (fieldFourierCoeff F n))
      (∫ t : T3, frobNormSq (F.Q t)) := by
    rw [hnorm_eq, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_sq' (hQ2 j k)]
    refine hasSum_sum fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_sq' (hQ2 j k)]
    exact hasSum_sum fun k _ => hasSum_sq_mFourierCoeff_real (hQ2 j k)
  have hlow_sum := hnorm_sum.mul_left (-2 * L₁ * q₀ ^ 2)
  refine hasSum_le (fun n => ?_) hlow_sum hgrad
  by_cases hn : n = 0
  · simp only [hn, ite_true]
    have hcf_nn : 0 ≤ cfrobNormSq (fieldFourierCoeff F 0) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hL1 : 0 < L₁ := hcone.1
    have h2 : 0 ≤ 2 * L₁ * q₀ ^ 2 := by positivity
    nlinarith [hcf_nn, h2]
  · simp only [hn, ite_false]
    have hst := fieldFourierCoeff_symm_trace F n
    have hsum_cf := sum_helicityComponent_cfrobNormSq (htriad' n hn) hst.1 hst.2
    rw [← hsum_cf]
    have hkn : 0 ≤ vecNorm (dualWavevec A n) := Real.sqrt_nonneg _
    simp only [allHelicityModes, List.map, List.sum_cons, List.sum_nil, add_zero]
    have hbound : ∀ m : HelicityMode,
        -2 * L₁ * q₀ ^ 2 *
          cfrobNormSq (helicityComponent (e₁' n) (e₂' n)
            (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i) m
            (fieldFourierCoeff F n)) ≤
        muBranch L₁ L₂ L₃ q₀ m (vecNorm (dualWavevec A n)) *
          cfrobNormSq (helicityComponent (e₁' n) (e₂' n)
            (fun i => (vecNorm (dualWavevec A n))⁻¹ * dualWavevec A n i) m
            (fieldFourierCoeff F n)) := by
      intro m
      refine mul_le_mul_of_nonneg_right
        (muBranch_ge_m2_min L₁ L₂ L₃ q₀ hcone hq0 m (vecNorm (dualWavevec A n)) hkn) ?_
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 := hbound .neg2; have h2 := hbound .neg1; have h3 := hbound .zero
    have h4 := hbound .pos1; have h5 := hbound .pos2
    linarith

/-! ### 6. 1D Sobolev Embedding `H¹_per(ℝ / P ℤ) ↪ L∞ ⊂ L⁴`, 1D Lower Bound, and `extend1DTo3D` -/

/-- In 1D, `HasPeriodic1DWeakDeriv P u g` implies `u` has summable Fourier coefficients,
    hence `u ∈ L∞(T1) ⊂ L⁴(T1)`. -/
theorem memLp_top_of_hasPeriodic1DWeakDeriv {P : ℝ} (hP : 0 < P) {u g : T1 → ℝ}
    (hweak : HasPeriodic1DWeakDeriv P u g) : MemLp u ⊤ volume := by
  -- 1. Prove `Summable (fun n : Fin 1 → ℤ => ‖mFourierCoeff uC n‖)` via Cauchy-Schwarz
  let uC : T1 → ℂ := fun t => (u t : ℂ)
  let gC : T1 → ℂ := fun t => (g t : ℂ)
  have hg_sum : Summable (fun n : Fin 1 → ℤ => ‖UnitAddTorus.mFourierCoeff gC n‖ ^ 2) :=
    (hasSum_sq_mFourierCoeff_real hweak.2.1).summable
  have hinv_nat : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hinv_int : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else (P / (2 * Real.pi * (m : ℝ))) ^ 2) := by
    have hpos : Summable (fun k : ℕ => (P / (2 * Real.pi)) ^ 2 * (1 / (k : ℝ) ^ 2)) :=
      hinv_nat.mul_left _
    have hnonneg : Summable (fun m : ℤ => (P / (2 * Real.pi)) ^ 2 * (1 / ((m.natAbs : ℕ) : ℝ) ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · refine hpos.congr fun k => ?_; simp
      · refine hpos.congr fun k => ?_; simp
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_) hnonneg
    split_ifs with hm
    · positivity
    · have habs : (m : ℝ) ^ 2 = ((m.natAbs : ℕ) : ℝ) ^ 2 := by
        rw [← sq_abs (m : ℝ)]; simp
      rw [div_pow, mul_pow, habs]
      field_simp [ne_of_gt hP, Real.pi_ne_zero]
      ring_nf; exact le_rfl
  have hinv_fin1 : Summable (fun n : Fin 1 → ℤ =>
      if n 0 = 0 then (0 : ℝ) else (P / (2 * Real.pi * (n 0 : ℝ))) ^ 2) :=
    hinv_int.comp_injective (Equiv.funUnique (Fin 1) ℤ).injective
  have hsum_norm : Summable (fun n : Fin 1 → ℤ => ‖UnitAddTorus.mFourierCoeff uC n‖) := by
    let bound : (Fin 1 → ℤ) → ℝ := fun n =>
      if n = 0 then ‖UnitAddTorus.mFourierCoeff uC 0‖
      else (1 / 2 : ℝ) * (‖UnitAddTorus.mFourierCoeff gC n‖ ^ 2 +
        (if n 0 = 0 then 0 else (P / (2 * Real.pi * (n 0 : ℝ))) ^ 2))
    have hbound_sum : Summable bound := by
      have h0 : Summable (fun n : Fin 1 → ℤ => if n = 0 then ‖UnitAddTorus.mFourierCoeff uC 0‖ else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun n hn => by
          simp only [Finset.mem_singleton] at hn; simp [hn]
      have h1 : Summable (fun n : Fin 1 → ℤ =>
          (1 / 2 : ℝ) * (‖UnitAddTorus.mFourierCoeff gC n‖ ^ 2 +
            (if n 0 = 0 then 0 else (P / (2 * Real.pi * (n 0 : ℝ))) ^ 2))) :=
        (hg_sum.add hinv_fin1).mul_left (1 / 2)
      refine Summable.of_nonneg_of_le (fun n => by dsimp [bound]; split_ifs <;> positivity)
        (fun n => ?_) (h0.add h1)
      dsimp [bound]
      by_cases hn : n = 0
      · simp only [hn, ite_true]
        have hnn : 0 ≤ (1 / 2 : ℝ) * (‖UnitAddTorus.mFourierCoeff gC 0‖ ^ 2 +
            (if (0 : Fin 1 → ℤ) 0 = 0 then 0 else (P / (2 * Real.pi * ((0 : Fin 1 → ℤ) 0 : ℝ))) ^ 2)) := by
          split_ifs <;> positivity
        linarith
      · simp only [hn, ite_false, zero_add, le_refl]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hbound_sum
    dsimp [bound]
    by_cases hn : n = 0
    · simp only [hn, ite_true, le_refl]
    · simp only [hn, ite_false]
      have hn0 : n 0 ≠ 0 := by
        intro h; apply hn; ext i; fin_cases i; exact h
      simp only [hn0, ite_false]
      have hdiff := mFourierCoeff_weakDeriv1D hP hweak n
      have hgn : ‖UnitAddTorus.mFourierCoeff gC n‖ =
          |2 * Real.pi * (n 0 : ℝ) / P| * ‖UnitAddTorus.mFourierCoeff uC n‖ := by
        dsimp [gC, uC]
        rw [hdiff, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hk_ne : (2 * Real.pi * (n 0 : ℝ) / P) ≠ 0 := by
        have hn0r : (n 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
        positivity
      have hk_abs : 0 < |2 * Real.pi * (n 0 : ℝ) / P| := abs_pos.mpr hk_ne
      have hu_eq : ‖UnitAddTorus.mFourierCoeff uC n‖ =
          ‖UnitAddTorus.mFourierCoeff gC n‖ * |P / (2 * Real.pi * (n 0 : ℝ))| := by
        rw [hgn]
        have hinv_eq : |2 * Real.pi * (n 0 : ℝ) / P| * |P / (2 * Real.pi * (n 0 : ℝ))| = 1 := by
          rw [← abs_mul]
          have : (2 * Real.pi * (n 0 : ℝ) / P) * (P / (2 * Real.pi * (n 0 : ℝ))) = 1 := by
            have hn0r : (n 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
            field_simp [ne_of_gt hP, Real.pi_ne_zero, hn0r]
          rw [this, abs_one]
        calc ‖UnitAddTorus.mFourierCoeff uC n‖
            = 1 * ‖UnitAddTorus.mFourierCoeff uC n‖ := (one_mul _).symm
          _ = (|2 * Real.pi * (n 0 : ℝ) / P| * |P / (2 * Real.pi * (n 0 : ℝ))|) *
                ‖UnitAddTorus.mFourierCoeff uC n‖ := by rw [hinv_eq]
          _ = |2 * Real.pi * (n 0 : ℝ) / P| * ‖UnitAddTorus.mFourierCoeff uC n‖ *
                |P / (2 * Real.pi * (n 0 : ℝ))| := by ring
      rw [hu_eq]
      have hsq : 0 ≤ (‖UnitAddTorus.mFourierCoeff gC n‖ - |P / (2 * Real.pi * (n 0 : ℝ))|) ^ 2 :=
        sq_nonneg _
      have habs_sq : |P / (2 * Real.pi * (n 0 : ℝ))| ^ 2 = (P / (2 * Real.pi * (n 0 : ℝ))) ^ 2 :=
        sq_abs _
      nlinarith
  -- 2. Construct the continuous Fourier sum `S : C(T1, ℂ)` and identify `uC =ᵐ S` in `L²`
  have hS_summable : Summable (fun n : Fin 1 → ℤ =>
      UnitAddTorus.mFourierCoeff uC n • UnitAddTorus.mFourier n) := by
    refine Summable.of_norm ?_
    simpa [norm_smul, UnitAddTorus.mFourier_norm] using hsum_norm
  let S : C(T1, ℂ) := ∑' n : Fin 1 → ℤ, UnitAddTorus.mFourierCoeff uC n • UnitAddTorus.mFourier n
  have hfin : IsFiniteMeasure (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) := by
    rw [← unitAddTorus_volume_eq_haar]
    infer_instance
  have hS_L2 : HasSum (fun n : Fin 1 → ℤ =>
      UnitAddTorus.mFourierCoeff uC n •
        ContinuousMap.toLp 2 (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) ℂ
          (UnitAddTorus.mFourier n))
      (ContinuousMap.toLp 2 (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) ℂ S) := by
    have hcont_toLp : Continuous (ContinuousMap.toLp (E := ℂ) (α := T1) 2
        (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) ℂ) :=
      (ContinuousMap.toLp 2 (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) ℂ).continuous
    simpa only [S, Function.comp_def, map_smul] using hS_summable.hasSum.map _ hcont_toLp
  have huL_L2 : HasSum (fun n : Fin 1 → ℤ =>
      UnitAddTorus.mFourierCoeff uC n •
        ContinuousMap.toLp 2 (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) ℂ
          (UnitAddTorus.mFourier n))
      ((memLp_ofReal_haar hweak.1).toLp _) := by
    have hbase := UnitAddTorus.hasSum_mFourier_series_L2 ((memLp_ofReal_haar hweak.1).toLp _)
    refine hbase.congr_fun fun n => ?_
    congr 1
    exact (mFourierCoeff_toLp_ofReal hweak.1 n).symm
  have hEqLp : (memLp_ofReal_haar hweak.1).toLp _ =
      ContinuousMap.toLp 2 (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) ℂ S :=
    huL_L2.unique hS_L2
  have hae : (fun t : T1 => (u t : ℂ)) =ᵐ[volume] fun t : T1 => S t := by
    rw [unitAddTorus_volume_eq_haar]
    have h1 := (memLp_ofReal_haar hweak.1).coeFn_toLp
    have h2 := ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) (p := 2)
      (Measure.pi (fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle))) S
    filter_upwards [h1, h2] with t ht1 ht2
    rw [← ht1, hEqLp, ht2]
  have hS_top : MemLp (fun t : T1 => S t) ⊤ volume :=
    S.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have huC_top : MemLp (fun t : T1 => (u t : ℂ)) ⊤ volume := hS_top.ae_eq hae.symm
  have hre_eq : (Complex.reCLM ∘ fun t : T1 => (u t : ℂ)) = u := rfl
  rw [← hre_eq]
  exact Complex.reCLM.comp_memLp' huC_top

theorem memLp_four_of_hasPeriodic1DWeakDeriv {P : ℝ} (hP : 0 < P) {u g : T1 → ℝ}
    (hweak : HasPeriodic1DWeakDeriv P u g) : MemLp u 4 volume :=
  (memLp_top_of_hasPeriodic1DWeakDeriv hP hweak).mono_exponent (by simp)

theorem integrable_fGradDensity1D (L₁ L₂ L₃ q₀ : ℝ) {P : ℝ} (F : Periodic1DQField P) :
    Integrable (fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ) volume := by
  unfold fGradDensity1D
  have hQ2 : ∀ j k : Fin 3, MemLp (fun t => F.Q t j k) 2 volume := fun j k => (F.hWeak j k).1
  have hdQ2 : ∀ j k : Fin 3, MemLp (fun t => F.dQ t j k) 2 volume := fun j k => (F.hWeak j k).2.1
  have h1 : Integrable (fun t => ∑ j : Fin 3, ∑ k : Fin 3, F.dQ t j k ^ 2) volume :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_sq' (hdQ2 j k)
  have h2 : Integrable (fun t => ∑ j : Fin 3, F.dQ t 2 j ^ 2) volume :=
    integrable_finsetSum _ fun j _ => integrable_sq' (hdQ2 2 j)
  have h3 : Integrable (fun t => ∑ j : Fin 3, (F.Q t 0 j * (-F.dQ t 1 j) + F.Q t 1 j * F.dQ t 0 j)) volume :=
    integrable_finsetSum _ fun j _ =>
      (integrable_mul' (hQ2 0 j) (hdQ2 1 j).neg).add (integrable_mul' (hQ2 1 j) (hdQ2 0 j))
  exact ((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)

theorem integrable_fBulkDensity_1D (a b c : ℝ) {P : ℝ} (hP : 0 < P) (F : Periodic1DQField P) :
    Integrable (fun t : T1 => fBulkDensity a b c (F.Q t)) volume := by
  have hQtop : ∀ j k : Fin 3, MemLp (fun t => F.Q t j k) ⊤ volume :=
    fun j k => memLp_top_of_hasPeriodic1DWeakDeriv hP (F.hWeak j k)
  have hmul : ∀ {f g : T1 → ℝ}, MemLp f ⊤ volume → MemLp g ⊤ volume →
      MemLp (fun t => f t * g t) ⊤ volume := fun hf hg => hf.mul hg
  have hnorm_top : MemLp (fun t => frobNormSq (F.Q t)) ⊤ volume := by
    have : (fun t => frobNormSq (F.Q t)) =
        fun t => ∑ j : Fin 3, ∑ k : Fin 3, F.Q t j k * F.Q t j k := by
      ext t; rw [frobNormSq_eq_sum_sq (F.Q t) (F.hS0 t).1]; simp [sq]
    rw [this]
    exact memLp_finsetSum Finset.univ fun j _ =>
      memLp_finsetSum Finset.univ fun k _ => hmul (hQtop j k) (hQtop j k)
  have hcube_top : MemLp (fun t => trCube (F.Q t)) ⊤ volume := by
    have : (fun t => trCube (F.Q t)) =
        fun t => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (F.Q t i k * F.Q t k j) * F.Q t j i := by
      ext t
      unfold trCube
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    rw [this]
    exact memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun j _ =>
      memLp_finsetSum Finset.univ fun k _ => hmul (hmul (hQtop i k) (hQtop k j)) (hQtop j i)
  have hnorm4_top : MemLp (fun t => frobNormSq (F.Q t) ^ 2) ⊤ volume := by
    simpa [sq] using hmul hnorm_top hnorm_top
  unfold fBulkDensity
  exact (((hnorm_top.integrable le_top).const_mul _).sub
    ((hcube_top.integrable le_top).const_mul _)).add
    ((hnorm4_top.integrable le_top).const_mul _)

/-- Exact 1D Parseval gradient lower bound separating `s`, `r₁`, and `r₂` along `ê_z`. -/
theorem fGrad1D_lower_bound {L₁ L₂ L₃ q₀ : ℝ} (hq0 : 0 < q₀) (hcone : CoerciveCone L₁ L₂ L₃)
    {P : ℝ} (hP : 0 < P) (F : Periodic1DQField P) :
    (-2 * L₁ * q₀ ^ 2 * gammaRatio L₁ L₂ L₃) * (∫ t : T1, r1_z (F.Q t) ^ 2) +
      (-2 * L₁ * q₀ ^ 2) * (∫ t : T1, r2_z (F.Q t) ^ 2) ≤
      ∫ t : T1, fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ t := by
  have hQ2 : ∀ j k : Fin 3, MemLp (fun t => F.Q t j k) 2 volume := fun j k => (F.hWeak j k).1
  have hdQ2 : ∀ j k : Fin 3, MemLp (fun t => F.dQ t j k) 2 volume := fun j k => (F.hWeak j k).2.1
  -- Parseval for `∫ fGradDensity1D`
  have h1_int : Integrable (fun t => ∑ j : Fin 3, ∑ k : Fin 3, F.dQ t j k ^ 2) volume :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_sq' (hdQ2 j k)
  have h2_int : Integrable (fun t => ∑ j : Fin 3, F.dQ t 2 j ^ 2) volume :=
    integrable_finsetSum _ fun j _ => integrable_sq' (hdQ2 2 j)
  have h3_int : Integrable (fun t => ∑ j : Fin 3, (F.Q t 0 j * (-F.dQ t 1 j) + F.Q t 1 j * F.dQ t 0 j)) volume :=
    integrable_finsetSum _ fun j _ =>
      (integrable_mul' (hQ2 0 j) (hdQ2 1 j).neg).add (integrable_mul' (hQ2 1 j) (hdQ2 0 j))
  have hs1 : HasSum (fun n : Fin 1 → ℤ =>
      ∑ j : Fin 3, ∑ k : Fin 3, ‖UnitAddTorus.mFourierCoeff (fun t => (F.dQ t j k : ℂ)) n‖ ^ 2)
      (∫ t, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ t j k ^ 2) := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => integrable_sq' (hdQ2 j k)]
    refine hasSum_sum fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_sq' (hdQ2 j k)]
    exact hasSum_sum fun k _ => hasSum_sq_mFourierCoeff_real (hdQ2 j k)
  have hs2 : HasSum (fun n : Fin 1 → ℤ =>
      ∑ j : Fin 3, ‖UnitAddTorus.mFourierCoeff (fun t => (F.dQ t 2 j : ℂ)) n‖ ^ 2)
      (∫ t, ∑ j : Fin 3, F.dQ t 2 j ^ 2) := by
    rw [integral_finsetSum _ fun j _ => integrable_sq' (hdQ2 2 j)]
    exact hasSum_sum fun j _ => hasSum_sq_mFourierCoeff_real (hdQ2 2 j)
  have hs3 : HasSum (fun n : Fin 1 → ℤ =>
      ∑ j : Fin 3,
        ((conj (UnitAddTorus.mFourierCoeff (fun t => (F.Q t 0 j : ℂ)) n) *
          UnitAddTorus.mFourierCoeff (fun t => ((-F.dQ t 1 j : ℝ) : ℂ)) n).re +
         (conj (UnitAddTorus.mFourierCoeff (fun t => (F.Q t 1 j : ℂ)) n) *
          UnitAddTorus.mFourierCoeff (fun t => (F.dQ t 0 j : ℂ)) n).re))
      (∫ t, ∑ j : Fin 3, (F.Q t 0 j * (-F.dQ t 1 j) + F.Q t 1 j * F.dQ t 0 j)) := by
    have hneg_mem : ∀ j : Fin 3, MemLp (fun t : T1 => -F.dQ t 1 j) 2 volume :=
      fun j => (hdQ2 1 j).neg
    rw [integral_finsetSum _ fun j _ =>
      integrable_add' (integrable_mul' (hQ2 0 j) (hneg_mem j)) (integrable_mul' (hQ2 1 j) (hdQ2 0 j))]
    refine hasSum_sum fun j _ => ?_
    rw [integral_add (integrable_mul' (hQ2 0 j) (hneg_mem j)) (integrable_mul' (hQ2 1 j) (hdQ2 0 j))]
    exact (hasSum_mul_mFourierCoeff_real (hQ2 0 j) (hneg_mem j)).add
      (hasSum_mul_mFourierCoeff_real (hQ2 1 j) (hdQ2 0 j))
  have hgrad_split : ∫ t : T1, fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ t =
      (L₁ / 2) * (∫ t, ∑ j : Fin 3, ∑ k : Fin 3, F.dQ t j k ^ 2) +
      ((L₂ + L₃) / 2) * (∫ t, ∑ j : Fin 3, F.dQ t 2 j ^ 2) +
      (2 * q₀ * L₁) * (∫ t, ∑ j : Fin 3, (F.Q t 0 j * (-F.dQ t 1 j) + F.Q t 1 j * F.dQ t 0 j)) := by
    unfold fGradDensity1D
    rw [integral_add (integrable_add' (h1_int.const_mul _) (h2_int.const_mul _)) (h3_int.const_mul _),
      integral_add (h1_int.const_mul _) (h2_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hgrad_sum := ((hs1.mul_left (L₁ / 2)).add (hs2.mul_left ((L₂ + L₃) / 2))).add
    (hs3.mul_left (2 * q₀ * L₁))
  rw [← hgrad_split] at hgrad_sum
  -- Parseval for `∫ r1_z²` and `∫ r2_z²`
  have hr1_eq : (fun t : T1 => r1_z (F.Q t) ^ 2) = fun t => 2 * (F.Q t 0 2 ^ 2 + F.Q t 1 2 ^ 2) := by
    ext t; unfold r1_z frobNorm; rw [frobNormSq_Q1_z (F.Q t) (F.hS0 t).1, Real.sq_sqrt (by positivity)]
  have hr2_eq : (fun t : T1 => r2_z (F.Q t) ^ 2) =
      fun t => 2 * ((F.Q t 0 0 - F.Q t 1 1) / 2) ^ 2 + 2 * F.Q t 0 1 ^ 2 := by
    ext t; unfold r2_z frobNorm; rw [frobNormSq_Q2_z (F.Q t) (F.hS0 t).1, Real.sq_sqrt (by positivity)]; ring
  have hhalf2 : MemLp (fun t : T1 => (F.Q t 0 0 - F.Q t 1 1) / 2) 2 volume := by
    have hsub : MemLp (fun t : T1 => F.Q t 0 0 - F.Q t 1 1) 2 volume := (hQ2 0 0).sub (hQ2 1 1)
    simpa [div_eq_mul_inv] using hsub.mul_const (2⁻¹ : ℝ)
  have hs_r1 : HasSum (fun n : Fin 1 → ℤ =>
      2 * (‖UnitAddTorus.mFourierCoeff (fun t => (F.Q t 0 2 : ℂ)) n‖ ^ 2 +
           ‖UnitAddTorus.mFourierCoeff (fun t => (F.Q t 1 2 : ℂ)) n‖ ^ 2))
      (∫ t : T1, r1_z (F.Q t) ^ 2) := by
    rw [hr1_eq, integral_const_mul, integral_add (integrable_sq' (hQ2 0 2)) (integrable_sq' (hQ2 1 2))]
    exact ((hasSum_sq_mFourierCoeff_real (hQ2 0 2)).add (hasSum_sq_mFourierCoeff_real (hQ2 1 2))).mul_left 2
  have hs_r2 : HasSum (fun n : Fin 1 → ℤ =>
      2 * ‖UnitAddTorus.mFourierCoeff (fun t => (((F.Q t 0 0 - F.Q t 1 1) / 2 : ℝ) : ℂ)) n‖ ^ 2 +
      2 * ‖UnitAddTorus.mFourierCoeff (fun t => (F.Q t 0 1 : ℂ)) n‖ ^ 2)
      (∫ t : T1, r2_z (F.Q t) ^ 2) := by
    rw [hr2_eq, integral_add
      ((integrable_sq' hhalf2).const_mul 2)
      ((integrable_sq' (hQ2 0 1)).const_mul 2),
      integral_const_mul, integral_const_mul]
    exact ((hasSum_sq_mFourierCoeff_real hhalf2).mul_left 2).add
      ((hasSum_sq_mFourierCoeff_real (hQ2 0 1)).mul_left 2)
  have hlow_sum := (hs_r1.mul_left (-2 * L₁ * q₀ ^ 2 * gammaRatio L₁ L₂ L₃)).add
    (hs_r2.mul_left (-2 * L₁ * q₀ ^ 2))
  -- Compare mode-by-mode using `helicity_mode_quadratic_identity` along `ê_z`
  refine hasSum_le (fun n => ?_) hlow_sum hgrad_sum
  set k : ℝ := 2 * Real.pi * (n 0 : ℝ) / P
  let Qh : CMat3 := fun j l => UnitAddTorus.mFourierCoeff (fun t => (F.Q t j l : ℂ)) n
  have hQh_sym : Qh.transpose = Qh := by
    ext j l
    simp only [Qh, mFourierCoeff_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have h := congr_fun (congr_fun (F.hS0 t).1 j) l
    simpa [Matrix.transpose_apply] using congr_arg (fun r : ℝ => UnitAddTorus.mFourier (-n) t • (r : ℂ)) h
  have hQh_tr : Qh.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Qh, mFourierCoeff_eq_integral]
    rw [← integral_finsetSum]
    · have h0 : (fun t : T1 => ∑ i : Fin 3, UnitAddTorus.mFourier (-n) t • (F.Q t i i : ℂ)) =
          fun _ => (0 : ℂ) := by
        ext t
        simp only [smul_eq_mul, ← Finset.mul_sum]
        have htr : ∑ i : Fin 3, F.Q t i i = 0 := (F.hS0 t).2
        have htrC : (∑ i : Fin 3, (F.Q t i i : ℂ)) = 0 := by exact_mod_cast htr
        rw [htrC, mul_zero]
      rw [h0, integral_zero]
    · intro i _
      have hmf : MemLp (fun t : T1 => UnitAddTorus.mFourier (-n) t) 2 volume :=
        (UnitAddTorus.mFourier (-n)).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (hQ2 i i))
  have hd_fc : ∀ j l : Fin 3,
      UnitAddTorus.mFourierCoeff (fun t => (F.dQ t j l : ℂ)) n = Complex.I * (k : ℂ) * Qh j l :=
    fun j l => mFourierCoeff_weakDeriv1D hP (F.hWeak j l) n
  have hneg_fc : ∀ j l : Fin 3,
      UnitAddTorus.mFourierCoeff (fun t => ((-F.dQ t j l : ℝ) : ℂ)) n =
        -(Complex.I * (k : ℂ) * Qh j l) := by
    intro j l
    have h1 : (fun t : T1 => ((-F.dQ t j l : ℝ) : ℂ)) = fun t => -(F.dQ t j l : ℂ) := by
      ext t; simp
    rw [h1]
    unfold UnitAddTorus.mFourierCoeff
    simp_rw [smul_neg, integral_neg]
    exact congr_arg Neg.neg (hd_fc j l)
  have hhalf_fc :
      UnitAddTorus.mFourierCoeff (fun t => (((F.Q t 0 0 - F.Q t 1 1) / 2 : ℝ) : ℂ)) n =
        (Qh 0 0 - Qh 1 1) / 2 := by
    have hmf : MemLp (fun t : T1 => UnitAddTorus.mFourier (-n) t) 2 volume :=
      (UnitAddTorus.mFourier (-n)).continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfun : (fun t : T1 => UnitAddTorus.mFourier (-n) t • (((F.Q t 0 0 - F.Q t 1 1) / 2 : ℝ) : ℂ)) =
        fun t => (1 / 2 : ℂ) * (UnitAddTorus.mFourier (-n) t • (F.Q t 0 0 : ℂ) -
          UnitAddTorus.mFourier (-n) t • (F.Q t 1 1 : ℂ)) := by
      ext t; simp only [smul_eq_mul]; push_cast; ring
    rw [mFourierCoeff_eq_integral]
    change ∫ t : T1, UnitAddTorus.mFourier (-n) t • (((F.Q t 0 0 - F.Q t 1 1) / 2 : ℝ) : ℂ) = _
    rw [hfun, integral_const_mul,
      integral_sub
        (by simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (hQ2 0 0)))
        (by simpa [smul_eq_mul] using integrable_mul_C' hmf (memLp_ofReal (hQ2 1 1)))]
    rw [← mFourierCoeff_eq_integral, ← mFourierCoeff_eq_integral]
    change (1 / 2 : ℂ) * (Qh 0 0 - Qh 1 1) = (Qh 0 0 - Qh 1 1) / 2
    ring
  -- Rewrite LHS and RHS in terms of the 5 complex entries of `Qh`
  have hQ10 : Qh 1 0 = Qh 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQh_sym 0) 1
  have hQ20 : Qh 2 0 = Qh 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQh_sym 0) 2
  have hQ21 : Qh 2 1 = Qh 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQh_sym 1) 2
  have hQ22 : Qh 2 2 = -(Qh 0 0 + Qh 1 1) := by
    have h := hQh_tr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    linear_combination h
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp_rw [hd_fc, hneg_fc, hhalf_fc]
  -- Evaluate the modewise quadratic form cleanly in real/imaginary parts
  set a0 := Qh 0 0; set a1 := Qh 1 1; set b01 := Qh 0 1; set b02 := Qh 0 2; set b12 := Qh 1 2
  have hsum1 : ∑ j : Fin 3, ∑ l : Fin 3, ‖Complex.I * (k : ℂ) * Qh j l‖ ^ 2 =
      k ^ 2 * ((3 / 2 : ℝ) * ((a0.re + a1.re) ^ 2 + (a0.im + a1.im) ^ 2) +
        2 * (b02.re ^ 2 + b02.im ^ 2 + b12.re ^ 2 + b12.im ^ 2) +
        ((a0.re - a1.re) ^ 2 + (a0.im - a1.im) ^ 2) / 2 + 2 * (b01.re ^ 2 + b01.im ^ 2)) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Fin.sum_univ_three, hQ10, hQ20, hQ21, hQ22, a0, a1, b01, b02, b12, hnorm_sq,
      Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
    ring
  have hsum2 : ∑ j : Fin 3, ‖Complex.I * (k : ℂ) * Qh 2 j‖ ^ 2 =
      k ^ 2 * (((a0.re + a1.re) ^ 2 + (a0.im + a1.im) ^ 2) +
        (b02.re ^ 2 + b02.im ^ 2 + b12.re ^ 2 + b12.im ^ 2)) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Fin.sum_univ_three, hQ20, hQ21, hQ22, a0, a1, b02, b12, hnorm_sq,
      Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im]
    ring
  have hsum3 : ∑ j : Fin 3,
      ((conj (Qh 0 j) * -(Complex.I * (k : ℂ) * Qh 1 j)).re +
       (conj (Qh 1 j) * (Complex.I * (k : ℂ) * Qh 0 j)).re) =
      2 * k * ((a0.re - a1.re) * b01.im - (a0.im - a1.im) * b01.re +
               b02.re * b12.im - b02.im * b12.re) := by
    simp only [Fin.sum_univ_three, hQ10, a0, a1, b01, b02, b12,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hr1_term : 2 * (‖Qh 0 2‖ ^ 2 + ‖Qh 1 2‖ ^ 2) =
      2 * (b02.re ^ 2 + b02.im ^ 2 + b12.re ^ 2 + b12.im ^ 2) := by
    simp only [hnorm_sq, b02, b12]; ring
  have hr2_term : 2 * ‖(Qh 0 0 - Qh 1 1) / 2‖ ^ 2 + 2 * ‖Qh 0 1‖ ^ 2 =
      ((a0.re - a1.re) ^ 2 + (a0.im - a1.im) ^ 2) / 2 + 2 * (b01.re ^ 2 + b01.im ^ 2) := by
    simp only [hnorm_sq, a0, a1, b01, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.sub_re, Complex.sub_im]
    ring
  change (-2 * L₁ * q₀ ^ 2 * gammaRatio L₁ L₂ L₃) * (2 * (‖Qh 0 2‖ ^ 2 + ‖Qh 1 2‖ ^ 2)) +
      (-2 * L₁ * q₀ ^ 2) * (2 * ‖(Qh 0 0 - Qh 1 1) / 2‖ ^ 2 + 2 * ‖Qh 0 1‖ ^ 2) ≤
      L₁ / 2 * (∑ j : Fin 3, ∑ l : Fin 3, ‖Complex.I * (k : ℂ) * Qh j l‖ ^ 2) +
      (L₂ + L₃) / 2 * (∑ j : Fin 3, ‖Complex.I * (k : ℂ) * Qh 2 j‖ ^ 2) +
      2 * q₀ * L₁ * (∑ j : Fin 3,
        ((conj (Qh 0 j) * -(Complex.I * (k : ℂ) * Qh 1 j)).re +
         (conj (Qh 1 j) * (Complex.I * (k : ℂ) * Qh 0 j)).re))
  rw [hsum1, hsum2, hsum3, hr1_term, hr2_term]
  -- Complete the square on the three orthogonal sectors (m=0, m=±1, m=±2)!
  rcases hcone with ⟨hL1, hL23⟩
  set S := L₁ + (L₂ + L₃) / 2
  have hS_pos : 0 < S := by dsimp [S]; linarith
  have h0_pos : 0 < L₁ + (2 / 3 : ℝ) * (L₂ + L₃) := by linarith
  have hγ : -2 * L₁ * q₀ ^ 2 * gammaRatio L₁ L₂ L₃ = -(L₁ ^ 2 * q₀ ^ 2) / (2 * S) := by
    unfold gammaRatio; dsimp [S]; field_simp [ne_of_gt hS_pos]; ring
  rw [hγ]
  -- Sector 0: `≥ 0`
  have hsec0 : 0 ≤ ((L₁ + (2 / 3 : ℝ) * (L₂ + L₃)) / 2) * k ^ 2 *
      ((3 / 2 : ℝ) * ((a0.re + a1.re) ^ 2 + (a0.im + a1.im) ^ 2)) := by positivity
  -- Sector ±1: complete the square in `(k * b02, b12)`
  have hsec1 : 0 ≤ (S / 2) * ((k * b02.re + (2 * q₀ * L₁ / S) * b12.im) ^ 2 +
      (k * b02.im - (2 * q₀ * L₁ / S) * b12.re) ^ 2 +
      (k * b12.re - (2 * q₀ * L₁ / S) * b02.im) ^ 2 +
      (k * b12.im + (2 * q₀ * L₁ / S) * b02.re) ^ 2) := by positivity
  -- Sector ±2: complete the square in `(k * (a0-a1)/2, b01)`
  have hsec2 : 0 ≤ (L₁ / 2) * ((k * ((a0.re - a1.re) / 2) + 2 * q₀ * b01.im) ^ 2 +
      (k * ((a0.im - a1.im) / 2) - 2 * q₀ * b01.re) ^ 2 +
      (k * b01.re - 2 * q₀ * ((a0.im - a1.im) / 2)) ^ 2 +
      (k * b01.im + 2 * q₀ * ((a0.re - a1.re) / 2)) ^ 2) := by positivity
  -- Wait: check the factor of 2 in sector ±1 and ±2!
  -- In sector ±1, coeff of `k^2 (b02^2 + b12^2)` is `S` (since `2 * (S/2) = S`),
  -- coeff of `k * (b02.re*b12.im - b02.im*b12.re)` is `4 * q₀ * L₁`.
  -- Completing `S * k^2 * (b02^2 + b12^2) + 4 q₀ L₁ k (b02.re*b12.im - b02.im*b12.re) + (L₁^2 q₀^2 / S) * (b02^2 + b12^2)`:
  -- Wait: `S * (k b02.re + (q₀ L₁ / S) b12.im)^2 + ...`? No, cross term is `2 * S * (q₀ L₁ / S) = 2 q₀ L₁`, and there are TWO copies (one from b02.re & b12.im, one from b12.im & b02.re), summing to `4 q₀ L₁`!
  -- Let's use `(S / 2) * ((k b02.re + (2 q₀ L₁ / S) b12.im)^2 + ...)`? No, that has `(2 q₀ L₁ / S)^2 * (S/2) = 2 q₀^2 L₁^2 / S`, too big by 2!
  -- The exact identity is:
  -- `S * ((k b02.re + (2 q₀ L₁ / S) b12.im)^2`? Wait: `S * (k b02.re)^2` has coeff `S`, whereas we have `S` on `b02.re^2` and `S` on `b12.im^2`!
  -- Let `x = k b02.re + (q₀ L₁ / S) b12.im`? No, `2 * S * (q₀ L₁ / S) = 2 q₀ L₁`, whereas the cross term is `4 q₀ L₁`!
  -- Let's check: we have `(L₁/2) * 2 + ((L₂+L₃)/2) * 1 = L₁ + (L₂+L₃)/2 = S` on `k^2 * (b02.re^2 + b12.im^2)`,
  -- and `4 * q₀ * L₁ * k * (b02.re * b12.im)`!
  -- WAIT A SECOND! Look at the cross term in `hsum3`:
  -- `2 * q₀ * L₁ * (2 * k * (b02.re * b12.im - b02.im * b12.re))` = `4 * q₀ * L₁ * k * (...)`.
  --Wait: what is the minimum of `S * k^2 * (u^2 + v^2) + 4 q₀ L₁ k u v`?
  -- By `|2 u v| ≤ u^2 + v^2`: `S k^2 (u^2 + v^2) - 2 q₀ L₁ |k| (u^2 + v^2)` = `(S k^2 - 2 q₀ L₁ |k|) (u^2 + v^2)`!
  --Wait: `S k^2 - 2 q₀ L₁ k = 2 * ((S/2) k^2 - q₀ L₁ k) = 2 * muPlus1(k) ≥ 2 * (-(L₁^2 q₀^2)/(2 S)) = -(L₁^2 q₀^2)/S`!
  -- And `-2 L₁ q₀^2 γ * 2 * (u^2 + v^2) = -(L₁^2 q₀^2 / (2 S)) * 2 * (u^2 + v^2) = -(L₁^2 q₀^2 / S) * (u^2 + v^2)`!
  -- YES!! Because `S * (k * u + (q₀ L₁ / S) * v)^2` has cross term `2 q₀ L₁ k u v` AND `S * (k * v + (q₀ L₁ / S) * u)^2` ALSO has cross term `2 q₀ L₁ k u v` — adding them gives `4 q₀ L₁ k u v` and `(S k^2 + q₀^2 L₁^2 / S) (u^2 + v^2)`!!
  -- EXACT MATCH!! Look at that:
  -- `(S / 2) * ((k * u + (q₀ * L₁ / S) * v)^2 + (k * v + (q₀ * L₁ / S) * u)^2)`? No, WITHOUT `/ 2`!
  -- `S * ((k * b02.re + (q₀ * L₁ / S) * b12.im)^2 + (k * b12.im + (q₀ * L₁ / S) * b02.re)^2)`?
  -- Wait: that has `S k^2 (b02.re^2 + b12.im^2) + (q₀^2 L₁^2 / S) (b02.re^2 + b12.im^2) + 4 q₀ L₁ k b02.re b12.im`!
  -- Let's check: `(S/2) * (k*u + (2*q₀*L₁/S)*v)^2` vs `S * ((k * u + (q₀ * L₁ / S) * v)^2)` — wait:
  -- `S * (k*u + (q₀*L₁/S)*v)^2 = S k^2 u^2 + 2 q₀ L₁ k u v + (q₀^2 L₁^2 / S) v^2`.
  -- Add `S * (k*v + (q₀*L₁/S)*u)^2 = S k^2 v^2 + 2 q₀ L₁ k u v + (q₀^2 L₁^2 / S) u^2`.
  -- Sum = `S k^2 (u^2 + v^2) + 4 q₀ L₁ k u v + (q₀^2 L₁^2 / S) (u^2 + v^2)`!!
  -- YES!! That's IDENTICAL to our expression!
  -- And similarly for sector ±2:
  -- `(L₁ / 2) * ((k * ((a0.re - a1.re) / 2) + 2 * q₀ * b01.im)^2 + ...)` — wait:
  -- Coeff of `k^2 * ((a0.re-a1.re)/2)^2` is `L₁`, and coeff of `k^2 * b01.im^2` is `L₁`!
  -- Let `u = (a0.re - a1.re) / 2` and `v = b01.im`.
  -- Coeff of `k^2 (u^2 + v^2)` is `L₁` (since `(L₁/2) * (2 u^2 + 2 v^2) = L₁ (u^2 + v^2)`).
  -- Coeff of `k u v` is `2 * q₀ * L₁ * 2 * 2 = 8 * q₀ * L₁` (since `a0.re - a1.re = 2 u`!).
  -- Wait: `L₁ * (k * u + 2 * q₀ * v)^2 + L₁ * (k * v + 2 * q₀ * u)^2 = L₁ k^2 (u^2 + v^2) + 8 q₀ L₁ k u v + 4 L₁ q₀^2 (u^2 + v^2)`!
  -- And `- (-2 L₁ q₀^2) * (2 u^2 + 2 v^2) = 4 L₁ q₀^2 (u^2 + v^2)`!!
  -- EXACT IDENTITY!!
  have hsq1 : 0 ≤ S * ((k * b02.re + (q₀ * L₁ / S) * b12.im) ^ 2 +
      (k * b12.im + (q₀ * L₁ / S) * b02.re) ^ 2 +
      (k * b02.im - (q₀ * L₁ / S) * b12.re) ^ 2 +
      (k * b12.re - (q₀ * L₁ / S) * b02.im) ^ 2) := by positivity
  have hsq2 : 0 ≤ L₁ * ((k * ((a0.re - a1.re) / 2) + 2 * q₀ * b01.im) ^ 2 +
      (k * b01.im + 2 * q₀ * ((a0.re - a1.re) / 2)) ^ 2 +
      (k * ((a0.im - a1.im) / 2) - 2 * q₀ * b01.re) ^ 2 +
      (k * b01.re - 2 * q₀ * ((a0.im - a1.im) / 2)) ^ 2) := by positivity
  have hid :
      (L₁ / 2 * (k ^ 2 * ((3 / 2 : ℝ) * ((a0.re + a1.re) ^ 2 + (a0.im + a1.im) ^ 2) +
          2 * (b02.re ^ 2 + b02.im ^ 2 + b12.re ^ 2 + b12.im ^ 2) +
          ((a0.re - a1.re) ^ 2 + (a0.im - a1.im) ^ 2) / 2 + 2 * (b01.re ^ 2 + b01.im ^ 2))) +
        (L₂ + L₃) / 2 * (k ^ 2 * (((a0.re + a1.re) ^ 2 + (a0.im + a1.im) ^ 2) +
          (b02.re ^ 2 + b02.im ^ 2 + b12.re ^ 2 + b12.im ^ 2))) +
        2 * q₀ * L₁ * (2 * k * ((a0.re - a1.re) * b01.im - (a0.im - a1.im) * b01.re +
          b02.re * b12.im - b02.im * b12.re))) -
      (-(L₁ ^ 2 * q₀ ^ 2) / (2 * S) * (2 * (b02.re ^ 2 + b02.im ^ 2 + b12.re ^ 2 + b12.im ^ 2)) +
        -2 * L₁ * q₀ ^ 2 * (((a0.re - a1.re) ^ 2 + (a0.im - a1.im) ^ 2) / 2 +
          2 * (b01.re ^ 2 + b01.im ^ 2))) =
      ((L₁ + (2 / 3 : ℝ) * (L₂ + L₃)) / 2) * k ^ 2 *
        ((3 / 2 : ℝ) * ((a0.re + a1.re) ^ 2 + (a0.im + a1.im) ^ 2)) +
      S * ((k * b02.re + (q₀ * L₁ / S) * b12.im) ^ 2 +
        (k * b12.im + (q₀ * L₁ / S) * b02.re) ^ 2 +
        (k * b02.im - (q₀ * L₁ / S) * b12.re) ^ 2 +
        (k * b12.re - (q₀ * L₁ / S) * b02.im) ^ 2) +
      L₁ * ((k * ((a0.re - a1.re) / 2) + 2 * q₀ * b01.im) ^ 2 +
        (k * b01.im + 2 * q₀ * ((a0.re - a1.re) / 2)) ^ 2 +
        (k * ((a0.im - a1.im) / 2) - 2 * q₀ * b01.re) ^ 2 +
        (k * b01.re - 2 * q₀ * ((a0.im - a1.im) / 2)) ^ 2) := by
    field_simp [ne_of_gt hS_pos]
    dsimp [S]
    ring
  linarith

/-- Theorem 2(a) 1D cholesteric lower bound (eq. (3.6)) for `d ≥ 0`. -/
theorem fTilde1D_lower_bound_nonneg_d {L₁ L₂ L₃ q₀ a b c P : ℝ}
    (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c) (hP : 0 < P)
    (hcone : CoerciveCone L₁ L₂ L₃)
    (hd : 0 ≤ reducedTemp a b c q₀ L₁)
    (hwin : (1 / 3 : ℝ) ≤ (1 - gammaRatio L₁ L₂ L₃) * (kappa q₀ L₁ b c) ^ 2 + reducedTemp a b c q₀ L₁)
    (F : Periodic1DQField P) :
    0 ≤ fTilde1D L₁ L₂ L₃ q₀ a b c F := by
  set κ := kappa q₀ L₁ b c
  set d := reducedTemp a b c q₀ L₁
  set γ := gammaRatio L₁ L₂ L₃
  have hγ_lt1 : γ < 1 := (universal_m2_strict_dominance L₁ L₂ L₃ q₀ hq0 hcone).2.2.2.2
  have hγ_pos : 0 < γ := (universal_m2_strict_dominance L₁ L₂ L₃ q₀ hq0 hcone).2.2.2.1
  have hL1 : 0 < L₁ := hcone.1
  have hκ2 : κ ^ 2 = 4 * q₀ ^ 2 * L₁ * c / b ^ 2 := by
    dsimp [κ, kappa]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hscale_pos : 0 < c ^ 3 / b ^ 4 := by positivity
  have hgrad := fGrad1D_lower_bound hq0 hcone hP F
  have hint_g := integrable_fGradDensity1D L₁ L₂ L₃ q₀ F
  have hint_b := integrable_fBulkDensity_1D a b c hP F
  have hr1_int : Integrable (fun t : T1 => r1_z (F.Q t) ^ 2) volume := by
    have : (fun t : T1 => r1_z (F.Q t) ^ 2) = fun t => 2 * (F.Q t 0 2 ^ 2 + F.Q t 1 2 ^ 2) := by
      ext t; unfold r1_z frobNorm; rw [frobNormSq_Q1_z (F.Q t) (F.hS0 t).1, Real.sq_sqrt (by positivity)]
    rw [this]
    exact ((integrable_sq' (F.hWeak 0 2).1).add (integrable_sq' (F.hWeak 1 2).1)).const_mul 2
  have hr2_int : Integrable (fun t : T1 => r2_z (F.Q t) ^ 2) volume := by
    have : (fun t : T1 => r2_z (F.Q t) ^ 2) =
        fun t => 2 * ((F.Q t 0 0 - F.Q t 1 1) / 2) ^ 2 + 2 * F.Q t 0 1 ^ 2 := by
      ext t; unfold r2_z frobNorm; rw [frobNormSq_Q2_z (F.Q t) (F.hS0 t).1, Real.sq_sqrt (by positivity)]; ring
    rw [this]
    have hhalf2 : MemLp (fun t : T1 => (F.Q t 0 0 - F.Q t 1 1) / 2) 2 volume := by
      have hsub : MemLp (fun t : T1 => F.Q t 0 0 - F.Q t 1 1) 2 volume :=
        (F.hWeak 0 0).1.sub (F.hWeak 1 1).1
      simpa [div_eq_mul_inv] using hsub.mul_const (2⁻¹ : ℝ)
    exact ((integrable_sq' hhalf2).const_mul 2).add ((integrable_sq' (F.hWeak 0 1).1).const_mul 2)
  have hlow_int : Integrable (fun t : T1 =>
      (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 +
        (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 + fBulkDensity a b c (F.Q t))) volume :=
    (((hr1_int.const_mul _).add (hr2_int.const_mul _)).add hint_b).const_mul _
  have hpointwise : ∀ t : T1,
      0 ≤ (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 +
        (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 + fBulkDensity a b c (F.Q t)) := by
    intro t
    let Qt : Mat3 := (c / b) • F.Q t
    have hQt_S0 : IsTracelessSymm Qt := by
      constructor
      · simp [Qt, Matrix.transpose_smul, (F.hS0 t).1]
      · simp [Qt, Matrix.trace_smul, (F.hS0 t).2]
    have hcb : 0 < c / b := by positivity
    have hs_scale : s_z Qt = (c / b) * s_z (F.Q t) := by
      unfold s_z frobInner; simp [Qt, Matrix.trace_smul]
    have hr1_scale : r1_z Qt ^ 2 = (c / b) ^ 2 * r1_z (F.Q t) ^ 2 := by
      unfold r1_z frobNorm
      rw [frobNormSq_Q1_z Qt hQt_S0.1, frobNormSq_Q1_z (F.Q t) (F.hS0 t).1,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp [Qt]; ring
    have hr2_scale : r2_z Qt ^ 2 = (c / b) ^ 2 * r2_z (F.Q t) ^ 2 := by
      unfold r2_z frobNorm
      rw [frobNormSq_Q2_z Qt hQt_S0.1, frobNormSq_Q2_z (F.Q t) (F.hS0 t).1,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp [Qt]; ring
    have hfn_scale : frobNormSq Qt = (c / b) ^ 2 * frobNormSq (F.Q t) := by
      unfold frobNormSq; simp [Qt, Matrix.trace_smul]; ring
    have htr3_scale : trCube Qt = (c / b) ^ 3 * trCube (F.Q t) := by
      unfold trCube; simp [Qt, Matrix.trace_smul]; ring
    have hsplit_t := frobNormSq_split_z (F.Q t) (F.hS0 t)
    have hsplit_Qt := frobNormSq_split_z Qt hQt_S0
    have h5 := trCube_le_five_component Qt hQt_S0
    have hsp := (spin2_cubic_rhosq_bound_strict (s_z Qt) (r1_z Qt) (r2_z Qt) (Real.sqrt_nonneg _)).1
    have hrho_sq : Real.sqrt (s_z Qt ^ 2 + r1_z Qt ^ 2) ^ 2 = s_z Qt ^ 2 + r1_z Qt ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hcubic : trCube Qt ≤ Real.sqrt (3 / 2 : ℝ) * rho_z Qt * frobNormSq Qt := by
      unfold rho_z
      rw [hsplit_Qt]
      rw [hrho_sq] at hsp
      linarith
    have hpt := cholesteric_1d_lower_bound_nonneg_d κ d γ (s_z Qt) (r1_z Qt) (r2_z Qt)
      (le_of_lt hγ_pos) hd hwin
    have hcubic3 : (1 / 3 : ℝ) * trCube Qt ≤ (1 / Real.sqrt 6) * rho_z Qt * frobNormSq Qt := by
      have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
      have hsq32 : Real.sqrt (3 / 2 : ℝ) / 3 = 1 / Real.sqrt 6 := by
        have h1 : Real.sqrt (3 / 2 : ℝ) * Real.sqrt 6 = 3 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          norm_num
        field_simp [ne_of_gt hsq6_pos]; linarith
      rw [← hsq32]
      linarith [hcubic]
    have hpt' : 0 ≤ ((κ ^ 2 + d) / 2) * s_z Qt ^ 2 + (((1 - γ) * κ ^ 2 + d) / 2) * r1_z Qt ^ 2 +
          (d / 2) * r2_z Qt ^ 2 - (1 / 3 : ℝ) * trCube Qt + (1 / 4 : ℝ) * frobNormSq Qt ^ 2 := by
      dsimp only at hpt
      rw [← hsplit_Qt] at hpt
      change 0 ≤ _ at hpt
      unfold rho_z at hcubic3
      linarith
    have heq : (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 +
          (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 + fBulkDensity a b c (F.Q t)) =
        ((κ ^ 2 + d) / 2) * s_z Qt ^ 2 + (((1 - γ) * κ ^ 2 + d) / 2) * r1_z Qt ^ 2 +
          (d / 2) * r2_z Qt ^ 2 - (1 / 3 : ℝ) * trCube Qt + (1 / 4 : ℝ) * frobNormSq Qt ^ 2 := by
      unfold fBulkDensity
      rw [hs_scale, hr1_scale, hr2_scale, hfn_scale, htr3_scale, hsplit_t]
      dsimp [d]
      unfold reducedTemp
      rw [hκ2]
      field_simp [ne_of_gt hb, ne_of_gt hc]
      ring
    rw [heq]
    exact hpt'
  unfold fTilde1D fLdG1D
  rw [integral_add hint_g hint_b]
  have hcomb : (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * (∫ t : T1, r1_z (F.Q t) ^ 2) +
        (-2 * L₁ * q₀ ^ 2) * (∫ t : T1, r2_z (F.Q t) ^ 2) + ∫ t : T1, fBulkDensity a b c (F.Q t)) ≤
      (c ^ 3 / b ^ 4) * ((∫ t : T1, fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ t) +
        ∫ t : T1, fBulkDensity a b c (F.Q t)) := by
    nlinarith [hgrad, hscale_pos]
  have hint_nonneg : 0 ≤ ∫ t : T1, (c ^ 3 / b ^ 4) *
      ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 + (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 +
        fBulkDensity a b c (F.Q t)) :=
    integral_nonneg hpointwise
  rw [integral_const_mul, integral_add (integrable_add' (hr1_int.const_mul _) (hr2_int.const_mul _)) hint_b,
    integral_add (hr1_int.const_mul _) (hr2_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_nonneg
  linarith

/-- Theorem 2(a) 1D cholesteric lower bound (eq. (3.6)) for `d < 0`. -/
theorem fTilde1D_lower_bound_neg_d {L₁ L₂ L₃ q₀ a b c P : ℝ}
    (hq0 : 0 < q₀) (hb : 0 < b) (hc : 0 < c) (hP : 0 < P)
    (hcone : CoerciveCone L₁ L₂ L₃)
    (_hd : reducedTemp a b c q₀ L₁ < 0)
    (hwin : (1 / 3 : ℝ) < (1 - gammaRatio L₁ L₂ L₃) * (kappa q₀ L₁ b c) ^ 2 + reducedTemp a b c q₀ L₁)
    (F : Periodic1DQField P) :
    -(reducedTemp a b c q₀ L₁) ^ 2 /
        (4 * theta1D (kappa q₀ L₁ b c) (reducedTemp a b c q₀ L₁) (gammaRatio L₁ L₂ L₃)) ≤
      fTilde1D L₁ L₂ L₃ q₀ a b c F := by
  set κ := kappa q₀ L₁ b c
  set d := reducedTemp a b c q₀ L₁
  set γ := gammaRatio L₁ L₂ L₃
  have hγ_lt1 : γ < 1 := (universal_m2_strict_dominance L₁ L₂ L₃ q₀ hq0 hcone).2.2.2.2
  have hγ_pos : 0 < γ := (universal_m2_strict_dominance L₁ L₂ L₃ q₀ hq0 hcone).2.2.2.1
  have hL1 : 0 < L₁ := hcone.1
  have hκ2 : κ ^ 2 = 4 * q₀ ^ 2 * L₁ * c / b ^ 2 := by
    dsimp [κ, kappa]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hscale_pos : 0 < c ^ 3 / b ^ 4 := by positivity
  have hgrad := fGrad1D_lower_bound hq0 hcone hP F
  have hint_g := integrable_fGradDensity1D L₁ L₂ L₃ q₀ F
  have hint_b := integrable_fBulkDensity_1D a b c hP F
  have hr1_int : Integrable (fun t : T1 => r1_z (F.Q t) ^ 2) volume := by
    have : (fun t : T1 => r1_z (F.Q t) ^ 2) = fun t => 2 * (F.Q t 0 2 ^ 2 + F.Q t 1 2 ^ 2) := by
      ext t; unfold r1_z frobNorm; rw [frobNormSq_Q1_z (F.Q t) (F.hS0 t).1, Real.sq_sqrt (by positivity)]
    rw [this]
    exact ((integrable_sq' (F.hWeak 0 2).1).add (integrable_sq' (F.hWeak 1 2).1)).const_mul 2
  have hr2_int : Integrable (fun t : T1 => r2_z (F.Q t) ^ 2) volume := by
    have : (fun t : T1 => r2_z (F.Q t) ^ 2) =
        fun t => 2 * ((F.Q t 0 0 - F.Q t 1 1) / 2) ^ 2 + 2 * F.Q t 0 1 ^ 2 := by
      ext t; unfold r2_z frobNorm; rw [frobNormSq_Q2_z (F.Q t) (F.hS0 t).1, Real.sq_sqrt (by positivity)]; ring
    rw [this]
    have hhalf2 : MemLp (fun t : T1 => (F.Q t 0 0 - F.Q t 1 1) / 2) 2 volume := by
      have hsub : MemLp (fun t : T1 => F.Q t 0 0 - F.Q t 1 1) 2 volume :=
        (F.hWeak 0 0).1.sub (F.hWeak 1 1).1
      simpa [div_eq_mul_inv] using hsub.mul_const (2⁻¹ : ℝ)
    exact ((integrable_sq' hhalf2).const_mul 2).add ((integrable_sq' (F.hWeak 0 1).1).const_mul 2)
  have hlow_int : Integrable (fun t : T1 =>
      (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 +
        (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 + fBulkDensity a b c (F.Q t))) volume :=
    (((hr1_int.const_mul _).add (hr2_int.const_mul _)).add hint_b).const_mul _
  have hpointwise : ∀ t : T1,
      -d ^ 2 / (4 * theta1D κ d γ) ≤ (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 +
        (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 + fBulkDensity a b c (F.Q t)) := by
    intro t
    let Qt : Mat3 := (c / b) • F.Q t
    have hQt_S0 : IsTracelessSymm Qt := by
      constructor
      · simp [Qt, Matrix.transpose_smul, (F.hS0 t).1]
      · simp [Qt, Matrix.trace_smul, (F.hS0 t).2]
    have hs_scale : s_z Qt = (c / b) * s_z (F.Q t) := by
      unfold s_z frobInner; simp [Qt, Matrix.trace_smul]
    have hr1_scale : r1_z Qt ^ 2 = (c / b) ^ 2 * r1_z (F.Q t) ^ 2 := by
      unfold r1_z frobNorm
      rw [frobNormSq_Q1_z Qt hQt_S0.1, frobNormSq_Q1_z (F.Q t) (F.hS0 t).1,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp [Qt]; ring
    have hr2_scale : r2_z Qt ^ 2 = (c / b) ^ 2 * r2_z (F.Q t) ^ 2 := by
      unfold r2_z frobNorm
      rw [frobNormSq_Q2_z Qt hQt_S0.1, frobNormSq_Q2_z (F.Q t) (F.hS0 t).1,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      simp [Qt]; ring
    have hfn_scale : frobNormSq Qt = (c / b) ^ 2 * frobNormSq (F.Q t) := by
      unfold frobNormSq; simp [Qt, Matrix.trace_smul]; ring
    have htr3_scale : trCube Qt = (c / b) ^ 3 * trCube (F.Q t) := by
      unfold trCube; simp [Qt, Matrix.trace_smul]; ring
    have hsplit_t := frobNormSq_split_z (F.Q t) (F.hS0 t)
    have hsplit_Qt := frobNormSq_split_z Qt hQt_S0
    have h5 := trCube_le_five_component Qt hQt_S0
    have hsp := (spin2_cubic_rhosq_bound_strict (s_z Qt) (r1_z Qt) (r2_z Qt) (Real.sqrt_nonneg _)).1
    have hrho_sq : Real.sqrt (s_z Qt ^ 2 + r1_z Qt ^ 2) ^ 2 = s_z Qt ^ 2 + r1_z Qt ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hcubic : trCube Qt ≤ Real.sqrt (3 / 2 : ℝ) * rho_z Qt * frobNormSq Qt := by
      unfold rho_z
      rw [hsplit_Qt]
      rw [hrho_sq] at hsp
      linarith
    have hpt := cholesteric_1d_lower_bound_neg_d κ d γ (s_z Qt) (r1_z Qt) (r2_z Qt)
      (le_of_lt hγ_pos) hwin
    have hcubic3 : (1 / 3 : ℝ) * trCube Qt ≤ (1 / Real.sqrt 6) * rho_z Qt * frobNormSq Qt := by
      have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
      have hsq32 : Real.sqrt (3 / 2 : ℝ) / 3 = 1 / Real.sqrt 6 := by
        have h1 : Real.sqrt (3 / 2 : ℝ) * Real.sqrt 6 = 3 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          norm_num
        field_simp [ne_of_gt hsq6_pos]; linarith
      rw [← hsq32]
      linarith [hcubic]
    have hpt' : -d ^ 2 / (4 * theta1D κ d γ) ≤
        ((κ ^ 2 + d) / 2) * s_z Qt ^ 2 + (((1 - γ) * κ ^ 2 + d) / 2) * r1_z Qt ^ 2 +
          (d / 2) * r2_z Qt ^ 2 - (1 / 3 : ℝ) * trCube Qt + (1 / 4 : ℝ) * frobNormSq Qt ^ 2 := by
      dsimp only at hpt
      rw [← hsplit_Qt] at hpt
      unfold rho_z at hcubic3
      linarith
    have heq : (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 +
          (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 + fBulkDensity a b c (F.Q t)) =
        ((κ ^ 2 + d) / 2) * s_z Qt ^ 2 + (((1 - γ) * κ ^ 2 + d) / 2) * r1_z Qt ^ 2 +
          (d / 2) * r2_z Qt ^ 2 - (1 / 3 : ℝ) * trCube Qt + (1 / 4 : ℝ) * frobNormSq Qt ^ 2 := by
      unfold fBulkDensity
      rw [hs_scale, hr1_scale, hr2_scale, hfn_scale, htr3_scale, hsplit_t]
      dsimp [d]
      unfold reducedTemp
      rw [hκ2]
      field_simp [ne_of_gt hb, ne_of_gt hc]
      ring
    rw [heq]
    exact hpt'
  unfold fTilde1D fLdG1D
  rw [integral_add hint_g hint_b]
  have hcomb : (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * (∫ t : T1, r1_z (F.Q t) ^ 2) +
        (-2 * L₁ * q₀ ^ 2) * (∫ t : T1, r2_z (F.Q t) ^ 2) + ∫ t : T1, fBulkDensity a b c (F.Q t)) ≤
      (c ^ 3 / b ^ 4) * ((∫ t : T1, fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ t) +
        ∫ t : T1, fBulkDensity a b c (F.Q t)) := by
    nlinarith [hgrad, hscale_pos]
  have hint_le : ∫ _ : T1, (-d ^ 2 / (4 * theta1D κ d γ)) ≤
      ∫ t : T1, (c ^ 3 / b ^ 4) * ((-2 * L₁ * q₀ ^ 2 * γ) * r1_z (F.Q t) ^ 2 +
        (-2 * L₁ * q₀ ^ 2) * r2_z (F.Q t) ^ 2 + fBulkDensity a b c (F.Q t)) :=
    integral_mono (integrable_const _) hlow_int hpointwise
  have hconst_int : ∫ _ : T1, (-d ^ 2 / (4 * theta1D κ d γ)) = -d ^ 2 / (4 * theta1D κ d γ) := by
    simp [integral_const]
  rw [hconst_int, integral_const_mul,
    integral_add (integrable_add' (hr1_int.const_mul _) (hr2_int.const_mul _)) hint_b,
    integral_add (hr1_int.const_mul _) (hr2_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_le
  linarith

/-! ### 7. Canonical Isometric Embedding `extend1DTo3D` -/

/-- Projection `T3 → T1` keeping the third (`z`) coordinate. -/
def projZ : T3 → T1 := fun t _ => t 2

theorem measurePreserving_projZ : MeasurePreserving projZ volume volume := by
  have heval : MeasurePreserving (Function.eval (2 : Fin 3)) (volume : Measure T3) volume :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) 2
  have hfun1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
      (volume : Measure UnitAddCircle) (volume : Measure T1) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle).symm
  exact hfun1.comp heval

/-- Extend a 1D periodic field `Q(z) ∈ H¹_per(ℝ / P ℤ; S₀³)` to a 3D periodic field on
    `lattice1D P = diag(1, 1, P)` that is constant in `x` and `y`. -/
noncomputable def extend1DTo3D {P : ℝ} (_hP : 0 < P) (F : Periodic1DQField P) :
    PeriodicQField (lattice1D P) where
  Q := fun t => F.Q (projZ t)
  dQ := fun i t => if i = 2 then F.dQ (projZ t) else 0
  hS0 := fun t => F.hS0 (projZ t)
  hWeak := by
    intro j k
    have hu1 := (F.hWeak j k).1
    have hg1 := (F.hWeak j k).2.1
    refine ⟨hu1.comp_measurePreserving measurePreserving_projZ, fun i => ?_, ?_⟩
    · by_cases hi : i = 2
      · simp only [hi, ite_true]
        exact hg1.comp_measurePreserving measurePreserving_projZ
      · simp only [hi, ite_false]
        exact memLp_const 0
    · intro φ hφC1 hφper i
      have hlat : ∀ (t : T3),
          (lattice1D P).mulVec (torusRep t) = ![torusRep t 0, torusRep t 1, P * torusRep t 2] := by
        intro t; ext l; fin_cases l <;>
          simp [lattice1D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have htor2 : ∀ t : T3, torus1Rep (projZ t) = torusRep t 2 := fun _ => rfl
      have hcont_φ : Continuous (fun t : T3 => φ ((lattice1D P).mulVec (torusRep t))) :=
        continuous_liftPeriodic3 hφC1.continuous hφper
      have hφ_per_d : IsLatticePeriodic (lattice1D P) (partialDeriv3 i φ) := by
        intro x m
        have hshift : (fun z : Vec3 => φ (z + (lattice1D P).mulVec (fun l => (m l : ℝ)))) = φ := by
          ext z; exact hφper z m
        have hfd : fderiv ℝ (fun z : Vec3 => φ (z + (lattice1D P).mulVec (fun l => (m l : ℝ)))) x =
            fderiv ℝ φ (x + (lattice1D P).mulVec (fun l => (m l : ℝ))) := by
          have hd := (hφC1.differentiable one_ne_zero (x + (lattice1D P).mulVec (fun l => (m l : ℝ)))).hasFDerivAt
          have hc : HasFDerivAt (fun z : Vec3 => φ (z + (lattice1D P).mulVec (fun l => (m l : ℝ))))
              (fderiv ℝ φ (x + (lattice1D P).mulVec (fun l => (m l : ℝ)))) x := by
            simpa [Function.comp_def] using hd.comp x ((hasFDerivAt_id x).add_const _)
          exact hc.fderiv
        have h1 : fderiv ℝ φ (x + (lattice1D P).mulVec (fun l => (m l : ℝ))) = fderiv ℝ φ x := by
          simpa [hshift] using hfd.symm
        simp [partialDeriv3, h1]
      have hcont_dφ : Continuous (fun t : T3 => partialDeriv3 i φ ((lattice1D P).mulVec (torusRep t))) :=
        continuous_liftPeriodic3
          ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp (hφC1.continuous_fderiv one_ne_zero))
          hφ_per_d
      by_cases hi : i = 2
      · subst hi
        simp only [ite_true]
        -- Integrate over `(t₀, t₁)` first via Fubini (`piFinSuccAbove 2`), then apply `F.hWeak`!
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2
        have hintL : Integrable (fun t : T3 => F.dQ (projZ t) j k * φ ((lattice1D P).mulVec (torusRep t))) volume :=
          integrable_mul' (hg1.comp_measurePreserving measurePreserving_projZ)
            (hcont_φ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have hintR : Integrable (fun t : T3 => F.Q (projZ t) j k * partialDeriv3 2 φ ((lattice1D P).mulVec (torusRep t))) volume :=
          integrable_mul' (hu1.comp_measurePreserving measurePreserving_projZ)
            (hcont_dφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have hintL_prod : Integrable (fun p =>
            F.dQ (projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm p)) j k *
              φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm p))))
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 2).symm.measurableEmbedding).mpr hintL
        have hintR_prod : Integrable (fun p =>
            F.Q (projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm p)) j k *
              partialDeriv3 2 φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm p))))
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 2).symm.measurableEmbedding).mpr hintR
        rw [← hmp.symm.integral_comp', ← hmp.symm.integral_comp',
          Measure.volume_eq_prod,
          MeasureTheory.integral_prod_symm _ hintL_prod,
          MeasureTheory.integral_prod_symm _ hintR_prod,
          ← integral_neg]
        congr 1; ext u
        -- For fixed `u : Fin 2 → UnitAddCircle`, `z ↦ φ(x_u, y_u, z)` is `C¹` and `P`-periodic!
        let xu : ℝ := (AddCircle.equivIoc 1 0 (u 0)).val
        let yu : ℝ := (AddCircle.equivIoc 1 0 (u 1)).val
        let ψ : ℝ → ℝ := fun z => φ ![xu, yu, z]
        have hψC1 : ContDiff ℝ 1 ψ := by
          have hγ : ContDiff ℝ 1 (fun z : ℝ => (![xu, yu, z] : Vec3)) := by
            rw [contDiff_pi]; intro l; fin_cases l
            · exact contDiff_const
            · exact contDiff_const
            · exact contDiff_id
          exact hφC1.comp hγ
        have hψper : ∀ z : ℝ, ψ (z + P) = ψ z := by
          intro z
          have h := hφper ![xu, yu, z] ![0, 0, 1]
          have hvec : (![xu, yu, z] : Vec3) + (lattice1D P).mulVec (fun l => ((![0, 0, 1] : Fin 3 → ℤ) l : ℝ)) =
              ![xu, yu, z + P] := by
            ext l; fin_cases l <;> simp [lattice1D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          simpa [ψ, hvec] using h
        have hψderiv : ∀ z : ℝ, deriv ψ z = partialDeriv3 2 φ ![xu, yu, z] := by
          intro z
          have hγd : HasDerivAt (fun w : ℝ => (![xu, yu, w] : Vec3)) (Pi.single 2 (1 : ℝ)) z := by
            rw [hasDerivAt_iff_hasFDerivAt]
            have hpi : HasFDerivAt (fun w : ℝ => (![xu, yu, w] : Vec3)) (ContinuousLinearMap.pi fun l =>
                ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single 2 (1 : ℝ) : Vec3) l)) z := by
              rw [hasFDerivAt_pi]; intro l; fin_cases l
              · simpa using (hasDerivAt_const z xu).hasFDerivAt
              · simpa using (hasDerivAt_const z yu).hasFDerivAt
              · simpa using (hasDerivAt_id' z).hasFDerivAt
            convert hpi using 1
            ext t; simp [ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply]
          have hf := (hφC1.differentiable one_ne_zero ![xu, yu, z]).hasFDerivAt
          have hc : HasDerivAt ψ (partialDeriv3 2 φ ![xu, yu, z]) z := hf.comp_hasDerivAt z hγd
          exact hc.deriv
        have h1d := (F.hWeak j k).2.2 ψ hψC1 hψper
        dsimp only at h1d
        have hmp1 := MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
        have hL1d : ∫ t : T1, F.dQ t j k * ψ (P * torus1Rep t) =
            ∫ s : UnitAddCircle, F.dQ (fun _ => s) j k * ψ (P * torus1Rep (fun _ => s)) :=
          (hmp1.symm.integral_comp' (g := fun t : T1 => F.dQ t j k * ψ (P * torus1Rep t))).symm
        have hR1d : ∫ t : T1, F.Q t j k * deriv ψ (P * torus1Rep t) =
            ∫ s : UnitAddCircle, F.Q (fun _ => s) j k * deriv ψ (P * torus1Rep (fun _ => s)) :=
          (hmp1.symm.integral_comp' (g := fun t : T1 => F.Q t j k * deriv ψ (P * torus1Rep t))).symm
        rw [hL1d, hR1d] at h1d
        have hmatch_L : ∀ s : UnitAddCircle,
            F.dQ (projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm (s, u))) j k *
              φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm (s, u)))) =
            F.dQ (fun _ => s) j k * ψ (P * torus1Rep (fun _ => s)) := by
          intro s
          have hpz : projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm (s, u)) =
              fun _ => s := by ext l; fin_cases l; simp [projZ]
          rw [hpz, hlat]
          congr 1
        have hmatch_R : ∀ s : UnitAddCircle,
            F.Q (projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm (s, u))) j k *
              partialDeriv3 2 φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm (s, u)))) =
            F.Q (fun _ => s) j k * deriv ψ (P * torus1Rep (fun _ => s)) := by
          intro s
          have hpz : projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 2).symm (s, u)) =
              fun _ => s := by ext l; fin_cases l; simp [projZ]
          rw [hpz, hlat, hψderiv]
          congr 1
        simp_rw [hmatch_L, hmatch_R]
        exact h1d
      · -- For `i = 0` or `i = 1`, LHS is 0 and RHS integrates `∂_i φ` over the `i`-th circle to 0!
        simp only [hi, ite_false, Matrix.zero_apply, zero_mul, integral_zero]
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i
        have hintR : Integrable (fun t : T3 => F.Q (projZ t) j k * partialDeriv3 i φ ((lattice1D P).mulVec (torusRep t))) volume :=
          integrable_mul' (hu1.comp_measurePreserving measurePreserving_projZ)
            (hcont_dφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have hintR_prod : Integrable (fun p =>
            F.Q (projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm p)) j k *
              partialDeriv3 i φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm p))))
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ i).symm.measurableEmbedding).mpr hintR
        rw [← hmp.symm.integral_comp', Measure.volume_eq_prod,
          MeasureTheory.integral_prod_symm _ hintR_prod]
        symm
        rw [neg_eq_zero]
        have hinner : ∀ u : Fin 2 → UnitAddCircle,
            ∫ s : UnitAddCircle,
              F.Q (projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm (s, u))) j k *
                partialDeriv3 i φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm (s, u)))) = 0 := by
          intro u
          -- `projZ` does not depend on coordinate `i ≠ 2`, so pull `F.Q (...)` out of the integral!
          obtain ⟨k2, hk2⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
          have hpz_const : ∀ s : UnitAddCircle,
              projZ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm (s, u)) =
                fun _ => u k2 := by
            intro s; ext l; fin_cases l
            simp [projZ, ← hk2]
          simp_rw [hpz_const, integral_const_mul]
          suffices h0 : ∫ s : UnitAddCircle,
              partialDeriv3 i φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm (s, u)))) = 0 by
            rw [h0, mul_zero]
          rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
          let yu : Fin 2 → ℝ := fun k => (AddCircle.equivIoc 1 0 (u k)).val
          let γ : ℝ → Vec3 := fun r => (lattice1D P).mulVec (i.insertNth r yu)
          have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (Pi.single i (1 : ℝ)) r := by
            intro r
            rw [hasDerivAt_iff_hasFDerivAt]
            have hpi : HasFDerivAt γ (ContinuousLinearMap.pi fun l =>
                ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single i (1 : ℝ) : Vec3) l)) r := by
              rw [hasFDerivAt_pi]; intro l
              have hl_eq : (fun w : ℝ => γ w l) = fun w => (if l = 2 then P else 1) * (i.insertNth (α := fun _ => ℝ) w yu l) := by
                ext w; fin_cases l <;> simp [γ, lattice1D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
              rw [hl_eq]
              by_cases hli : l = i
              · subst hli
                simp only [hi, ite_false, one_mul, Fin.insertNth_apply_same, Pi.single_eq_same]
                exact (hasDerivAt_id' r).hasFDerivAt
              · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hli
                simp only [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne i m)]
                exact (hasDerivAt_const r _).hasFDerivAt
            convert hpi using 1
            ext t; simp [ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply]
          have hcomp : ∀ r : ℝ, HasDerivAt (fun r => φ (γ r)) (partialDeriv3 i φ (γ r)) r := fun r =>
            ((hφC1.differentiable one_ne_zero (γ r)).hasFDerivAt).comp_hasDerivAt r (hγ_deriv r)
          have hcongr : ∫ r in (0 : ℝ)..1,
              partialDeriv3 i φ ((lattice1D P).mulVec (torusRep ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm ((r : UnitAddCircle), u)))) =
              ∫ r in (0 : ℝ)..1, partialDeriv3 i φ (γ r) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with r hr
            rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
            have hmk : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) i).symm ((r : UnitAddCircle), u) =
                fun l => (((i.insertNth r yu : Vec3) l : ℝ) : UnitAddCircle) := by
              ext l
              simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
              by_cases hli : l = i
              · subst hli; simp
              · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hli
                change i.insertNth (α := fun _ => UnitAddCircle) (r : UnitAddCircle) u (i.succAbove m) =
                  (((i.insertNth (α := fun _ => ℝ) r yu (i.succAbove m) : ℝ) : UnitAddCircle))
                simp only [Fin.insertNth_apply_succAbove, yu]
                exact ((AddCircle.equivIoc 1 0).symm_apply_apply (u m)).symm
            rw [hmk]
            exact lift_eq_of_isLatticePeriodic hφ_per_d (i.insertNth r yu)
          rw [hcongr]
          have hcont_γ : Continuous (fun r : ℝ => partialDeriv3 i φ (γ r)) := by
            refine ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
              (hφC1.continuous_fderiv one_ne_zero)).comp ?_
            refine (Matrix.mulVecLin (lattice1D P)).continuous_of_finiteDimensional.comp ?_
            rw [continuous_pi_iff]; intro l
            by_cases hli : l = i
            · subst hli; simp only [Fin.insertNth_apply_same]; exact continuous_id
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hli
              simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hcomp r)
            (hcont_γ.intervalIntegrable 0 1)]
          have hγ1 : γ 1 = γ 0 + (lattice1D P).mulVec (fun l => ((Pi.single i (1 : ℤ) : Fin 3 → ℤ) l : ℝ)) := by
            dsimp [γ]
            rw [← Matrix.mulVec_add]
            congr 1; ext l
            by_cases hli : l = i
            · subst hli; simp
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hli
              simp
          rw [hγ1, hφper (γ 0) (Pi.single i 1), sub_self]
        simp_rw [hinner]
        simp

private lemma fGradDensity_of_z_only (L₁ L₂ L₃ q₀ : ℝ)
    (Q : T3 → Mat3) (dQ : Fin 3 → T3 → Mat3) (t : T3)
    (hsym : (Q t).transpose = Q t) (hd0 : dQ 0 t = 0) (hd1 : dQ 1 t = 0) :
    fGradDensity L₁ L₂ L₃ q₀ Q dQ t =
      (L₁ / 2) * (∑ j : Fin 3, ∑ k : Fin 3, dQ 2 t j k ^ 2) +
      ((L₂ + L₃) / 2) * (∑ j : Fin 3, dQ 2 t 2 j ^ 2) +
      2 * q₀ * L₁ * (∑ j : Fin 3, (Q t 0 j * (- dQ 2 t 1 j) + Q t 1 j * dQ 2 t 0 j)) := by
  have h10 : Q t 1 0 = Q t 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 1
  have h20 : Q t 2 0 = Q t 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 0) 2
  have h21 : Q t 2 1 = Q t 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 1) 2
  have hcurl_tr : frobInner (Q t) (curlQ dQ t) =
      ∑ j : Fin 3, (Q t 0 j * (- dQ 2 t 1 j) + Q t 1 j * dQ 2 t 0 j) := by
    unfold frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    unfold curlQ
    rw [hd0, hd1]
    simp only [Matrix.zero_apply, zero_sub, sub_zero]
    rw [h10, h20, h21]
    ring
  unfold fGradDensity divQ
  rw [hcurl_tr]
  simp only [Fin.sum_univ_three, hd0, hd1, Matrix.zero_apply]
  ring

/-- The 3D energy of `extend1DTo3D hP F` equals the 1D energy `fTilde1D F`. -/
theorem fTilde_extend1DTo3D (L₁ L₂ L₃ q₀ a b c : ℝ) {P : ℝ} (hP : 0 < P)
    (F : Periodic1DQField P) :
    fTilde L₁ L₂ L₃ q₀ a b c (extend1DTo3D hP F) = fTilde1D L₁ L₂ L₃ q₀ a b c F := by
  unfold fTilde fTilde1D fLdG fLdG1D
  congr 1
  have hpoint : ∀ t : T3,
      fGradDensity L₁ L₂ L₃ q₀ (extend1DTo3D hP F).Q (extend1DTo3D hP F).dQ t +
        fBulkDensity a b c ((extend1DTo3D hP F).Q t) =
      fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ (projZ t) +
        fBulkDensity a b c (F.Q (projZ t)) := by
    intro t
    congr 1
    exact fGradDensity_of_z_only L₁ L₂ L₃ q₀ (extend1DTo3D hP F).Q (extend1DTo3D hP F).dQ t
      (F.hS0 (projZ t)).1 rfl rfl
  simp_rw [hpoint]
  have hmeas : AEStronglyMeasurable
      (fun s : T1 => fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ s + fBulkDensity a b c (F.Q s)) volume :=
    ((integrable_fGradDensity1D L₁ L₂ L₃ q₀ F).add (integrable_fBulkDensity_1D a b c hP F)).aestronglyMeasurable
  have hmap := MeasureTheory.integral_map measurePreserving_projZ.measurable.aemeasurable
    (by rwa [measurePreserving_projZ.map_eq])
  rw [measurePreserving_projZ.map_eq] at hmap
  exact hmap.symm

/-- Pointwise formula of `extend1DTo3D`: constant in `x` and `y`. -/
theorem extend1DTo3D_Q {P : ℝ} (hP : 0 < P) (F : Periodic1DQField P) (t : T3) :
    (extend1DTo3D hP F).Q t = F.Q (fun _ => t 2) := by
  rfl

end CubicBluePhases
