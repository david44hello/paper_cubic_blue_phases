-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Definitions: Cubic Blue Phases vs. One-Dimensional States

Defines the exact mathematical objects of *Cubic Blue Phases Beat Every One-Dimensional Pattern
in Strongly Chiral Liquid Crystals at Certain Temperatures*:
- Symmetric traceless `3 × 3` real matrices `S₀³` (`IsTracelessSymm`), Frobenius inner product,
  norm, and cubic trace.
- Chiral Landau--de Gennes parameters `(L₁, L₂, L₃, q₀, a, b, c)`, coercive cone, dimensionless
  parameters `(κ, d, γ)`, and helicity dispersion branches `μ_m(k)`.
- Arbitrary periodic 3-tori `ℝ³ / (A ℤ³)` via `UnitAddTorus (Fin 3)`, distributional periodic
  Sobolev space `H¹_per(𝕋³; S₀³)` (`PeriodicQField`), and 1D periodic states
  `H¹_per(ℝ / P ℤ; S₀³)` (`Periodic1DQField`).
- Spin-2 helicity basis `M_m(k̂)` and axis-`ê_z` orthogonal decomposition `Q = Q₀ + Q₁ + Q₂`.
- Explicit 6-wave cubic blue-phase trial states `Q_{O⁵}` (`I432`) and `Q_{O⁸}` (`I4₁32`, BP I),
  their critical thresholds `d_crit^{O⁵} = 529/17964` and `d_crit^{O⁸} = 50/4041`, and the
  explicit open supremacy regions `R_BP^{O⁵}` and `R_BP^{O⁸}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex
open scoped BigOperators

namespace CubicBluePhases

/-! ### 1. Matrices, Vectors, and `S₀³` -/

/-- Real `3 × 3` matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Complex `3 × 3` matrices (for Fourier modes). -/
abbrev CMat3 := Matrix (Fin 3) (Fin 3) ℂ

/-- Real 3-vectors. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Complex 3-vectors. -/
abbrev CVec3 := Fin 3 → ℂ

/-- The space `S₀³ = {Q ∈ ℝ^{3×3} : Qᵀ = Q, tr Q = 0}` of symmetric traceless `3 × 3` tensors. -/
def IsTracelessSymm (Q : Mat3) : Prop :=
  Q.transpose = Q ∧ Q.trace = 0

/-- Trace pairing `A : B = tr(A B)` on `ℝ^{3×3}` (the Frobenius inner product when `A` is symmetric). -/
def frobInner (A B : Mat3) : ℝ :=
  (A * B).trace

/-- Trace square `tr(Q²)` (the squared Frobenius norm `|Q|²` for symmetric `Q`). -/
def frobNormSq (Q : Mat3) : ℝ :=
  (Q * Q).trace

/-- Square root `√(tr(Q²))` (the Frobenius norm `|Q|` for symmetric `Q`). -/
noncomputable def frobNorm (Q : Mat3) : ℝ :=
  Real.sqrt (frobNormSq Q)

/-- Cubic trace invariant `tr(Q³)`. -/
def trCube (Q : Mat3) : ℝ :=
  (Q * Q * Q).trace

/-- Hermitian Frobenius inner product `A* : B = tr(Aᴴ B)` on `ℂ^{3×3}`. -/
def cfrobInner (A B : CMat3) : ℂ :=
  (A.conjTranspose * B).trace

/-- Squared Frobenius norm `|Q|² = ∑_{i,j} ‖Q_{ij}‖²` on `ℂ^{3×3}`. -/
noncomputable def cfrobNormSq (Q : CMat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ‖Q i j‖ ^ 2

/-- Euclidean dot product on `ℝ³`. -/
def vecDot (u v : Vec3) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm on `ℝ³`. -/
def vecNormSq (u : Vec3) : ℝ :=
  vecDot u u

/-- Euclidean norm on `ℝ³`. -/
noncomputable def vecNorm (u : Vec3) : ℝ :=
  Real.sqrt (vecNormSq u)

/-- Standard 3D cross product on `ℝ³`. -/
def vecCross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Outer product `u ⊗ v` of two real 3-vectors. -/
def outerR (u v : Vec3) : Mat3 :=
  fun i j => u i * v j

/-- Outer product `u ⊗ v` of two complex 3-vectors. -/
def outerC (u v : CVec3) : CMat3 :=
  fun i j => u i * v j

/-- Predicate that `(e₁, e₂, e₃)` is a right-handed orthonormal triad in `ℝ³`. -/
def IsRHOrthonormalTriad (e₁ e₂ e₃ : Vec3) : Prop :=
  vecNormSq e₁ = 1 ∧ vecNormSq e₂ = 1 ∧ vecNormSq e₃ = 1 ∧
  vecDot e₁ e₂ = 0 ∧ vecDot e₁ e₃ = 0 ∧ vecDot e₂ e₃ = 0 ∧
  vecCross e₁ e₂ = e₃

/-! ### 2. Elastic Cone, Dimensionless Parameters, and Dispersion Branches -/

/-- Periodic coercivity cone `L₁ > 0` and `L₂ + L₃ > -(3/2) L₁` (eq. (3.1)). -/
def CoerciveCone (L₁ L₂ L₃ : ℝ) : Prop :=
  0 < L₁ ∧ -(3 / 2 : ℝ) * L₁ < L₂ + L₃

/-- Dimensionless chirality `κ = 2 q₀ √(L₁ c) / b` (eq. (2.2)). -/
noncomputable def kappa (q₀ L₁ b c : ℝ) : ℝ :=
  2 * q₀ * Real.sqrt (L₁ * c) / b

/-- Reduced temperature `d = a c / b² - κ²` (eq. (2.2)). -/
noncomputable def reducedTemp (a b c q₀ L₁ : ℝ) : ℝ :=
  a * c / b ^ 2 - (kappa q₀ L₁ b c) ^ 2

/-- Elastic helicity gap ratio `γ = L₁ / (4 (L₁ + (L₂ + L₃)/2))` (eq. (2.2)). -/
noncomputable def gammaRatio (L₁ L₂ L₃ : ℝ) : ℝ :=
  L₁ / (4 * (L₁ + (L₂ + L₃) / 2))

/-- The five spin-2 helicity modes `m ∈ {-2, -1, 0, +1, +2}`. -/
inductive HelicityMode
  | neg2
  | neg1
  | zero
  | pos1
  | pos2
  deriving DecidableEq, Repr

/-- Opposite helicity mode `-m`. -/
def HelicityMode.neg : HelicityMode → HelicityMode
  | .neg2 => .pos2
  | .neg1 => .pos1
  | .zero => .zero
  | .pos1 => .neg1
  | .pos2 => .neg2

/-- All five helicity modes as a list for summation. -/
def allHelicityModes : List HelicityMode :=
  [.neg2, .neg1, .zero, .pos1, .pos2]

/-- `m = 0` helicity dispersion branch `μ₀(k) = (1/2)(L₁ + (2/3) L₂₃) k²`. -/
noncomputable def muZero (L₁ L₂ L₃ k : ℝ) : ℝ :=
  ((L₁ + (2 / 3 : ℝ) * (L₂ + L₃)) / 2) * k ^ 2

/-- `m = +1` helicity dispersion branch `μ_{+1}(k) = (1/2)(L₁ + (1/2) L₂₃) k² - q₀ L₁ k`. -/
noncomputable def muPlus1 (L₁ L₂ L₃ q₀ k : ℝ) : ℝ :=
  ((L₁ + (L₂ + L₃) / 2) / 2) * k ^ 2 - q₀ * L₁ * k

/-- `m = -1` helicity dispersion branch `μ_{-1}(k) = (1/2)(L₁ + (1/2) L₂₃) k² + q₀ L₁ k`. -/
noncomputable def muMinus1 (L₁ L₂ L₃ q₀ k : ℝ) : ℝ :=
  ((L₁ + (L₂ + L₃) / 2) / 2) * k ^ 2 + q₀ * L₁ * k

/-- `m = +2` helicity dispersion branch `μ_{+2}(k) = (L₁/2) k² - 2 q₀ L₁ k`. -/
noncomputable def muPlus2 (L₁ q₀ k : ℝ) : ℝ :=
  (L₁ / 2) * k ^ 2 - 2 * q₀ * L₁ * k

/-- `m = -2` helicity dispersion branch `μ_{-2}(k) = (L₁/2) k² + 2 q₀ L₁ k`. -/
noncomputable def muMinus2 (L₁ q₀ k : ℝ) : ℝ :=
  (L₁ / 2) * k ^ 2 + 2 * q₀ * L₁ * k

/-- Unified helicity dispersion branch `μ_m(k)` for `m ∈ {-2, -1, 0, +1, +2}`. -/
noncomputable def muBranch (L₁ L₂ L₃ q₀ : ℝ) : HelicityMode → ℝ → ℝ
  | .neg2 => muMinus2 L₁ q₀
  | .neg1 => muMinus1 L₁ L₂ L₃ q₀
  | .zero => muZero L₁ L₂ L₃
  | .pos1 => muPlus1 L₁ L₂ L₃ q₀
  | .pos2 => muPlus2 L₁ q₀

/-! ### 3. Spin-2 Helicity Basis and Axis-`ê_z` Splitting -/

/-- Complex helical vector `e₊ = (e₁ + i e₂) / √2`. -/
noncomputable def ePlus (e₁ e₂ : Vec3) : CVec3 :=
  fun i => ((e₁ i : ℂ) + Complex.I * (e₂ i : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Complex helical vector `e₋ = (e₁ - i e₂) / √2`. -/
noncomputable def eMinus (e₁ e₂ : Vec3) : CVec3 :=
  fun i => ((e₁ i : ℂ) - Complex.I * (e₂ i : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Orthonormal spin-2 tensor basis `M_m(k̂)` of `S₀³ ⊗ ℂ` (eq. (2.3)) for a right-handed
    orthonormal triad `(e₁, e₂, k̂)`. -/
noncomputable def spin2Basis (e₁ e₂ kHat : Vec3) : HelicityMode → CMat3
  | .zero =>
      let kC : CVec3 := fun i => (kHat i : ℂ)
      ((3 : ℂ) • outerC kC kC - (1 : CMat3)) * ((Real.sqrt 6 : ℂ)⁻¹ • (1 : CMat3))
  | .pos1 =>
      let kC : CVec3 := fun i => (kHat i : ℂ)
      let ep := ePlus e₁ e₂
      ((Real.sqrt 2 : ℂ)⁻¹) • (outerC kC ep + outerC ep kC)
  | .neg1 =>
      let kC : CVec3 := fun i => (kHat i : ℂ)
      let em := eMinus e₁ e₂
      ((Real.sqrt 2 : ℂ)⁻¹) • (outerC kC em + outerC em kC)
  | .pos2 =>
      let ep := ePlus e₁ e₂
      outerC ep ep
  | .neg2 =>
      let em := eMinus e₁ e₂
      outerC em em

/-- Helicity component `Q̂_m(k) = (M_{-m}(k̂)* : Q̂(k)) M_{-m}(k̂)` (eq. (2.4)). -/
noncomputable def helicityComponent (e₁ e₂ kHat : Vec3) (m : HelicityMode) (Qh : CMat3) : CMat3 :=
  let M := spin2Basis e₁ e₂ kHat m.neg
  cfrobInner M Qh • M

/-- The real tensor `M₀(ê_z) = diag(-1, -1, 2) / √6`. -/
noncomputable def M0_z : Mat3 :=
  (Real.sqrt 6)⁻¹ • Matrix.diagonal ![-1, -1, 2]

/-- Component `s = Q : M₀(ê_z)` along `ê_z`. -/
noncomputable def s_z (Q : Mat3) : ℝ :=
  frobInner Q M0_z

/-- Orthogonal projection `Q₀` onto `span(M₀(ê_z))`. -/
noncomputable def Q0_z (Q : Mat3) : Mat3 :=
  s_z Q • M0_z

/-- Orthogonal projection `Q₁` onto `span(M_{±1}(ê_z))` (real). -/
def Q1_z (Q : Mat3) : Mat3 :=
  Matrix.of ![![0, 0, Q 0 2], ![0, 0, Q 1 2], ![Q 2 0, Q 2 1, 0]]

/-- Orthogonal projection `Q₂` onto `span(M_{±2}(ê_z))` (real). -/
noncomputable def Q2_z (Q : Mat3) : Mat3 :=
  let d := (Q 0 0 - Q 1 1) / 2
  Matrix.of ![![d, Q 0 1, 0], ![Q 1 0, -d, 0], ![0, 0, 0]]

/-- Norm `r₁ = |Q₁|` of the `m = ±1` part along `ê_z`. -/
noncomputable def r1_z (Q : Mat3) : ℝ :=
  frobNorm (Q1_z Q)

/-- Norm `r₂ = |Q₂|` of the `m = ±2` part along `ê_z`. -/
noncomputable def r2_z (Q : Mat3) : ℝ :=
  frobNorm (Q2_z Q)

/-- Combined non-`±2` norm `ρ = √(s² + r₁²)` along `ê_z`. -/
noncomputable def rho_z (Q : Mat3) : ℝ :=
  Real.sqrt (s_z Q ^ 2 + r1_z Q ^ 2)

/-! ### 4. Periodic Tori, Distributional Sobolev Spaces `H¹_per`, and LdG Energy -/

/-- Unit 3-torus `(ℝ / ℤ)³`, carrying unit Haar measure `volume` (representing cell averages). -/
abbrev T3 := UnitAddTorus (Fin 3)

/-- Unit 1-torus `(ℝ / ℤ)¹`, carrying unit Haar measure `volume`. -/
abbrev T1 := UnitAddTorus (Fin 1)

/-- Canonical representative of `t ∈ T3` in `(0, 1]³`. -/
noncomputable def torusRep (t : T3) : Vec3 :=
  fun j => (UnitAddTorus.measurableEquivPiIoc (b := fun _ => (0 : ℝ)) t).val j

/-- Canonical representative of `t ∈ T1` in `(0, 1]`. -/
noncomputable def torus1Rep (t : T1) : ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (b := fun _ => (0 : ℝ)) t).val 0

/-- Dual-lattice wavevector `k(n) = 2π (A⁻¹)ᵀ n ∈ Λ*` for lattice `Λ = A ℤ³`. -/
noncomputable def dualWavevec (A : Mat3) (n : Fin 3 → ℤ) : Vec3 :=
  fun i => 2 * Real.pi * ∑ j : Fin 3, (A⁻¹) j i * (n j : ℝ)

/-- A function `φ : ℝ³ → ℝ` is `Λ`-periodic for `Λ = A ℤ³`. -/
def IsLatticePeriodic (A : Mat3) (φ : Vec3 → ℝ) : Prop :=
  ∀ (x : Vec3) (m : Fin 3 → ℤ), φ (x + A.mulVec (fun j => (m j : ℝ))) = φ x

/-- Classical partial derivative `∂_i φ(x)` in physical coordinates on `ℝ³`. -/
noncomputable def partialDeriv3 (i : Fin 3) (φ : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ φ x (Pi.single i 1)

/-- Classical matrix curl `(∇ × Q)_{ab}(x) = ε_{apq} ∂_p Q_{qb}(x)` in physical coordinates. -/
noncomputable def curlAt (Q : Vec3 → Mat3) (x : Vec3) (aIdx bIdx : Fin 3) : ℝ :=
  if aIdx = 0 then
    partialDeriv3 1 (fun y => Q y 2 bIdx) x - partialDeriv3 2 (fun y => Q y 1 bIdx) x
  else if aIdx = 1 then
    partialDeriv3 2 (fun y => Q y 0 bIdx) x - partialDeriv3 0 (fun y => Q y 2 bIdx) x
  else
    partialDeriv3 0 (fun y => Q y 1 bIdx) x - partialDeriv3 1 (fun y => Q y 0 bIdx) x

/-- Distributional weak gradient `g = ∇u` on `𝕋³ = ℝ³ / (A ℤ³)`:
    `u ∈ L²(𝕋³)`, `g_i ∈ L²(𝕋³)`, and integration by parts holds against every `C¹` `Λ`-periodic
    test function `φ`. -/
def HasPeriodicWeakGrad (A : Mat3) (u : T3 → ℝ) (g : Fin 3 → T3 → ℝ) : Prop :=
  MemLp u 2 volume ∧
  (∀ i : Fin 3, MemLp (g i) 2 volume) ∧
  ∀ (φ : Vec3 → ℝ), ContDiff ℝ 1 φ → IsLatticePeriodic A φ →
    ∀ i : Fin 3,
      ∫ t : T3, g i t * φ (A.mulVec (torusRep t)) =
        - ∫ t : T3, u t * partialDeriv3 i φ (A.mulVec (torusRep t))

/-- A periodic tensor field `Q ∈ H¹_per(𝕋³; S₀³)` on the 3-torus `𝕋³ = ℝ³ / (A ℤ³)`. -/
structure PeriodicQField (A : Mat3) where
  Q : T3 → Mat3
  dQ : Fin 3 → T3 → Mat3
  hS0 : ∀ t : T3, IsTracelessSymm (Q t)
  hWeak : ∀ j k : Fin 3, HasPeriodicWeakGrad A (fun t => Q t j k) (fun i t => dQ i t j k)

/-- Pointwise divergence `(∇ · Q)_j = ∑_i ∂_i Q_{ij}`. -/
def divQ (dQ : Fin 3 → T3 → Mat3) (t : T3) (j : Fin 3) : ℝ :=
  ∑ i : Fin 3, dQ i t i j

/-- Pointwise curl `(∇ × Q)_{ij} = ε_{ipq} ∂_p Q_{qj}`. -/
def curlQ (dQ : Fin 3 → T3 → Mat3) (t : T3) : Mat3 :=
  fun i j =>
    match i with
    | ⟨0, _⟩ => dQ 1 t 2 j - dQ 2 t 1 j
    | ⟨1, _⟩ => dQ 2 t 0 j - dQ 0 t 2 j
    | ⟨2, _⟩ => dQ 0 t 1 j - dQ 1 t 0 j

/-- Gradient energy density `f_grad(Q)` (eq. (2.1)). -/
def fGradDensity (L₁ L₂ L₃ q₀ : ℝ) (Q : T3 → Mat3) (dQ : Fin 3 → T3 → Mat3) (t : T3) : ℝ :=
  (L₁ / 2) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, dQ i t j k ^ 2) +
  (L₂ / 2) * (∑ j : Fin 3, divQ dQ t j ^ 2) +
  (L₃ / 2) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, dQ i t j k * dQ j t i k) +
  2 * q₀ * L₁ * frobInner (Q t) (curlQ dQ t)

/-- Bulk Landau--de Gennes energy density `f_B(Q)` (eq. (2.1)). -/
def fBulkDensity (a b c : ℝ) (Q : Mat3) : ℝ :=
  (a / 2) * frobNormSq Q - (b / 3) * trCube Q + (c / 4) * frobNormSq Q ^ 2

/-- Chiral Landau--de Gennes free energy per unit volume `f_LdG[Q]` (eq. (2.1)). -/
noncomputable def fLdG (L₁ L₂ L₃ q₀ a b c : ℝ) {A : Mat3} (F : PeriodicQField A) : ℝ :=
  ∫ t : T3, (fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t + fBulkDensity a b c (F.Q t))

/-- Dimensionless scaled energy `f̃[Q] = (c³ / b⁴) f_LdG[Q]` (eq. (2.2)). -/
noncomputable def fTilde (L₁ L₂ L₃ q₀ a b c : ℝ) {A : Mat3} (F : PeriodicQField A) : ℝ :=
  (c ^ 3 / b ^ 4) * fLdG L₁ L₂ L₃ q₀ a b c F

/-- Matrix Fourier coefficient `Q̂(n)` of a periodic field on `𝕋³`. -/
noncomputable def fieldFourierCoeff {A : Mat3} (F : PeriodicQField A) (n : Fin 3 → ℤ) : CMat3 :=
  fun j k => UnitAddTorus.mFourierCoeff (fun t => (F.Q t j k : ℂ)) n

/-! ### 5. One-Dimensional Periodic States `H¹_per(ℝ / P ℤ; S₀³)` -/

/-- Distributional weak derivative `g = d u / dz` on `ℝ / P ℤ` (`P > 0`). -/
def HasPeriodic1DWeakDeriv (P : ℝ) (u g : T1 → ℝ) : Prop :=
  MemLp u 2 volume ∧
  MemLp g 2 volume ∧
  ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → (∀ z : ℝ, φ (z + P) = φ z) →
    ∫ t : T1, g t * φ (P * torus1Rep t) =
      - ∫ t : T1, u t * deriv φ (P * torus1Rep t)

/-- A 1D periodic state `Q(z) ∈ H¹_per(ℝ / P ℤ; S₀³)` of period `P > 0`. -/
structure Periodic1DQField (P : ℝ) where
  Q : T1 → Mat3
  dQ : T1 → Mat3
  hS0 : ∀ t : T1, IsTracelessSymm (Q t)
  hWeak : ∀ j k : Fin 3, HasPeriodic1DWeakDeriv P (fun t => Q t j k) (fun t => dQ t j k)

/-- Lattice `diag(1, 1, P)` for regarding a 1D `P`-periodic field `Q(z)` as a 3D field constant
    in `x` and `y`. -/
def lattice1D (P : ℝ) : Mat3 :=
  Matrix.diagonal ![1, 1, P]

/-- 1D gradient energy density (specialized from `f_grad` with `∂_x = ∂_y = 0`). -/
def fGradDensity1D (L₁ L₂ L₃ q₀ : ℝ) (Q dQ : T1 → Mat3) (t : T1) : ℝ :=
  (L₁ / 2) * (∑ j : Fin 3, ∑ k : Fin 3, dQ t j k ^ 2) +
  ((L₂ + L₃) / 2) * (∑ j : Fin 3, dQ t 2 j ^ 2) +
  2 * q₀ * L₁ * (∑ j : Fin 3, (Q t 0 j * (- dQ t 1 j) + Q t 1 j * dQ t 0 j))

/-- 1D chiral Landau--de Gennes free energy per unit length `f_LdG[Q(z)]`. -/
noncomputable def fLdG1D (L₁ L₂ L₃ q₀ a b c : ℝ) {P : ℝ} (F : Periodic1DQField P) : ℝ :=
  ∫ t : T1, (fGradDensity1D L₁ L₂ L₃ q₀ F.Q F.dQ t + fBulkDensity a b c (F.Q t))

/-- Dimensionless scaled 1D energy `f̃[Q(z)]`. -/
noncomputable def fTilde1D (L₁ L₂ L₃ q₀ a b c : ℝ) {P : ℝ} (F : Periodic1DQField P) : ℝ :=
  (c ^ 3 / b ^ 4) * fLdG1D L₁ L₂ L₃ q₀ a b c F

/-! ### 6. Explicit Six-Wave Cubic Blue Phases `O⁵` (`I432`) and `O⁸` (`I4₁32`) -/

/-- Six `<110>` unit wavevector directions `k̂_j` (`j = 1, …, 6`) of Section 2.3. -/
noncomputable def kHat6 : Fin 6 → Vec3
  | ⟨0, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![1, 1, 0] : Vec3) i
  | ⟨1, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![1, -1, 0] : Vec3) i
  | ⟨2, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![0, 1, 1] : Vec3) i
  | ⟨3, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![0, 1, -1] : Vec3) i
  | ⟨4, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![1, 0, 1] : Vec3) i
  | ⟨5, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![-1, 0, 1] : Vec3) i

/-- First transverse unit vector `e₁^{(j)}` of the `j`-th right-handed frame (Section 2.3). -/
noncomputable def e1_6 : Fin 6 → Vec3
  | ⟨0, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![1, -1, 0] : Vec3) i
  | ⟨1, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![-1, -1, 0] : Vec3) i
  | ⟨2, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![0, 1, -1] : Vec3) i
  | ⟨3, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![0, -1, -1] : Vec3) i
  | ⟨4, _⟩ => ![0, 1, 0]
  | ⟨5, _⟩ => ![0, 1, 0]

/-- Second transverse unit vector `e₂^{(j)}` of the `j`-th right-handed frame (Section 2.3). -/
noncomputable def e2_6 : Fin 6 → Vec3
  | ⟨0, _⟩ => ![0, 0, -1]
  | ⟨1, _⟩ => ![0, 0, -1]
  | ⟨2, _⟩ => ![-1, 0, 0]
  | ⟨3, _⟩ => ![-1, 0, 0]
  | ⟨4, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![-1, 0, 1] : Vec3) i
  | ⟨5, _⟩ => fun i => (Real.sqrt 2)⁻¹ * (![-1, 0, -1] : Vec3) i

/-- Explicit 6-wave real symmetric traceless field `Q_φ(x)` on `[0, √2 π / q₀]³` (eq. (2.5)). -/
noncomputable def Q_phi (ϕ : Fin 6 → ℝ) (q₀ : ℝ) (x : Vec3) : Mat3 :=
  ∑ j : Fin 6,
    (Real.cos (2 * q₀ * vecDot (kHat6 j) x + ϕ j) •
        (outerR (e1_6 j) (e1_6 j) - outerR (e2_6 j) (e2_6 j)) +
     Real.sin (2 * q₀ * vecDot (kHat6 j) x + ϕ j) •
        (outerR (e1_6 j) (e2_6 j) + outerR (e2_6 j) (e1_6 j)))

/-- Phases `φ = (0, 0, 0, 0, 0, 0)` for `O⁵` (`I432`) (eq. (2.6)). -/
def phasesO5 : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]

/-- Phases `φ = (0, 0, 0, π, π/2, 3π/2)` for `O⁸` (`I4₁32`, BP I) (eq. (2.6)). -/
noncomputable def phasesO8 : Fin 6 → ℝ := ![0, 0, 0, Real.pi, Real.pi / 2, 3 * Real.pi / 2]

/-- Explicit `O⁵` (`I432`) cubic blue-phase field `Q_{O⁵}(x)` (eq. (2.6)). -/
noncomputable def Q_O5 (q₀ : ℝ) (x : Vec3) : Mat3 :=
  Q_phi phasesO5 q₀ x

/-- Explicit `O⁸` (`I4₁32`, BP I) cubic blue-phase field `Q_{O⁸}(x)` (eq. (2.6)). -/
noncomputable def Q_O8 (q₀ : ℝ) (x : Vec3) : Mat3 :=
  Q_phi phasesO8 q₀ x

/-- Cubic period lattice `(√2 π / q₀) I₃` for `Q_{O⁵}` and `Q_{O⁸}`. -/
noncomputable def cubicLattice (q₀ : ℝ) : Mat3 :=
  (Real.sqrt 2 * Real.pi / q₀) • (1 : Mat3)

/-- Exact quartic trial energy `(d/2) I₂ A² - (1/3) I₃ A³ + (1/4) I₄ A⁴`. -/
def cubicTrialEnergy (I₂ I₃ I₄ d A : ℝ) : ℝ :=
  (d / 2) * I₂ * A ^ 2 - (1 / 3 : ℝ) * I₃ * A ^ 3 + (1 / 4 : ℝ) * I₄ * A ^ 4

/-- Optimal non-negative amplitude `A*(d) ≥ 0` minimizing `cubicTrialEnergy I₂ I₃ I₄ d A`. -/
noncomputable def cubicBestAmp (I₂ I₃ I₄ d : ℝ) : ℝ :=
  if d ≤ 2 * I₃ ^ 2 / (9 * I₂ * I₄) then
    (I₃ + Real.sqrt (I₃ ^ 2 - 4 * d * I₂ * I₄)) / (2 * I₄)
  else
    0

/-- Minimum trial energy `f̃_G(d) = min_{A ≥ 0} cubicTrialEnergy I₂ I₃ I₄ d A`. -/
noncomputable def cubicMinEnergy (I₂ I₃ I₄ d : ℝ) : ℝ :=
  cubicTrialEnergy I₂ I₃ I₄ d (cubicBestAmp I₂ I₃ I₄ d)

/-- Exact invariants `(I₂, I₃, I₄)` and critical temperature for `O⁵` (`I432`). -/
def I2_O5 : ℝ := 12
def I3_O5 : ℝ := 69 / 4
def I4_O5 : ℝ := 1497 / 8
def dCritO5 : ℝ := 529 / 17964

/-- Exact invariants `(I₂, I₃, I₄)` and critical temperature for `O⁸` (`I4₁32`). -/
def I2_O8 : ℝ := 12
noncomputable def I3_O8 : ℝ := 15 / Real.sqrt 2
def I4_O8 : ℝ := 1347 / 8
def dCritO8 : ℝ := 50 / 4041

/-- Optimal scaled energy `f̃_{O⁵}(d)` of the `O⁵` trial family. -/
noncomputable def fTildeMinO5 (d : ℝ) : ℝ :=
  cubicMinEnergy I2_O5 I3_O5 I4_O5 d

/-- Optimal scaled energy `f̃_{O⁸}(d)` of the `O⁸` trial family. -/
noncomputable def fTildeMinO8 (d : ℝ) : ℝ :=
  cubicMinEnergy I2_O8 I3_O8 I4_O8 d

/-- Parameter `θ(κ, d, γ) = 1 - 1 / (3 ((1 - γ) κ² + d))` (eq. (3.6)). -/
noncomputable def theta1D (κ d γ : ℝ) : ℝ :=
  1 - 1 / (3 * ((1 - γ) * κ ^ 2 + d))

/-- Explicit open supremacy region `R_BP^{O⁵}` in `(κ, d) ∈ (0, ∞) × ℝ` (Theorem 2(b)). -/
def regionBP_O5 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧
       (1 / 3 : ℝ) < (1 - γ) * p.1 ^ 2 + p.2 ∧
       p.2 < dCritO5 ∧
       fTildeMinO5 p.2 < - (max 0 (-p.2)) ^ 2 / (4 * theta1D p.1 p.2 γ)}

/-- Explicit open supremacy region `R_BP^{O⁸}` in `(κ, d) ∈ (0, ∞) × ℝ` (Theorem 2(b)). -/
def regionBP_O8 (γ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧
       (1 / 3 : ℝ) < (1 - γ) * p.1 ^ 2 + p.2 ∧
       p.2 < dCritO8 ∧
       fTildeMinO8 p.2 < - (max 0 (-p.2)) ^ 2 / (4 * theta1D p.1 p.2 γ)}

end CubicBluePhases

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
      (∫ t : T3, fGradDensity L₁ L₂ L₃ q₀ F.Q F.dQ t) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end CubicBluePhases.Paper
