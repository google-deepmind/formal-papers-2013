module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott T Alsid, Mario A Serna, "Unifying
   Geometrical Representations of Gauge Theory", arXiv:1308.1092 (v1),
   https://arxiv.org/abs/1308.1092, DOI: https://doi.org/10.1007/s10701-014-9841-x. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import TauCeti.Topology.Grassmannian.Tautological

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Unifying Geometrical Representations of Gauge Theory

Defines the shared objects and local coordinate operators for Alsid and Serna (2015),
*Unifying Geometrical Representations of Gauge Theory* (`arXiv:1308.1092v1`), built directly on
canonical `TauCeti.finiteOrthonormalFrame`, `TauCeti.finiteGrassmannian`,
`TauCeti.finiteGrassmannian.Tautological`, and `PseudoEuclidean` Lorentzian carriers.

## Main declarations

- `lorentzSign`, `lorentzInner`, `kaluzaKleinMetric`, `kaluzaKleinDilatonMetric`,
  `kaluzaKleinMassSq`: Lorentzian spacetime signature, the 5D Kaluza–Klein line element
  (`\label{Sec2.1}`), dilaton extension, and mass tower.
- `partialDeriv`, `matPartialDeriv`, `frameVec`, `frameMatrix`, `frameProjectorMat`,
  `frameProjectorOp`, `matterField`, `realFrameConn`, `so2VectorPotential`, `grassmannianConn`,
  `complexifyFrame`, `ymFieldStrength`, `abelianFieldStrength`: Grassmannian representation
  (`\label{Sec2.2}`, `\label{A}`) and gauge-curvature operators
  (`\label{SecHiddenTimeDependence}`).
- `leviCivita3`, `leviCivita2`, `su2Gen`, `so2Gen`, `coordTangents`, `tangentMetric`,
  `tetradMetric`, `christoffelSymbol`, `haagensenJohnsonA`, `hsgConnSO2`, `pullbackPotential`,
  `pullbackFieldStrength`: Hidden-spatial-geometry tetrad, metric, Levi-Civita Christoffel
  symbols (`\label{Sec2.3}`, `\label{sec4}`), and 2D slice pullback operators (`\label{pullback}`).

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Sections 2–5 and
  Appendix A (`\label{AppendixVariableDefs}`).

## Formalization notes

None in definitions; see `Papers/arxiv-1308.1092/README.md` (`## Formalization Notes`) and
`Papers/arxiv-1308.1092/ErrataWitnesses.lean` for statement sign/index discrepancies in the source
equations (Christoffel sign in Eq. (8), `i` factor in Section 2.2/Eq. (10), `SO(2)` sign in
Eqs. (25)–(26), swapped plane-wave metric/tetrad coefficients and `xy`-slice component label in
Section 5.1, and `F_{στ}` antisymmetry sign in Section 5.3).
-/

public section

open scoped Matrix ComplexOrder
open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### 1. Lorentzian Signature and Kaluza–Klein Metric -/

/-- The `(n - 1, 1)` Lorentzian signature vector `(-1, 1, ..., 1)` on `Fin n`, matching the
convention `η = diag(-1, 1, ..., 1)` with coordinate `0` timelike. -/
def lorentzSign (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then -1 else 1

/-- Definitional formula for `lorentzSign`. -/
theorem lorentzSign_def (n : ℕ) :
    lorentzSign n = fun i : Fin n ↦ if i.1 = 0 then -1 else 1 := by rfl

@[simp]
theorem lorentzSign_zero {n : ℕ} : lorentzSign (n + 1) 0 = -1 := by rfl

@[simp]
theorem lorentzSign_succ {n : ℕ} (i : Fin n) : lorentzSign (n + 1) i.succ = 1 := by
  simp [lorentzSign_def]

/-- `lorentzSign n` is a causal sign vector (`(lorentzSign n i) ^ 2 = 1`). -/
theorem isCausalSignVec_lorentzSign (n : ℕ) : PseudoEuclidean.IsCausalSignVec (lorentzSign n) := by
  intro i
  simp only [lorentzSign_def]
  split_ifs <;> norm_num

/-- In dimension `4`, `lorentzSign 4` agrees with `PseudoEuclidean.minkowski13Sign`. -/
theorem lorentzSign_four_eq_minkowski13Sign :
    lorentzSign 4 = ![-1, 1, 1, 1] := by
  ext i
  fin_cases i <;> simp [lorentzSign_def]

@[simp]
theorem lorentzSign_castAdd {d N : ℕ} (i : Fin d) :
    lorentzSign (d + N) (Fin.castAdd N i) = lorentzSign d i := by
  simp [lorentzSign_def]

@[simp]
theorem lorentzSign_natAdd {d N : ℕ} (hd : 0 < d) (k : Fin N) :
    lorentzSign (d + N) (Fin.natAdd d k) = 1 := by
  have hd0 : d ≠ 0 := hd.ne'
  simp [lorentzSign_def, hd0]

/-- The `(n - 1, 1)` Lorentzian inner product `PseudoEuclidean.signedInner (lorentzSign n)` on
`Fin n → ℝ`. -/
def lorentzInner (n : ℕ) (u v : Fin n → ℝ) : ℝ :=
  PseudoEuclidean.signedInner (lorentzSign n) u v

/-- Definitional formula for `lorentzInner`. -/
theorem lorentzInner_def (n : ℕ) (u v : Fin n → ℝ) :
    lorentzInner n u v = PseudoEuclidean.signedInner (lorentzSign n) u v := by rfl

@[simp]
theorem lorentzInner_apply (n : ℕ) (u v : Fin n → ℝ) :
    lorentzInner n u v = ∑ i : Fin n, lorentzSign n i * u i * v i := by
  rw [lorentzInner_def, PseudoEuclidean.signedInner_apply]

/-- Block expansion of `lorentzInner (d + N)` into a `Fin d` Lorentzian piece plus a `Fin N`
Euclidean dot product when `0 < d`. -/
theorem lorentzInner_append {d N : ℕ} (hd : 0 < d) (u₁ v₁ : Fin d → ℝ) (u₂ v₂ : Fin N → ℝ) :
    lorentzInner (d + N) (Fin.append u₁ u₂) (Fin.append v₁ v₂) =
      lorentzInner d u₁ v₁ + ∑ k : Fin N, u₂ k * v₂ k := by
  rw [lorentzInner_apply, lorentzInner_apply, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [lorentzSign_def]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd0 : d ≠ 0 := hd.ne'
    simp [lorentzSign_def, hd0]

/-- The `(d + 1) × (d + 1)` Kaluza–Klein metric matrix representing
`ds² = g_{μν} dx^μ dx^ν + (R A_μ dx^μ + dx^5)²` from Eq. (2). -/
def kaluzaKleinMetric {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (A : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 1 (fun μ ↦ R * A μ) j)
      (fun μ ↦ Fin.lastCases (R * A μ) (fun ν ↦ g μ ν + R ^ 2 * A μ * A ν) j)
      i

/-- Definitional formula for `kaluzaKleinMetric`. -/
theorem kaluzaKleinMetric_def {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (R : ℝ) (A : Fin d → ℝ) :
    kaluzaKleinMetric g R A = Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases 1 (fun μ ↦ R * A μ) j)
        (fun μ ↦ Fin.lastCases (R * A μ) (fun ν ↦ g μ ν + R ^ 2 * A μ * A ν) j)
        i := by rfl

@[simp]
theorem kaluzaKleinMetric_castSucc_castSucc {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R : ℝ) (A : Fin d → ℝ) (μ ν : Fin d) :
    kaluzaKleinMetric g R A μ.castSucc ν.castSucc = g μ ν + R ^ 2 * A μ * A ν := by
  simp [kaluzaKleinMetric_def]

@[simp]
theorem kaluzaKleinMetric_castSucc_last {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R : ℝ) (A : Fin d → ℝ) (μ : Fin d) :
    kaluzaKleinMetric g R A μ.castSucc (Fin.last d) = R * A μ := by
  simp [kaluzaKleinMetric_def]

@[simp]
theorem kaluzaKleinMetric_last_castSucc {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R : ℝ) (A : Fin d → ℝ) (ν : Fin d) :
    kaluzaKleinMetric g R A (Fin.last d) ν.castSucc = R * A ν := by
  simp [kaluzaKleinMetric_def]

@[simp]
theorem kaluzaKleinMetric_last_last {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R : ℝ) (A : Fin d → ℝ) :
    kaluzaKleinMetric g R A (Fin.last d) (Fin.last d) = 1 := by
  simp [kaluzaKleinMetric_def]

/-- The `(d + 1) × (d + 1)` Kaluza–Klein metric with scalar dilaton field `Φ`, representing
`ds² = g_{μν} dx^μ dx^ν + Φ² (R A_μ dx^μ + dx^5)²`. -/
def kaluzaKleinDilatonMetric {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (R Φ : ℝ) (A : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (Φ ^ 2) (fun μ ↦ R * Φ ^ 2 * A μ) j)
      (fun μ ↦ Fin.lastCases (R * Φ ^ 2 * A μ) (fun ν ↦ g μ ν + R ^ 2 * Φ ^ 2 * A μ * A ν) j)
      i

/-- Definitional formula for `kaluzaKleinDilatonMetric`. -/
theorem kaluzaKleinDilatonMetric_def {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R Φ : ℝ) (A : Fin d → ℝ) :
    kaluzaKleinDilatonMetric g R Φ A = Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases (Φ ^ 2) (fun μ ↦ R * Φ ^ 2 * A μ) j)
        (fun μ ↦ Fin.lastCases (R * Φ ^ 2 * A μ) (fun ν ↦ g μ ν + R ^ 2 * Φ ^ 2 * A μ * A ν) j)
        i := by rfl

@[simp]
theorem kaluzaKleinDilatonMetric_castSucc_castSucc {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R Φ : ℝ) (A : Fin d → ℝ) (μ ν : Fin d) :
    kaluzaKleinDilatonMetric g R Φ A μ.castSucc ν.castSucc =
      g μ ν + R ^ 2 * Φ ^ 2 * A μ * A ν := by
  simp [kaluzaKleinDilatonMetric_def]

@[simp]
theorem kaluzaKleinDilatonMetric_castSucc_last {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R Φ : ℝ) (A : Fin d → ℝ) (μ : Fin d) :
    kaluzaKleinDilatonMetric g R Φ A μ.castSucc (Fin.last d) = R * Φ ^ 2 * A μ := by
  simp [kaluzaKleinDilatonMetric_def]

@[simp]
theorem kaluzaKleinDilatonMetric_last_castSucc {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R Φ : ℝ) (A : Fin d → ℝ) (ν : Fin d) :
    kaluzaKleinDilatonMetric g R Φ A (Fin.last d) ν.castSucc = R * Φ ^ 2 * A ν := by
  simp [kaluzaKleinDilatonMetric_def]

@[simp]
theorem kaluzaKleinDilatonMetric_last_last {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ)
    (R Φ : ℝ) (A : Fin d → ℝ) :
    kaluzaKleinDilatonMetric g R Φ A (Fin.last d) (Fin.last d) = Φ ^ 2 := by
  simp [kaluzaKleinDilatonMetric_def]

/-- Squared mass of the `n`-th Kaluza–Klein Fourier mode along a compact circle of radius `R`:
`m² = (n / R)²`. -/
def kaluzaKleinMassSq (n : ℤ) (R : ℝ) : ℝ :=
  ((n : ℝ) / R) ^ 2

/-- Definitional formula for `kaluzaKleinMassSq`. -/
theorem kaluzaKleinMassSq_def (n : ℤ) (R : ℝ) :
    kaluzaKleinMassSq n R = ((n : ℝ) / R) ^ 2 := by rfl

@[simp]
theorem kaluzaKleinMassSq_zero (R : ℝ) : kaluzaKleinMassSq 0 R = 0 := by
  simp [kaluzaKleinMassSq_def]

/-! ### 2. Coordinate Partial Derivatives and Grassmannian Gauge Objects -/

/-- Directional partial derivative `∂_μ f(x)` along the `μ`-th standard coordinate vector
`Pi.single μ 1` on `Fin d → ℝ`. -/
def partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin d → ℝ) → F) (μ : Fin d) (x : Fin d → ℝ) : F :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Definitional formula for `partialDeriv`. -/
theorem partialDeriv_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin d → ℝ) → F) (μ : Fin d) (x : Fin d → ℝ) :
    partialDeriv f μ x = fderiv ℝ f x (Pi.single μ 1) := by rfl

@[simp]
theorem partialDeriv_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (μ : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun _ ↦ c) μ x = 0 := by
  simp [partialDeriv_def]

theorem partialDeriv_add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin d → ℝ) → F} {μ : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ f y + g y) μ x = partialDeriv f μ x + partialDeriv g μ x := by
  simp only [partialDeriv_def]
  rw [show (fun y ↦ f y + g y) = f + g from rfl, fderiv_add hf hg, add_apply]

theorem partialDeriv_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : (Fin d → ℝ) → F} {μ : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ f y - g y) μ x = partialDeriv f μ x - partialDeriv g μ x := by
  simp only [partialDeriv_def]
  rw [show (fun y ↦ f y - g y) = f - g from rfl, fderiv_sub hf hg, sub_apply]

theorem partialDeriv_smul_const {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : (Fin d → ℝ) → F} (μ : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y ↦ c • f y) μ x = c • partialDeriv f μ x := by
  simp [partialDeriv_def, show (fun y ↦ c • f y) = c • f from rfl, fderiv_const_smul_field]

/-- Evaluate `partialDeriv` directly from a `HasFDerivAt` witness. -/
theorem partialDeriv_eq_of_hasFDerivAt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin d → ℝ) → F}
    {f' : (Fin d → ℝ) →L[ℝ] F} {μ : Fin d} {x : Fin d → ℝ}
    (hf : HasFDerivAt f f' x) :
    partialDeriv f μ x = f' (Pi.single μ 1) := by
  rw [partialDeriv_def, hf.fderiv]

/-- Product rule for `partialDeriv` of scalar/algebra-valued functions. -/
theorem partialDeriv_mul {d : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {f g : (Fin d → ℝ) → 𝕜} {μ : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ f y * g y) μ x =
      partialDeriv f μ x * g x + f x * partialDeriv g μ x := by
  have h := DFunLike.congr_fun ((hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv) (Pi.single μ 1)
  simpa only [partialDeriv_def, add_apply, smul_apply, smul_eq_mul, add_comm,
    mul_comm (g x)] using h

/-- Linearity of `partialDeriv` over finite sums. -/
theorem partialDeriv_sum {d : ℕ} {ι : Type*} {s : Finset ι} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → (Fin d → ℝ) → F} {μ : Fin d}
    {x : Fin d → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv (fun y ↦ ∑ i ∈ s, f i y) μ x = ∑ i ∈ s, partialDeriv (f i) μ x := by
  have h : HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt
  rw [partialDeriv_def, h.fderiv]
  simp [partialDeriv_def]

/-- Complex conjugation commutes with `partialDeriv`. -/
theorem partialDeriv_star {d : ℕ} {𝕜 : Type*} [RCLike 𝕜] {f : (Fin d → ℝ) → 𝕜}
    {μ : Fin d} {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv (fun y ↦ star (f y)) μ x = star (partialDeriv f μ x) := by
  let conjMap : 𝕜 →L[ℝ] 𝕜 := (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y ↦ conjMap (f y))
      (conjMap.comp (fderiv ℝ f x)) x :=
    conjMap.hasFDerivAt.comp x hf.hasFDerivAt
  simpa [conjMap, partialDeriv_def] using
    DFunLike.congr_fun hcomp.fderiv (Pi.single μ 1)

/-- The `a`-th basis vector `e_a` of an orthonormal frame `f : finiteOrthonormalFrame 𝕜 n N`,
viewed inside `EuclideanSpace 𝕜 (Fin N)`. -/
def frameVec {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N) (a : Fin n) :
    EuclideanSpace 𝕜 (Fin N) :=
  WithLp.toLp 2 (f.1 a)

/-- Definitional formula for `frameVec`. -/
theorem frameVec_def {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N)
    (a : Fin n) : frameVec f a = WithLp.toLp 2 (f.1 a) := by rfl

@[simp]
theorem frameVec_apply {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N)
    (a : Fin n) (k : Fin N) : frameVec f a k = f.1 a k := by rfl

/-- The vectors `frameVec f` form an orthonormal family in `EuclideanSpace 𝕜 (Fin N)`. -/
theorem orthonormal_frameVec {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N) :
    Orthonormal 𝕜 (frameVec f) :=
  f.2

/-- Coordinate evaluation of `partialDeriv` on an `EuclideanSpace`-valued frame vector. -/
theorem partialDeriv_frameVec_apply {d n N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin d → ℝ) → finiteOrthonormalFrame 𝕜 n N} {b : Fin n} {μ : Fin d}
    {x : Fin d → ℝ} (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x)
    (k : Fin N) :
    partialDeriv (fun y ↦ frameVec (f y) b) μ x k =
      partialDeriv (fun y ↦ (f y).1 b k) μ x := by
  let toLpCLM : (Fin N → 𝕜) →L[ℝ] EuclideanSpace 𝕜 (Fin N) :=
    ((WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm : (Fin N → 𝕜) →ₗ[𝕜] _).restrictScalars ℝ
      |>.toContinuousLinearMap
  let evalCLM : EuclideanSpace 𝕜 (Fin N) →L[ℝ] 𝕜 :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ 𝕜) k).comp
      ((EuclideanSpace.equiv (Fin N) 𝕜).toContinuousLinearMap.restrictScalars ℝ)
  have hf_lp : DifferentiableAt ℝ (fun y ↦ frameVec (f y) b) x := by
    change DifferentiableAt ℝ (fun y ↦ toLpCLM ((f y).1 b)) x
    exact toLpCLM.differentiableAt.comp x (differentiableAt_pi.mpr hf)
  have hcomp : HasFDerivAt (fun y ↦ evalCLM (frameVec (f y) b))
      (evalCLM.comp (fderiv ℝ (fun y ↦ frameVec (f y) b) x)) x :=
    evalCLM.hasFDerivAt.comp x hf_lp.hasFDerivAt
  have hval : partialDeriv (fun y ↦ (f y).1 b k) μ x =
      partialDeriv (fun y ↦ frameVec (f y) b) μ x k := by
    simpa [evalCLM, partialDeriv_def, frameVec_def] using
      DFunLike.congr_fun hcomp.fderiv (Pi.single μ 1)
  exact hval.symm

/-- Orthonormality pairing of `frameVec f`. -/
@[simp]
theorem inner_frameVec {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} [DecidableEq (Fin n)]
    (f : finiteOrthonormalFrame 𝕜 n N) (a b : Fin n) :
    inner 𝕜 (frameVec f a) (frameVec f b) = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp f.2 a b

/-- The rectangular `N × n` frame matrix `E` with `(k, a)`-entry `e_a^k`. -/
def frameMatrix {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N) :
    Matrix (Fin N) (Fin n) 𝕜 :=
  Matrix.of fun k a ↦ f.1 a k

/-- Definitional formula for `frameMatrix`. -/
theorem frameMatrix_def {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N) :
    frameMatrix f = Matrix.of fun k a ↦ f.1 a k := by rfl

@[simp]
theorem frameMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N)
    (k : Fin N) (a : Fin n) : frameMatrix f k a = f.1 a k := by rfl

/-- Orthonormality in matrix form: `Eᴴ * E = 1`. -/
@[simp]
theorem frameMatrix_conjTranspose_mul_frameMatrix {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    [DecidableEq (Fin n)] (f : finiteOrthonormalFrame 𝕜 n N) :
    (frameMatrix f)ᴴ * frameMatrix f = 1 := by
  ext a b
  have h : inner 𝕜 (frameVec f a) (frameVec f b) = if a = b then (1 : 𝕜) else 0 :=
    inner_frameVec f a b
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h

/-- Outer-product projection matrix `P = E E^*`, matching `P^j_k = e_a^j e^{a}_k`. -/
def frameProjectorMat {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  frameMatrix f * (frameMatrix f)ᴴ

/-- Definitional formula for `frameProjectorMat`. -/
theorem frameProjectorMat_def {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) :
    frameProjectorMat f = frameMatrix f * (frameMatrix f)ᴴ := by rfl

@[simp]
theorem frameProjectorMat_apply {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) (j k : Fin N) :
    frameProjectorMat f j k = ∑ a : Fin n, f.1 a j * star (f.1 a k) := by
  simp [frameProjectorMat_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Canonical orthogonal projection operator on `EuclideanSpace 𝕜 (Fin N)` onto the Grassmannian
subspace spanned by `f`, defined via `TauCeti.finiteGrassmannian.toEuclidean`. -/
def frameProjectorOp {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (f : finiteOrthonormalFrame 𝕜 n N) :
    EuclideanSpace 𝕜 (Fin N) →L[𝕜] EuclideanSpace 𝕜 (Fin N) :=
  (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean.starProjection

/-- Definitional formula for `frameProjectorOp`. -/
theorem frameProjectorOp_def {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) :
    frameProjectorOp f =
      (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean.starProjection := by rfl

/-- Matter vector `ϕ = ∑ a, φ a • e_a` embedded in `EuclideanSpace 𝕜 (Fin N)` (Eq. (3)). -/
def matterField {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (φ : Fin n → 𝕜)
    (f : finiteOrthonormalFrame 𝕜 n N) : EuclideanSpace 𝕜 (Fin N) :=
  ∑ a : Fin n, φ a • frameVec f a

/-- Definitional formula for `matterField`. -/
theorem matterField_def {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (φ : Fin n → 𝕜)
    (f : finiteOrthonormalFrame 𝕜 n N) :
    matterField φ f = ∑ a : Fin n, φ a • frameVec f a := by rfl

/-- Every `matterField φ f` belongs to the Euclidean subspace spanning `f`. -/
theorem matterField_mem_toEuclidean {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (φ : Fin n → 𝕜)
    (f : finiteOrthonormalFrame 𝕜 n N) :
    matterField φ f ∈ (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean := by
  rw [finiteGrassmannian.toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame,
    matterField_def]
  exact Submodule.sum_mem _ fun a _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Canonical tautological-bundle element represented by `matterField φ f`. -/
def matterFieldTautological {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} (φ : Fin n → 𝕜)
    (f : finiteOrthonormalFrame 𝕜 n N) :
    finiteGrassmannian.Tautological 𝕜 n N (finiteGrassmannian.frameSpan f.toFullRankFrame) :=
  ⟨matterField φ f, by
    rw [Submodule.range_starProjection]
    exact matterField_mem_toEuclidean φ f⟩

/-- Real `so(n)` frame connection matrix `(ω_μ)^a_b = ⟪e_a, ∂_μ e_b⟫` for a smooth map into real
orthonormal frames. -/
def realFrameConn {d n N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N)
    (μ : Fin d) (x : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ inner ℝ (frameVec (f x) a) (partialDeriv (fun y ↦ frameVec (f y) b) μ x)

/-- Definitional formula for `realFrameConn`. -/
theorem realFrameConn_def {d n N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N)
    (μ : Fin d) (x : Fin d → ℝ) :
    realFrameConn f μ x =
      Matrix.of fun a b ↦
        inner ℝ (frameVec (f x) a) (partialDeriv (fun y ↦ frameVec (f y) b) μ x) := by rfl

@[simp]
theorem realFrameConn_apply {d n N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N)
    (μ : Fin d) (x : Fin d → ℝ) (a b : Fin n) :
    realFrameConn f μ x a b =
      inner ℝ (frameVec (f x) a) (partialDeriv (fun y ↦ frameVec (f y) b) μ x) := by rfl

/-- Induced `SO(2)` vector potential `A_μ = e_2 · ∂_μ e_1` from a real `2`-frame in `ℝ^N`,
matching Section 3 (`A_μ = e² · ∂_μ e₁ = -e¹ · ∂_μ e₂`). -/
def so2VectorPotential {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (μ : Fin d) (x : Fin d → ℝ) : ℝ :=
  realFrameConn f μ x 1 0

/-- Definitional formula for `so2VectorPotential`. -/
theorem so2VectorPotential_def {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (μ : Fin d) (x : Fin d → ℝ) :
    so2VectorPotential f μ x =
      inner ℝ (frameVec (f x) 1) (partialDeriv (fun y ↦ frameVec (f y) 0) μ x) := by rfl

/-- Embedding a real orthonormal frame into complex `N`-space. -/
def complexifyFrame {n N : ℕ} (f : finiteOrthonormalFrame ℝ n N) :
    finiteOrthonormalFrame ℂ n N :=
  ⟨fun a k ↦ (f.1 a k : ℂ), by
    rw [orthonormal_iff_ite]
    intro a b
    have hreal : (∑ k : Fin N, f.1 a k * f.1 b k) = if a = b then (1 : ℝ) else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
        orthonormal_iff_ite.mp f.2 a b
    have hc : (∑ k : Fin N, ((f.1 a k : ℂ) * (f.1 b k : ℂ))) =
        if a = b then (1 : ℂ) else 0 := by
      simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum] using
        show ((∑ k : Fin N, f.1 a k * f.1 b k : ℝ) : ℂ) =
            if a = b then (1 : ℂ) else 0 by
          rw [hreal]; split_ifs <;> simp
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hc⟩

@[simp]
theorem complexifyFrame_apply {n N : ℕ} (f : finiteOrthonormalFrame ℝ n N)
    (a : Fin n) (k : Fin N) : (complexifyFrame f).1 a k = (f.1 a k : ℂ) := by rfl

/-- Complex Grassmannian gauge potential `(A_μ)^a_b = i ⟪e_a, ∂_μ e_b⟫` from Eq. (4). -/
def grassmannianConn {d n N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N)
    (μ : Fin d) (x : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Complex.I • Matrix.of fun a b ↦
    inner ℂ (frameVec (f x) a) (partialDeriv (fun y ↦ frameVec (f y) b) μ x)

/-- Definitional formula for `grassmannianConn`. -/
theorem grassmannianConn_def {d n N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N)
    (μ : Fin d) (x : Fin d → ℝ) :
    grassmannianConn f μ x =
      Complex.I • Matrix.of fun a b ↦
        inner ℂ (frameVec (f x) a) (partialDeriv (fun y ↦ frameVec (f y) b) μ x) := by rfl

@[simp]
theorem grassmannianConn_apply {d n N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N)
    (μ : Fin d) (x : Fin d → ℝ) (a b : Fin n) :
    grassmannianConn f μ x a b =
      Complex.I * inner ℂ (frameVec (f x) a) (partialDeriv (fun y ↦ frameVec (f y) b) μ x) := by rfl

/-- Coordinatewise partial derivative `∂_μ M(x)` of a matrix-valued field `M : ℝ^d → Matrix`. -/
def matPartialDeriv {d m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜) (μ : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ partialDeriv (fun y ↦ M y i j) μ x

/-- Definitional formula for `matPartialDeriv`. -/
theorem matPartialDeriv_def {d m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜) (μ : Fin d) (x : Fin d → ℝ) :
    matPartialDeriv M μ x = Matrix.of fun i j ↦ partialDeriv (fun y ↦ M y i j) μ x := by rfl

@[simp]
theorem matPartialDeriv_apply {d m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜) (μ : Fin d) (x : Fin d → ℝ)
    (i : Fin m) (j : Fin n) :
    matPartialDeriv M μ x i j = partialDeriv (fun y ↦ M y i j) μ x := by rfl

/-- Linearity of `matPartialDeriv` under matrix addition. -/
theorem matPartialDeriv_add {d m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {M₁ M₂ : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜} {μ : Fin d} {x : Fin d → ℝ}
    (h₁ : ∀ i j, DifferentiableAt ℝ (fun y ↦ M₁ y i j) x)
    (h₂ : ∀ i j, DifferentiableAt ℝ (fun y ↦ M₂ y i j) x) :
    matPartialDeriv (fun y ↦ M₁ y + M₂ y) μ x =
      matPartialDeriv M₁ μ x + matPartialDeriv M₂ μ x := by
  ext i j
  exact partialDeriv_add (h₁ i j) (h₂ i j)

/-- Linearity of `matPartialDeriv` under matrix subtraction. -/
theorem matPartialDeriv_sub {d m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜]
    {M₁ M₂ : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜} {μ : Fin d} {x : Fin d → ℝ}
    (h₁ : ∀ i j, DifferentiableAt ℝ (fun y ↦ M₁ y i j) x)
    (h₂ : ∀ i j, DifferentiableAt ℝ (fun y ↦ M₂ y i j) x) :
    matPartialDeriv (fun y ↦ M₁ y - M₂ y) μ x =
      matPartialDeriv M₁ μ x - matPartialDeriv M₂ μ x := by
  ext i j
  exact partialDeriv_sub (h₁ i j) (h₂ i j)

/-- Constant-scalar equivariance of `matPartialDeriv`. -/
theorem matPartialDeriv_smul_const {d m n : ℕ} {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [NormedSpace ℝ 𝕜] (c : ℝ) (M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜)
    (μ : Fin d) (x : Fin d → ℝ) :
    matPartialDeriv (fun y ↦ c • M y) μ x = c • matPartialDeriv M μ x := by
  ext i j
  exact partialDeriv_smul_const c μ x

/-- Leibniz product rule for `matPartialDeriv` of matrix products. -/
theorem matPartialDeriv_mul {d m k n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜]
    {M₁ : (Fin d → ℝ) → Matrix (Fin m) (Fin k) 𝕜}
    {M₂ : (Fin d → ℝ) → Matrix (Fin k) (Fin n) 𝕜} {μ : Fin d} {x : Fin d → ℝ}
    (h₁ : ∀ i r, DifferentiableAt ℝ (fun y ↦ M₁ y i r) x)
    (h₂ : ∀ r j, DifferentiableAt ℝ (fun y ↦ M₂ y r j) x) :
    matPartialDeriv (fun y ↦ M₁ y * M₂ y) μ x =
      matPartialDeriv M₁ μ x * M₂ x + M₁ x * matPartialDeriv M₂ μ x := by
  ext i j
  simp only [matPartialDeriv_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [partialDeriv_sum fun r _ ↦ (h₁ i r).fun_mul (h₂ r j)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ partialDeriv_mul (h₁ i r) (h₂ r j)

/-- Conjugate transpose commutes with `matPartialDeriv`. -/
theorem matPartialDeriv_conjTranspose {d m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜} {μ : Fin d} {x : Fin d → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    matPartialDeriv (fun y ↦ (M y)ᴴ) μ x = (matPartialDeriv M μ x)ᴴ := by
  ext i j
  simp only [matPartialDeriv_apply, Matrix.conjTranspose_apply]
  exact partialDeriv_star (hM j i)

/-- Matrix form `A_μ = i Eᴴ ∂_μ E` of `grassmannianConn`. -/
theorem grassmannianConn_eq_I_smul_conjTranspose_mul {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ b : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) :
    grassmannianConn f μ x =
      Complex.I • ((frameMatrix (f x))ᴴ *
        matPartialDeriv (fun y ↦ frameMatrix (f y)) μ x) := by
  ext a b
  simp only [grassmannianConn_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, frameMatrix_apply, matPartialDeriv_apply]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_frameVec_apply (hf b) k, frameVec_def]
  simp [mul_comm]

/-- Matrix form `ω_μ = Eᵀ ∂_μ E` of `realFrameConn`. -/
theorem realFrameConn_eq_transpose_mul {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ b : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) :
    realFrameConn f μ x =
      (frameMatrix (f x))ᵀ * matPartialDeriv (fun y ↦ frameMatrix (f y)) μ x := by
  ext a b
  simp only [realFrameConn_apply, Matrix.mul_apply, Matrix.transpose_apply,
    frameMatrix_apply, matPartialDeriv_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_frameVec_apply (hf b) k, frameVec_def]
  simp [mul_comm]

/-- Yang–Mills field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ - i [A_μ, A_ν]` associated to a
Hermitian matrix potential `A_μ` (`(A_μ)^a_b = i e^a · ∂_μ e_b`). -/
def ymFieldStrength {d n : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (μ ν : Fin d) (x : Fin d → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  matPartialDeriv (A ν) μ x - matPartialDeriv (A μ) ν x -
    Complex.I • (A μ x * A ν x - A ν x * A μ x)

/-- Definitional formula for `ymFieldStrength`. -/
theorem ymFieldStrength_def {d n : ℕ}
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (μ ν : Fin d) (x : Fin d → ℝ) :
    ymFieldStrength A μ ν x =
      matPartialDeriv (A ν) μ x - matPartialDeriv (A μ) ν x -
        Complex.I • (A μ x * A ν x - A ν x * A μ x) := by rfl

/-- Abelian field strength tensor `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` for a scalar `1`-form `A`. -/
def abelianFieldStrength {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ)
    (μ ν : Fin d) (x : Fin d → ℝ) : ℝ :=
  partialDeriv (A ν) μ x - partialDeriv (A μ) ν x

/-- Definitional formula for `abelianFieldStrength`. -/
theorem abelianFieldStrength_def {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ)
    (μ ν : Fin d) (x : Fin d → ℝ) :
    abelianFieldStrength A μ ν x = partialDeriv (A ν) μ x - partialDeriv (A μ) ν x := by rfl

/-! ### 3. Hidden-Spatial-Geometry Tetrads, Christoffel Symbols, and Pullbacks -/

/-- The 3D Levi-Civita completely antisymmetric symbol `ε^{abc}`. -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
  else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (2, 1, 0) ∨ (a, b, c) = (1, 0, 2) then -1
  else 0

@[simp]
theorem leviCivita3_012 : leviCivita3 0 1 2 = 1 := by rfl

@[simp]
theorem leviCivita3_120 : leviCivita3 1 2 0 = 1 := by rfl

@[simp]
theorem leviCivita3_201 : leviCivita3 2 0 1 = 1 := by rfl

@[simp]
theorem leviCivita3_021 : leviCivita3 0 2 1 = -1 := by rfl

@[simp]
theorem leviCivita3_210 : leviCivita3 2 1 0 = -1 := by rfl

@[simp]
theorem leviCivita3_102 : leviCivita3 1 0 2 = -1 := by rfl

/-- Cyclic invariance `ε^{abc} = ε^{bca}` of the 3D Levi-Civita symbol. -/
theorem leviCivita3_cycle (a b c : Fin 3) : leviCivita3 a b c = leviCivita3 b c a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita3]

/-- Swap antisymmetry `ε^{abc} = -ε^{bac}` of the 3D Levi-Civita symbol. -/
theorem leviCivita3_swap₁₂ (a b c : Fin 3) : leviCivita3 a b c = -leviCivita3 b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita3]

/-- The 2D Levi-Civita antisymmetric symbol `ε^{ab}` (`ε^{01} = 1`, `ε^{10} = -1`). -/
def leviCivita2 (a b : Fin 2) : ℝ :=
  if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0

@[simp]
theorem leviCivita2_01 : leviCivita2 0 1 = 1 := by rfl

@[simp]
theorem leviCivita2_10 : leviCivita2 1 0 = -1 := by rfl

@[simp]
theorem leviCivita2_self (a : Fin 2) : leviCivita2 a a = 0 := by
  fin_cases a <;> simp [leviCivita2]

/-- Antisymmetry `ε^{ab} = -ε^{ba}` of the 2D Levi-Civita symbol. -/
theorem leviCivita2_swap (a b : Fin 2) : leviCivita2 a b = -leviCivita2 b a := by
  fin_cases a <;> fin_cases b <;> simp [leviCivita2]

/-- Adjoint `SU(2)` generator `(T^c)^a_b = -i ε^{abc}` from Eq. (21). -/
def su2Gen (c : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b ↦ -Complex.I * (leviCivita3 a b c : ℂ)

@[simp]
theorem su2Gen_apply (c a b : Fin 3) :
    su2Gen c a b = -Complex.I * (leviCivita3 a b c : ℂ) := by rfl

/-- Generator `T^a_b = -i ε^{ab}` of `SO(2)` from Eq. (23) (Section 5, line 461). -/
def so2Gen : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ -Complex.I * (leviCivita2 a b : ℂ)

@[simp]
theorem so2Gen_apply (a b : Fin 2) :
    so2Gen a b = -Complex.I * (leviCivita2 a b : ℂ) := by rfl

/-- Coordinate tangent vectors `t_j(x) = ∂_j X(x)` of a map `X : (Fin n → ℝ) → (Fin N → ℝ)`. -/
def coordTangents {n N : ℕ} (X : (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ) (j : Fin n) :
    Fin N → ℝ :=
  partialDeriv X j x

/-- Definitional formula for `coordTangents`. -/
theorem coordTangents_def {n N : ℕ} (X : (Fin n → ℝ) → (Fin N → ℝ)) (x : Fin n → ℝ)
    (j : Fin n) : coordTangents X x j = partialDeriv X j x := by rfl

/-- Induced Riemannian metric matrix `g_{jk} = ∑ r, t_j^r t_k^r` of coordinate tangent vectors. -/
def tangentMetric {n N : ℕ} (t : Fin n → Fin N → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦ ∑ r : Fin N, t j r * t k r

@[simp]
theorem tangentMetric_apply {n N : ℕ} (t : Fin n → Fin N → ℝ) (j k : Fin n) :
    tangentMetric t j k = ∑ r : Fin N, t j r * t k r := by rfl

/-- Riemannian metric matrix `g_{jk} = ∑ a, u^a_j u^a_k = (uᵀ u)_{jk}` induced by a square tetrad
matrix `u` (`u a j = u^a_j`). -/
def tetradMetric {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  uᵀ * u

@[simp]
theorem tetradMetric_apply {n : ℕ} (u : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    tetradMetric u j k = ∑ a : Fin n, u a j * u a k := by
  simp [tetradMetric, Matrix.mul_apply]

/-- Levi-Civita Christoffel symbol of the second kind
`Γ^i_{jk} = ½ ∑_m g^{im} (∂_j g_{mk} + ∂_k g_{jm} - ∂_m g_{jk})` (repaired Eq. (8)). -/
def christoffelSymbol {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ i m *
    (partialDeriv (fun y ↦ g y m k) j x + partialDeriv (fun y ↦ g y j m) k x -
      partialDeriv (fun y ↦ g y j k) m x)

/-- Definitional formula for `christoffelSymbol`. -/
theorem christoffelSymbol_def {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) :
    christoffelSymbol g i j k x =
      (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ i m *
        (partialDeriv (fun y ↦ g y m k) j x + partialDeriv (fun y ↦ g y j m) k x -
          partialDeriv (fun y ↦ g y j k) m x) := by rfl

/-- The Haagensen–Johnson inversion formula Eq. (6) expressing the `SO(3)` gauge potential
`A^a_j` in terms of a 3D tetrad field `u`:
`A^a_j = (∑_{n,m,k,b} ε^{nmk} ∂_m u^b_k (u^a_n u^b_j - ½ u^b_n u^a_j)) / det u`. -/
def haagensenJohnsonA (u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (a j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (∑ n : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
    leviCivita3 n m k * partialDeriv (fun y ↦ u y b k) m x *
      (u x a n * u x b j - (1 / 2 : ℝ) * u x b n * u x a j)) / (u x).det

/-- Definitional formula for `haagensenJohnsonA`. -/
theorem haagensenJohnsonA_def (u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (a j : Fin 3) (x : Fin 3 → ℝ) :
    haagensenJohnsonA u a j x =
      (∑ n : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
        leviCivita3 n m k * partialDeriv (fun y ↦ u y b k) m x *
          (u x a n * u x b j - (1 / 2 : ℝ) * u x b n * u x a j)) / (u x).det := by rfl

/-- Repaired `SO(2)` hidden-spatial-geometry gauge potential formula (Eq. (26) with `+1/2`
consistent with `T^a_b = -i ε^{ab}`):
`A_j = ½ ∑_{a,c,k,l} ε_{ac} g^{kl} u^c_l (∂_j u^a_k - ∑_i Γ^i_{jk} u^a_i)`. -/
def hsgConnSO2 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ c : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
    leviCivita2 a c * (g x)⁻¹ k l * u x c l *
      (partialDeriv (fun y ↦ u y a k) j x - ∑ i : Fin 2, christoffelSymbol g i j k x * u x a i)

/-- Definitional formula for `hsgConnSO2`. -/
theorem hsgConnSO2_def (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    hsgConnSO2 g u j x =
      (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ c : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        leviCivita2 a c * (g x)⁻¹ k l * u x c l *
          (partialDeriv (fun y ↦ u y a k) j x -
            ∑ i : Fin 2, christoffelSymbol g i j k x * u x a i) := by rfl

/-- Pullback of a spacetime vector potential `A_μ` onto an `m`-dimensional slice `φ : ℝ^m → ℝ^d`,
given by `(φ^* A)_j = ∑_μ (∂_j φ^μ) A_μ(φ(y))` (Eq. (24)). -/
def pullbackPotential {m d : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (A : Fin d → (Fin d → ℝ) → ℝ) (j : Fin m) (y : Fin m → ℝ) : ℝ :=
  ∑ μ : Fin d, partialDeriv (fun z ↦ φ z μ) j y * A μ (φ y)

/-- Definitional formula for `pullbackPotential`. -/
theorem pullbackPotential_def {m d : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (A : Fin d → (Fin d → ℝ) → ℝ) (j : Fin m) (y : Fin m → ℝ) :
    pullbackPotential φ A j y = ∑ μ : Fin d, partialDeriv (fun z ↦ φ z μ) j y * A μ (φ y) := by
  rfl

/-- Pullback of an ambient 2-form field strength `F_{μν}` onto an `m`-dimensional slice
`φ : ℝ^m → ℝ^d`, given by `(φ^* F)_{jk} = ∑_{μ,ν} (∂_j φ^μ)(∂_k φ^ν) F_{μν}(φ(y))` (Eq. (24)). -/
def pullbackFieldStrength {m d : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (F : Fin d → Fin d → (Fin d → ℝ) → ℝ) (j k : Fin m) (y : Fin m → ℝ) : ℝ :=
  ∑ μ : Fin d, ∑ ν : Fin d,
    partialDeriv (fun z ↦ φ z μ) j y * partialDeriv (fun z ↦ φ z ν) k y * F μ ν (φ y)

/-- Definitional formula for `pullbackFieldStrength`. -/
theorem pullbackFieldStrength_def {m d : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (F : Fin d → Fin d → (Fin d → ℝ) → ℝ) (j k : Fin m) (y : Fin m → ℝ) :
    pullbackFieldStrength φ F j k y =
      ∑ μ : Fin d, ∑ ν : Fin d,
        partialDeriv (fun z ↦ φ z μ) j y * partialDeriv (fun z ↦ φ z ν) k y * F μ ν (φ y) := by
  rfl

end

end Papers.arxiv_1308_1092
