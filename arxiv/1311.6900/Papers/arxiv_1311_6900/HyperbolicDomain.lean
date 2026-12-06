module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas C. Wilcox, Georg Stadler, Tan
   Bui-Thanh, Omar Ghattas, "Discretely exact derivatives for hyperbolic PDE-constrained
   optimization problems discretized by the discontinuous Galerkin method", arXiv:1311.6900v1,
   https://arxiv.org/abs/1311.6900v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.StokesBoundaryIntegral.OutwardNormal
public import Papers.arxiv_1311_6900.HyperbolicSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.StokesBoundaryIntegral.GaussGreenC1

/-!
# General-Domain Multidimensional (`d ≥ 2`) Hyperbolic Adjoint and dG Equivalence

General-domain formalization of Sections 2.1–2.4 (`dggradient_clean.tex`, Eqs. (4)–(14),
lines 408–764) of L. C. Wilcox, G. Stadler, T. Bui-Thanh, and O. Ghattas, *Discretely exact
derivatives for hyperbolic PDE-constrained optimization problems discretized by the discontinuous
Galerkin method* (`arXiv:1311.6900v1`; public domain dedication
`https://creativecommons.org/licenses/publicdomain/`) on arbitrary bounded `C^{k,γ}` open domains
`Ω ⊆ ℝ^d` (`d ≥ 2`, covering `d = 2, 3`; the `d = 1` interval case is in
`Papers.arxiv_1311_6900.HyperbolicDG`), under standard Lean axioms.

## Main declarations

- `flux_div_ibp`: multidimensional spatial flux-divergence integration by parts on any bounded
  `C^{k,γ}` domain `Ω ⊆ ℝ^d` (`d ≥ 2`) via `TauCeti.PDE.IsBoundedCkHolderDomain` and
  `euclideanSurfaceMeasure Ω` with intrinsic outward unit normal `domainOutwardUnitNormal Ω`.
- `dgWeakForm`, `dgStrongForm`, `dgWeakForm_eq_dgStrongForm`: equivalence of weak (Eq. (13)) and
  strong (Eq. (14)) dG forms on any bounded `C^{k,γ}` element `Ω^e ⊆ ℝ^d`.
- `costFunctional`, `costFunctionalLinearization`, `continuousLagrangian`,
  `continuousLagrangianVariation`, `continuousLagrangianParamDeriv`,
  `hasDerivAt_continuousLagrangian_param`: Eqs. (4)–(5), (8), and concrete parameter variation
  Eq. (11a) on general bounded `C^{k,γ}` domains `Ω ⊆ ℝ^d`.
- `continuous_lagrangian_variation_domain_eq`,
  `continuous_lagrangian_variation_domain_eq_of_outflowPos`,
  `continuous_lagrangian_variation_domain_eq_zero_of_adjoint`: continuous hyperbolic adjoint
  stationarity (Eqs. (9), (10a)–(10c)) on general bounded `C^{k,γ}` domains `Ω ⊆ ℝ^d`.
- `witness_dgWeakForm_eq_dgStrongForm_disk`, `witness_hasDerivAt_continuousLagrangian_param_disk`,
  `witness_continuous_lagrangian_variation_zero_disk`: non-box 2D unit-disk witnesses.
-/

public section

namespace Papers.arxiv_1311_6900.Hyperbolic

open MeasureTheory
open scoped Matrix

section GeneralDomain

private lemma domainIntervalIntegral_eq_zero_of_eqOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  have h : ∫ x in a..b, f x = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr hf
  rw [h, intervalIntegral.integral_zero]

private lemma integrable_dotProduct_outwardNormal_coord {d k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (i : Fin d) :
    Integrable (fun x ↦ u x * (TauCeti.PDE.domainOutwardUnitNormal Ω x).ofLp i)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ u x • EuclideanSpace.single i (1 : ℝ)
  have hF_cont : ContinuousOn F (closure Ω) := hu_cont.smul continuousOn_const
  have hint := hΩ.integrable_inner_domainOutwardUnitNormal hF_cont
  refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [F, real_inner_smul_left, EuclideanSpace.inner_single_left]

/-- Multidimensional (`d ≥ 2`) spatial flux-divergence integration by parts on any bounded
`C^{k,γ}` domain `Ω ⊆ ℝ^d`:
`∫_Ω (∑ i, ∂_i(A_i q)) · (W p) = ∫_{∂Ω} (A_ν q) · (W p) dσ - ∫_Ω ∑ i, (A_i q) · ∂_i(W p)`,
where `A_ν(x) = normalFluxMatrix (fun i ↦ A i x) (domainOutwardUnitNormal Ω x)`. -/
theorem flux_div_ibp {d k n : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω)
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {q p : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {Aq' : Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {Wp' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    (hAq_cont : ∀ i : Fin d, ContinuousOn (fun y ↦ (A i y).mulVec (q y)) (closure Ω))
    (hAq_c1 : ∀ i : Fin d, ContDiffOn ℝ 1 (fun y ↦ (A i y).mulVec (q y)) Ω)
    (hWp_cont : ContinuousOn (fun y ↦ (W y).mulVec (p y)) (closure Ω))
    (hWp_c1 : ContDiffOn ℝ 1 (fun y ↦ (W y).mulVec (p y)) Ω)
    (hAq : ∀ x ∈ Ω, ∀ i : Fin d, HasFDerivAt (fun y ↦ (A i y).mulVec (q y)) (Aq' i x) x)
    (hWp : ∀ x ∈ Ω, HasFDerivAt (fun y ↦ (W y).mulVec (p y)) (Wp' x) x)
    (hInt1_coord : ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) Ω)
    (hInt2_coord : ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) Ω) :
    (∫ x in Ω,
      dotProduct (∑ i : Fin d, Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) =
      (∫ x, dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (q x))
          ((W x).mulVec (p x)) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) -
      ∫ x in Ω,
        ∑ i : Fin d, dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1)) := by
  let proj : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    dotProduct ((A i x).mulVec (q x)) ((W x).mulVec (p x))
  let u' : Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i x ↦
    ∑ j : Fin n,
      (((A i x).mulVec (q x) j) • ((proj j).comp (Wp' x)) +
       ((W x).mulVec (p x) j) • ((proj j).comp (Aq' i x)))
  have hu_cont : ∀ i : Fin d, ContinuousOn (u i) (closure Ω) := fun i ↦ by
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp_continuousOn (hAq_cont i)).mul
      ((continuous_apply j).comp_continuousOn hWp_cont)
  have hu_c1 : ∀ i : Fin d, ContDiffOn ℝ 1 (u i) Ω := fun i ↦ by
    refine ContDiffOn.sum fun j _ ↦ ?_
    exact ((proj j).contDiff.comp_contDiffOn (hAq_c1 i)).mul
      ((proj j).contDiff.comp_contDiffOn hWp_c1)
  have hu_fderiv : ∀ i : Fin d, ∀ x ∈ Ω, HasFDerivAt (u i) (u' i x) x := fun i x hx ↦ by
    have hAqj : ∀ j : Fin n, HasFDerivAt (fun y ↦ ((A i y).mulVec (q y)) j)
        ((proj j).comp (Aq' i x)) x := fun j ↦ by
      simpa only [Function.comp_def, proj, ContinuousLinearMap.proj_apply] using
        (proj j).hasFDerivAt.comp x (hAq x hx i)
    have hWpj : ∀ j : Fin n, HasFDerivAt (fun y ↦ ((W y).mulVec (p y)) j)
        ((proj j).comp (Wp' x)) x := fun j ↦ by
      simpa only [Function.comp_def, proj, ContinuousLinearMap.proj_apply] using
        (proj j).hasFDerivAt.comp x (hWp x hx)
    exact HasFDerivAt.fun_sum fun j _ ↦ (hAqj j).mul (hWpj j)
  have hu'_coord : ∀ i : Fin d, ∀ x : EuclideanSpace ℝ (Fin d),
      u' i x (EuclideanSpace.single i 1) =
        dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x)) +
          dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1)) := fun i x ↦ by
    simp only [u', proj, Finset.sum_apply, smul_eq_mul, FunLike.coe_sum, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_add_distrib, add_comm]
    simp only [dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcoord : ∀ i : Fin d,
      (∫ x in Ω, dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) +
        (∫ x in Ω, dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) =
      ∫ x, u i x * (TauCeti.PDE.domainOutwardUnitNormal Ω x).ofLp i
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := fun i ↦ by
    have hEq : Set.EqOn (fun x ↦ fderiv ℝ (u i) x (EuclideanSpace.single i 1))
        (fun x ↦ dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x)) +
          dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) Ω :=
      fun x hx ↦ by
        dsimp only
        rw [(hu_fderiv i x hx).fderiv, hu'_coord i x]
    have hdu_int : IntegrableOn (fun x ↦ fderiv ℝ (u i) x (EuclideanSpace.single i 1)) Ω :=
      ((hInt1_coord i).add (hInt2_coord i)).congr_fun hEq.symm hΩ.isOpen.measurableSet
    have hibp := hΩ.integral_fderiv_coord_eq_boundary_integral i (hu_cont i) (hu_c1 i) hdu_int
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hEq,
      MeasureTheory.integral_add (hInt1_coord i) (hInt2_coord i)] at hibp
    exact hibp
  have hsum :
      (∫ x in Ω,
        dotProduct (∑ i : Fin d, Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) +
      (∫ x in Ω,
        ∑ i : Fin d, dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) =
      ∑ i : Fin d, ∫ x, u i x * (TauCeti.PDE.domainOutwardUnitNormal Ω x).ofLp i
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    have hInt1_sum :
        (∫ x in Ω,
          dotProduct (∑ i : Fin d, Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) =
        ∑ i : Fin d, ∫ x in Ω,
          dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x)) := by
      rw [setIntegral_congr_fun hΩ.isOpen.measurableSet
        (fun x _ ↦ sum_dotProduct _ _ _)]
      exact MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hInt1_coord i
    have hInt2_sum :
        (∫ x in Ω,
          ∑ i : Fin d, dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) =
        ∑ i : Fin d, ∫ x in Ω,
          dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1)) :=
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hInt2_coord i
    rw [hInt1_sum, hInt2_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  have hbdy :
      (∑ i : Fin d, ∫ x, u i x * (TauCeti.PDE.domainOutwardUnitNormal Ω x).ofLp i
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
      ∫ x, dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (q x))
          ((W x).mulVec (p x)) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_dotProduct_outwardNormal_coord hΩ (hu_cont i) i)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmul :
        (normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (q x) =
        ∑ i : Fin d, (TauCeti.PDE.domainOutwardUnitNormal Ω x).ofLp i • ((A i x).mulVec (q x)) := by
      ext j
      simp only [normalFluxMatrix_def, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    dsimp only
    rw [hmul, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, mul_comm]
  linarith [hsum, hbdy]

/-- General-domain (`Ω^e ⊆ ℝ^d`) elementwise weak-form dG operator (Eq. (13)). -/
@[expose] noncomputable def dgWeakForm {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (q qt p : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (Wp' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ)))
    (F_dag : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  (∫ x in Ω,
    dotProduct (qt x) ((W x).mulVec (p x)) -
      ∑ i : Fin d, dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) +
    ∫ x, dotProduct (F_dag x) ((W x).mulVec (p x)) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)

/-- General-domain (`Ω^e ⊆ ℝ^d`) elementwise strong-form dG operator (Eq. (14)). -/
@[expose] noncomputable def dgStrongForm {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (q qt p : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (Aq' : Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ)))
    (F_dag : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  (∫ x in Ω,
    dotProduct (qt x) ((W x).mulVec (p x)) +
      dotProduct (∑ i : Fin d, Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) -
    ∫ x, dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (q x) -
          F_dag x)
        ((W x).mulVec (p x)) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)

/-- Equivalence between weak dG (Eq. (13)) and strong dG (Eq. (14)) on any bounded `C^{k,γ}`
element `Ω^e ⊆ ℝ^d` (`d ≥ 2`) under exact Bochner integration. -/
theorem dgWeakForm_eq_dgStrongForm {d k n : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω)
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {q qt p : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {Aq' : Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {Wp' : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {F_dag : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hAq_cont : ∀ i : Fin d, ContinuousOn (fun y ↦ (A i y).mulVec (q y)) (closure Ω))
    (hAq_c1 : ∀ i : Fin d, ContDiffOn ℝ 1 (fun y ↦ (A i y).mulVec (q y)) Ω)
    (hWp_cont : ContinuousOn (fun y ↦ (W y).mulVec (p y)) (closure Ω))
    (hWp_c1 : ContDiffOn ℝ 1 (fun y ↦ (W y).mulVec (p y)) Ω)
    (hAq : ∀ x ∈ Ω, ∀ i : Fin d, HasFDerivAt (fun y ↦ (A i y).mulVec (q y)) (Aq' i x) x)
    (hWp : ∀ x ∈ Ω, HasFDerivAt (fun y ↦ (W y).mulVec (p y)) (Wp' x) x)
    (hQt : IntegrableOn (fun x ↦ dotProduct (qt x) ((W x).mulVec (p x))) Ω)
    (hInt1_coord : ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) Ω)
    (hInt2_coord : ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) Ω)
    (hDag : Integrable (fun x ↦ dotProduct (F_dag x) ((W x).mulVec (p x)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    dgWeakForm Ω A W q qt p Wp' F_dag = dgStrongForm Ω A W q qt p Aq' F_dag := by
  have hInt1 : IntegrableOn (fun x ↦
      dotProduct (∑ i : Fin d, Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) Ω := by
    have hEq : (fun x ↦ dotProduct (∑ i : Fin d, Aq' i x (EuclideanSpace.single i 1))
        ((W x).mulVec (p x))) =
        fun x ↦ ∑ i : Fin d,
          dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x)) := by
      ext x; exact sum_dotProduct _ _ _
    rw [hEq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hInt1_coord i
  have hInt2 : IntegrableOn (fun x ↦
      ∑ i : Fin d, dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) Ω :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hInt2_coord i
  have hFlux : Integrable (fun x ↦ dotProduct
      ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec (q x))
      ((W x).mulVec (p x))) (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      dotProduct ((A i x).mulVec (q x)) ((W x).mulVec (p x))
    have hu_cont : ∀ i : Fin d, ContinuousOn (u i) (closure Ω) := fun i ↦ by
      refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      exact ((continuous_apply j).comp_continuousOn (hAq_cont i)).mul
        ((continuous_apply j).comp_continuousOn hWp_cont)
    have hSum : Integrable (fun x ↦ ∑ i : Fin d,
        u i x * (TauCeti.PDE.domainOutwardUnitNormal Ω x).ofLp i)
        (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
      MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
        integrable_dotProduct_outwardNormal_coord hΩ (hu_cont i) i
    refine hSum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmul :
        (normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (q x) =
        ∑ i : Fin d, (TauCeti.PDE.domainOutwardUnitNormal Ω x).ofLp i • ((A i x).mulVec (q x)) := by
      ext j
      simp only [normalFluxMatrix_def, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    dsimp only
    rw [hmul, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, mul_comm]
  have hibp := flux_div_ibp hΩ hAq_cont hAq_c1 hWp_cont hWp_c1 hAq hWp hInt1_coord hInt2_coord
  have hBdySub :
      (∫ x, dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
              (q x) -
            F_dag x)
          ((W x).mulVec (p x)) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
      (∫ x, dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (q x))
          ((W x).mulVec (p x)) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) -
        ∫ x, dotProduct (F_dag x) ((W x).mulVec (p x))
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    have hEq : (fun x ↦ dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (q x) -
          F_dag x)
        ((W x).mulVec (p x))) =
        fun x ↦ dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (q x))
          ((W x).mulVec (p x)) -
        dotProduct (F_dag x) ((W x).mulVec (p x)) := by
      ext x; exact sub_dotProduct _ _ _
    rw [hEq]
    exact MeasureTheory.integral_sub hFlux hDag
  rw [dgWeakForm, dgStrongForm, MeasureTheory.integral_sub hQt hInt2,
    MeasureTheory.integral_add hQt hInt1, hBdySub, hibp]
  ring

/-- General-domain (`Ω ⊆ ℝ^d`) cost functional (Eq. (4)). -/
@[expose] noncomputable def costFunctional {d n mOut : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ)
    (jGamma : (Fin mOut → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin mOut) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω, jOmega (q x t)) +
    (∫ t in (0 : ℝ)..T, ∫ x, jGamma ((C x).mulVec (q x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) +
    ∫ x in Ω, jT (q x T)

/-- Linearization of `costFunctional` (Eq. (5)) in direction `qTilde`. -/
@[expose] noncomputable def costFunctionalLinearization {d n mOut : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ)
    (jPrimeGamma : (Fin mOut → ℝ) → Fin mOut → ℝ)
    (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin mOut) (Fin n) ℝ)
    (q qTilde : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) +
    (∫ t in (0 : ℝ)..T, ∫ x,
      dotProduct (jPrimeGamma ((C x).mulVec (q x t))) ((C x).mulVec (qTilde x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) +
    ∫ x in Ω, dotProduct (jPrimeT (q x T)) (qTilde x T)

/-- General-domain (`Ω ⊆ ℝ^d`) continuous hyperbolic Lagrangian (Eq. (8)). -/
@[expose] noncomputable def continuousLagrangian {d n mOut : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ)
    (jGamma : (Fin mOut → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin mOut) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (q qt divFq f p : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ) : ℝ :=
  costFunctional Ω T jOmega jGamma jT C q +
    ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))

/-- General-domain (`Ω ⊆ ℝ^d`) state variation `L_q(c, q, p)(qTilde)` of `continuousLagrangian`. -/
@[expose] noncomputable def continuousLagrangianVariation {d n mOut : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ)
    (jPrimeGamma : (Fin mOut → ℝ) → Fin mOut → ℝ)
    (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (C : EuclideanSpace ℝ (Fin d) → Matrix (Fin mOut) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (q qTilde qTildeT divFqTilde p : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ) : ℝ :=
  costFunctionalLinearization Ω T jPrimeOmega jPrimeGamma jPrimeT C q qTilde +
    ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      dotProduct (qTildeT x t + divFqTilde x t) ((W x).mulVec (p x t))

/-- General-domain (`Ω ⊆ ℝ^d`) parameter derivative `L_c(c, q, p)(cTilde)` (Eq. (11a)). -/
@[expose] noncomputable def continuousLagrangianParamDeriv {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (divFcq p : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (divFcq x t) ((W x).mulVec (p x t))

/-- Concrete general-domain parameter-variation theorem (Eq. (11a)): differentiating
`continuousLagrangian` along a parameter perturbation `s ↦ divFq + s • divFcq` yields
`continuousLagrangianParamDeriv`. -/
theorem hasDerivAt_continuousLagrangian_param {d n mOut : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {jOmega : (Fin n → ℝ) → ℝ}
    {jGamma : (Fin mOut → ℝ) → ℝ}
    {jT : (Fin n → ℝ) → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin mOut) (Fin n) ℝ}
    {W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {q qt divFq divFcq f p : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ}
    (hRes_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) Ω)
    (hAc_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (divFcq x t) ((W x).mulVec (p x t))) Ω)
    (hRes_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T)
    (hAc_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (divFcq x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ continuousLagrangian Ω T jOmega jGamma jT C W
        q qt (fun x t ↦ divFq x t + s • divFcq x t) f p)
      (continuousLagrangianParamDeriv Ω T W divFcq p) 0 := by
  have hAff : (fun s : ℝ ↦ continuousLagrangian Ω T jOmega jGamma jT C W
        q qt (fun x t ↦ divFq x t + s • divFcq x t) f p) =
      fun s : ℝ ↦ continuousLagrangian Ω T jOmega jGamma jT C W
        q qt divFq f p + s * continuousLagrangianParamDeriv Ω T W divFcq p := by
    ext s
    simp only [continuousLagrangian, continuousLagrangianParamDeriv]
    have hInner : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        (∫ x in Ω, dotProduct (qt x t + (divFq x t + s • divFcq x t) - f x t)
          ((W x).mulVec (p x t))) =
        (∫ x in Ω, dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) +
          s * (∫ x in Ω, dotProduct (divFcq x t) ((W x).mulVec (p x t))) := fun t ht ↦ by
      have hPt : ∀ x, dotProduct (qt x t + (divFq x t + s • divFcq x t) - f x t)
          ((W x).mulVec (p x t)) =
          dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t)) +
            s * dotProduct (divFcq x t) ((W x).mulVec (p x t)) := fun x ↦ by
        have hVec : qt x t + (divFq x t + s • divFcq x t) - f x t =
            (qt x t + divFq x t - f x t) + s • divFcq x t := by abel
        rw [hVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp_rw [hPt]
      rw [MeasureTheory.integral_add (hRes_intx t ht) ((hAc_intx t ht).const_mul s),
        MeasureTheory.integral_const_mul]
    rw [intervalIntegral.integral_congr hInner,
      intervalIntegral.integral_add hRes_outer (hAc_outer.const_mul s),
      intervalIntegral.integral_const_mul]; ring
  rw [hAff]
  simpa using (hasDerivAt_const (0 : ℝ)
      (continuousLagrangian Ω T jOmega jGamma jT C W q qt divFq f p)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (continuousLagrangianParamDeriv Ω T W divFcq p))

/-- General-domain (`d ≥ 2`) continuous hyperbolic Lagrangian variation identity (Eqs. (8)–(10) on
any bounded `C^{k,γ}` domain `Ω ⊆ ℝ^d`): integrating by parts in time and in space via
`flux_div_ibp` decomposes `continuousLagrangianVariation` into the interior adjoint PDE residual
(`W p_t + F* ∇(W p) - j'_Ω(q)`), the final-time residual (`W p(·, T) + j'_T(q(·, T))`), and the
boundary residual along `∂Ω` with intrinsic outward unit normal `domainOutwardUnitNormal Ω`. -/
theorem continuous_lagrangian_variation_domain_eq {d k n mOut : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω)
    {T : ℝ} (hT : 0 ≤ T)
    {jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ}
    {jPrimeGamma : (Fin mOut → ℝ) → Fin mOut → ℝ}
    {jPrimeT : (Fin n → ℝ) → Fin n → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin mOut) (Fin n) ℝ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {q qTilde qTildeT p p_t : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ}
    {AqTilde' : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {Wp' : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    (hW : ∀ x ∈ Ω, (W x).IsSymm)
    (hq0 : ∀ x ∈ Ω, qTilde x 0 = 0)
    (hqTildeT : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ j : Fin n,
      HasDerivAt (fun s ↦ qTilde x s j) (qTildeT x t j) t)
    (hpt : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ j : Fin n,
      HasDerivAt (fun s ↦ p x s j) (p_t x t j) t)
    (hqTildeT_intt : ∀ x ∈ Ω, ∀ j : Fin n,
      IntervalIntegrable (fun t ↦ qTildeT x t j) MeasureTheory.volume 0 T)
    (hpt_intt : ∀ x ∈ Ω, ∀ j : Fin n,
      IntervalIntegrable (fun t ↦ p_t x t j) MeasureTheory.volume 0 T)
    (hAq_cont : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d,
      ContinuousOn (fun y ↦ (A i y).mulVec (qTilde y t)) (closure Ω))
    (hAq_c1 : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d,
      ContDiffOn ℝ 1 (fun y ↦ (A i y).mulVec (qTilde y t)) Ω)
    (hWp_cont : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ContinuousOn (fun y ↦ (W y).mulVec (p y t)) (closure Ω))
    (hWp_c1 : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ContDiffOn ℝ 1 (fun y ↦ (W y).mulVec (p y t)) Ω)
    (hAq : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Ω, ∀ i : Fin d,
      HasFDerivAt (fun y ↦ (A i y).mulVec (qTilde y t)) (AqTilde' t i x) x)
    (hWp : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Ω,
      HasFDerivAt (fun y ↦ (W y).mulVec (p y t)) (Wp' t x) x)
    (hQt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTildeT x t) ((W x).mulVec (p x t))) Ω)
    (hInt1_coord : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct (AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t))) Ω)
    (hInt2_coord : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) Ω)
    (hJOmega_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (jPrimeOmega (q x t)) (qTilde x t)) Ω)
    (hPt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) Ω)
    (hQt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Ioc (0 : ℝ) T ×ˢ Ω))
    (hPt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (Set.Ioc (0 : ℝ) T ×ˢ Ω))
    (hDiv_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t)))
      MeasureTheory.volume 0 T)
    (hAdj_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      ∑ i : Fin d, dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1)))
      MeasureTheory.volume 0 T)
    (hJOmega_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume 0 T)
    (hJT_intx : IntegrableOn (fun x ↦ dotProduct (jPrimeT (q x T)) (qTilde x T)) Ω)
    (hWT_intx : IntegrableOn (fun x ↦ dotProduct (qTilde x T) ((W x).mulVec (p x T))) Ω)
    (hGamma_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, Integrable
      (fun x ↦ dotProduct (jPrimeGamma ((C x).mulVec (q x t))) ((C x).mulVec (qTilde x t)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hFlux_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, Integrable
      (fun x ↦ dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (qTilde x t))
        ((W x).mulVec (p x t)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hGamma_outer : IntervalIntegrable (fun t ↦ ∫ x,
      dotProduct (jPrimeGamma ((C x).mulVec (q x t))) ((C x).mulVec (qTilde x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 T)
    (hFlux_outer : IntervalIntegrable (fun t ↦ ∫ x, dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (qTilde x t))
        ((W x).mulVec (p x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 T) :
    continuousLagrangianVariation Ω T jPrimeOmega jPrimeGamma jPrimeT C W q qTilde qTildeT
        (fun x t ↦ ∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1)) p =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        dotProduct (jPrimeOmega (q x t) -
          ((W x).mulVec (p_t x t) +
            ∑ i : Fin d, (A i x)ᵀ.mulVec (Wp' t x (EuclideanSpace.single i 1)))) (qTilde x t)) +
      (∫ x in Ω, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) +
      (∫ t in (0 : ℝ)..T, ∫ x,
        dotProduct (jPrimeGamma ((C x).mulVec (q x t))) ((C x).mulVec (qTilde x t)) +
        dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (qTilde x t))
          ((W x).mulVec (p x t))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) := by
  have hDiv_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1))
        ((W x).mulVec (p x t))) Ω := fun t ht ↦ by
    have hEq : (fun x ↦ dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1))
        ((W x).mulVec (p x t))) =
        fun x ↦ ∑ i : Fin d,
          dotProduct (AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t)) := by
      ext x; exact sum_dotProduct _ _ _
    rw [hEq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hInt1_coord t ht i
  have hAdj_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ ∑ i : Fin d,
        dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) Ω :=
    fun t ht ↦ MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hInt2_coord t ht i
  have hQt_prod : Integrable (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t)))
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict Ω)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hPt_prod : Integrable (Function.uncurry fun t x ↦
      dotProduct (p_t x t) ((W x).mulVec (qTilde x t)))
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict Ω)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hQt_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hQt_prod.integral_prod_left
  have hPt_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) volume 0 T := by
    have hEq : (fun t ↦ ∫ x in Ω, dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) =
        (fun t ↦ ∫ x in Ω, dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) := by
      ext t; exact MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet
        fun x hx ↦ (hW x hx).dotProduct_mulVec_comm
    rw [← hEq, intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hPt_prod.integral_prod_left
  have hSplit :
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        dotProduct (qTildeT x t + ∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1))
          ((W x).mulVec (p x t))) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) +
        (∫ t in (0 : ℝ)..T, ∫ x in Ω,
          dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1))
            ((W x).mulVec (p x t))) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦
        (∫ x in Ω, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) +
        (∫ x in Ω, dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1))
          ((W x).mulVec (p x t)))) (fun t ht ↦ by
      simp_rw [add_dotProduct]
      exact MeasureTheory.integral_add (hQt_intx t ht) (hDiv_intx t ht)),
      intervalIntegral.integral_add hQt_outer hDiv_outer]
  have hTimeIBP :
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
      (∫ x in Ω, dotProduct (qTilde x T) ((W x).mulVec (p x T))) -
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) := by
    have hSwap1 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T, dotProduct (qTildeT x t) ((W x).mulVec (p x t)) := by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact MeasureTheory.integral_integral_swap hQt_prod
    have hSwap2 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) =
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (qTilde x t) ((W x).mulVec (p_t x t)) := by
      simp_rw [intervalIntegral.integral_of_le hT]
      rw [← MeasureTheory.integral_integral_swap hPt_prod]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      exact MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet
        fun x hx ↦ (hW x hx).dotProduct_mulVec_comm
    have hPtRight : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T,
        dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) Ω := by
      simp_rw [intervalIntegral.integral_of_le hT]
      exact hPt_prod.integral_prod_right
    rw [hSwap1]
    have hCongr : (∫ x in Ω, ∫ t in (0 : ℝ)..T, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
        ∫ x in Ω, (dotProduct (qTilde x T) ((W x).mulVec (p x T)) -
          ∫ t in (0 : ℝ)..T, dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) :=
      MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
        have hibp := intervalIntegral_dotProduct_mulVec_ibp (hW x hx) (hqTildeT x hx) (hpt x hx)
          (hqTildeT_intt x hx) (hpt_intt x hx)
        rw [hq0 x hx, zero_dotProduct, sub_zero] at hibp; exact hibp
    rw [hCongr, MeasureTheory.integral_sub hWT_intx hPtRight, hSwap2]
  have hSpaceIBP :
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1))
          ((W x).mulVec (p x t))) =
      (∫ t in (0 : ℝ)..T, ∫ x, dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (qTilde x t))
          ((W x).mulVec (p x t))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) -
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, ∑ i : Fin d,
        dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) := by
    rw [intervalIntegral.integral_congr (fun t ht ↦
      flux_div_ibp hΩ (hAq_cont t ht) (hAq_c1 t ht) (hWp_cont t ht) (hWp_c1 t ht)
        (hAq t ht) (hWp t ht) (hInt1_coord t ht) (hInt2_coord t ht)),
      intervalIntegral.integral_sub hFlux_outer hAdj_outer]
  have hVolCombine :
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) -
        ((∫ t in (0 : ℝ)..T, ∫ x in Ω, dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) +
          (∫ t in (0 : ℝ)..T, ∫ x in Ω, ∑ i : Fin d,
            dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1)))) =
      ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        dotProduct (jPrimeOmega (q x t) -
          ((W x).mulVec (p_t x t) +
            ∑ i : Fin d, (A i x)ᵀ.mulVec (Wp' t x (EuclideanSpace.single i 1)))) (qTilde x t) := by
    rw [← intervalIntegral.integral_add hPt_outer hAdj_outer,
      ← intervalIntegral.integral_sub hJOmega_outer (hPt_outer.add hAdj_outer)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hSumInt : IntegrableOn (fun x ↦
        dotProduct (qTilde x t) ((W x).mulVec (p_t x t)) +
        ∑ i : Fin d, dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1)))
        Ω := (hPt_intx t ht).add (hAdj_intx t ht)
    rw [← MeasureTheory.integral_add (hPt_intx t ht) (hAdj_intx t ht),
      ← MeasureTheory.integral_sub (hJOmega_intx t ht) hSumInt]
    refine MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    have hAdjSum : (∑ i : Fin d,
        dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) =
        dotProduct (∑ i : Fin d, (A i x)ᵀ.mulVec (Wp' t x (EuclideanSpace.single i 1)))
          (qTilde x t) := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_comm ((A i x).mulVec (qTilde x t)), Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [sub_dotProduct, add_dotProduct, dotProduct_comm ((W x).mulVec (p_t x t)), hAdjSum]
  have hEndCombine :
      (∫ x in Ω, dotProduct (jPrimeT (q x T)) (qTilde x T)) +
        (∫ x in Ω, dotProduct (qTilde x T) ((W x).mulVec (p x T))) =
      ∫ x in Ω, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T) := by
    rw [← MeasureTheory.integral_add hJT_intx hWT_intx]
    exact MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by
      rw [add_dotProduct, dotProduct_comm ((W x).mulVec (p x T))]
  have hBdyCombine :
      (∫ t in (0 : ℝ)..T, ∫ x,
        dotProduct (jPrimeGamma ((C x).mulVec (q x t))) ((C x).mulVec (qTilde x t))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) +
      (∫ t in (0 : ℝ)..T, ∫ x, dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (qTilde x t))
          ((W x).mulVec (p x t))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
      ∫ t in (0 : ℝ)..T, ∫ x,
        dotProduct (jPrimeGamma ((C x).mulVec (q x t))) ((C x).mulVec (qTilde x t)) +
        dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (qTilde x t))
          ((W x).mulVec (p x t))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    rw [← intervalIntegral.integral_add hGamma_outer hFlux_outer]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    exact (MeasureTheory.integral_add (hGamma_intx t ht) (hFlux_intx t ht)).symm
  rw [continuousLagrangianVariation, costFunctionalLinearization, hSplit, hTimeIBP, hSpaceIBP]
  linarith [hVolCombine, hEndCombine, hBdyCombine]

/-- General-domain (`d ≥ 2`) continuous Lagrangian variation identity under outflow-positive
characteristic boundary decompositions along `∂Ω` (Eq. (9)), assuming homogeneous inflow
variations `B(x) *ᵥ qTilde(x, t) = 0` on `∂Ω`. -/
theorem continuous_lagrangian_variation_domain_eq_of_outflowPos {d k n mOut : ℕ} {γ : ℝ}
    {ιIn ιZero : EuclideanSpace ℝ (Fin d) → Type*}
    [∀ x, Fintype (ιIn x)] [∀ x, Fintype (ιZero x)]
    [∀ x, DecidableEq (ιIn x)] [∀ x, DecidableEq (ιZero x)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω)
    {T : ℝ} (hT : 0 ≤ T)
    {jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ}
    {jPrimeGamma : (Fin mOut → ℝ) → Fin mOut → ℝ}
    {jPrimeT : (Fin n → ℝ) → Fin n → ℝ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {q qTilde qTildeT p p_t : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ}
    {AqTilde' : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {Wp' : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {L : ∀ x, Matrix (ιIn x ⊕ ιZero x ⊕ Fin mOut) (Fin n) ℝ}
    {Linv : ∀ x, Matrix (Fin n) (ιIn x ⊕ ιZero x ⊕ Fin mOut) ℝ}
    {lamIn : ∀ x, ιIn x → ℝ}
    {lamOut : EuclideanSpace ℝ (Fin d) → Fin mOut → ℝ}
    (hW : ∀ x ∈ Ω, (W x).IsSymm)
    (hq0 : ∀ x ∈ Ω, qTilde x 0 = 0)
    (hqTildeT : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ j : Fin n,
      HasDerivAt (fun s ↦ qTilde x s j) (qTildeT x t j) t)
    (hpt : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ j : Fin n,
      HasDerivAt (fun s ↦ p x s j) (p_t x t j) t)
    (hqTildeT_intt : ∀ x ∈ Ω, ∀ j : Fin n,
      IntervalIntegrable (fun t ↦ qTildeT x t j) MeasureTheory.volume 0 T)
    (hpt_intt : ∀ x ∈ Ω, ∀ j : Fin n,
      IntervalIntegrable (fun t ↦ p_t x t j) MeasureTheory.volume 0 T)
    (hAq_cont : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d,
      ContinuousOn (fun y ↦ (A i y).mulVec (qTilde y t)) (closure Ω))
    (hAq_c1 : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d,
      ContDiffOn ℝ 1 (fun y ↦ (A i y).mulVec (qTilde y t)) Ω)
    (hWp_cont : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ContinuousOn (fun y ↦ (W y).mulVec (p y t)) (closure Ω))
    (hWp_c1 : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ContDiffOn ℝ 1 (fun y ↦ (W y).mulVec (p y t)) Ω)
    (hAq : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Ω, ∀ i : Fin d,
      HasFDerivAt (fun y ↦ (A i y).mulVec (qTilde y t)) (AqTilde' t i x) x)
    (hWp : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Ω,
      HasFDerivAt (fun y ↦ (W y).mulVec (p y t)) (Wp' t x) x)
    (hQt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTildeT x t) ((W x).mulVec (p x t))) Ω)
    (hInt1_coord : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct (AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t))) Ω)
    (hInt2_coord : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) Ω)
    (hJOmega_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (jPrimeOmega (q x t)) (qTilde x t)) Ω)
    (hPt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) Ω)
    (hQt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Ioc (0 : ℝ) T ×ˢ Ω))
    (hPt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (Set.Ioc (0 : ℝ) T ×ˢ Ω))
    (hDiv_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t)))
      MeasureTheory.volume 0 T)
    (hAdj_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      ∑ i : Fin d, dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1)))
      MeasureTheory.volume 0 T)
    (hJOmega_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume 0 T)
    (hJT_intx : IntegrableOn (fun x ↦ dotProduct (jPrimeT (q x T)) (qTilde x T)) Ω)
    (hWT_intx : IntegrableOn (fun x ↦ dotProduct (qTilde x T) ((W x).mulVec (p x T))) Ω)
    (hGamma_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, Integrable
      (fun x ↦ dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hFlux_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, Integrable
      (fun x ↦ dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (qTilde x t))
        ((W x).mulVec (p x t)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hGamma_outer : IntervalIntegrable (fun t ↦ ∫ x,
      dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 T)
    (hFlux_outer : IntervalIntegrable (fun t ↦ ∫ x, dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (qTilde x t))
        ((W x).mulVec (p x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 T)
    (hDecomp : ∀ x ∈ frontier Ω,
      normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x) =
        Linv x * Matrix.diagonal (charEigenvalues (lamIn x) (lamOut x)) * L x)
    (hB_zero : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ frontier Ω,
      (inflowBlock (L x)).mulVec (qTilde x t) = 0) :
    continuousLagrangianVariation Ω T jPrimeOmega jPrimeGamma jPrimeT
        (fun x ↦ outflowBlock (L x)) W q qTilde qTildeT
        (fun x t ↦ ∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1)) p =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        dotProduct (jPrimeOmega (q x t) -
          ((W x).mulVec (p_t x t) +
            ∑ i : Fin d, (A i x)ᵀ.mulVec (Wp' t x (EuclideanSpace.single i 1)))) (qTilde x t)) +
      (∫ x in Ω, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) +
      (∫ t in (0 : ℝ)..T, ∫ x,
        dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)) +
            (outflowAdjointBlockOutflowPos (Linv x) (lamOut x)).mulVec
              ((W x).mulVec (p x t)))
          ((outflowBlock (L x)).mulVec (qTilde x t))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) := by
  rw [continuous_lagrangian_variation_domain_eq hΩ hT hW hq0 hqTildeT hpt hqTildeT_intt hpt_intt
    hAq_cont hAq_c1 hWp_cont hWp_c1 hAq hWp hQt_intx hInt1_coord hInt2_coord hJOmega_intx
    hPt_intx hQt_fubini hPt_fubini hDiv_outer hAdj_outer hJOmega_outer hJT_intx hWT_intx
    hGamma_intx hFlux_intx hGamma_outer hFlux_outer]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hae : ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω),
      dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
          ((outflowBlock (L x)).mulVec (qTilde x t)) +
        dotProduct
          ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
            (qTilde x t))
          ((W x).mulVec (p x t)) =
      dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)) +
          (outflowAdjointBlockOutflowPos (Linv x) (lamOut x)).mulVec ((W x).mulVec (p x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t)) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    refine ae_restrict_of_forall_mem measurableSet_frontier fun x hx ↦ ?_
    rw [boundary_inner_decomp_outflowPos (hDecomp x hx), hB_zero t ht x hx, zero_dotProduct,
      sub_zero, add_dotProduct, dotProduct_comm ((outflowBlock (L x)).mulVec (qTilde x t))]
  exact MeasureTheory.integral_congr_ae hae

/-- General-domain (`d ≥ 2`) continuous hyperbolic adjoint stationarity theorem (Eqs. (10a)–(10c)
on any bounded `C^{k,γ}` domain `Ω ⊆ ℝ^d`): when `p` satisfies the continuous adjoint PDE on `Ω`,
final-time condition at `T`, and outflow-positive characteristic boundary conditions along `∂Ω`, the
Lagrangian variation `continuousLagrangianVariation` vanishes for every admissible variation
`qTilde`. -/
theorem continuous_lagrangian_variation_domain_eq_zero_of_adjoint {d k n mOut : ℕ} {γ : ℝ}
    {ιIn ιZero : EuclideanSpace ℝ (Fin d) → Type*}
    [∀ x, Fintype (ιIn x)] [∀ x, Fintype (ιZero x)]
    [∀ x, DecidableEq (ιIn x)] [∀ x, DecidableEq (ιZero x)]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain k γ Ω)
    {T : ℝ} (hT : 0 ≤ T)
    {jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ}
    {jPrimeGamma : (Fin mOut → ℝ) → Fin mOut → ℝ}
    {jPrimeT : (Fin n → ℝ) → Fin n → ℝ}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {W : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ}
    {q qTilde qTildeT p p_t : EuclideanSpace ℝ (Fin d) → ℝ → Fin n → ℝ}
    {AqTilde' : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {Wp' : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin n → ℝ))}
    {L : ∀ x, Matrix (ιIn x ⊕ ιZero x ⊕ Fin mOut) (Fin n) ℝ}
    {Linv : ∀ x, Matrix (Fin n) (ιIn x ⊕ ιZero x ⊕ Fin mOut) ℝ}
    {lamIn : ∀ x, ιIn x → ℝ}
    {lamOut : EuclideanSpace ℝ (Fin d) → Fin mOut → ℝ}
    (hW : ∀ x ∈ Ω, (W x).IsSymm)
    (hq0 : ∀ x ∈ Ω, qTilde x 0 = 0)
    (hqTildeT : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ j : Fin n,
      HasDerivAt (fun s ↦ qTilde x s j) (qTildeT x t j) t)
    (hpt : ∀ x ∈ Ω, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ j : Fin n,
      HasDerivAt (fun s ↦ p x s j) (p_t x t j) t)
    (hqTildeT_intt : ∀ x ∈ Ω, ∀ j : Fin n,
      IntervalIntegrable (fun t ↦ qTildeT x t j) MeasureTheory.volume 0 T)
    (hpt_intt : ∀ x ∈ Ω, ∀ j : Fin n,
      IntervalIntegrable (fun t ↦ p_t x t j) MeasureTheory.volume 0 T)
    (hAq_cont : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d,
      ContinuousOn (fun y ↦ (A i y).mulVec (qTilde y t)) (closure Ω))
    (hAq_c1 : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d,
      ContDiffOn ℝ 1 (fun y ↦ (A i y).mulVec (qTilde y t)) Ω)
    (hWp_cont : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ContinuousOn (fun y ↦ (W y).mulVec (p y t)) (closure Ω))
    (hWp_c1 : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      ContDiffOn ℝ 1 (fun y ↦ (W y).mulVec (p y t)) Ω)
    (hAq : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Ω, ∀ i : Fin d,
      HasFDerivAt (fun y ↦ (A i y).mulVec (qTilde y t)) (AqTilde' t i x) x)
    (hWp : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Ω,
      HasFDerivAt (fun y ↦ (W y).mulVec (p y t)) (Wp' t x) x)
    (hQt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTildeT x t) ((W x).mulVec (p x t))) Ω)
    (hInt1_coord : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct (AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t))) Ω)
    (hInt2_coord : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin d, IntegrableOn
      (fun x ↦ dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) Ω)
    (hJOmega_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (jPrimeOmega (q x t)) (qTilde x t)) Ω)
    (hPt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntegrableOn
      (fun x ↦ dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) Ω)
    (hQt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Ioc (0 : ℝ) T ×ˢ Ω))
    (hPt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (Set.Ioc (0 : ℝ) T ×ˢ Ω))
    (hDiv_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t)))
      MeasureTheory.volume 0 T)
    (hAdj_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      ∑ i : Fin d, dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1)))
      MeasureTheory.volume 0 T)
    (hJOmega_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume 0 T)
    (hJT_intx : IntegrableOn (fun x ↦ dotProduct (jPrimeT (q x T)) (qTilde x T)) Ω)
    (hWT_intx : IntegrableOn (fun x ↦ dotProduct (qTilde x T) ((W x).mulVec (p x T))) Ω)
    (hGamma_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, Integrable
      (fun x ↦ dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hFlux_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, Integrable
      (fun x ↦ dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (qTilde x t))
        ((W x).mulVec (p x t)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hGamma_outer : IntervalIntegrable (fun t ↦ ∫ x,
      dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 T)
    (hFlux_outer : IntervalIntegrable (fun t ↦ ∫ x, dotProduct
        ((normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec
          (qTilde x t))
        ((W x).mulVec (p x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 T)
    (hDecomp : ∀ x ∈ frontier Ω,
      normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x) =
        Linv x * Matrix.diagonal (charEigenvalues (lamIn x) (lamOut x)) * L x)
    (hB_zero : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ frontier Ω,
      (inflowBlock (L x)).mulVec (qTilde x t) = 0)
    (hAdjPDE : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Ω,
      (W x).mulVec (p_t x t) + ∑ i : Fin d, (A i x)ᵀ.mulVec (Wp' t x (EuclideanSpace.single i 1)) =
        jPrimeOmega (q x t))
    (hAdjBdy : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ frontier Ω,
      (outflowAdjointBlockOutflowPos (Linv x) (lamOut x)).mulVec ((W x).mulVec (p x t)) =
        -jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
    (hAdjEnd : ∀ x ∈ Ω, (W x).mulVec (p x T) = -jPrimeT (q x T)) :
    continuousLagrangianVariation Ω T jPrimeOmega jPrimeGamma jPrimeT
        (fun x ↦ outflowBlock (L x)) W q qTilde qTildeT
        (fun x t ↦ ∑ i : Fin d, AqTilde' t i x (EuclideanSpace.single i 1)) p = 0 := by
  rw [continuous_lagrangian_variation_domain_eq_of_outflowPos hΩ hT hW hq0 hqTildeT hpt
    hqTildeT_intt hpt_intt hAq_cont hAq_c1 hWp_cont hWp_c1 hAq hWp hQt_intx hInt1_coord
    hInt2_coord hJOmega_intx hPt_intx hQt_fubini hPt_fubini hDiv_outer hAdj_outer hJOmega_outer
    hJT_intx hWT_intx hGamma_intx hFlux_intx hGamma_outer hFlux_outer hDecomp hB_zero]
  have h1 : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      dotProduct (jPrimeOmega (q x t) -
        ((W x).mulVec (p_t x t) +
          ∑ i : Fin d, (A i x)ᵀ.mulVec (Wp' t x (EuclideanSpace.single i 1)))) (qTilde x t)) = 0 :=
    domainIntervalIntegral_eq_zero_of_eqOn fun t ht ↦ by
      rw [MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet (g := fun _ ↦ (0 : ℝ))
          fun x hx ↦ by rw [hAdjPDE t ht x hx, sub_self, zero_dotProduct],
        MeasureTheory.integral_zero]
  have h2 : (∫ x in Ω, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet (g := fun _ ↦ (0 : ℝ))
      fun x hx ↦ by rw [hAdjEnd x hx, add_neg_cancel, zero_dotProduct], MeasureTheory.integral_zero]
  have h3 : (∫ t in (0 : ℝ)..T, ∫ x,
      dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)) +
          (outflowAdjointBlockOutflowPos (Linv x) (lamOut x)).mulVec ((W x).mulVec (p x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) = 0 :=
    domainIntervalIntegral_eq_zero_of_eqOn fun t ht ↦ by
      have hae : (fun x ↦
          dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)) +
              (outflowAdjointBlockOutflowPos (Linv x) (lamOut x)).mulVec ((W x).mulVec (p x t)))
            ((outflowBlock (L x)).mulVec (qTilde x t))) =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω]
          fun _ ↦ (0 : ℝ) := by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        refine ae_restrict_of_forall_mem measurableSet_frontier fun x hx ↦ ?_
        dsimp only
        rw [hAdjBdy t ht x hx, add_neg_cancel, zero_dotProduct]
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
  rw [h1, h2, h3]; ring

end GeneralDomain

section DiskWitnesses

private lemma disk_unit_ball_isBoundedCkHolderDomain :
    TauCeti.PDE.IsBoundedCkHolderDomain 1 0
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0)
    le_rfl le_rfl le_rfl zero_le_one zero_lt_one 0

private lemma contDiff_euc_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma continuous_euc_coord {d : ℕ} (i : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (contDiff_euc_coord i).continuous

private lemma disk_symm_orth_decomp (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ,
      Matrix.of (fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then a else b) else (if c = 0 then b else -a)) =
        Lᵀ * Matrix.diagonal
          (charEigenvalues (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ 1)) * L := by
  by_cases ha : 0 ≤ a
  · let r : ℝ := Real.sqrt (2 * (1 + a))
    have h1a : 0 < 1 + a := by linarith
    have hr2 : r ^ 2 = 2 * (1 + a) := Real.sq_sqrt (by linarith)
    have hr2' : r * r = 2 * (1 + a) := by simpa [sq] using hr2
    have hr0 : r ≠ 0 := by
      intro hr
      rw [hr] at hr2
      linarith
    let L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun row col ↦ match row with
        | Sum.inl _ => if col = 0 then -b / r else (1 + a) / r
        | Sum.inr (Sum.inl e) => e.elim0
        | Sum.inr (Sum.inr _) => if col = 0 then (1 + a) / r else b / r
    refine ⟨L, ?_⟩
    ext row col
    fin_cases row <;> fin_cases col <;> dsimp <;>
      simp [Matrix.mul_apply, L, Fintype.sum_sum_type] <;>
      field_simp [hr0] <;> rw [hr2] <;> ring_nf <;> linarith [hab]
  · let r : ℝ := Real.sqrt (2 * (1 - a))
    have h1a : 0 < 1 - a := by linarith
    have hr2 : r ^ 2 = 2 * (1 - a) := Real.sq_sqrt (by linarith)
    have hr2' : r * r = 2 * (1 - a) := by simpa [sq] using hr2
    have hr0 : r ≠ 0 := by
      intro hr
      rw [hr] at hr2
      linarith
    let L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun row col ↦ match row with
        | Sum.inl _ => if col = 0 then -(1 - a) / r else b / r
        | Sum.inr (Sum.inl e) => e.elim0
        | Sum.inr (Sum.inr _) => if col = 0 then b / r else (1 - a) / r
    refine ⟨L, ?_⟩
    ext row col
    fin_cases row <;> fin_cases col <;> dsimp <;>
      simp [Matrix.mul_apply, L, Fintype.sum_sum_type] <;>
      field_simp [hr0] <;> rw [hr2] <;> ring_nf <;> linarith [hab]

/-- Concrete non-box 2D witness for `dgWeakForm_eq_dgStrongForm` on the open unit disk
`Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` with `n = 1`, `A₀ = [[2]]`, `A₁ = [[3]]`,
`W = [[1]]`, `q(x) = x₀ + x₁`, `p(x) = x₀ + 2 x₁`, and nonzero numerical flux `F_dag = 2`. -/
theorem witness_dgWeakForm_eq_dgStrongForm_disk :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun i _ ↦
      if i = 0 then Matrix.of fun _ _ ↦ 2 else Matrix.of fun _ _ ↦ 3
    let W : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun x _ ↦ x 0 + x 1
    let qt : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun x _ ↦ x 0 + 2 * x 1
    let Aq' : Fin 2 → EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℝ)) :=
      fun i _ ↦ ContinuousLinearMap.pi fun _ ↦ (if i = 0 then (2 : ℝ) else 3) • (p0 + p1)
    let Wp' : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℝ)) :=
      fun _ ↦ ContinuousLinearMap.pi fun _ ↦ p0 + (2 : ℝ) • p1
    let F_dag : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 2
    dgWeakForm Ω A W q qt p Wp' F_dag = dgStrongForm Ω A W q qt p Aq' F_dag := by
  intro Ω p0 p1 A W q qt p Aq' Wp' F_dag
  have hΩ := disk_unit_ball_isBoundedCkHolderDomain
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  have hAq_cd : ∀ i : Fin 2,
      ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (A i y).mulVec (q y)) :=
    fun i ↦ contDiff_pi.mpr fun j ↦ by
      fin_cases j
      fin_cases i
      · simpa [A, Matrix.mulVec, dotProduct, q] using
          ((contDiff_euc_coord (d := 2) 0).add (contDiff_euc_coord (d := 2) 1)).const_smul (2 : ℝ)
      · simpa [A, Matrix.mulVec, dotProduct, q] using
          ((contDiff_euc_coord (d := 2) 0).add (contDiff_euc_coord (d := 2) 1)).const_smul (3 : ℝ)
  have hWp_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (W y).mulVec (p y)) :=
    contDiff_pi.mpr fun j ↦ by
      fin_cases j
      simpa [W, Matrix.mulVec, dotProduct, p] using
        (contDiff_euc_coord (d := 2) 0).add ((contDiff_euc_coord (d := 2) 1).const_smul (2 : ℝ))
  have hAq_has : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
      HasFDerivAt (fun y ↦ (A i y).mulVec (q y)) (Aq' i x) x := fun x i ↦ by
    rw [hasFDerivAt_pi]
    intro j; fin_cases j; fin_cases i
    · have h0 := p0.hasFDerivAt (x := x)
      have h1 := p1.hasFDerivAt (x := x)
      simpa [A, Matrix.mulVec, dotProduct, q, Aq', p0, p1] using (h0.fun_add h1).const_mul 2
    · have h0 := p0.hasFDerivAt (x := x)
      have h1 := p1.hasFDerivAt (x := x)
      simpa [A, Matrix.mulVec, dotProduct, q, Aq', p0, p1] using (h0.fun_add h1).const_mul 3
  have hWp_has : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y ↦ (W y).mulVec (p y)) (Wp' x) x := fun x ↦ by
    rw [hasFDerivAt_pi]
    intro j; fin_cases j
    have h0 := p0.hasFDerivAt (x := x)
    have h1 := p1.hasFDerivAt (x := x)
    simpa [W, Matrix.mulVec, dotProduct, p, Wp', p0, p1] using h0.fun_add (h1.const_mul 2)
  have hK := hΩ.isBounded.isCompact_closure
  have hQt : IntegrableOn (fun x ↦ dotProduct (qt x) ((W x).mulVec (p x))) Ω := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (qt x) ((W x).mulVec (p x))) := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (qt x) ((W x).mulVec (p x))) = fun x ↦ x 0 + 2 * x 1 := by
        ext x; simp [dotProduct, qt, W, Matrix.one_mulVec, p]
      rw [hfun]
      exact (continuous_euc_coord (d := 2) 0).add
        (continuous_const.mul (continuous_euc_coord (d := 2) 1))
    exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hInt1 : ∀ i : Fin 2, IntegrableOn
      (fun x ↦ dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) Ω :=
    fun i ↦ by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (Aq' i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x))) := by
        refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_
        exact (continuous_apply j).comp hWp_cd.continuous
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hInt2 : ∀ i : Fin 2, IntegrableOn
      (fun x ↦ dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) Ω :=
    fun i ↦ by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct ((A i x).mulVec (q x)) (Wp' x (EuclideanSpace.single i 1))) := by
        refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
        exact ((continuous_apply j).comp (hAq_cd i).continuous).mul continuous_const
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hDag : Integrable (fun x ↦ dotProduct (F_dag x) ((W x).mulVec (p x)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        dotProduct (F_dag x) ((W x).mulVec (p x))) := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      exact continuous_const.mul ((continuous_apply j).comp hWp_cd.continuous)
    have hFr : IsCompact (frontier Ω) :=
      hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hbdd : ContinuousOn (fun x ↦ dotProduct (F_dag x) ((W x).mulVec (p x))) (frontier Ω) :=
      hc.continuousOn
    obtain ⟨M, hM⟩ := hFr.exists_bound_of_continuousOn hbdd
    refine Integrable.of_bound hc.aestronglyMeasurable M ?_
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_of_forall_mem measurableSet_frontier hM
  exact dgWeakForm_eq_dgStrongForm hΩ (fun i ↦ (hAq_cd i).continuous.continuousOn)
    (fun i ↦ (hAq_cd i).contDiffOn) hWp_cd.continuous.continuousOn hWp_cd.contDiffOn
    (fun x _ i ↦ hAq_has x i) (fun x _ ↦ hWp_has x) hQt hInt1 hInt2 hDag

/-- Concrete non-box 2D witness for `hasDerivAt_continuousLagrangian_param` (Eq. (11a)) on the
open unit disk `Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` over `[0, 1]`. -/
theorem witness_hasDerivAt_continuousLagrangian_param_disk :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let W : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let qt : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let divFq : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 2
    let divFcq : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 3
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 4
    HasDerivAt
      (fun s : ℝ ↦ continuousLagrangian (mOut := 0) Ω 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ Matrix.of fun i _ ↦ Fin.elim0 i) W q qt
        (fun x t ↦ divFq x t + s • divFcq x t) f p)
      (continuousLagrangianParamDeriv Ω 1 W divFcq p) 0 := by
  intro Ω W q qt divFq divFcq f p
  have hΩ := disk_unit_ball_isBoundedCkHolderDomain
  have hRes_intx : ∀ t ∈ Set.uIcc (0 : ℝ) 1, IntegrableOn
      (fun x ↦ dotProduct (qt x t + divFq x t - f x t) ((W x).mulVec (p x t))) Ω :=
    fun _ _ ↦ by
      simpa [dotProduct, qt, divFq, f, W, Matrix.one_mulVec, p] using
        integrableOn_const (hs := hΩ.volume_lt_top.ne)
  have hAc_intx : ∀ t ∈ Set.uIcc (0 : ℝ) 1, IntegrableOn
      (fun x ↦ dotProduct (divFcq x t) ((W x).mulVec (p x t))) Ω :=
    fun _ _ ↦ by
      simpa [dotProduct, divFcq, W, Matrix.one_mulVec, p] using
        integrableOn_const (hs := hΩ.volume_lt_top.ne)
  exact hasDerivAt_continuousLagrangian_param hRes_intx hAc_intx
    (by dsimp [qt, divFq, f, W, p]; exact intervalIntegrable_const)
    (by dsimp [divFcq, W, p]; exact intervalIntegrable_const)

/-- Joint non-vacuity witness for `continuous_lagrangian_variation_domain_eq_zero_of_adjoint`
on the non-box 2D unit disk `Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` over `t ∈ [0, 1]`,
with `n = 2`, symmetric hyperbolic fluxes `A₀ = diag(1, -1)` and `A₁ = [[0, 1], [1, 0]]`, `W = I₂`,
nonzero state `q(x, t) = x`, nonzero adjoint `p(x, t) = -x`, nonzero admissible variation
`qTilde(x, t) = (t * (1 - ‖x‖^2), 0)`, and nonzero cost derivatives `j'_Ω = (-2, 0)`,
`j'_Γ = id`, `j'_T = id`. -/
theorem witness_continuous_lagrangian_variation_zero_disk :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i _ ↦
      if i = 0 then Matrix.diagonal ![1, -1]
      else Matrix.of fun r c ↦ if r ≠ c then 1 else 0
    let W : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let q : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → ℝ := fun x _ ↦ ![x 0, x 1]
    let qTilde : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → ℝ := fun x t ↦
      ![t * (1 - (x 0 ^ 2 + x 1 ^ 2)), 0]
    let qTildeT : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → ℝ := fun x _ ↦
      ![1 - (x 0 ^ 2 + x 1 ^ 2), 0]
    let p : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → ℝ := fun x _ ↦ ![-x 0, -x 1]
    let jPrimeOmega : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ ↦ ![-2, 0]
    let jPrimeGamma : (Fin 1 → ℝ) → Fin 1 → ℝ := id
    let jPrimeT : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    ∃ (L : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ)
      (AqTilde' : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))),
      (∀ x ∈ frontier Ω,
        normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x) =
          (L x)ᵀ * Matrix.diagonal
            (charEigenvalues (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ 1)) * L x) ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
        HasFDerivAt (fun y ↦ (A i y).mulVec (qTilde y t)) (AqTilde' t i x) x) ∧
      continuousLagrangianVariation Ω 1 jPrimeOmega jPrimeGamma jPrimeT
        (fun x ↦ outflowBlock (L x)) W q qTilde qTildeT
        (fun x t ↦ ∑ i : Fin 2, AqTilde' t i x (EuclideanSpace.single i 1)) p = 0 := by
  classical
  intro Ω A W q qTilde qTildeT p jPrimeOmega jPrimeGamma jPrimeT
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hΩ := disk_unit_ball_isBoundedCkHolderDomain
  let hDecompEx : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∃ L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ,
        x ∈ frontier Ω →
        normalFluxMatrix (fun i ↦ A i x) (TauCeti.PDE.domainOutwardUnitNormal Ω x) =
          Lᵀ * Matrix.diagonal (charEigenvalues (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ 1)) *
            L := by
    intro x
    by_cases hx : x ∈ frontier Ω
    · have hnorm : ‖TauCeti.PDE.domainOutwardUnitNormal Ω x‖ = 1 :=
        hΩ.norm_domainOutwardUnitNormal hx
      have hsq : (TauCeti.PDE.domainOutwardUnitNormal Ω x 0) ^ 2 +
          (TauCeti.PDE.domainOutwardUnitNormal Ω x 1) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq (TauCeti.PDE.domainOutwardUnitNormal Ω x)
        rw [hnorm, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
          sq_abs] at this
        exact this.symm
      obtain ⟨L, hL⟩ := disk_symm_orth_decomp _ _ hsq
      refine ⟨L, fun _ ↦ ?_⟩
      rw [← hL]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [normalFluxMatrix_apply, A, Fin.sum_univ_two]
    · exact ⟨0, fun h ↦ absurd h hx⟩
  let L : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ :=
    fun x ↦ Classical.choose (hDecompEx x)
  let AqTilde' : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)) := fun t i x ↦
    ContinuousLinearMap.pi fun j ↦
      if i = 0 then
        (if j = 0 then (-2 * t * x 0) • p0 + (-2 * t * x 1) • p1 else 0)
      else
        (if j = 0 then 0 else (-2 * t * x 0) • p0 + (-2 * t * x 1) • p1)
  let Wp' : ℝ → EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)) :=
    fun _ _ ↦ ContinuousLinearMap.pi fun j ↦ if j = 0 then -p0 else -p1
  have hK := hΩ.isBounded.isCompact_closure
  have hFrontierSq : ∀ x ∈ frontier Ω, x 0 ^ 2 + x 1 ^ 2 = 1 := fun x hx ↦ by
    have hfr : frontier Ω = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [Ω] using frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
    rw [hfr, mem_sphere_zero_iff_norm] at hx
    have := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
      sq_abs] at this
    exact this.symm
  have hqTilde_bdy : ∀ t : ℝ, ∀ x ∈ frontier Ω, qTilde x t = 0 := fun t x hx ↦ by
    ext j; fin_cases j <;> simp [qTilde, hFrontierSq x hx]
  have hqTilde_cd : ∀ t : ℝ, ∀ i : Fin 2,
      ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (A i y).mulVec (qTilde y t)) :=
    fun t i ↦ contDiff_pi.mpr fun j ↦ by
      have hq0_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          t * (1 - (y 0 ^ 2 + y 1 ^ 2))) :=
        contDiff_const.mul (contDiff_const.sub
          (((contDiff_euc_coord 0).pow 2).add ((contDiff_euc_coord 1).pow 2)))
      fin_cases i <;> fin_cases j
      · simpa [A, Matrix.mulVec, dotProduct, qTilde, Fin.sum_univ_two] using hq0_cd
      · simpa [A, Matrix.mulVec, dotProduct, qTilde, Fin.sum_univ_two] using contDiff_const
      · simpa [A, Matrix.mulVec, dotProduct, qTilde, Fin.sum_univ_two] using contDiff_const
      · simpa [A, Matrix.mulVec, dotProduct, qTilde, Fin.sum_univ_two] using hq0_cd
  have hWp_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (W y).mulVec (p y 0)) :=
    contDiff_pi.mpr fun j ↦ by
      fin_cases j
      · simpa [W, Matrix.mulVec, dotProduct, p, Fin.sum_univ_two] using
          (contDiff_euc_coord (d := 2) 0).neg
      · simpa [W, Matrix.mulVec, dotProduct, p, Fin.sum_univ_two] using
          (contDiff_euc_coord (d := 2) 1).neg
  have hAq_has : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
      HasFDerivAt (fun y ↦ (A i y).mulVec (qTilde y t)) (AqTilde' t i x) x := fun t x i ↦ by
    have hq0_has : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        t * (1 - (y 0 ^ 2 + y 1 ^ 2)))
        ((-2 * t * x 0) • p0 + (-2 * t * x 1) • p1) x := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
        have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) = fun y ↦ p0 y * p0 y := by
          ext y; simp [p0, sq]
        have hder : p0 x • p0 + p0 x • p0 = (2 * x 0) • p0 := by ext v; simp [p0]; ring
        rw [hfn, ← hder]; exact (p0.hasFDerivAt (x := x)).fun_mul (p0.hasFDerivAt (x := x))
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p1) x := by
        have hfn : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) = fun y ↦ p1 y * p1 y := by
          ext y; simp [p1, sq]
        have hder : p1 x • p1 + p1 x • p1 = (2 * x 1) • p1 := by ext v; simp [p1]; ring
        rw [hfn, ← hder]; exact (p1.hasFDerivAt (x := x)).fun_mul (p1.hasFDerivAt (x := x))
      have hsub := ((hasFDerivAt_const (1 : ℝ) x).sub (h0.fun_add h1)).const_mul t
      convert hsub using 1
      ext v
      simp [p0, p1]; ring
    rw [hasFDerivAt_pi]
    intro j
    fin_cases i <;> fin_cases j
    · simpa [A, Matrix.mulVec, dotProduct, qTilde, AqTilde', Fin.sum_univ_two] using hq0_has
    · simpa [A, Matrix.mulVec, dotProduct, qTilde, AqTilde', Fin.sum_univ_two] using
        hasFDerivAt_const (0 : ℝ) x
    · simpa [A, Matrix.mulVec, dotProduct, qTilde, AqTilde', Fin.sum_univ_two] using
        hasFDerivAt_const (0 : ℝ) x
    · simpa [A, Matrix.mulVec, dotProduct, qTilde, AqTilde', Fin.sum_univ_two] using hq0_has
  refine ⟨L, AqTilde', fun x hx ↦ Classical.choose_spec (hDecompEx x) hx, hAq_has, ?_⟩
  have hWp_has : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y ↦ (W y).mulVec (p y t)) (Wp' t x) x := fun t x ↦ by
    rw [hasFDerivAt_pi]
    intro j; fin_cases j
    · simpa [W, Matrix.one_mulVec, p, Wp', p0] using (p0.hasFDerivAt (x := x)).fun_neg
    · simpa [W, Matrix.one_mulVec, p, Wp', p1] using (p1.hasFDerivAt (x := x)).fun_neg
  have hCont_prod1 : Continuous (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) := by
    have hfun : (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
        dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
        fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ -(1 - (z.2 0 ^ 2 + z.2 1 ^ 2)) * z.2 0 := by
      ext ⟨t, x⟩; simp [qTildeT, W, Matrix.one_mulVec, p, dotProduct, Fin.sum_univ_two]; ring
    rw [hfun]
    exact ((continuous_const.sub
      ((((continuous_euc_coord (d := 2) 0).comp continuous_snd).pow 2).add
        (((continuous_euc_coord (d := 2) 1).comp continuous_snd).pow 2))).neg).mul
      ((continuous_euc_coord (d := 2) 0).comp continuous_snd)
  have hCompactProd : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) := isCompact_Icc.prod hK
  have hQt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.Ioc (0 : ℝ) 1 ×ˢ Ω) :=
    (hCont_prod1.continuousOn.integrableOn_compact hCompactProd).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self subset_closure)
  have hPt_fubini : IntegrableOn (Function.uncurry fun t x ↦
      dotProduct (0 : Fin 2 → ℝ) ((W x).mulVec (qTilde x t))) (Set.Ioc (0 : ℝ) 1 ×ˢ Ω) := by
    have hfun : (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
        dotProduct (0 : Fin 2 → ℝ) ((W x).mulVec (qTilde x t))) = fun _ ↦ 0 := by
      ext ⟨t, x⟩; simp [zero_dotProduct]
    rw [hfun]; exact integrableOn_zero
  have hInt1_coord : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i : Fin 2, IntegrableOn
      (fun x ↦ dotProduct (AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t))) Ω :=
    fun t _ i ↦ by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t))) := by
        fin_cases i
        · dsimp
          have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ dotProduct
              (AqTilde' t 0 x (EuclideanSpace.single 0 1)) ((W x).mulVec (p x t))) =
              fun x ↦ 2 * t * x 0 ^ 2 := by
            ext x; simp [AqTilde', W, Matrix.one_mulVec, p, dotProduct, p0, p1, Fin.sum_univ_two]
            ring
          rw [hfun]; exact continuous_const.mul ((continuous_euc_coord (d := 2) 0).pow 2)
        · dsimp
          have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ dotProduct
              (AqTilde' t 1 x (EuclideanSpace.single 1 1)) ((W x).mulVec (p x t))) =
              fun x ↦ 2 * t * x 1 ^ 2 := by
            ext x; simp [AqTilde', W, Matrix.one_mulVec, p, dotProduct, p0, p1, Fin.sum_univ_two]
            ring
          rw [hfun]; exact continuous_const.mul ((continuous_euc_coord (d := 2) 1).pow 2)
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hInt2_coord : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ∀ i : Fin 2, IntegrableOn
      (fun x ↦ dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) Ω :=
    fun t _ i ↦ by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1))) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp (hqTilde_cd t i).continuous).mul continuous_const
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hDiv_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω, dotProduct
      (∑ i : Fin 2, AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t)))
      MeasureTheory.volume 0 1 := by
    have hfun : (fun t ↦ ∫ x in Ω, dotProduct
        (∑ i : Fin 2, AqTilde' t i x (EuclideanSpace.single i 1)) ((W x).mulVec (p x t))) =
        fun t ↦ t * ∫ x in Ω, (2 * x 0 ^ 2 + 2 * x 1 ^ 2) := by
      ext t; rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      simp [AqTilde', W, Matrix.one_mulVec, p, dotProduct, p0, p1, Fin.sum_univ_two]; ring
    rw [hfun]; exact (continuousOn_id.mul continuousOn_const).intervalIntegrable
  have hAdj_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω, ∑ i : Fin 2,
      dotProduct ((A i x).mulVec (qTilde x t)) (Wp' t x (EuclideanSpace.single i 1)))
      MeasureTheory.volume 0 1 := by
    have hfun : (fun t ↦ ∫ x in Ω, ∑ i : Fin 2, dotProduct ((A i x).mulVec (qTilde x t))
        (Wp' t x (EuclideanSpace.single i 1))) =
        fun t ↦ t * ∫ x in Ω, -(2 : ℝ) * (1 - (x 0 ^ 2 + x 1 ^ 2)) := by
      ext t; rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      simp [A, Matrix.mulVec, qTilde, Wp', dotProduct, p0, p1, Fin.sum_univ_two]; ring
    rw [hfun]; exact (continuousOn_id.mul continuousOn_const).intervalIntegrable
  have hJOmega_outer : IntervalIntegrable (fun t ↦ ∫ x in Ω,
      dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume 0 1 := by
    have hfun : (fun t ↦ ∫ x in Ω, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) =
        fun t ↦ t * ∫ x in Ω, (-2) * (1 - (x 0 ^ 2 + x 1 ^ 2)) := by
      ext t; rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      simp [jPrimeOmega, qTilde, dotProduct, Fin.sum_univ_two]; ring
    rw [hfun]; exact (continuousOn_id.mul continuousOn_const).intervalIntegrable
  have hGamma_intx : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Integrable
      (fun x ↦ dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t))) (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    fun t _ ↦ (integrable_zero _ _ _).congr (by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_of_forall_mem measurableSet_frontier fun x hx ↦ by
        simp [hqTilde_bdy t x hx])
  have hFlux_intx : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Integrable
      (fun x ↦ dotProduct ((normalFluxMatrix (fun i ↦ A i x)
        (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec (qTilde x t)) ((W x).mulVec (p x t)))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := fun t _ ↦ (integrable_zero _ _ _).congr (by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_of_forall_mem measurableSet_frontier fun x hx ↦ by
      simp [hqTilde_bdy t x hx])
  have hGamma_outer : IntervalIntegrable (fun t ↦ ∫ x, dotProduct (jPrimeGamma
      ((outflowBlock (L x)).mulVec (q x t))) ((outflowBlock (L x)).mulVec (qTilde x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 1 := by
    have hfun : (fun t ↦ ∫ x, dotProduct (jPrimeGamma ((outflowBlock (L x)).mulVec (q x t)))
        ((outflowBlock (L x)).mulVec (qTilde x t)) ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) =
        fun _ ↦ 0 := by
      ext t; rw [MeasureTheory.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        exact ae_restrict_of_forall_mem measurableSet_frontier fun x hx ↦ by
          simp [hqTilde_bdy t x hx]), MeasureTheory.integral_zero]
    rw [hfun]; exact intervalIntegrable_const
  have hFlux_outer : IntervalIntegrable (fun t ↦ ∫ x, dotProduct ((normalFluxMatrix (fun i ↦ A i x)
      (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec (qTilde x t)) ((W x).mulVec (p x t))
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) MeasureTheory.volume 0 1 := by
    have hfun : (fun t ↦ ∫ x, dotProduct ((normalFluxMatrix (fun i ↦ A i x)
        (TauCeti.PDE.domainOutwardUnitNormal Ω x)).mulVec (qTilde x t)) ((W x).mulVec (p x t))
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)) = fun _ ↦ 0 := by
      ext t; rw [MeasureTheory.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        exact ae_restrict_of_forall_mem measurableSet_frontier fun x hx ↦ by
          simp [hqTilde_bdy t x hx]), MeasureTheory.integral_zero]
    rw [hfun]; exact intervalIntegrable_const
  exact continuous_lagrangian_variation_domain_eq_zero_of_adjoint
    (p_t := fun _ _ _ ↦ (0 : ℝ)) (Linv := fun x ↦ (L x)ᵀ) hΩ zero_le_one
    (fun _ _ ↦ Matrix.isSymm_one)
    (fun x _ ↦ by ext j; fin_cases j <;> simp [qTilde])
    (fun x _ t _ j ↦ by
      fin_cases j
      · simpa [qTilde, qTildeT] using (hasDerivAt_id t).mul_const (1 - (x 0 ^ 2 + x 1 ^ 2))
      · simpa [qTilde, qTildeT] using hasDerivAt_const t (0 : ℝ))
    (fun x _ t _ j ↦ by
      fin_cases j
      · exact hasDerivAt_const t (-x 0)
      · exact hasDerivAt_const t (-x 1))
    (fun _ _ _ ↦ intervalIntegrable_const)
    (fun _ _ _ ↦ intervalIntegrable_const)
    (fun t _ i ↦ (hqTilde_cd t i).continuous.continuousOn)
    (fun t _ i ↦ (hqTilde_cd t i).contDiffOn)
    (fun t _ ↦ by simpa [p] using hWp_cd.continuous.continuousOn)
    (fun t _ ↦ by simpa [p] using hWp_cd.contDiffOn)
    (fun t _ x _ i ↦ hAq_has t x i)
    (fun t _ x _ ↦ hWp_has t x)
    (fun t _ ↦
      ((hCont_prod1.comp ((continuous_const (y := t)).prodMk
        continuous_id)).continuousOn.integrableOn_compact hK).mono_set subset_closure)
    hInt1_coord hInt2_coord
    (fun t _ ↦ by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (jPrimeOmega (q x t)) (qTilde x t)) := by
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
            dotProduct (jPrimeOmega (q x t)) (qTilde x t)) =
            fun x ↦ (-2) * (t * (1 - (x 0 ^ 2 + x 1 ^ 2))) := by
          ext x; simp [jPrimeOmega, qTilde, dotProduct, Fin.sum_univ_two]
        rw [hfun]
        exact continuous_const.mul (continuous_const.mul (continuous_const.sub
          (((continuous_euc_coord (d := 2) 0).pow 2).add
            ((continuous_euc_coord (d := 2) 1).pow 2))))
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure)
    (fun t _ ↦ by
      have hfun : (fun x ↦ dotProduct (qTilde x t) ((W x).mulVec (fun _ ↦ 0))) = fun _ ↦ 0 := by
        ext x; change dotProduct (qTilde x t) ((W x).mulVec 0) = 0; simp
      rw [hfun]; exact integrableOn_zero)
    hQt_fubini hPt_fubini hDiv_outer hAdj_outer hJOmega_outer
    (by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (jPrimeT (q x 1)) (qTilde x 1)) := by
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
            dotProduct (jPrimeT (q x 1)) (qTilde x 1)) =
            fun x ↦ x 0 * (1 - (x 0 ^ 2 + x 1 ^ 2)) := by
          ext x; simp [jPrimeT, q, qTilde, dotProduct, Fin.sum_univ_two]
        rw [hfun]
        exact (continuous_euc_coord (d := 2) 0).mul (continuous_const.sub
          (((continuous_euc_coord (d := 2) 0).pow 2).add
            ((continuous_euc_coord (d := 2) 1).pow 2)))
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure)
    (by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
          dotProduct (qTilde x 1) ((W x).mulVec (p x 1))) := by
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
            dotProduct (qTilde x 1) ((W x).mulVec (p x 1))) =
            fun x ↦ (1 - (x 0 ^ 2 + x 1 ^ 2)) * (-x 0) := by
          ext x; simp [qTilde, W, Matrix.one_mulVec, p, dotProduct, Fin.sum_univ_two]
        rw [hfun]
        exact (continuous_const.sub (((continuous_euc_coord (d := 2) 0).pow 2).add
          ((continuous_euc_coord (d := 2) 1).pow 2))).mul (continuous_euc_coord (d := 2) 0).neg
      exact (hc.continuousOn.integrableOn_compact hK).mono_set subset_closure)
    hGamma_intx hFlux_intx hGamma_outer hFlux_outer
    (fun x hx ↦ Classical.choose_spec (hDecompEx x) hx)
    (fun t _ x hx ↦ by simp [hqTilde_bdy t x hx])
    (fun t _ x _ ↦ by
      ext j; fin_cases j
      · simp [W, Matrix.one_mulVec, A, Matrix.mulVec, dotProduct, Wp', p0, p1, jPrimeOmega,
          Fin.sum_univ_two]; norm_num
      · simp [W, Matrix.one_mulVec, A, Matrix.mulVec, dotProduct, Wp', p0, p1, jPrimeOmega,
          Fin.sum_univ_two])
    (fun t _ x _ ↦ by
      ext j; fin_cases j
      simp [W, p, q, jPrimeGamma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring)
    (fun x _ ↦ by ext j; fin_cases j <;> simp [W, Matrix.one_mulVec, p, jPrimeT, q])

end DiskWitnesses

end Papers.arxiv_1311_6900.Hyperbolic
