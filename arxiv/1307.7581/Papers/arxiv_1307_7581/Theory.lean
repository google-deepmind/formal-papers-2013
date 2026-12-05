module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1307_7581.FokkerPlanck

import PaperLib.Analysis.Variational.EulerLagrange
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Slow-Fast Variational Action, Hamiltonians, and Switching-Time Scaling

Formalization of Subsection 2.2 ("Formulation of the Optimal Path", lines 354–514) of
Christoffer R. Heckman and Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large
fluctuation approach* (`arXiv:1307.7581v2`), on finite-dimensional Euclidean Hilbert spaces
`EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_1307_7581.fderivX`, `Papers.arxiv_1307_7581.fderivY`,
  `Papers.arxiv_1307_7581.adjoint_fderivX_apply`,
  `Papers.arxiv_1307_7581.adjoint_fderivY_apply`:
  partial Fréchet derivatives with respect to slow and fast coordinates and their Euclidean
  coordinate-sum adjoint representations.
* `Papers.arxiv_1307_7581.slowFastAction`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_x`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_x_ibp`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_y`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_y_ibp`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_phi`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_lx`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_ly`:
  constrained slow-fast variational action functional, all five directional Gateaux derivatives,
  and integration-by-parts reductions under vanishing endpoint variations.
* `Papers.arxiv_1307_7581.slowFastAction_stationary_iff`,
  `Papers.arxiv_1307_7581.eulerLagrangeX_iff_coord`,
  `Papers.arxiv_1307_7581.eulerLagrangeY_iff_coord`,
  `Papers.arxiv_1307_7581.slowFastAction_onShell`:
  exact equivalence between vanishing first variations and the five Euler–Lagrange equations on
  `Icc a b` (`a < b`), coordinate-sum formulations, and the on-shell action identity.
* `Papers.arxiv_1307_7581.slowHamiltonian`,
  `Papers.arxiv_1307_7581.hasFDerivAt_slowHamiltonian_lx`,
  `Papers.arxiv_1307_7581.hasFDerivAt_slowHamiltonian_x`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowHamiltonian_eq_zero`,
  `Papers.arxiv_1307_7581.gradR`,
  `Papers.arxiv_1307_7581.slowHamiltonian_gradR_eq_zero_iff`:
  reduced slow Hamiltonian, Hamilton's equations, energy conservation, and exact equivalence of
  the zero-energy locus `H(x, ∇R(x)) = 0` with the singular Eikonal equation.
* `Papers.arxiv_1307_7581.expandedHamiltonian`,
  `Papers.arxiv_1307_7581.hasDerivAt_expandedHamiltonian_eq_zero`,
  `Papers.arxiv_1307_7581.maupertuis_of_expandedHamiltonian_eq_zero`,
  `Papers.arxiv_1307_7581.slowFastAction_eq_maupertuis_integral`,
  `Papers.arxiv_1307_7581.switchingTime`,
  `Papers.arxiv_1307_7581.logb_ten_switchingTime`:
  expanded slow-fast Hamiltonian, conservation along Euler–Lagrange trajectories, zero-energy
  Maupertuis action reduction, and base-10 logarithmic switching-time scaling.

## Source correspondence

Read against `article_111513_arxiv.tex` (`arXiv:1307.7581v2`,
Subsection 2.2, lines 354–514):

* Eqs. `(11)`–`(17)` (lines 377–455): `Papers.arxiv_1307_7581.slowFastAction`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_x`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_x_ibp`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_y`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_y_ibp`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_phi`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_lx`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowFastAction_ly`,
  `Papers.arxiv_1307_7581.slowFastAction_stationary_iff`,
  `Papers.arxiv_1307_7581.eulerLagrangeX_iff_coord`,
  `Papers.arxiv_1307_7581.eulerLagrangeY_iff_coord`,
  `Papers.arxiv_1307_7581.slowFastAction_onShell`.
* Eqs. `(18)`–`(21)` (lines 465–508):
  `Papers.arxiv_1307_7581.slowHamiltonian`,
  `Papers.arxiv_1307_7581.hasFDerivAt_slowHamiltonian_lx`,
  `Papers.arxiv_1307_7581.hasFDerivAt_slowHamiltonian_x`,
  `Papers.arxiv_1307_7581.hasDerivAt_slowHamiltonian_eq_zero`,
  `Papers.arxiv_1307_7581.slowHamiltonian_gradR_eq_zero_iff`,
  `Papers.arxiv_1307_7581.expandedHamiltonian`,
  `Papers.arxiv_1307_7581.hasDerivAt_expandedHamiltonian_eq_zero`,
  `Papers.arxiv_1307_7581.maupertuis_of_expandedHamiltonian_eq_zero`,
  `Papers.arxiv_1307_7581.slowFastAction_eq_maupertuis_integral`,
  `Papers.arxiv_1307_7581.switchingTime`, `Papers.arxiv_1307_7581.logb_ten_switchingTime`.
-/

@[expose] public section

namespace Papers.arxiv_1307_7581

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace Topology

section VariationalAction

variable {m n : ℕ}

/-- Partial Fréchet derivative of `H : ℝᵐ × ℝⁿ → E` with respect to the slow variable `x ∈ ℝᵐ`. -/
noncomputable def fderivX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → E)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
  (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ _ _)

/-- Defining formula for `Papers.arxiv_1307_7581.fderivX`. -/
theorem fderivX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → E)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    fderivX H z = (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ _ _) := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_1307_7581.fderivX`. -/
@[simp, grind =] theorem fderivX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → E)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    fderivX H z u = fderiv ℝ H z (u, 0) := (rfl)

/-- Partial Fréchet derivative of `H : ℝᵐ × ℝⁿ → E` with respect to the fast variable `y ∈ ℝⁿ`. -/
noncomputable def fderivY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → E)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
  (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ _ _)

/-- Defining formula for `Papers.arxiv_1307_7581.fderivY`. -/
theorem fderivY_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → E)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    fderivY H z = (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ _ _) := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_1307_7581.fderivY`. -/
@[simp, grind =] theorem fderivY_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → E)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    fderivY H z v = fderiv ℝ H z (0, v) := (rfl)

/-- Coordinate-sum representation of `(fderivX H z).adjoint v` in the standard Euclidean basis. -/
theorem adjoint_fderivX_apply {k : ℕ}
    {H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hH : DifferentiableAt ℝ H z) (v : EuclideanSpace ℝ (Fin k)) (i : Fin m) :
    ((fderivX H z).adjoint v) i =
      ∑ j : Fin k, v j * partialX i (fun w ↦ H w j) z := by
  have h1 : ((fderivX H z).adjoint v) i =
      ⟪EuclideanSpace.single i (1 : ℝ), (fderivX H z).adjoint v⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hproj : HasFDerivAt (fun w ↦ H w j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j).comp (fderiv ℝ H z)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j).hasFDerivAt.comp z hH.hasFDerivAt
  rw [partialX_def, hproj.fderiv]
  simp [fderivX_apply, RCLike.inner_apply]

/-- Coordinate-sum representation of `(fderivY H z).adjoint v` in the standard Euclidean basis. -/
theorem adjoint_fderivY_apply {k : ℕ}
    {H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hH : DifferentiableAt ℝ H z) (v : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    ((fderivY H z).adjoint v) i =
      ∑ j : Fin k, v j * partialY i (fun w ↦ H w j) z := by
  have h1 : ((fderivY H z).adjoint v) i =
      ⟪EuclideanSpace.single i (1 : ℝ), (fderivY H z).adjoint v⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hproj : HasFDerivAt (fun w ↦ H w j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j).comp (fderiv ℝ H z)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j).hasFDerivAt.comp z hH.hasFDerivAt
  rw [partialY_def, hproj.fderiv]
  simp [fderivY_apply, RCLike.inner_apply]

/-- **Slow-fast variational action functional** on `[a, b]` with Lagrange multipliers `lx, ly`
enforcing the slow and fast dynamical constraints and quadratic white-noise cost `(1 / 2) ‖Φ‖²`. -/
noncomputable def slowFastAction
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (Φ lx : ℝ → EuclideanSpace ℝ (Fin m)) (ly : ℝ → EuclideanSpace ℝ (Fin n))
    (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    ((1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
      ⟪lx t, derivWithin x (Icc a b) t - F (x t, y t) - Φ t⟫_ℝ +
      ⟪ly t, ε • derivWithin y (Icc a b) t - G (x t, y t)⟫_ℝ)

/-- Defining formula for `Papers.arxiv_1307_7581.slowFastAction`. -/
theorem slowFastAction_def
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (Φ lx : ℝ → EuclideanSpace ℝ (Fin m)) (ly : ℝ → EuclideanSpace ℝ (Fin n))
    (a b : ℝ) :
    slowFastAction F G ε x y Φ lx ly a b =
      ∫ t in a..b,
        ((1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
          ⟪lx t, derivWithin x (Icc a b) t - F (x t, y t) - Φ t⟫_ℝ +
          ⟪ly t, ε • derivWithin y (Icc a b) t - G (x t, y t)⟫_ℝ) := (rfl)

/-- The slow-fast action over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =] theorem slowFastAction_same
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin n))
    (Φ lx : ℝ → EuclideanSpace ℝ (Fin m)) (ly : ℝ → EuclideanSpace ℝ (Fin n))
    (a : ℝ) :
    slowFastAction F G ε x y Φ lx ly a a = 0 := intervalIntegral.integral_same

private theorem integral_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr (uIcc_of_le hab ▸ h)

private theorem integral_inner_derivWithin_eq_neg_of_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u η : ℝ → E} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hηa : η a = 0) (hηb : η b = 0) :
    (∫ t in a..b, ⟪u t, derivWithin η (Icc a b) t⟫_ℝ) =
      -∫ t in a..b, ⟪derivWithin u (Icc a b) t, η t⟫_ℝ := by
  have hud := uniqueDiffOn_Icc hab
  have hderiv : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ ⟪u s, η s⟫_ℝ)
      (⟪derivWithin u (Icc a b) t, η t⟫_ℝ + ⟪u t, derivWithin η (Icc a b) t⟫_ℝ) t := fun t ht ↦ by
    simpa only [add_comm] using ((hu.differentiableOn one_ne_zero t
      (Ioo_subset_Icc_self ht)).hasDerivWithinAt.inner ℝ
      (hη.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hint₁ : IntervalIntegrable (fun t ↦ ⟪derivWithin u (Icc a b) t, η t⟫_ℝ) volume a b :=
    ((hu.continuousOn_derivWithin hud le_rfl).inner
      hη.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪u t, derivWithin η (Icc a b) t⟫_ℝ) volume a b :=
    (hu.continuousOn.inner
      (hη.continuousOn_derivWithin hud le_rfl)).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hu.continuousOn.inner hη.continuousOn) hderiv (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂, hηa, hηb, inner_zero_right, inner_zero_right,
    sub_self] at hftc
  linarith

private theorem continuous_adjoint_fderivX {k : ℕ}
    {H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hH : ContDiff ℝ 1 H) : Continuous (fun z ↦ (fderivX H z).adjoint) :=
  ContinuousLinearMap.adjoint.continuous.comp
    ((hH.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private theorem continuous_adjoint_fderivY {k : ℕ}
    {H : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    (hH : ContDiff ℝ 1 H) : Continuous (fun z ↦ (fderivY H z).adjoint) :=
  ContinuousLinearMap.adjoint.continuous.comp
    ((hH.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private theorem continuousOn_slowFastAction_integrand
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x x' Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y y' ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hF : Continuous F) (hG : Continuous G)
    (hx : ContinuousOn x (Icc a b)) (hx' : ContinuousOn x' (Icc a b))
    (hy : ContinuousOn y (Icc a b)) (hy' : ContinuousOn y' (Icc a b))
    (hΦ : ContinuousOn Φ (Icc a b)) (hlx : ContinuousOn lx (Icc a b))
    (hly : ContinuousOn ly (Icc a b)) :
    ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
      ⟪lx t, x' t - F (x t, y t) - Φ t⟫_ℝ +
      ⟪ly t, ε • y' t - G (x t, y t)⟫_ℝ) (Icc a b) := by
  have hz : ContinuousOn (fun t ↦ (x t, y t)) (Icc a b) := hx.prodMk hy
  have ht1 : ContinuousOn (fun t ↦ (1 / 2 : ℝ) * ‖Φ t‖ ^ 2) (Icc a b) :=
    continuousOn_const.mul (hΦ.norm.pow 2)
  have ht2 : ContinuousOn (fun t ↦ ⟪lx t, x' t - F (x t, y t) - Φ t⟫_ℝ) (Icc a b) :=
    hlx.inner ((hx'.sub (hF.comp_continuousOn hz)).sub hΦ)
  have ht3 : ContinuousOn (fun t ↦ ⟪ly t, ε • y' t - G (x t, y t)⟫_ℝ) (Icc a b) :=
    hly.inner ((hy'.const_smul ε).sub (hG.comp_continuousOn hz))
  exact (ht1.add ht2).add ht3

private theorem intervalIntegrable_slowFastAction_integrand
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) :
    IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
      ⟪lx t, derivWithin x (Icc a b) t - F (x t, y t) - Φ t⟫_ℝ +
      ⟪ly t, ε • derivWithin y (Icc a b) t - G (x t, y t)⟫_ℝ) volume a b := by
  have hud := uniqueDiffOn_Icc hab
  exact (continuousOn_slowFastAction_integrand hF.continuous hG.continuous hx.continuousOn
    (hx.continuousOn_derivWithin hud le_rfl) hy.continuousOn
    (hy.continuousOn_derivWithin hud le_rfl) hΦ.continuousOn hlx.continuousOn
    hly.continuousOn).intervalIntegrable_of_Icc hab.le

private theorem hasDerivAt_integral_inner_pert
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {a b : ℝ} (hab : a < b)
    {H : E₁ → E₂} (hH : ContDiff ℝ 1 H)
    {u η : ℝ → E₁} {w : ℝ → E₂}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hw : ContDiffOn ℝ 1 w (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in a..b, ⟪w t, H (u t + s • η t)⟫_ℝ)
      (∫ t in a..b, ⟪(fderiv ℝ H (u t)).adjoint (w t), η t⟫_ℝ) 0 := by
  let A : ℝ → ℝ → ℝ := fun s t ↦ ⟪w t, H (u t + s • η t)⟫_ℝ
  let A' : ℝ → ℝ → ℝ := fun s t ↦ ⟪(fderiv ℝ H (u t + s • η t)).adjoint (w t), η t⟫_ℝ
  have hadj_cont : Continuous (fun q : E₁ ↦ (fderiv ℝ H q).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp (hH.continuous_fderiv one_ne_zero)
  have hA_cont : ∀ s : ℝ, ContinuousOn (A s) (Icc a b) := fun s ↦
    hw.continuousOn.inner (hH.continuous.comp_continuousOn
      (hu.continuousOn.add (hη.continuousOn.const_smul s)))
  have hA'_cont : ContinuousOn A'.uncurry (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    have hsnd : MapsTo Prod.snd (Icc (-1 : ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
    have hup := hu.continuousOn.comp continuousOn_snd hsnd
    have hηp := hη.continuousOn.comp continuousOn_snd hsnd
    have hwp := hw.continuousOn.comp continuousOn_snd hsnd
    exact ((hadj_cont.comp_continuousOn
      (hup.add (continuousOn_fst.smul hηp))).clm_apply hwp).inner hηp
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hA'_cont.norm
  have hAs_meas : ∀ s : ℝ, AEStronglyMeasurable (A s) (volume.restrict (Ι a b)) := fun s ↦ by
    simpa only [uIoc_of_le hab.le] using
      ((hA_cont s).intervalIntegrable_of_Icc hab.le).1.aestronglyMeasurable
  have hA'0_meas : AEStronglyMeasurable (A' 0) (volume.restrict (Ι a b)) := by
    have h0 : ContinuousOn (A' 0) (Icc a b) := by
      have h0eq : A' 0 = fun t ↦ ⟪(fderiv ℝ H (u t)).adjoint (w t), η t⟫_ℝ := by
        ext t; simp [A']
      rw [h0eq]
      exact ((hadj_cont.comp_continuousOn hu.continuousOn).clm_apply
        hw.continuousOn).inner hη.continuousOn
    simpa only [uIoc_of_le hab.le] using
      (h0.intervalIntegrable_of_Icc hab.le).1.aestronglyMeasurable
  have hpt_deriv : ∀ t ∈ Icc a b, ∀ s : ℝ, HasDerivAt (fun r ↦ A r t) (A' s t) s := by
    intro t _ s
    have hpath : HasDerivAt (fun r : ℝ ↦ u t + r • η t) (η t) s := by
      simpa using ((hasDerivAt_id s).smul_const (η t)).const_add (u t)
    have hHd : HasDerivAt (fun r : ℝ ↦ H (u t + r • η t))
        (fderiv ℝ H (u t + s • η t) (η t)) s :=
      (hH.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt s hpath
    exact ((hasDerivAt_const s (w t)).inner ℝ hHd).congr_deriv
      (by simp [A', ContinuousLinearMap.adjoint_inner_left])
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := A) (F' := A') (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1) (bound := fun _ ↦ M)
    (Icc_mem_nhds (by norm_num) (by norm_num)) (Eventually.of_forall hAs_meas)
    ((hA_cont 0).intervalIntegrable_of_Icc hab.le) hA'0_meas
    (Eventually.of_forall fun t ht s hs ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact hM (mem_image_of_mem (fun p : ℝ × ℝ ↦ ‖A'.uncurry p‖)
        (mk_mem_prod hs (Ioc_subset_Icc_self ht)))) intervalIntegrable_const
    (Eventually.of_forall fun t ht s _ ↦ by
      rw [uIoc_of_le hab.le] at ht
      exact hpt_deriv t (Ioc_subset_Icc_self ht) s)).2
  have hdrv : (∫ t in a..b, A' 0 t) = ∫ t in a..b, ⟪(fderiv ℝ H (u t)).adjoint (w t), η t⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [A']
  rwa [hdrv] at hmain

/-- **Gateaux derivative of `slowFastAction` with respect to `x` (pre-IBP form).** -/
theorem hasDerivAt_slowFastAction_x
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx ξ : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) (hξ : ContDiffOn ℝ 1 ξ (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε (fun t ↦ x t + s • ξ t) y Φ lx ly a b)
      (∫ t in a..b, (⟪lx t, derivWithin ξ (Icc a b) t⟫_ℝ -
        ⟪(fderivX F (x t, y t)).adjoint (lx t) + (fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ))
      0 := by
  have hud := uniqueDiffOn_Icc hab
  let z : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ WithLp.toLp 2 (x t, y t)
  let δz : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ WithLp.toLp 2 (ξ t, 0)
  let eLp : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ _ _
  have hz : ContDiffOn ℝ 1 z (Icc a b) :=
    eLp.symm.contDiff.comp_contDiffOn (hx.prodMk hy)
  have hδz : ContDiffOn ℝ 1 δz (Icc a b) :=
    eLp.symm.contDiff.comp_contDiffOn (hξ.prodMk (contDiffOn_const (c := 0)))
  have hFLp : ContDiff ℝ 1 (F ∘ eLp) := hF.comp eLp.contDiff
  have hGLp : ContDiff ℝ 1 (G ∘ eLp) := hG.comp eLp.contDiff
  have hpertF := hasDerivAt_integral_inner_pert hab hFLp hz hδz hlx
  have hpertG := hasDerivAt_integral_inner_pert hab hGLp hz hδz hly
  have hadjF : ∀ t, ⟪(fderiv ℝ (F ∘ eLp) (z t)).adjoint (lx t), δz t⟫_ℝ =
      ⟪(fderivX F (x t, y t)).adjoint (lx t), ξ t⟫_ℝ := fun t ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have hd : fderiv ℝ (F ∘ eLp) (z t) (δz t) = fderiv ℝ F (x t, y t) (ξ t, 0) := by
      have hf1 := ((hF.differentiable one_ne_zero).differentiableAt (x := eLp (z t))).hasFDerivAt
      have hf2 := (hf1.comp (z t) eLp.hasFDerivAt).fderiv
      rw [hf2]; rfl
    rw [hd]; rfl
  have hadjG : ∀ t, ⟪(fderiv ℝ (G ∘ eLp) (z t)).adjoint (ly t), δz t⟫_ℝ =
      ⟪(fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ := fun t ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have hd : fderiv ℝ (G ∘ eLp) (z t) (δz t) = fderiv ℝ G (x t, y t) (ξ t, 0) := by
      have hg1 := ((hG.differentiable one_ne_zero).differentiableAt (x := eLp (z t))).hasFDerivAt
      have hg2 := (hg1.comp (z t) eLp.hasFDerivAt).fderiv
      rw [hg2]; rfl
    rw [hd]; rfl
  have hderiv_lin : ∀ s : ℝ, ∀ t ∈ Icc a b,
      derivWithin (fun r ↦ x r + s • ξ r) (Icc a b) t =
        derivWithin x (Icc a b) t + s • derivWithin ξ (Icc a b) t := fun s t ht ↦
    ((hx.differentiableOn one_ne_zero t ht).hasDerivWithinAt.fun_add
      ((hξ.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_smul s)).derivWithin
      (hud t ht)
  let c0 : ℝ := ∫ t in a..b, ((1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
    ⟪lx t, derivWithin x (Icc a b) t - Φ t⟫_ℝ + ⟪ly t, ε • derivWithin y (Icc a b) t⟫_ℝ)
  let c1 : ℝ := ∫ t in a..b, ⟪lx t, derivWithin ξ (Icc a b) t⟫_ℝ
  have hc0_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
      ⟪lx t, derivWithin x (Icc a b) t - Φ t⟫_ℝ +
      ⟪ly t, ε • derivWithin y (Icc a b) t⟫_ℝ) volume a b :=
    (((continuousOn_const.mul (hΦ.continuousOn.norm.pow 2)).add
      (hlx.continuousOn.inner ((hx.continuousOn_derivWithin hud le_rfl).sub hΦ.continuousOn))).add
      (hly.continuousOn.inner
        ((hy.continuousOn_derivWithin hud le_rfl).const_smul ε))).intervalIntegrable_of_Icc hab.le
  have hc1_int : IntervalIntegrable (fun t ↦ ⟪lx t, derivWithin ξ (Icc a b) t⟫_ℝ) volume a b :=
    (hlx.continuousOn.inner
      (hξ.continuousOn_derivWithin hud le_rfl)).intervalIntegrable_of_Icc hab.le
  have hsplit : ∀ s : ℝ, slowFastAction F G ε (fun t ↦ x t + s • ξ t) y Φ lx ly a b =
      (c0 + s * c1) - (∫ t in a..b, ⟪lx t, (F ∘ eLp) (z t + s • δz t)⟫_ℝ) -
        (∫ t in a..b, ⟪ly t, (G ∘ eLp) (z t + s • δz t)⟫_ℝ) := fun s ↦ by
    have hFs_int : IntervalIntegrable
        (fun t ↦ ⟪lx t, (F ∘ eLp) (z t + s • δz t)⟫_ℝ) volume a b :=
      (hlx.continuousOn.inner (hFLp.continuous.comp_continuousOn
        (hz.continuousOn.add (hδz.continuousOn.const_smul s)))).intervalIntegrable_of_Icc hab.le
    have hGs_int : IntervalIntegrable
        (fun t ↦ ⟪ly t, (G ∘ eLp) (z t + s • δz t)⟫_ℝ) volume a b :=
      (hly.continuousOn.inner (hGLp.continuous.comp_continuousOn
        (hz.continuousOn.add (hδz.continuousOn.const_smul s)))).intervalIntegrable_of_Icc hab.le
    have hlin_int : c0 + s * c1 = ∫ t in a..b, ((1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
        ⟪lx t, derivWithin x (Icc a b) t - Φ t⟫_ℝ + ⟪ly t, ε • derivWithin y (Icc a b) t⟫_ℝ +
        s * ⟪lx t, derivWithin ξ (Icc a b) t⟫_ℝ) := by
      simp only [c0, c1, ← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_add hc0_int (hc1_int.const_mul s)).symm
    rw [hlin_int, ← intervalIntegral.integral_sub (hc0_int.add (hc1_int.const_mul s)) hFs_int,
      ← intervalIntegral.integral_sub
        ((hc0_int.add (hc1_int.const_mul s)).sub hFs_int) hGs_int, slowFastAction_def]
    refine integral_congr_Icc hab.le fun t ht ↦ ?_
    have heval : eLp (z t + s • δz t) = (x t + s • ξ t, y t) := by
      ext <;> simp [z, δz, eLp]
    simp only [Function.comp_apply, heval, hderiv_lin s t ht, inner_sub_right, inner_add_right,
      real_inner_smul_right]; ring
  have hlin_d : HasDerivAt (fun s : ℝ ↦ c0 + s * c1) c1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0
  have hd_comb := ((hlin_d.fun_sub hpertF).fun_sub hpertG).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ hsplit s)
  refine hd_comb.congr_deriv ?_
  have hadjF_int : IntervalIntegrable
      (fun t ↦ ⟪(fderivX F (x t, y t)).adjoint (lx t), ξ t⟫_ℝ) volume a b :=
    ((((continuous_adjoint_fderivX hF).comp_continuousOn
      (hx.continuousOn.prodMk hy.continuousOn)).clm_apply hlx.continuousOn).inner
      hξ.continuousOn).intervalIntegrable_of_Icc hab.le
  have hadjG_int : IntervalIntegrable
      (fun t ↦ ⟪(fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ) volume a b :=
    ((((continuous_adjoint_fderivX hG).comp_continuousOn
      (hx.continuousOn.prodMk hy.continuousOn)).clm_apply hly.continuousOn).inner
      hξ.continuousOn).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_congr fun t _ ↦ hadjF t,
    intervalIntegral.integral_congr fun t _ ↦ hadjG t]
  have h1 := intervalIntegral.integral_add hadjF_int hadjG_int
  have h2 := intervalIntegral.integral_sub hc1_int (hadjF_int.add hadjG_int)
  have h3 : (∫ t in a..b, (⟪lx t, derivWithin ξ (Icc a b) t⟫_ℝ -
      (⟪(fderivX F (x t, y t)).adjoint (lx t), ξ t⟫_ℝ +
        ⟪(fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ))) =
      ∫ t in a..b, (⟪lx t, derivWithin ξ (Icc a b) t⟫_ℝ -
        ⟪(fderivX F (x t, y t)).adjoint (lx t) +
          (fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [inner_add_left]
  simp only [c1] at *; linarith

/-- **Integrated-by-parts Gateaux derivative of `slowFastAction` with respect to `x`.** When
`ξ a = 0` and `ξ b = 0`, integrating by parts produces the Euler–Lagrange integrand
`-(derivWithin lx (Icc a b) t + (fderivX F)† (lx t) + (fderivX G)† (ly t))`. -/
theorem hasDerivAt_slowFastAction_x_ibp
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx ξ : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) (hξ : ContDiffOn ℝ 1 ξ (Icc a b))
    (hξa : ξ a = 0) (hξb : ξ b = 0) :
    HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε (fun t ↦ x t + s • ξ t) y Φ lx ly a b)
      (∫ t in a..b, ⟪-(derivWithin lx (Icc a b) t +
        (fderivX F (x t, y t)).adjoint (lx t) + (fderivX G (x t, y t)).adjoint (ly t)), ξ t⟫_ℝ)
      0 := by
  have hud := uniqueDiffOn_Icc hab
  refine (hasDerivAt_slowFastAction_x (ε := ε) hab hF hG hx hy hΦ hlx hly hξ).congr_deriv ?_
  have hz : ContinuousOn (fun t ↦ (x t, y t)) (Icc a b) := hx.continuousOn.prodMk hy.continuousOn
  have hterm_cont : ContinuousOn (fun t ↦ (fderivX F (x t, y t)).adjoint (lx t) +
      (fderivX G (x t, y t)).adjoint (ly t)) (Icc a b) :=
    (((continuous_adjoint_fderivX hF).comp_continuousOn hz).clm_apply hlx.continuousOn).add
      (((continuous_adjoint_fderivX hG).comp_continuousOn hz).clm_apply hly.continuousOn)
  have hint₁ : IntervalIntegrable (fun t ↦ ⟪lx t, derivWithin ξ (Icc a b) t⟫_ℝ) volume a b :=
    (hlx.continuousOn.inner
      (hξ.continuousOn_derivWithin hud le_rfl)).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪(fderivX F (x t, y t)).adjoint (lx t) +
      (fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ) volume a b :=
    (hterm_cont.inner hξ.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint₃ : IntervalIntegrable (fun t ↦ ⟪derivWithin lx (Icc a b) t, ξ t⟫_ℝ) volume a b :=
    ((hlx.continuousOn_derivWithin hud le_rfl).inner
      hξ.continuousOn).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_sub hint₁ hint₂,
    integral_inner_derivWithin_eq_neg_of_zero hab hlx hξ hξa hξb]
  have hcongr : (∫ t in a..b, ⟪-(derivWithin lx (Icc a b) t +
      (fderivX F (x t, y t)).adjoint (lx t) + (fderivX G (x t, y t)).adjoint (ly t)), ξ t⟫_ℝ) =
      ∫ t in a..b, -(⟪derivWithin lx (Icc a b) t, ξ t⟫_ℝ +
        ⟪(fderivX F (x t, y t)).adjoint (lx t) +
          (fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [inner_neg_left, inner_add_left]; ring
  have hsum := intervalIntegral.integral_add hint₃ hint₂
  have hneg := intervalIntegral.integral_neg (a := a) (b := b) (μ := volume)
    (f := fun t ↦ ⟪derivWithin lx (Icc a b) t, ξ t⟫_ℝ +
      ⟪(fderivX F (x t, y t)).adjoint (lx t) + (fderivX G (x t, y t)).adjoint (ly t), ξ t⟫_ℝ)
  linarith

/-- **Gateaux derivative of `slowFastAction` with respect to `y` (pre-IBP form).** -/
theorem hasDerivAt_slowFastAction_y
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly ζ : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) (hζ : ContDiffOn ℝ 1 ζ (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε x (fun t ↦ y t + s • ζ t) Φ lx ly a b)
      (∫ t in a..b, (⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ -
        ⟪(fderivY G (x t, y t)).adjoint (ly t) + (fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ))
      0 := by
  have hud := uniqueDiffOn_Icc hab
  let z : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ WithLp.toLp 2 (x t, y t)
  let δz : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    fun t ↦ WithLp.toLp 2 (0, ζ t)
  let eLp : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ _ _
  have hz : ContDiffOn ℝ 1 z (Icc a b) :=
    eLp.symm.contDiff.comp_contDiffOn (hx.prodMk hy)
  have hδz : ContDiffOn ℝ 1 δz (Icc a b) :=
    eLp.symm.contDiff.comp_contDiffOn ((contDiffOn_const (c := 0)).prodMk hζ)
  have hFLp : ContDiff ℝ 1 (F ∘ eLp) := hF.comp eLp.contDiff
  have hGLp : ContDiff ℝ 1 (G ∘ eLp) := hG.comp eLp.contDiff
  have hpertF := hasDerivAt_integral_inner_pert hab hFLp hz hδz hlx
  have hpertG := hasDerivAt_integral_inner_pert hab hGLp hz hδz hly
  have hadjF : ∀ t, ⟪(fderiv ℝ (F ∘ eLp) (z t)).adjoint (lx t), δz t⟫_ℝ =
      ⟪(fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ := fun t ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have hd : fderiv ℝ (F ∘ eLp) (z t) (δz t) = fderiv ℝ F (x t, y t) (0, ζ t) := by
      have hf1 := ((hF.differentiable one_ne_zero).differentiableAt (x := eLp (z t))).hasFDerivAt
      have hf2 := (hf1.comp (z t) eLp.hasFDerivAt).fderiv
      rw [hf2]; rfl
    rw [hd]; rfl
  have hadjG : ∀ t, ⟪(fderiv ℝ (G ∘ eLp) (z t)).adjoint (ly t), δz t⟫_ℝ =
      ⟪(fderivY G (x t, y t)).adjoint (ly t), ζ t⟫_ℝ := fun t ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have hd : fderiv ℝ (G ∘ eLp) (z t) (δz t) = fderiv ℝ G (x t, y t) (0, ζ t) := by
      have hg1 := ((hG.differentiable one_ne_zero).differentiableAt (x := eLp (z t))).hasFDerivAt
      have hg2 := (hg1.comp (z t) eLp.hasFDerivAt).fderiv
      rw [hg2]; rfl
    rw [hd]; rfl
  have hderiv_lin : ∀ s : ℝ, ∀ t ∈ Icc a b,
      derivWithin (fun r ↦ y r + s • ζ r) (Icc a b) t =
        derivWithin y (Icc a b) t + s • derivWithin ζ (Icc a b) t := fun s t ht ↦
    ((hy.differentiableOn one_ne_zero t ht).hasDerivWithinAt.fun_add
      ((hζ.differentiableOn one_ne_zero t ht).hasDerivWithinAt.const_smul s)).derivWithin
      (hud t ht)
  let c0 : ℝ := ∫ t in a..b, ((1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
    ⟪lx t, derivWithin x (Icc a b) t - Φ t⟫_ℝ + ⟪ly t, ε • derivWithin y (Icc a b) t⟫_ℝ)
  let c1 : ℝ := ∫ t in a..b, ⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ
  have hc0_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
      ⟪lx t, derivWithin x (Icc a b) t - Φ t⟫_ℝ +
      ⟪ly t, ε • derivWithin y (Icc a b) t⟫_ℝ) volume a b :=
    (((continuousOn_const.mul (hΦ.continuousOn.norm.pow 2)).add
      (hlx.continuousOn.inner ((hx.continuousOn_derivWithin hud le_rfl).sub hΦ.continuousOn))).add
      (hly.continuousOn.inner
        ((hy.continuousOn_derivWithin hud le_rfl).const_smul ε))).intervalIntegrable_of_Icc hab.le
  have hc1_int : IntervalIntegrable (fun t ↦ ⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ) volume a b :=
    ((hly.continuousOn.const_smul ε).inner
      (hζ.continuousOn_derivWithin hud le_rfl)).intervalIntegrable_of_Icc hab.le
  have hsplit : ∀ s : ℝ, slowFastAction F G ε x (fun t ↦ y t + s • ζ t) Φ lx ly a b =
      (c0 + s * c1) - (∫ t in a..b, ⟪lx t, (F ∘ eLp) (z t + s • δz t)⟫_ℝ) -
        (∫ t in a..b, ⟪ly t, (G ∘ eLp) (z t + s • δz t)⟫_ℝ) := fun s ↦ by
    have hFs_int : IntervalIntegrable
        (fun t ↦ ⟪lx t, (F ∘ eLp) (z t + s • δz t)⟫_ℝ) volume a b :=
      (hlx.continuousOn.inner (hFLp.continuous.comp_continuousOn
        (hz.continuousOn.add (hδz.continuousOn.const_smul s)))).intervalIntegrable_of_Icc hab.le
    have hGs_int : IntervalIntegrable
        (fun t ↦ ⟪ly t, (G ∘ eLp) (z t + s • δz t)⟫_ℝ) volume a b :=
      (hly.continuousOn.inner (hGLp.continuous.comp_continuousOn
        (hz.continuousOn.add (hδz.continuousOn.const_smul s)))).intervalIntegrable_of_Icc hab.le
    have hlin_int : c0 + s * c1 = ∫ t in a..b, ((1 / 2 : ℝ) * ‖Φ t‖ ^ 2 +
        ⟪lx t, derivWithin x (Icc a b) t - Φ t⟫_ℝ + ⟪ly t, ε • derivWithin y (Icc a b) t⟫_ℝ +
        s * ⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ) := by
      simp only [c0, c1, ← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_add hc0_int (hc1_int.const_mul s)).symm
    rw [hlin_int, ← intervalIntegral.integral_sub (hc0_int.add (hc1_int.const_mul s)) hFs_int,
      ← intervalIntegral.integral_sub
        ((hc0_int.add (hc1_int.const_mul s)).sub hFs_int) hGs_int, slowFastAction_def]
    refine integral_congr_Icc hab.le fun t ht ↦ ?_
    have heval : eLp (z t + s • δz t) = (x t, y t + s • ζ t) := by
      ext <;> simp [z, δz, eLp]
    simp only [Function.comp_apply, heval, hderiv_lin s t ht, smul_add, smul_comm ε s,
      inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
  have hlin_d : HasDerivAt (fun s : ℝ ↦ c0 + s * c1) c1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0
  have hd_comb := ((hlin_d.fun_sub hpertF).fun_sub hpertG).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ hsplit s)
  refine hd_comb.congr_deriv ?_
  have hadjF_int : IntervalIntegrable
      (fun t ↦ ⟪(fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ) volume a b :=
    ((((continuous_adjoint_fderivY hF).comp_continuousOn
      (hx.continuousOn.prodMk hy.continuousOn)).clm_apply hlx.continuousOn).inner
      hζ.continuousOn).intervalIntegrable_of_Icc hab.le
  have hadjG_int : IntervalIntegrable
      (fun t ↦ ⟪(fderivY G (x t, y t)).adjoint (ly t), ζ t⟫_ℝ) volume a b :=
    ((((continuous_adjoint_fderivY hG).comp_continuousOn
      (hx.continuousOn.prodMk hy.continuousOn)).clm_apply hly.continuousOn).inner
      hζ.continuousOn).intervalIntegrable_of_Icc hab.le
  rw [intervalIntegral.integral_congr fun t _ ↦ hadjF t,
    intervalIntegral.integral_congr fun t _ ↦ hadjG t]
  have h1 := intervalIntegral.integral_add hadjG_int hadjF_int
  have h2 := intervalIntegral.integral_sub hc1_int (hadjG_int.add hadjF_int)
  have h3 : (∫ t in a..b, (⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ -
      (⟪(fderivY G (x t, y t)).adjoint (ly t), ζ t⟫_ℝ +
        ⟪(fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ))) =
      ∫ t in a..b, (⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ -
        ⟪(fderivY G (x t, y t)).adjoint (ly t) +
          (fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [inner_add_left]
  simp only [c1] at *; linarith

/-- **Integrated-by-parts Gateaux derivative of `slowFastAction` with respect to `y`.** When
`ζ a = 0` and `ζ b = 0`, integrating by parts produces the Euler–Lagrange integrand
`-(ε • derivWithin ly (Icc a b) t + (fderivY G)† (ly t) + (fderivY F)† (lx t))`. -/
theorem hasDerivAt_slowFastAction_y_ibp
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly ζ : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) (hζ : ContDiffOn ℝ 1 ζ (Icc a b))
    (hζa : ζ a = 0) (hζb : ζ b = 0) :
    HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε x (fun t ↦ y t + s • ζ t) Φ lx ly a b)
      (∫ t in a..b, ⟪-(ε • derivWithin ly (Icc a b) t +
        (fderivY G (x t, y t)).adjoint (ly t) + (fderivY F (x t, y t)).adjoint (lx t)), ζ t⟫_ℝ)
      0 := by
  have hud := uniqueDiffOn_Icc hab
  refine (hasDerivAt_slowFastAction_y (ε := ε) hab hF hG hx hy hΦ hlx hly hζ).congr_deriv ?_
  have hz : ContinuousOn (fun t ↦ (x t, y t)) (Icc a b) := hx.continuousOn.prodMk hy.continuousOn
  have hterm_cont : ContinuousOn (fun t ↦ (fderivY G (x t, y t)).adjoint (ly t) +
      (fderivY F (x t, y t)).adjoint (lx t)) (Icc a b) :=
    (((continuous_adjoint_fderivY hG).comp_continuousOn hz).clm_apply hly.continuousOn).add
      (((continuous_adjoint_fderivY hF).comp_continuousOn hz).clm_apply hlx.continuousOn)
  have hint₁ : IntervalIntegrable (fun t ↦ ⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ) volume a b :=
    ((hly.continuousOn.const_smul ε).inner
      (hζ.continuousOn_derivWithin hud le_rfl)).intervalIntegrable_of_Icc hab.le
  have hint₂ : IntervalIntegrable (fun t ↦ ⟪(fderivY G (x t, y t)).adjoint (ly t) +
      (fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ) volume a b :=
    (hterm_cont.inner hζ.continuousOn).intervalIntegrable_of_Icc hab.le
  have hint₃ : IntervalIntegrable (fun t ↦ ⟪ε • derivWithin ly (Icc a b) t, ζ t⟫_ℝ) volume a b :=
    (((hly.continuousOn_derivWithin hud le_rfl).const_smul ε).inner
      hζ.continuousOn).intervalIntegrable_of_Icc hab.le
  have hibp := integral_inner_derivWithin_eq_neg_of_zero hab (hly.const_smul ε) hζ hζa hζb
  have hibp' : (∫ t in a..b, ⟪ε • ly t, derivWithin ζ (Icc a b) t⟫_ℝ) =
      -∫ t in a..b, ⟪ε • derivWithin ly (Icc a b) t, ζ t⟫_ℝ := by
    rw [hibp]; congr 1
    refine integral_congr_Icc hab.le fun t ht ↦ ?_
    have hdsmul : derivWithin (fun r ↦ ε • ly r) (Icc a b) t = ε • derivWithin ly (Icc a b) t :=
      (((hly.differentiableOn one_ne_zero t ht).hasDerivWithinAt).const_smul ε).derivWithin
        (hud t ht)
    rw [hdsmul]
  rw [intervalIntegral.integral_sub hint₁ hint₂, hibp']
  have hcongr : (∫ t in a..b, ⟪-(ε • derivWithin ly (Icc a b) t +
      (fderivY G (x t, y t)).adjoint (ly t) + (fderivY F (x t, y t)).adjoint (lx t)), ζ t⟫_ℝ) =
      ∫ t in a..b, -(⟪ε • derivWithin ly (Icc a b) t, ζ t⟫_ℝ +
        ⟪(fderivY G (x t, y t)).adjoint (ly t) +
          (fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [inner_neg_left, inner_add_left]; ring
  have hsum := intervalIntegral.integral_add hint₃ hint₂
  have hneg := intervalIntegral.integral_neg (a := a) (b := b) (μ := volume)
    (f := fun t ↦ ⟪ε • derivWithin ly (Icc a b) t, ζ t⟫_ℝ +
      ⟪(fderivY G (x t, y t)).adjoint (ly t) + (fderivY F (x t, y t)).adjoint (lx t), ζ t⟫_ℝ)
  linarith

/-- **Gateaux derivative of `slowFastAction` with respect to the noise path `Φ`.** -/
theorem hasDerivAt_slowFastAction_phi
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx ψ : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) (hψ : ContDiffOn ℝ 1 ψ (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε x y (fun t ↦ Φ t + s • ψ t) lx ly a b)
      (∫ t in a..b, ⟪Φ t - lx t, ψ t⟫_ℝ) 0 := by
  have hI0 := intervalIntegrable_slowFastAction_integrand (ε := ε) hab hF hG hx hy hΦ hlx hly
  have hI1 : IntervalIntegrable (fun t ↦ ⟪Φ t - lx t, ψ t⟫_ℝ) volume a b :=
    ((hΦ.continuousOn.sub hlx.continuousOn).inner hψ.continuousOn).intervalIntegrable_of_Icc hab.le
  have hI2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖ψ t‖ ^ 2) volume a b :=
    (continuousOn_const.mul (hψ.continuousOn.norm.pow 2)).intervalIntegrable_of_Icc hab.le
  have hpoly : (fun s : ℝ ↦ slowFastAction F G ε x y (fun t ↦ Φ t + s • ψ t) lx ly a b) =
      fun s : ℝ ↦ slowFastAction F G ε x y Φ lx ly a b +
        s * (∫ t in a..b, ⟪Φ t - lx t, ψ t⟫_ℝ) +
        s ^ 2 * (∫ t in a..b, (1 / 2 : ℝ) * ‖ψ t‖ ^ 2) := by
    ext s
    rw [slowFastAction_def, slowFastAction_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI0 (hI1.const_mul s),
      ← intervalIntegral.integral_add (hI0.add (hI1.const_mul s)) (hI2.const_mul (s ^ 2))]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      inner_sub_left, sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right]; ring
  rw [hpoly]
  have hd : HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε x y Φ lx ly a b +
      s * (∫ t in a..b, ⟪Φ t - lx t, ψ t⟫_ℝ) +
      s ^ 2 * (∫ t in a..b, (1 / 2 : ℝ) * ‖ψ t‖ ^ 2))
      (0 + 1 * (∫ t in a..b, ⟪Φ t - lx t, ψ t⟫_ℝ) +
        (2 * (0 : ℝ) ^ 1) * (∫ t in a..b, (1 / 2 : ℝ) * ‖ψ t‖ ^ 2)) 0 :=
    ((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  simpa using hd

/-- **Gateaux derivative of `slowFastAction` with respect to the slow multiplier `lx`.** -/
theorem hasDerivAt_slowFastAction_lx
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx μx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) (hμx : ContDiffOn ℝ 1 μx (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε x y Φ (fun t ↦ lx t + s • μx t) ly a b)
      (∫ t in a..b, ⟪derivWithin x (Icc a b) t - F (x t, y t) - Φ t, μx t⟫_ℝ) 0 := by
  have hud := uniqueDiffOn_Icc hab
  have hz : ContinuousOn (fun t ↦ (x t, y t)) (Icc a b) := hx.continuousOn.prodMk hy.continuousOn
  have hI0 := intervalIntegrable_slowFastAction_integrand (ε := ε) hab hF hG hx hy hΦ hlx hly
  have hI1 : IntervalIntegrable
      (fun t ↦ ⟪derivWithin x (Icc a b) t - F (x t, y t) - Φ t, μx t⟫_ℝ) volume a b :=
    ((((hx.continuousOn_derivWithin hud le_rfl).sub
      (hF.continuous.comp_continuousOn hz)).sub hΦ.continuousOn).inner
      hμx.continuousOn).intervalIntegrable_of_Icc hab.le
  have haff : (fun s : ℝ ↦ slowFastAction F G ε x y Φ (fun t ↦ lx t + s • μx t) ly a b) =
      fun s : ℝ ↦ slowFastAction F G ε x y Φ lx ly a b +
        s * (∫ t in a..b, ⟪derivWithin x (Icc a b) t - F (x t, y t) - Φ t, μx t⟫_ℝ) := by
    ext s
    rw [slowFastAction_def, slowFastAction_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hI0 (hI1.const_mul s)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (μx t)]; ring
  rw [haff]
  refine ((hasDerivAt_const (0 : ℝ) (slowFastAction F G ε x y Φ lx ly a b)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ t in a..b, ⟪derivWithin x (Icc a b) t - F (x t, y t) - Φ t, μx t⟫_ℝ))).congr_deriv ?_
  simp

/-- **Gateaux derivative of `slowFastAction` with respect to the fast multiplier `ly`.** -/
theorem hasDerivAt_slowFastAction_ly
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly μy : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) (hμy : ContDiffOn ℝ 1 μy (Icc a b)) :
    HasDerivAt (fun s : ℝ ↦ slowFastAction F G ε x y Φ lx (fun t ↦ ly t + s • μy t) a b)
      (∫ t in a..b, ⟪ε • derivWithin y (Icc a b) t - G (x t, y t), μy t⟫_ℝ) 0 := by
  have hud := uniqueDiffOn_Icc hab
  have hz : ContinuousOn (fun t ↦ (x t, y t)) (Icc a b) := hx.continuousOn.prodMk hy.continuousOn
  have hI0 := intervalIntegrable_slowFastAction_integrand (ε := ε) hab hF hG hx hy hΦ hlx hly
  have hI1 : IntervalIntegrable
      (fun t ↦ ⟪ε • derivWithin y (Icc a b) t - G (x t, y t), μy t⟫_ℝ) volume a b :=
    (((hy.continuousOn_derivWithin hud le_rfl).const_smul ε |>.sub
      (hG.continuous.comp_continuousOn hz)).inner hμy.continuousOn).intervalIntegrable_of_Icc hab.le
  have haff : (fun s : ℝ ↦ slowFastAction F G ε x y Φ lx (fun t ↦ ly t + s • μy t) a b) =
      fun s : ℝ ↦ slowFastAction F G ε x y Φ lx ly a b +
        s * (∫ t in a..b, ⟪ε • derivWithin y (Icc a b) t - G (x t, y t), μy t⟫_ℝ) := by
    ext s
    rw [slowFastAction_def, slowFastAction_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hI0 (hI1.const_mul s)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (μy t)]; ring
  rw [haff]
  refine ((hasDerivAt_const (0 : ℝ) (slowFastAction F G ε x y Φ lx ly a b)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ t in a..b, ⟪ε • derivWithin y (Icc a b) t - G (x t, y t), μy t⟫_ℝ))).congr_deriv ?_
  simp

/-- **Exact stationarity equivalence for the slow-fast variational action.** For `a < b`,
`C¹` vector fields `F, G`, and `C¹` curves `x, y, Φ, lx, ly` on `Icc a b`, all five directional
Gateaux derivatives of `slowFastAction` vanish along every `C¹` variation vanishing at the
endpoints `a, b` if and only if the five Euler–Lagrange equations hold pointwise on `Icc a b`:
1. `derivWithin lx (Icc a b) t + (fderivX F (x t, y t))† (lx t) +`
   `(fderivX G (x t, y t))† (ly t) = 0`,
2. `ε • derivWithin ly (Icc a b) t + (fderivY G (x t, y t))† (ly t) +`
   `(fderivY F (x t, y t))† (lx t) = 0`,
3. `ε • derivWithin y (Icc a b) t = G (x t, y t)`,
4. `derivWithin x (Icc a b) t = F (x t, y t) + Φ t`,
5. `Φ t = lx t`. -/
theorem slowFastAction_stationary_iff
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a < b) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hx : ContDiffOn ℝ 1 x (Icc a b)) (hy : ContDiffOn ℝ 1 y (Icc a b))
    (hΦ : ContDiffOn ℝ 1 Φ (Icc a b)) (hlx : ContDiffOn ℝ 1 lx (Icc a b))
    (hly : ContDiffOn ℝ 1 ly (Icc a b)) :
    ((∀ ξ : ℝ → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ 1 ξ (Icc a b) → ξ a = 0 → ξ b = 0 →
        deriv (fun s : ℝ ↦ slowFastAction F G ε (fun t ↦ x t + s • ξ t) y Φ lx ly a b) 0 = 0) ∧
      (∀ ζ : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 ζ (Icc a b) → ζ a = 0 → ζ b = 0 →
        deriv (fun s : ℝ ↦ slowFastAction F G ε x (fun t ↦ y t + s • ζ t) Φ lx ly a b) 0 = 0) ∧
      (∀ μy : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 μy (Icc a b) → μy a = 0 → μy b = 0 →
        deriv (fun s : ℝ ↦ slowFastAction F G ε x y Φ lx (fun t ↦ ly t + s • μy t) a b) 0 = 0) ∧
      (∀ μx : ℝ → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ 1 μx (Icc a b) → μx a = 0 → μx b = 0 →
        deriv (fun s : ℝ ↦ slowFastAction F G ε x y Φ (fun t ↦ lx t + s • μx t) ly a b) 0 = 0) ∧
      (∀ ψ : ℝ → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ 1 ψ (Icc a b) → ψ a = 0 → ψ b = 0 →
        deriv (fun s : ℝ ↦ slowFastAction F G ε x y (fun t ↦ Φ t + s • ψ t) lx ly a b) 0 = 0)) ↔
    (∀ t ∈ Icc a b,
      derivWithin lx (Icc a b) t + (fderivX F (x t, y t)).adjoint (lx t) +
        (fderivX G (x t, y t)).adjoint (ly t) = 0 ∧
      ε • derivWithin ly (Icc a b) t + (fderivY G (x t, y t)).adjoint (ly t) +
        (fderivY F (x t, y t)).adjoint (lx t) = 0 ∧
      ε • derivWithin y (Icc a b) t = G (x t, y t) ∧
      derivWithin x (Icc a b) t = F (x t, y t) + Φ t ∧
      Φ t = lx t) := by
  have hud := uniqueDiffOn_Icc hab
  have hz : ContinuousOn (fun t ↦ (x t, y t)) (Icc a b) := hx.continuousOn.prodMk hy.continuousOn
  have h1c : ContinuousOn (fun t ↦ -(derivWithin lx (Icc a b) t +
      (fderivX F (x t, y t)).adjoint (lx t) + (fderivX G (x t, y t)).adjoint (ly t))) (Icc a b) :=
    (((hlx.continuousOn_derivWithin hud le_rfl).add
      (((continuous_adjoint_fderivX hF).comp_continuousOn hz).clm_apply hlx.continuousOn)).add
      (((continuous_adjoint_fderivX hG).comp_continuousOn hz).clm_apply hly.continuousOn)).neg
  have h2c : ContinuousOn (fun t ↦ -(ε • derivWithin ly (Icc a b) t +
      (fderivY G (x t, y t)).adjoint (ly t) + (fderivY F (x t, y t)).adjoint (lx t))) (Icc a b) :=
    ((((hly.continuousOn_derivWithin hud le_rfl).const_smul ε).add
      (((continuous_adjoint_fderivY hG).comp_continuousOn hz).clm_apply hly.continuousOn)).add
      (((continuous_adjoint_fderivY hF).comp_continuousOn hz).clm_apply hlx.continuousOn)).neg
  have h3c : ContinuousOn (fun t ↦ ε • derivWithin y (Icc a b) t - G (x t, y t)) (Icc a b) :=
    ((hy.continuousOn_derivWithin hud le_rfl).const_smul ε).sub
      (hG.continuous.comp_continuousOn hz)
  have h4c : ContinuousOn (fun t ↦ derivWithin x (Icc a b) t - F (x t, y t) - Φ t) (Icc a b) :=
    ((hx.continuousOn_derivWithin hud le_rfl).sub (hF.continuous.comp_continuousOn hz)).sub
      hΦ.continuousOn
  have h5c : ContinuousOn (fun t ↦ Φ t - lx t) (Icc a b) := hΦ.continuousOn.sub hlx.continuousOn
  have h1 : (∀ ξ : ℝ → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ 1 ξ (Icc a b) → ξ a = 0 → ξ b = 0 →
      deriv (fun s : ℝ ↦ slowFastAction F G ε (fun t ↦ x t + s • ξ t) y Φ lx ly a b) 0 = 0) ↔
      ∀ t ∈ Icc a b, derivWithin lx (Icc a b) t + (fderivX F (x t, y t)).adjoint (lx t) +
        (fderivX G (x t, y t)).adjoint (ly t) = 0 := by
    have hfl := TauCeti.fundamental_lemma_calculus_of_variations_iff hab h1c
    constructor
    · intro h t ht
      exact neg_eq_zero.1 (hfl.1 (fun ξ hξ hξa hξb ↦ by
        rw [← (hasDerivAt_slowFastAction_x_ibp hab hF hG hx hy hΦ hlx hly hξ hξa hξb).deriv]
        exact h ξ hξ hξa hξb) t ht)
    · intro h ξ hξ hξa hξb
      rw [(hasDerivAt_slowFastAction_x_ibp hab hF hG hx hy hΦ hlx hly hξ hξa hξb).deriv]
      exact hfl.2 (fun t ht ↦ neg_eq_zero.2 (h t ht)) ξ hξ hξa hξb
  have h2 : (∀ ζ : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 ζ (Icc a b) → ζ a = 0 → ζ b = 0 →
      deriv (fun s : ℝ ↦ slowFastAction F G ε x (fun t ↦ y t + s • ζ t) Φ lx ly a b) 0 = 0) ↔
      ∀ t ∈ Icc a b, ε • derivWithin ly (Icc a b) t + (fderivY G (x t, y t)).adjoint (ly t) +
        (fderivY F (x t, y t)).adjoint (lx t) = 0 := by
    have hfl := TauCeti.fundamental_lemma_calculus_of_variations_iff hab h2c
    constructor
    · intro h t ht
      exact neg_eq_zero.1 (hfl.1 (fun ζ hζ hζa hζb ↦ by
        rw [← (hasDerivAt_slowFastAction_y_ibp hab hF hG hx hy hΦ hlx hly hζ hζa hζb).deriv]
        exact h ζ hζ hζa hζb) t ht)
    · intro h ζ hζ hζa hζb
      rw [(hasDerivAt_slowFastAction_y_ibp hab hF hG hx hy hΦ hlx hly hζ hζa hζb).deriv]
      exact hfl.2 (fun t ht ↦ neg_eq_zero.2 (h t ht)) ζ hζ hζa hζb
  have h3 : (∀ μy : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 μy (Icc a b) → μy a = 0 →
      μy b = 0 →
      deriv (fun s : ℝ ↦ slowFastAction F G ε x y Φ lx (fun t ↦ ly t + s • μy t) a b) 0 = 0) ↔
      ∀ t ∈ Icc a b, ε • derivWithin y (Icc a b) t = G (x t, y t) := by
    have hfl := TauCeti.fundamental_lemma_calculus_of_variations_iff hab h3c
    constructor
    · intro h t ht
      exact sub_eq_zero.1 (hfl.1 (fun μy hμy ha hb ↦ by
        rw [← (hasDerivAt_slowFastAction_ly hab hF hG hx hy hΦ hlx hly hμy).deriv]
        exact h μy hμy ha hb) t ht)
    · intro h μy hμy ha hb
      rw [(hasDerivAt_slowFastAction_ly hab hF hG hx hy hΦ hlx hly hμy).deriv]
      exact hfl.2 (fun t ht ↦ sub_eq_zero.2 (h t ht)) μy hμy ha hb
  have h4 : (∀ μx : ℝ → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ 1 μx (Icc a b) → μx a = 0 →
      μx b = 0 →
      deriv (fun s : ℝ ↦ slowFastAction F G ε x y Φ (fun t ↦ lx t + s • μx t) ly a b) 0 = 0) ↔
      ∀ t ∈ Icc a b, derivWithin x (Icc a b) t = F (x t, y t) + Φ t := by
    have hfl := TauCeti.fundamental_lemma_calculus_of_variations_iff hab h4c
    constructor
    · intro h t ht
      have h0 := hfl.1 (fun μx hμx ha hb ↦ by
        rw [← (hasDerivAt_slowFastAction_lx hab hF hG hx hy hΦ hlx hly hμx).deriv]
        exact h μx hμx ha hb) t ht
      exact sub_eq_zero.1 (by rwa [sub_sub] at h0)
    · intro h μx hμx ha hb
      rw [(hasDerivAt_slowFastAction_lx hab hF hG hx hy hΦ hlx hly hμx).deriv]
      exact hfl.2 (fun t ht ↦ by rw [sub_sub, sub_eq_zero]; exact h t ht) μx hμx ha hb
  have h5 : (∀ ψ : ℝ → EuclideanSpace ℝ (Fin m), ContDiffOn ℝ 1 ψ (Icc a b) → ψ a = 0 → ψ b = 0 →
      deriv (fun s : ℝ ↦ slowFastAction F G ε x y (fun t ↦ Φ t + s • ψ t) lx ly a b) 0 = 0) ↔
      ∀ t ∈ Icc a b, Φ t = lx t := by
    have hfl := TauCeti.fundamental_lemma_calculus_of_variations_iff hab h5c
    constructor
    · intro h t ht
      exact sub_eq_zero.1 (hfl.1 (fun ψ hψ ha hb ↦ by
        rw [← (hasDerivAt_slowFastAction_phi hab hF hG hx hy hΦ hlx hly hψ).deriv]
        exact h ψ hψ ha hb) t ht)
    · intro h ψ hψ ha hb
      rw [(hasDerivAt_slowFastAction_phi hab hF hG hx hy hΦ hlx hly hψ).deriv]
      exact hfl.2 (fun t ht ↦ sub_eq_zero.2 (h t ht)) ψ hψ ha hb
  rw [h1, h2, h3, h4, h5]
  exact ⟨fun ⟨a1, a2, a3, a4, a5⟩ t ht ↦ ⟨a1 t ht, a2 t ht, a3 t ht, a4 t ht, a5 t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2.1, fun t ht ↦ (h t ht).2.2.1,
      fun t ht ↦ (h t ht).2.2.2.1, fun t ht ↦ (h t ht).2.2.2.2⟩⟩

/-- **Coordinate-sum form of the slow adjoint Euler–Lagrange equation.** -/
theorem eulerLagrangeX_iff_coord
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hlx : DifferentiableWithinAt ℝ lx (Icc a b) t)
    (hF : DifferentiableAt ℝ F (x t, y t)) (hG : DifferentiableAt ℝ G (x t, y t)) :
    derivWithin lx (Icc a b) t + (fderivX F (x t, y t)).adjoint (lx t) +
        (fderivX G (x t, y t)).adjoint (ly t) = 0 ↔
      ∀ i : Fin m, derivWithin (fun s ↦ lx s i) (Icc a b) t +
        (∑ j : Fin m, lx t j * partialX i (fun w ↦ F w j) (x t, y t)) +
        (∑ j : Fin n, ly t j * partialX i (fun w ↦ G w j) (x t, y t)) = 0 := by
  have hud := uniqueDiffOn_Icc hab t ht
  have hcoord : ∀ i : Fin m, derivWithin (fun s ↦ lx s i) (Icc a b) t =
      derivWithin lx (Icc a b) t i := fun i ↦ by
    have hd : HasDerivWithinAt (fun s ↦ lx s i) ((derivWithin lx (Icc a b) t) i) (Icc a b) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).hasFDerivAt.comp_hasDerivWithinAt t
        hlx.hasDerivWithinAt
    exact hd.derivWithin hud
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.zero_apply, hcoord i, adjoint_fderivX_apply hF,
    adjoint_fderivX_apply hG]

/-- **Coordinate-sum form of the fast adjoint Euler–Lagrange equation.** -/
theorem eulerLagrangeY_iff_coord
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hly : DifferentiableWithinAt ℝ ly (Icc a b) t)
    (hF : DifferentiableAt ℝ F (x t, y t)) (hG : DifferentiableAt ℝ G (x t, y t)) :
    ε • derivWithin ly (Icc a b) t + (fderivY G (x t, y t)).adjoint (ly t) +
        (fderivY F (x t, y t)).adjoint (lx t) = 0 ↔
      ∀ i : Fin n, ε * derivWithin (fun s ↦ ly s i) (Icc a b) t +
        (∑ j : Fin n, ly t j * partialY i (fun w ↦ G w j) (x t, y t)) +
        (∑ j : Fin m, lx t j * partialY i (fun w ↦ F w j) (x t, y t)) = 0 := by
  have hud := uniqueDiffOn_Icc hab t ht
  have hcoord : ∀ i : Fin n, derivWithin (fun s ↦ ly s i) (Icc a b) t =
      derivWithin ly (Icc a b) t i := fun i ↦ by
    have hd : HasDerivWithinAt (fun s ↦ ly s i) ((derivWithin ly (Icc a b) t) i) (Icc a b) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt.comp_hasDerivWithinAt t
        hly.hasDerivWithinAt
    exact hd.derivWithin hud
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hcoord i,
    adjoint_fderivY_apply hG, adjoint_fderivY_apply hF]

/-- **On-shell action identity.** Along any trajectory satisfying the dynamical constraints
`ε • ẏ = G(x, y)`, `ẋ = F(x, y) + Φ`, and `Φ = lx` on `Icc a b` (`a ≤ b`), the variational action
reduces to `(1 / 2) * ∫ t in a..b, ‖lx t‖ ^ 2`. -/
theorem slowFastAction_onShell
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a ≤ b)
    (hy_eq : ∀ t ∈ Icc a b, ε • derivWithin y (Icc a b) t = G (x t, y t))
    (hx_eq : ∀ t ∈ Icc a b, derivWithin x (Icc a b) t = F (x t, y t) + Φ t)
    (hΦ_eq : ∀ t ∈ Icc a b, Φ t = lx t) :
    slowFastAction F G ε x y Φ lx ly a b = (1 / 2 : ℝ) * ∫ t in a..b, ‖lx t‖ ^ 2 := by
  rw [slowFastAction_def, ← intervalIntegral.integral_const_mul]
  refine integral_congr_Icc hab fun t ht ↦ ?_
  rw [hx_eq t ht, hy_eq t ht, hΦ_eq t ht]; simp

end VariationalAction

section HamiltoniansAndSwitching

variable {m n : ℕ}

/-- **Reduced slow Hamiltonian** `H(x, lx) = ⟪F_slow x, lx⟫_ℝ + (1 / 2) * ‖lx‖ ^ 2`. -/
noncomputable def slowHamiltonian (F_slow : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x lx : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪F_slow x, lx⟫_ℝ + (1 / 2 : ℝ) * ‖lx‖ ^ 2

/-- Defining formula for `Papers.arxiv_1307_7581.slowHamiltonian`. -/
theorem slowHamiltonian_def (F_slow : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x lx : EuclideanSpace ℝ (Fin m)) :
    slowHamiltonian F_slow x lx = ⟪F_slow x, lx⟫_ℝ + (1 / 2 : ℝ) * ‖lx‖ ^ 2 := (rfl)

/-- The slow Hamiltonian vanishes when the conjugate momentum `lx` is zero. -/
@[simp, grind =] theorem slowHamiltonian_zero_right
    (F_slow : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    slowHamiltonian F_slow x 0 = 0 := by simp [slowHamiltonian_def]

/-- **Momentum partial gradient of the slow Hamiltonian.** `∇_{lx} H(x, lx) = F_slow x + lx`,
matching the slow position equation `ẋ = F_slow(x) + lx`. -/
theorem hasFDerivAt_slowHamiltonian_lx
    (F_slow : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x lx : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun p ↦ slowHamiltonian F_slow x p) (innerSL ℝ (F_slow x + lx)) lx := by
  have h1 : HasFDerivAt (fun p ↦ ⟪F_slow x, p⟫_ℝ) (innerSL ℝ (F_slow x)) lx :=
    (innerSL ℝ (F_slow x)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      (innerSL ℝ lx) lx := by
    have hn : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin m) ↦ ‖p‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ lx) lx := by
      have h := (hasFDerivAt_id lx).inner ℝ (hasFDerivAt_id lx)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv
        (ext fun v ↦ ?_)
      · exact (real_inner_self_eq_norm_sq p).symm
      · simp [innerSL_apply_apply, real_inner_comm]; ring
    refine (hn.const_mul (1 / 2 : ℝ)).congr_fderiv (ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv
    (ext fun v ↦ ?_)
  · exact (slowHamiltonian_def F_slow x p).symm
  · simp [innerSL_apply_apply]

/-- **Position partial gradient of the slow Hamiltonian.** For differentiable `F_slow`,
`∇_x H(x, lx) = (fderiv ℝ F_slow x)† lx`, matching the slow momentum equation
`l̇_x = -(fderiv ℝ F_slow x)† lx`. -/
theorem hasFDerivAt_slowHamiltonian_x
    {F_slow : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin m)} (hF : DifferentiableAt ℝ F_slow x)
    (lx : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun q ↦ slowHamiltonian F_slow q lx)
      (innerSL ℝ ((fderiv ℝ F_slow x).adjoint lx)) x := by
  have h1 : HasFDerivAt (fun q ↦ ⟪F_slow q, lx⟫_ℝ)
      ((innerSL ℝ lx).comp (fderiv ℝ F_slow x)) x := by
    have h := (innerSL ℝ lx).hasFDerivAt.comp x hF.hasFDerivAt
    have heq : (fun q ↦ ⟪lx, F_slow q⟫_ℝ) = fun q ↦ ⟪F_slow q, lx⟫_ℝ := by
      ext q; exact real_inner_comm _ _
    simpa [Function.comp_def, heq] using h
  have h2 := h1.add (hasFDerivAt_const ((1 / 2 : ℝ) * ‖lx‖ ^ 2) x)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)).congr_fderiv
    (ext fun v ↦ ?_)
  · exact (slowHamiltonian_def F_slow q lx).symm
  · simp [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- **Conservation of the slow Hamiltonian** along any solution of the slow Hamiltonian system
`ẋ = F_slow(x) + lx`, `l̇_x = -(fderiv ℝ F_slow x)† lx`. -/
theorem hasDerivAt_slowHamiltonian_eq_zero
    {F_slow : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {x lx : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hF : DifferentiableAt ℝ F_slow (x t))
    (hx : HasDerivAt x (F_slow (x t) + lx t) t)
    (hlx : HasDerivAt lx (-((fderiv ℝ F_slow (x t)).adjoint (lx t))) t) :
    HasDerivAt (fun s ↦ slowHamiltonian F_slow (x s) (lx s)) 0 t := by
  have hFx : HasDerivAt (fun s ↦ F_slow (x s))
      (fderiv ℝ F_slow (x t) (F_slow (x t) + lx t)) t :=
    hF.hasFDerivAt.comp_hasDerivAt t hx
  have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖lx s‖ ^ 2)
      (⟪lx t, -((fderiv ℝ F_slow (x t)).adjoint (lx t))⟫_ℝ) t := by
    have hn : HasDerivAt (fun s ↦ ‖lx s‖ ^ 2)
        (2 * ⟪lx t, -((fderiv ℝ F_slow (x t)).adjoint (lx t))⟫_ℝ) t := by
      have h := hlx.inner ℝ hlx
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · exact (real_inner_self_eq_norm_sq (lx s)).symm
      · rw [real_inner_comm (lx t)]; ring
    refine (hn.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
  refine ((hFx.inner ℝ hlx).add h2).congr_deriv ?_
  have hadj : ⟪(fderiv ℝ F_slow (x t)) (F_slow (x t) + lx t), lx t⟫_ℝ =
      ⟪F_slow (x t) + lx t, (fderiv ℝ F_slow (x t)).adjoint (lx t)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  rw [hadj, inner_neg_right, inner_neg_right, inner_add_left]
  ring

/-- Euclidean gradient vector of a scalar function `R : ℝᵐ → ℝ` at `x`. -/
noncomputable def gradR (R : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ fderiv ℝ R x (EuclideanSpace.single i 1))

/-- Defining formula for `Papers.arxiv_1307_7581.gradR`. -/
theorem gradR_def (R : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    gradR R x = WithLp.toLp 2 (fun i : Fin m ↦ fderiv ℝ R x (EuclideanSpace.single i 1)) := (rfl)

/-- Coordinate evaluation of `Papers.arxiv_1307_7581.gradR`. -/
@[simp, grind =] theorem gradR_apply (R : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    gradR R x i = fderiv ℝ R x (EuclideanSpace.single i 1) := (rfl)

/-- **Hamilton–Jacobi / Eikonal equivalence for the slow system.** Setting `lx = ∇R(x)` in the
zero-energy surface `slowHamiltonian F_slow x (gradR R x) = 0` is equivalent to the first-order
nonlinear Eikonal equation `∑ i, -(∂_{x_i} R) * F_i = (1 / 2) * ∑ i, (∂_{x_i} R) ^ 2`. -/
theorem slowHamiltonian_gradR_eq_zero_iff
    (F_slow : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (R : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    slowHamiltonian F_slow x (gradR R x) = 0 ↔
      ∑ i : Fin m, -(fderiv ℝ R x (EuclideanSpace.single i 1)) * F_slow x i =
        (1 / 2 : ℝ) * ∑ i : Fin m, (fderiv ℝ R x (EuclideanSpace.single i 1)) ^ 2 := by
  rw [slowHamiltonian_def, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [RCLike.inner_apply, conj_trivial, gradR_apply, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- **Expanded slow-fast Hamiltonian**
`H(x, y, lx, ly) = ⟪F (x, y), lx⟫_ℝ + (1 / 2) * ‖lx‖ ^ 2 + ⟪G (x, y), ly⟫_ℝ`. -/
noncomputable def expandedHamiltonian
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (lx : EuclideanSpace ℝ (Fin m)) (ly : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪F (x, y), lx⟫_ℝ + (1 / 2 : ℝ) * ‖lx‖ ^ 2 + ⟪G (x, y), ly⟫_ℝ

/-- Defining formula for `Papers.arxiv_1307_7581.expandedHamiltonian`. -/
theorem expandedHamiltonian_def
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
    (lx : EuclideanSpace ℝ (Fin m)) (ly : EuclideanSpace ℝ (Fin n)) :
    expandedHamiltonian F G x y lx ly =
      ⟪F (x, y), lx⟫_ℝ + (1 / 2 : ℝ) * ‖lx‖ ^ 2 + ⟪G (x, y), ly⟫_ℝ := (rfl)

/-- The expanded Hamiltonian vanishes when both conjugate momenta vanish. -/
@[simp, grind =] theorem expandedHamiltonian_zero_momenta
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    expandedHamiltonian F G x y 0 0 = 0 := by simp [expandedHamiltonian_def]

/-- **Conservation of the expanded Hamiltonian** along any solution of the five Euler–Lagrange
equations (for arbitrary `ε : ℝ`, including the singular limit `ε = 0`). -/
theorem hasDerivAt_expandedHamiltonian_eq_zero
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {x' lx' : EuclideanSpace ℝ (Fin m)} {y' ly' : EuclideanSpace ℝ (Fin n)} {ε t : ℝ}
    (hF : DifferentiableAt ℝ F (x t, y t)) (hG : DifferentiableAt ℝ G (x t, y t))
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hlx : HasDerivAt lx lx' t) (hly : HasDerivAt ly ly' t)
    (h1 : lx' + (fderivX F (x t, y t)).adjoint (lx t) +
      (fderivX G (x t, y t)).adjoint (ly t) = 0)
    (h2 : ε • ly' + (fderivY G (x t, y t)).adjoint (ly t) +
      (fderivY F (x t, y t)).adjoint (lx t) = 0)
    (h3 : ε • y' = G (x t, y t))
    (h4 : x' = F (x t, y t) + Φ t)
    (h5 : Φ t = lx t) :
    HasDerivAt (fun s ↦ expandedHamiltonian F G (x s) (y s) (lx s) (ly s)) 0 t := by
  have hz : HasDerivAt (fun s ↦ (x s, y s)) (x', y') t := hx.prodMk hy
  have hFz : HasDerivAt (fun s ↦ F (x s, y s)) (fderiv ℝ F (x t, y t) (x', y')) t :=
    hF.hasFDerivAt.comp_hasDerivAt t hz
  have hGz : HasDerivAt (fun s ↦ G (x s, y s)) (fderiv ℝ G (x t, y t) (x', y')) t :=
    hG.hasFDerivAt.comp_hasDerivAt t hz
  have hFsplit : fderiv ℝ F (x t, y t) (x', y') =
      fderivX F (x t, y t) x' + fderivY F (x t, y t) y' := by
    have hxy : (x', y') =
        (x', (0 : EuclideanSpace ℝ (Fin n))) + ((0 : EuclideanSpace ℝ (Fin m)), y') := by simp
    rw [hxy, map_add]; rfl
  have hGsplit : fderiv ℝ G (x t, y t) (x', y') =
      fderivX G (x t, y t) x' + fderivY G (x t, y t) y' := by
    have hxy : (x', y') =
        (x', (0 : EuclideanSpace ℝ (Fin n))) + ((0 : EuclideanSpace ℝ (Fin m)), y') := by simp
    rw [hxy, map_add]; rfl
  have hterm2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖lx s‖ ^ 2) (⟪lx t, lx'⟫_ℝ) t := by
    have hn : HasDerivAt (fun s ↦ ‖lx s‖ ^ 2) (2 * ⟪lx t, lx'⟫_ℝ) t := by
      have h := hlx.inner ℝ hlx
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · exact (real_inner_self_eq_norm_sq (lx s)).symm
      · rw [real_inner_comm (lx t)]; ring
    refine (hn.const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
  refine (((hFz.inner ℝ hlx).add hterm2).add (hGz.inner ℝ hly)).congr_deriv ?_
  have hlx'_eq : lx' = -((fderivX F (x t, y t)).adjoint (lx t) +
      (fderivX G (x t, y t)).adjoint (ly t)) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_assoc] at h1)
  have hly'_eq : (fderivY G (x t, y t)).adjoint (ly t) +
      (fderivY F (x t, y t)).adjoint (lx t) = -(ε • ly') :=
    eq_neg_of_add_eq_zero_right (by rwa [add_assoc] at h2)
  have hx'_eq : x' = F (x t, y t) + lx t := by rw [h4, h5]
  have hFX : ⟪fderivX F (x t, y t) x', lx t⟫_ℝ = ⟪x', (fderivX F (x t, y t)).adjoint (lx t)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have hFY : ⟪fderivY F (x t, y t) y', lx t⟫_ℝ = ⟪y', (fderivY F (x t, y t)).adjoint (lx t)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have hGX : ⟪fderivX G (x t, y t) x', ly t⟫_ℝ = ⟪x', (fderivX G (x t, y t)).adjoint (ly t)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have hGY : ⟪fderivY G (x t, y t) y', ly t⟫_ℝ = ⟪y', (fderivY G (x t, y t)).adjoint (ly t)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  rw [hFsplit, hGsplit, inner_add_left, inner_add_left, hFX, hFY, hGX, hGY]
  have hsumX : ⟪x', (fderivX F (x t, y t)).adjoint (lx t)⟫_ℝ +
      ⟪x', (fderivX G (x t, y t)).adjoint (ly t)⟫_ℝ +
      ⟪F (x t, y t), lx'⟫_ℝ + ⟪lx t, lx'⟫_ℝ = 0 := by
    rw [add_assoc _ ⟪F (x t, y t), lx'⟫_ℝ _, ← inner_add_right, ← inner_add_left, ← hx'_eq,
      hlx'_eq, inner_neg_right, add_neg_cancel]
  have hsumY : ⟪y', (fderivY F (x t, y t)).adjoint (lx t)⟫_ℝ +
      ⟪y', (fderivY G (x t, y t)).adjoint (ly t)⟫_ℝ + ⟪G (x t, y t), ly'⟫_ℝ = 0 := by
    rw [← inner_add_right, add_comm ((fderivY F (x t, y t)).adjoint (lx t)), hly'_eq, ← h3,
      inner_neg_right, real_inner_smul_right, real_inner_smul_left]; ring
  linarith

/-- **Zero-energy Maupertuis identity.** Whenever `expandedHamiltonian F G x y lx ly = 0` and the
on-shell velocity relations `x' = F (x, y) + lx` and `ε • y' = G (x, y)` hold, the quadratic
action density `(1 / 2) * ‖lx‖ ^ 2` equals the canonical form `⟪lx, x'⟫_ℝ + ε * ⟪ly, y'⟫_ℝ`. -/
theorem maupertuis_of_expandedHamiltonian_eq_zero
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x lx x' : EuclideanSpace ℝ (Fin m)} {y ly y' : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hH : expandedHamiltonian F G x y lx ly = 0)
    (hx' : x' = F (x, y) + lx) (hy' : ε • y' = G (x, y)) :
    (1 / 2 : ℝ) * ‖lx‖ ^ 2 = ⟪lx, x'⟫_ℝ + ε * ⟪ly, y'⟫_ℝ := by
  rw [expandedHamiltonian_def, real_inner_comm lx (F (x, y)),
    real_inner_comm ly (G (x, y))] at hH
  rw [hx', inner_add_right, real_inner_self_eq_norm_sq, ← real_inner_smul_right, hy']
  linarith

/-- **Integral Maupertuis identity** for the variational action on `[a, b]` (`a ≤ b`) along a
zero-energy on-shell trajectory. -/
theorem slowFastAction_eq_maupertuis_integral
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x Φ lx : ℝ → EuclideanSpace ℝ (Fin m)} {y ly : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε a b : ℝ} (hab : a ≤ b)
    (hH : ∀ t ∈ Icc a b, expandedHamiltonian F G (x t) (y t) (lx t) (ly t) = 0)
    (hy_eq : ∀ t ∈ Icc a b, ε • derivWithin y (Icc a b) t = G (x t, y t))
    (hx_eq : ∀ t ∈ Icc a b, derivWithin x (Icc a b) t = F (x t, y t) + Φ t)
    (hΦ_eq : ∀ t ∈ Icc a b, Φ t = lx t) :
    slowFastAction F G ε x y Φ lx ly a b =
      ∫ t in a..b, (⟪lx t, derivWithin x (Icc a b) t⟫_ℝ +
        ε * ⟪ly t, derivWithin y (Icc a b) t⟫_ℝ) := by
  rw [slowFastAction_onShell hab hy_eq hx_eq hΦ_eq, ← intervalIntegral.integral_const_mul]
  refine integral_congr_Icc hab fun t ht ↦ ?_
  exact maupertuis_of_expandedHamiltonian_eq_zero (hH t ht)
    (by rw [hx_eq t ht, hΦ_eq t ht]) (hy_eq t ht)

/-- **Mean switching time scaling** `T_S(c, D, R) = c * exp (R / (2 * D))`. -/
noncomputable def switchingTime (c D R : ℝ) : ℝ :=
  c * Real.exp (R / (2 * D))

/-- Defining formula for `Papers.arxiv_1307_7581.switchingTime`. -/
theorem switchingTime_def (c D R : ℝ) :
    switchingTime c D R = c * Real.exp (R / (2 * D)) := (rfl)

/-- For zero action `R = 0`, the switching time equals the prefactor `c`. -/
@[simp, grind =] theorem switchingTime_zero_action (c D : ℝ) :
    switchingTime c D 0 = c := by simp [switchingTime_def]

/-- The switching time is strictly positive whenever the prefactor `c` is strictly positive. -/
theorem switchingTime_pos {c : ℝ} (hc : 0 < c) (D R : ℝ) :
    0 < switchingTime c D R := mul_pos hc (Real.exp_pos _)

/-- **Base-10 logarithmic switching-time scaling.** For `0 < c` and `D ≠ 0`,
`log₁₀(switchingTime c D R)` is affine in `1 / D` with slope `R / (2 * log 10)` and intercept
`log₁₀(c)`. -/
theorem logb_ten_switchingTime {c D : ℝ} (hc : 0 < c) (hD : D ≠ 0) (R : ℝ) :
    Real.logb 10 (switchingTime c D R) =
      (R / (2 * Real.log 10)) * (1 / D) + Real.logb 10 c := by
  rw [switchingTime_def, Real.logb, Real.logb, Real.log_mul hc.ne' (Real.exp_ne_zero _),
    Real.log_exp]
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hD, hlog10]; ring

end HamiltoniansAndSwitching

end Papers.arxiv_1307_7581
