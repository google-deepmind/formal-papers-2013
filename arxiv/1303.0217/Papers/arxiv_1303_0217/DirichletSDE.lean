module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Bakosi, J. R. Ristorcelli, "A stochastic
   diffusion process for the Dirichlet distribution", arXiv:1303.0217,
   https://arxiv.org/abs/1303.0217. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
public import Papers.arxiv_1303_0217.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Admissibility, Gardiner Potential Equivalence, and Dirichlet Stationarity (`arXiv:1303.0217`)

Formalization of Section 3 (admissibility constraints, potential-condition characterization, and
stationary Fokker–Planck theorem for general $N$) of J. Bakosi and J. R. Ristorcelli,
*A stochastic diffusion process for the Dirichlet distribution*, `arXiv:1303.0217` (`md-1.2.tex`,
LA-UR-12-26980, *Int. J. Stoch. Anal.*, 2013):

1. **Admissibility constraints on the diffusion covariance** (`dirichletDiffusionCov_isSymm`,
   `dirichletDiffusionCov_eq_root_mul_transpose`, `posSemidef_dirichletDiffusionCov`,
   `posDef_dirichletDiffusionCov`, `det_dirichletDiffusionCov_ne_zero`): establishes symmetry, the
   square-root factorization $b(y) b(y)^\top = B(y)$, positive semidefiniteness on
   `closedSimplexChartRegion`, and strict positive definiteness and invertibility ($\det B \ne 0$)
   on `dirichletChartRegion` (Constraint 1, lines 239–248).
2. **Gardiner potential representation and equivalence**
   (`dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential`,
   `coordPartial_dirichletPotential_eq`, `coordPartial_log_dirichletChartPDFReal_eq`,
   `fokkerPlanckPotentialForce_dirichlet_eq`, `satisfiesPotentialCondition_dirichlet_iff`): proves
   $\mathscr{D}(y) = C \exp(-\phi(y))$ on the open simplex and shows that Gardiner's potential
   condition holds if and only if $\omega_\alpha = \frac{b_\alpha}{\kappa_\alpha} S_\alpha$ and
   $\omega_{i_0} = \frac{b_\alpha}{\kappa_\alpha}(1 - S_\alpha)$ for every $\alpha \ne i_0$
   (Eqs. 7–13, forcing compatibility).
3. **Vanishing current, stationary Fokker–Planck theorem, and joint non-vacuity**
   (`fokkerPlanckCurrent_dirichlet_eq_zero`, `fokkerPlanckOperator_dirichlet_eq_zero`,
   `fokkerPlanckOperator_dirichlet_of_compat`, `dirichletDiffusion_nonvacuous_witness_fin_three`):
   proves that `TauCeti.Probability.dirichletChartPDFReal` has identically zero probability current
   and solves the stationary Fokker–Planck equation $\mathcal{L}^*_{a, B} \mathscr{D} = 0$
   throughout `dirichletChartRegion`, together with an explicit asymmetric $N = 3$ witness.

## Main declarations

* `Papers.arxiv_1303_0217.dirichletDiffusionCov_isSymm`,
  `Papers.arxiv_1303_0217.dirichletDiffusionCov_eq_root_mul_transpose`,
  `Papers.arxiv_1303_0217.posSemidef_dirichletDiffusionCov`,
  `Papers.arxiv_1303_0217.posDef_dirichletDiffusionCov`,
  `Papers.arxiv_1303_0217.det_dirichletDiffusionCov_ne_zero`: admissibility constraints on $B$.
* `Papers.arxiv_1303_0217.dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential`,
  `Papers.arxiv_1303_0217.coordPartial_dirichletPotential_eq`,
  `Papers.arxiv_1303_0217.coordPartial_log_dirichletChartPDFReal_eq`,
  `Papers.arxiv_1303_0217.fokkerPlanckPotentialForce_dirichlet_eq`,
  `Papers.arxiv_1303_0217.satisfiesPotentialCondition_dirichlet_iff`: potential representation and
  iff characterization of Eqs. (12)–(13).
* `Papers.arxiv_1303_0217.fokkerPlanckCurrent_dirichlet_eq_zero`,
  `Papers.arxiv_1303_0217.fokkerPlanckOperator_dirichlet_eq_zero`,
  `Papers.arxiv_1303_0217.fokkerPlanckOperator_dirichlet_of_compat`,
  `Papers.arxiv_1303_0217.dirichletDiffusion_nonvacuous_witness_fin_three`: stationary
  Fokker–Planck theorem and asymmetric $N = 3$ non-vacuity witness.

## Source correspondence

Corresponds to `md-1.2.tex` (`arXiv:1303.0217`):
* Section 3, Constraints 1–2 and Eqs. `(5)`–`(13)` (`\label{eq:Ito}`, lines 189–326):
  `dirichletDiffusionCov_isSymm`,
  `dirichletDiffusionCov_eq_root_mul_transpose`, `posSemidef_dirichletDiffusionCov`,
  `posDef_dirichletDiffusionCov`, `det_dirichletDiffusionCov_ne_zero`,
  `dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential`,
  `satisfiesPotentialCondition_dirichlet_iff`, `fokkerPlanckCurrent_dirichlet_eq_zero`,
  `fokkerPlanckOperator_dirichlet_eq_zero`, `fokkerPlanckOperator_dirichlet_of_compat`.

## Formalization Notes

None for the Section 3 potential derivation and stationarity theorem (see `Defs.lean` and
`README.md#formalization-notes` for the Section 2 corner-drift boundary note).
-/

public section

namespace Papers.arxiv_1303_0217

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

section ConstraintsAndPotential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of the Dirichlet diffusion covariance matrix field `dirichletDiffusionCov`. -/
theorem dirichletDiffusionCov_isSymm (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) :
    (dirichletDiffusionCov i₀ κ y).IsSymm := by
  rw [dirichletDiffusionCov_apply]
  exact Matrix.isSymm_diagonal _

/-- On the closed simplex with $\kappa_\alpha \ge 0$, the SDE diffusion root satisfies
$b(y) b(y)^\top = B(y)$ (Constraint 1a). -/
theorem dirichletDiffusionCov_eq_root_mul_transpose {i₀ : ι} {κ : {i // i ≠ i₀} → ℝ}
    (hκ : ∀ α, 0 ≤ κ α) {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ closedSimplexChartRegion i₀) :
    dirichletDiffusionRoot i₀ κ y * (dirichletDiffusionRoot i₀ κ y)ᵀ =
      dirichletDiffusionCov i₀ κ y := by
  rw [mem_closedSimplexChartRegion_iff] at hy
  rw [dirichletDiffusionRoot_apply, dirichletDiffusionCov_apply, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext α
  have hvar : 0 ≤ dirichletDiffusionVar i₀ κ y α := by
    rw [dirichletDiffusionVar_apply, dirichletChart_apply_self]
    exact mul_nonneg (mul_nonneg (hκ α) (hy.1 α)) (sub_nonneg.mpr hy.2)
  exact Real.mul_self_sqrt hvar

/-- On the closed simplex with $\kappa_\alpha \ge 0$, the Dirichlet diffusion covariance matrix
$B(y)$ is symmetric positive semidefinite (Constraint 1). -/
theorem posSemidef_dirichletDiffusionCov {i₀ : ι} {κ : {i // i ≠ i₀} → ℝ}
    (hκ : ∀ α, 0 ≤ κ α) {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ closedSimplexChartRegion i₀) :
    (dirichletDiffusionCov i₀ κ y).PosSemidef := by
  rw [mem_closedSimplexChartRegion_iff] at hy
  rw [dirichletDiffusionCov_apply]
  refine Matrix.PosSemidef.diagonal fun α ↦ ?_
  rw [dirichletDiffusionVar_apply, dirichletChart_apply_self]
  exact mul_nonneg (mul_nonneg (hκ α) (hy.1 α)) (sub_nonneg.mpr hy.2)

/-- On the open simplex `TauCeti.Probability.dirichletChartRegion` with $\kappa_\alpha > 0$,
$B(y)$ is symmetric positive definite (Constraint 1). -/
theorem posDef_dirichletDiffusionCov {i₀ : ι} {κ : {i // i ≠ i₀} → ℝ}
    (hκ : ∀ α, 0 < κ α) {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    (dirichletDiffusionCov i₀ κ y).PosDef := by
  obtain ⟨hy1, hy2⟩ := mem_dirichletChartRegion_iff.mp hy
  rw [dirichletDiffusionCov_apply]
  refine Matrix.PosDef.diagonal fun α ↦ ?_
  rw [dirichletDiffusionVar_apply, dirichletChart_apply_self]
  exact mul_pos (mul_pos (hκ α) (hy1 α)) (sub_pos.mpr hy2)

/-- On the open simplex `TauCeti.Probability.dirichletChartRegion` with $\kappa_\alpha \ne 0$,
$\det B(y) \ne 0$, so $B(y)^{-1}$ exists (Constraint 1). -/
theorem det_dirichletDiffusionCov_ne_zero {i₀ : ι} {κ : {i // i ≠ i₀} → ℝ}
    (hκ : ∀ α, κ α ≠ 0) {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    (dirichletDiffusionCov i₀ κ y).det ≠ 0 := by
  obtain ⟨hy1, hy2⟩ := mem_dirichletChartRegion_iff.mp hy
  rw [dirichletDiffusionCov_apply, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro α _
  rw [dirichletDiffusionVar_apply, dirichletChart_apply_self]
  exact mul_ne_zero (mul_ne_zero (hκ α) (hy1 α).ne') (sub_pos.mpr hy2).ne'

/-- On the open simplex, the Dirichlet density equals $C \exp(-\phi(y))$ with normalizing constant
$C = \frac{\Gamma(\sum_i \omega_i)}{\prod_i \Gamma(\omega_i)} > 0$ (Eqs. 8–11). -/
theorem dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential (ω : ι → ℝ) {i₀ : ι}
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    dirichletChartPDFReal ω i₀ y =
      (Real.Gamma (∑ i, ω i) / ∏ i, Real.Gamma (ω i)) *
        Real.exp (-dirichletPotential ω i₀ y) := by
  rw [dirichletChartPDFReal_eq_prod_dirichletChart ω hy, dirichletPotential_apply, neg_neg,
    Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos : 0 < dirichletChart i₀ y i := dirichletChart_pos hy i
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Single-coordinate derivative of the eliminated coordinate $t \mapsto Y_{i_0}(y[\beta \mapsto
t])$ is $-1$. -/
lemma hasDerivAt_dirichletChart_self_update (i₀ : ι) (y : {i // i ≠ i₀} → ℝ)
    (β : {i // i ≠ i₀}) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ dirichletChart i₀ (Function.update y β s) i₀) (-1) t := by
  have heq : (fun s : ℝ ↦ dirichletChart i₀ (Function.update y β s) i₀) =
      fun s : ℝ ↦ (1 - ∑ j ∈ Finset.univ.erase β, y j) + (-s) := by
    ext s
    rw [dirichletChart_apply_self, ← Finset.add_sum_erase Finset.univ (Function.update y β s)
      (Finset.mem_univ β), Function.update_self]
    have hsum : ∑ j ∈ Finset.univ.erase β, Function.update y β s j =
        ∑ j ∈ Finset.univ.erase β, y j := Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]
    ring
  rw [heq]
  exact ((hasDerivAt_id t).neg).const_add (1 - ∑ j ∈ Finset.univ.erase β, y j)

/-- Differentiability of $t \mapsto Y_{i_0}(y[\beta \mapsto t])$ along axis $\beta$. -/
lemma differentiableAt_dirichletChart_self (i₀ : ι) (y : {i // i ≠ i₀} → ℝ)
    (β : {i // i ≠ i₀}) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ dirichletChart i₀ (Function.update y β s) i₀) t :=
  (hasDerivAt_dirichletChart_self_update i₀ y β t).differentiableAt

/-- Local agreement of `ProbabilityTheory.fokkerPlanckCurrent` for densities equal on an open
domain $U$. -/
theorem fokkerPlanckCurrent_congr_of_eqOn {i₀ : ι}
    {a : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ)}
    {B : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ}
    {F G : ({i // i ≠ i₀} → ℝ) → ℝ} {U : Set ({i // i ≠ i₀} → ℝ)}
    (hU : IsOpen U) (hFG : ∀ y ∈ U, F y = G y) {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ U)
    (α : {i // i ≠ i₀}) :
    fokkerPlanckCurrent a B F x α = fokkerPlanckCurrent a B G x α := by
  have hevF : F =ᶠ[𝓝 x] G := Filter.eventually_of_mem (hU.mem_nhds hx) hFG
  simp only [fokkerPlanckCurrent_apply, hFG x hx]
  congr 2
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  refine coordPartial_congr_of_eventuallyEq β ?_
  exact hevF.mono fun y hy ↦ by dsimp only; rw [hy]

/-- Local agreement of `ProbabilityTheory.fokkerPlanckOperator` for densities equal on an open
domain $U$. -/
theorem fokkerPlanckOperator_congr_of_eqOn {i₀ : ι}
    {a : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ)}
    {B : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ}
    {F G : ({i // i ≠ i₀} → ℝ) → ℝ} {U : Set ({i // i ≠ i₀} → ℝ)}
    (hU : IsOpen U) (hFG : ∀ y ∈ U, F y = G y) {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ U) :
    fokkerPlanckOperator a B F x = fokkerPlanckOperator a B G x := by
  have hevF : F =ᶠ[𝓝 x] G := Filter.eventually_of_mem (hU.mem_nhds hx) hFG
  simp only [fokkerPlanckOperator_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact coordPartial_congr_of_eventuallyEq α (hevF.mono fun y hy ↦ by dsimp only; rw [hy])
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    refine coordPartial_congr_of_eventuallyEq α ?_
    refine Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ ?_
    have hev_y : F =ᶠ[𝓝 y] G := Filter.eventually_of_mem (hU.mem_nhds hy) hFG
    exact coordPartial_congr_of_eventuallyEq β (hev_y.mono fun z hz ↦ by dsimp only; rw [hz])

/-- Derivative of `dirichletPotential ω i₀` along coordinate axis $\beta$ on the open simplex. -/
theorem hasDerivAt_dirichletPotential (ω : ι → ℝ) {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ dirichletChartRegion i₀) (β : {i // i ≠ i₀}) :
    HasDerivAt (fun t : ℝ ↦ dirichletPotential ω i₀ (Function.update y β t))
      (-((ω β - 1) / y β - (ω i₀ - 1) / dirichletChart i₀ y i₀)) (y β) := by
  obtain ⟨hy1, _⟩ := mem_dirichletChartRegion_iff.mp hy
  have hterm : ∀ i : ι, HasDerivAt
      (fun t : ℝ ↦ (ω i - 1) * Real.log (dirichletChart i₀ (Function.update y β t) i))
      (if i = (β : ι) then (ω β - 1) / y β
       else if i = i₀ then -((ω i₀ - 1) / dirichletChart i₀ y i₀)
       else 0) (y β) := by
    intro i
    by_cases hiβ : i = (β : ι)
    · have heq : (fun t : ℝ ↦ (ω i - 1) *
            Real.log (dirichletChart i₀ (Function.update y β t) i)) =
          fun t : ℝ ↦ (ω β - 1) * Real.log t := by
        ext t
        rw [hiβ, dirichletChart_apply_coe, Function.update_self]
      rw [heq, ite_eq_left hiβ]
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_id (y β)).log (hy1 β).ne').const_mul (ω β - 1)
    · by_cases hii₀ : i = i₀
      · rw [ite_eq_right hiβ, ite_eq_left hii₀]
        have heq_i₀ : (fun t : ℝ ↦ (ω i - 1) *
              Real.log (dirichletChart i₀ (Function.update y β t) i)) =
            fun t : ℝ ↦ (ω i₀ - 1) *
              Real.log (dirichletChart i₀ (Function.update y β t) i₀) := by
          rw [hii₀]
        rw [heq_i₀]
        have hself := hasDerivAt_dirichletChart_self_update i₀ y β (y β)
        have hne : dirichletChart i₀ (Function.update y β (y β)) i₀ ≠ 0 := by
          rw [Function.update_eq_self]
          exact (dirichletChart_pos hy i₀).ne'
        have hlog := (hself.log hne).const_mul (ω i₀ - 1)
        rw [Function.update_eq_self] at hlog
        convert hlog using 1
        ring
      · rw [ite_eq_right hiβ, ite_eq_right hii₀]
        have hconst : (fun t : ℝ ↦ (ω i - 1) *
              Real.log (dirichletChart i₀ (Function.update y β t) i)) =
            fun _ ↦ (ω i - 1) * Real.log (y ⟨i, hii₀⟩) := by
          ext t
          rw [dirichletChart_apply_of_ne i₀ _ hii₀,
            Function.update_of_ne (fun h ↦ hiβ (congrArg Subtype.val h))]
        rw [hconst]
        exact hasDerivAt_const (y β) _
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_eq :
      (∑ i : ι, if i = (β : ι) then (ω β - 1) / y β
        else if i = i₀ then -((ω i₀ - 1) / dirichletChart i₀ y i₀) else 0) =
      (ω β - 1) / y β - (ω i₀ - 1) / dirichletChart i₀ y i₀ := by
    have hsplit : ∀ i : ι,
        (if i = (β : ι) then (ω β - 1) / y β
          else if i = i₀ then -((ω i₀ - 1) / dirichletChart i₀ y i₀) else 0) =
        (if i = (β : ι) then (ω β - 1) / y β else 0) +
          (if i = i₀ then -((ω i₀ - 1) / dirichletChart i₀ y i₀) else 0) := fun i ↦ by
      by_cases hb : i = (β : ι)
      · simp [hb, β.2]
      · simp [hb]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hsum_eq] at hsum
  have hneg := hsum.fun_neg
  have hfun : (fun x ↦ -∑ i : ι, (ω i - 1) *
      Real.log (dirichletChart i₀ (Function.update y β x) i)) =
      fun t : ℝ ↦ dirichletPotential ω i₀ (Function.update y β t) := by
    ext t
    rw [dirichletPotential_apply]
  rwa [hfun] at hneg

/-- Axis differentiability of `dirichletPotential` on `TauCeti.Probability.dirichletChartRegion`. -/
lemma differentiableAt_dirichletPotential (ω : ι → ℝ) {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ dirichletChartRegion i₀) (β : {i // i ≠ i₀}) :
    DifferentiableAt ℝ (fun t : ℝ ↦ dirichletPotential ω i₀ (Function.update y β t)) (y β) :=
  (hasDerivAt_dirichletPotential ω hy β).differentiableAt

/-- Negative gradient of the Dirichlet potential on the open simplex:
$-\partial_\beta \phi(y) = \frac{\omega_\beta - 1}{y_\beta} - \frac{\omega_{i_0} - 1}{Y_{i_0}(y)}$.
-/
theorem coordPartial_dirichletPotential_eq (ω : ι → ℝ) {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ dirichletChartRegion i₀) (β : {i // i ≠ i₀}) :
    -coordPartial β (dirichletPotential ω i₀) y =
      (ω β - 1) / y β - (ω i₀ - 1) / dirichletChart i₀ y i₀ := by
  rw [coordPartial_eq_deriv_update, (hasDerivAt_dirichletPotential ω hy β).deriv]
  ring

/-- Logarithmic gradient of `TauCeti.Probability.dirichletChartPDFReal` on the open simplex
(Eq. 7 LHS). -/
theorem coordPartial_log_dirichletChartPDFReal_eq {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) {i₀ : ι}
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) (β : {i // i ≠ i₀}) :
    coordPartial β (fun z ↦ Real.log (dirichletChartPDFReal ω i₀ z)) y =
      (ω β - 1) / y β - (ω i₀ - 1) / dirichletChart i₀ y i₀ := by
  let C : ℝ := Real.Gamma (∑ i, ω i) / ∏ i, Real.Gamma (ω i)
  have hC : 0 < C := div_pos
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hω i) ⟨i₀, Finset.mem_univ i₀⟩))
    (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hω i))
  have hev : (fun z ↦ Real.log (dirichletChartPDFReal ω i₀ z)) =ᶠ[𝓝 y]
      fun z ↦ Real.log C - dirichletPotential ω i₀ z := by
    refine Filter.eventually_of_mem ((isOpen_dirichletChartRegion i₀).mem_nhds hy) fun z hz ↦ ?_
    dsimp only
    rw [dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential ω hz,
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [coordPartial_congr_of_eventuallyEq β hev,
    coordPartial_sub_at β (differentiableAt_const _) (differentiableAt_dirichletPotential ω hy β),
    coordPartial_const, zero_sub, coordPartial_dirichletPotential_eq ω hy β]

/-- Derivative of the diagonal diffusion entry $z \mapsto \kappa_\beta z_\beta Y_{i_0}(z)$ along
axis $\beta$ is $\kappa_\beta (Y_{i_0}(y) - y_\beta)$. -/
theorem coordPartial_dirichletDiffusionVar_eq (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) (β : {i // i ≠ i₀}) :
    coordPartial β (fun z ↦ dirichletDiffusionVar i₀ κ z β) y =
      κ β * (dirichletChart i₀ y i₀ - y β) := by
  rw [coordPartial_eq_deriv_update]
  have hself := hasDerivAt_dirichletChart_self_update i₀ y β (y β)
  have hid : HasDerivAt (fun t : ℝ ↦ Function.update y β t β) 1 (y β) := by
    simp only [Function.update_self]
    exact hasDerivAt_id (y β)
  have hmul : HasDerivAt (fun t : ℝ ↦ κ β * Function.update y β t β *
      dirichletChart i₀ (Function.update y β t) i₀)
      ((κ β * 1) * dirichletChart i₀ (Function.update y β (y β)) i₀ +
        κ β * Function.update y β (y β) β * (-1)) (y β) :=
    (hid.const_mul (κ β)).mul hself
  rw [Function.update_eq_self] at hmul
  rw [dirichletDiffusionVar_def]
  exact hmul.deriv.trans (by ring)

/-- Explicit formula for Gardiner's potential force vector of the Dirichlet diffusion on
`TauCeti.Probability.dirichletChartRegion`. -/
theorem fokkerPlanckPotentialForce_dirichlet_eq {i₀ : ι} (b : {i // i ≠ i₀} → ℝ)
    {κ : {i // i ≠ i₀} → ℝ} (hκ : ∀ α, κ α ≠ 0) (S : {i // i ≠ i₀} → ℝ)
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) (β : {i // i ≠ i₀}) :
    fokkerPlanckPotentialForce (dirichletDiffusionDrift i₀ b S)
      (dirichletDiffusionCov i₀ κ) y β =
      ((b β / κ β) * S β - 1) / y β -
        ((b β / κ β) * (1 - S β) - 1) / dirichletChart i₀ y i₀ := by
  obtain ⟨hy1, _⟩ := mem_dirichletChartRegion_iff.mp hy
  have hd : ∀ α : {i // i ≠ i₀}, dirichletDiffusionVar i₀ κ y α ≠ 0 := fun α ↦ by
    rw [dirichletDiffusionVar_apply]
    exact mul_ne_zero (mul_ne_zero (hκ α) (hy1 α).ne') (dirichletChart_pos hy i₀).ne'
  rw [dirichletDiffusionCov_def, fokkerPlanckPotentialForce_diagonal
    (dirichletDiffusionDrift i₀ b S) (dirichletDiffusionVar i₀ κ) hd β,
    coordPartial_dirichletDiffusionVar_eq, dirichletDiffusionDrift_apply,
    dirichletDiffusionVar_apply]
  have hκβ : κ β ≠ 0 := hκ β
  have hyβ : y β ≠ 0 := (hy1 β).ne'
  have hy0 : dirichletChart i₀ y i₀ ≠ 0 := (dirichletChart_pos hy i₀).ne'
  field_simp
  ring

/-- **Characterization of Gardiner's potential condition (Eqs. 7, 12, and 13)**: for $\kappa_\alpha
\ne 0$ and $\omega_i > 0$, `(dirichletDiffusionDrift, dirichletDiffusionCov,
dirichletChartPDFReal ω i₀)` satisfies `SatisfiesPotentialCondition` on the open simplex if and only
if $\omega_\alpha = \frac{b_\alpha}{\kappa_\alpha} S_\alpha$ and
$\omega_{i_0} = \frac{b_\alpha}{\kappa_\alpha}(1 - S_\alpha)$ for every $\alpha \ne i_0$ (which in
particular forces `SatisfiesDirichletCompat b κ S`). -/
theorem satisfiesPotentialCondition_dirichlet_iff {i₀ : ι} (b : {i // i ≠ i₀} → ℝ)
    {κ : {i // i ≠ i₀} → ℝ} (hκ : ∀ α, κ α ≠ 0) (S : {i // i ≠ i₀} → ℝ) {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) :
    SatisfiesPotentialCondition (dirichletDiffusionDrift i₀ b S)
      (dirichletDiffusionCov i₀ κ) (dirichletChartPDFReal ω i₀) (dirichletChartRegion i₀) ↔
      ∀ α : {i // i ≠ i₀},
        ω α = (b α / κ α) * S α ∧ ω i₀ = (b α / κ α) * (1 - S α) := by
  rw [satisfiesPotentialCondition_iff]
  constructor
  · intro hpot α
    obtain ⟨y, hy⟩ := nonempty_dirichletChartRegion i₀
    obtain ⟨hy1, hy2⟩ := mem_dirichletChartRegion_iff.mp hy
    let y' : {i // i ≠ i₀} → ℝ := fun j ↦ y j / 2
    have hy' : y' ∈ dirichletChartRegion i₀ := by
      refine mem_dirichletChartRegion_iff.mpr ⟨fun j ↦ half_pos (hy1 j), ?_⟩
      simp only [y', ← Finset.sum_div]
      linarith
    have he1 := hpot y hy α
    have he2 := hpot y' hy' α
    rw [coordPartial_log_dirichletChartPDFReal_eq hω hy α,
      fokkerPlanckPotentialForce_dirichlet_eq b hκ S hy α] at he1
    rw [coordPartial_log_dirichletChartPDFReal_eq hω hy' α,
      fokkerPlanckPotentialForce_dirichlet_eq b hκ S hy' α] at he2
    set A : ℝ := (ω α - 1) - ((b α / κ α) * S α - 1)
    set B : ℝ := (ω i₀ - 1) - ((b α / κ α) * (1 - S α) - 1)
    have hY0 : 0 < dirichletChart i₀ y i₀ := dirichletChart_pos hy i₀
    have hY0' : dirichletChart i₀ y' i₀ = (1 + dirichletChart i₀ y i₀) / 2 := by
      simp only [dirichletChart_apply_self, y', ← Finset.sum_div]
      ring
    have hrel1 : A / y α = B / dirichletChart i₀ y i₀ := by
      have hsub := sub_eq_zero.mpr he1
      have hrewrite : A / y α - B / dirichletChart i₀ y i₀ = 0 := by
        convert hsub using 1
        simp only [A, B]
        ring
      exact sub_eq_zero.mp hrewrite
    have hrel2 : A / (y α / 2) = B / ((1 + dirichletChart i₀ y i₀) / 2) := by
      have hsub := sub_eq_zero.mpr he2
      have hrewrite : A / y' α - B / dirichletChart i₀ y' i₀ = 0 := by
        convert hsub using 1
        simp only [A, B]
        ring
      rw [hY0'] at hrewrite
      exact sub_eq_zero.mp hrewrite
    have hrel2' : A / y α = B / (1 + dirichletChart i₀ y i₀) := by
      calc A / y α = (1 / 2) * (A / (y α / 2)) := by field_simp
        _ = (1 / 2) * (B / ((1 + dirichletChart i₀ y i₀) / 2)) :=
          congrArg ((1 / 2 : ℝ) * ·) hrel2
        _ = B / (1 + dirichletChart i₀ y i₀) := by field_simp
    have hBdiv : B / dirichletChart i₀ y i₀ = B / (1 + dirichletChart i₀ y i₀) :=
      hrel1.symm.trans hrel2'
    have hB : B = 0 := by
      have hdiff : B * (1 + dirichletChart i₀ y i₀) = B * dirichletChart i₀ y i₀ := by
        field_simp [hY0.ne', (by linarith : 0 < 1 + dirichletChart i₀ y i₀)] at hBdiv
        exact hBdiv
      linarith
    have hA : A = 0 := by
      rw [hB, zero_div] at hrel1
      exact (div_eq_zero_iff.mp hrel1).resolve_right (hy1 α).ne'
    have hα_eq : ω α = (b α / κ α) * S α := by simp only [A] at hA; linarith
    have hi₀_eq : ω i₀ = (b α / κ α) * (1 - S α) := by simp only [B] at hB; linarith
    exact ⟨hα_eq, hi₀_eq⟩
  · intro h y hy β
    rw [coordPartial_log_dirichletChartPDFReal_eq hω hy β,
      fokkerPlanckPotentialForce_dirichlet_eq b hκ S hy β, (h β).1, (h β).2]

end ConstraintsAndPotential

section StationaryFokkerPlanck

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Vanishing probability current for the Dirichlet diffusion** (Sec. 3): under the parameter
correspondence $\omega_\alpha = \frac{b_\alpha}{\kappa_\alpha} S_\alpha$ and
$\omega_{i_0} = \frac{b_\alpha}{\kappa_\alpha}(1 - S_\alpha)$ ($\kappa_\alpha \ne 0$,
$\omega_i > 0$), the probability current $J_\alpha(x)$ of `dirichletChartPDFReal ω i₀` vanishes at
every $x$ in the open simplex `dirichletChartRegion i₀`. -/
theorem fokkerPlanckCurrent_dirichlet_eq_zero {i₀ : ι} (b : {i // i ≠ i₀} → ℝ)
    {κ : {i // i ≠ i₀} → ℝ} (hκ : ∀ α, κ α ≠ 0) (S : {i // i ≠ i₀} → ℝ) {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) (hω_ne : ∀ α : {i // i ≠ i₀}, ω α = (b α / κ α) * S α)
    (hω_self : ∀ α : {i // i ≠ i₀}, ω i₀ = (b α / κ α) * (1 - S α))
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) (α : {i // i ≠ i₀}) :
    fokkerPlanckCurrent (dirichletDiffusionDrift i₀ b S) (dirichletDiffusionCov i₀ κ)
      (dirichletChartPDFReal ω i₀) x α = 0 := by
  let C : ℝ := Real.Gamma (∑ i, ω i) / ∏ i, Real.Gamma (ω i)
  have hC : 0 < C := div_pos
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hω i) ⟨i₀, Finset.mem_univ i₀⟩))
    (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hω i))
  rw [fokkerPlanckCurrent_congr_of_eqOn (isOpen_dirichletChartRegion i₀)
    (fun y hy ↦ dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential ω hy) hx α]
  refine fokkerPlanckCurrent_eq_zero_of_exp_neg_potential hC
    (det_dirichletDiffusionCov_ne_zero hκ hx) ?_
    (fun β ↦ differentiableAt_dirichletPotential ω hx β) ?_ α
  · intro γ β
    by_cases hγβ : γ = β
    · subst hγβ
      simp only [dirichletDiffusionCov_apply, Matrix.diagonal_apply_eq, dirichletDiffusionVar_apply]
      have hcoord : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update x γ t γ) (x γ) := by
        simp only [Function.update_self]
        exact differentiableAt_id
      exact ((hcoord.const_mul (κ γ)).mul (differentiableAt_dirichletChart_self i₀ x γ (x γ)))
    · have hzero : (fun t : ℝ ↦ dirichletDiffusionCov i₀ κ (Function.update x β t) γ β) =
          fun _ ↦ (0 : ℝ) := funext fun t ↦ by
        simp [dirichletDiffusionCov_apply, Matrix.diagonal_apply_ne _ hγβ]
      rw [hzero]
      exact differentiableAt_const 0
  · intro β
    rw [coordPartial_dirichletPotential_eq ω hx β,
      fokkerPlanckPotentialForce_dirichlet_eq b hκ S hx β, hω_ne β, hω_self β]

/-- **Stationary Fokker–Planck theorem for the Dirichlet distribution** (Sec. 2 & Sec. 3): under
$\omega_\alpha = \frac{b_\alpha}{\kappa_\alpha} S_\alpha$ and
$\omega_{i_0} = \frac{b_\alpha}{\kappa_\alpha}(1 - S_\alpha)$ ($\kappa_\alpha \ne 0$,
$\omega_i > 0$), `TauCeti.Probability.dirichletChartPDFReal ω i₀` is a classical stationary
solution of the Fokker–Planck equation on `TauCeti.Probability.dirichletChartRegion`:
$(\mathcal{L}^*_{a, B} \mathscr{D})(x) = 0$ for all $x \in \mathrm{dirichletChartRegion}\, i_0$. -/
theorem fokkerPlanckOperator_dirichlet_eq_zero {i₀ : ι} (b : {i // i ≠ i₀} → ℝ)
    {κ : {i // i ≠ i₀} → ℝ} (hκ : ∀ α, κ α ≠ 0) (S : {i // i ≠ i₀} → ℝ) {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) (hω_ne : ∀ α : {i // i ≠ i₀}, ω α = (b α / κ α) * S α)
    (hω_self : ∀ α : {i // i ≠ i₀}, ω i₀ = (b α / κ α) * (1 - S α))
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) :
    fokkerPlanckOperator (dirichletDiffusionDrift i₀ b S) (dirichletDiffusionCov i₀ κ)
      (dirichletChartPDFReal ω i₀) x = 0 := by
  let C : ℝ := Real.Gamma (∑ i, ω i) / ∏ i, Real.Gamma (ω i)
  let F_exp : ({i // i ≠ i₀} → ℝ) → ℝ := fun y ↦ C * Real.exp (-dirichletPotential ω i₀ y)
  have hJ_exp : ∀ y ∈ dirichletChartRegion i₀, ∀ α : {i // i ≠ i₀},
      fokkerPlanckCurrent (dirichletDiffusionDrift i₀ b S) (dirichletDiffusionCov i₀ κ)
        F_exp y α = 0 := fun y hy α ↦ by
    rw [← fokkerPlanckCurrent_congr_of_eqOn (isOpen_dirichletChartRegion i₀)
      (fun z hz ↦ dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential ω hz) hy α]
    exact fokkerPlanckCurrent_dirichlet_eq_zero b hκ S hω hω_ne hω_self hy α
  have hF_exp_diff : ∀ y ∈ dirichletChartRegion i₀, ∀ α : {i // i ≠ i₀},
      DifferentiableAt ℝ (fun t : ℝ ↦ F_exp (Function.update y α t)) (y α) := fun y hy α ↦
    (((differentiableAt_dirichletPotential ω hy α).neg).exp).const_mul C
  have haF : ∀ y ∈ dirichletChartRegion i₀, ∀ α : {i // i ≠ i₀},
      DifferentiableAt ℝ (fun t : ℝ ↦
        dirichletDiffusionDrift i₀ b S (Function.update y α t) α *
          F_exp (Function.update y α t)) (y α) := fun y hy α ↦ by
    have ha_diff : DifferentiableAt ℝ (fun t : ℝ ↦
        dirichletDiffusionDrift i₀ b S (Function.update y α t) α) (y α) := by
      simp only [dirichletDiffusionDrift_apply, Function.update_self]
      exact (((differentiableAt_dirichletChart_self i₀ y α (y α)).const_mul (S α)).sub
        ((differentiableAt_id).const_mul (1 - S α))).const_mul (b α / 2)
    exact ha_diff.mul (hF_exp_diff y hy α)
  have hBF : ∀ α β : {i // i ≠ i₀}, DifferentiableAt ℝ (fun t : ℝ ↦
      coordPartial β (fun z ↦ dirichletDiffusionCov i₀ κ z α β * F_exp z)
        (Function.update x α t)) (x α) := fun α β ↦ by
    by_cases hαβ : α = β
    · subst hαβ
      have hev_t : ∀ᶠ t in 𝓝 (x α),
          coordPartial α (fun z ↦ dirichletDiffusionCov i₀ κ z α α * F_exp z)
            (Function.update x α t) =
          2 * (dirichletDiffusionDrift i₀ b S (Function.update x α t) α *
            F_exp (Function.update x α t)) := by
        have hcont : ContinuousAt (Function.update x α) (x α) :=
          (differentiable_update_coord x α).continuous.continuousAt
        have hmem : ∀ᶠ t in 𝓝 (x α), Function.update x α t ∈ dirichletChartRegion i₀ :=
          hcont.eventually ((isOpen_dirichletChartRegion i₀).mem_nhds
            (by simpa [Function.update_eq_self] using hx))
        refine hmem.mono fun t ht ↦ ?_
        have hJ := hJ_exp (Function.update x α t) ht α
        rw [dirichletDiffusionCov_def, fokkerPlanckCurrent_diagonal] at hJ
        have heq_mul : (fun z ↦ dirichletDiffusionCov i₀ κ z α α * F_exp z) =
            fun z ↦ dirichletDiffusionVar i₀ κ z α * F_exp z := by
          ext z; simp [dirichletDiffusionCov_apply]
        rw [heq_mul]
        linarith
      have h2aF : DifferentiableAt ℝ (fun t : ℝ ↦
          2 * (dirichletDiffusionDrift i₀ b S (Function.update x α t) α *
            F_exp (Function.update x α t))) (x α) :=
        (haF x hx α).const_mul 2
      exact h2aF.congr_of_eventuallyEq hev_t
    · have hzero : (fun t : ℝ ↦
          coordPartial β (fun z ↦ dirichletDiffusionCov i₀ κ z α β * F_exp z)
            (Function.update x α t)) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
        have h0 : (fun z ↦ dirichletDiffusionCov i₀ κ z α β * F_exp z) = fun _ ↦ (0 : ℝ) :=
          funext fun z ↦ by
            simp [dirichletDiffusionCov_apply, Matrix.diagonal_apply_ne _ hαβ]
        rw [h0, coordPartial_const]
      rw [hzero]
      exact differentiableAt_const 0
  rw [fokkerPlanckOperator_congr_of_eqOn (isOpen_dirichletChartRegion i₀)
    (fun y hy ↦ dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential ω hy) hx]
  exact fokkerPlanckOperator_eq_zero_of_current_eq_zero (isOpen_dirichletChartRegion i₀)
    hJ_exp hx (haF x hx) hBF

/-- **Main stationary theorem from compatible SDE coefficients (Sec. 2, Sec. 3 & Sec. 6)**: given
any non-degenerate dimension $|\iota| \ge 2$ and SDE coefficients $b_\alpha > 0$,
$\kappa_\alpha > 0$, $0 < S_\alpha < 1$ satisfying `SatisfiesDirichletCompat b κ S`, the Dirichlet
density `TauCeti.Probability.dirichletChartPDFReal (dirichletOrderParams i₀ b κ S) i₀` satisfies the
stationary Fokker–Planck equation throughout `TauCeti.Probability.dirichletChartRegion i₀`. -/
theorem fokkerPlanckOperator_dirichlet_of_compat {i₀ : ι} [Nontrivial ι]
    {b κ S : {i // i ≠ i₀} → ℝ} (hb : ∀ α, 0 < b α) (hκ : ∀ α, 0 < κ α)
    (hS : ∀ α, 0 < S α ∧ S α < 1) (hc : SatisfiesDirichletCompat b κ S)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) :
    fokkerPlanckOperator (dirichletDiffusionDrift i₀ b S) (dirichletDiffusionCov i₀ κ)
      (dirichletChartPDFReal (dirichletOrderParams i₀ b κ S) i₀) x = 0 :=
  fokkerPlanckOperator_dirichlet_eq_zero b (fun α ↦ (hκ α).ne') S
    (dirichletOrderParams_pos hb hκ hS)
    (dirichletOrderParams_of_ne b κ S)
    (dirichletOrderParams_self_of_compat hc) hx

end StationaryFokkerPlanck

section Witness

/-- Explicit asymmetric $N = 3$ non-vacuity witness showing that all hypotheses of
`posDef_dirichletDiffusionCov`, `SatisfiesPotentialCondition`,
`fokkerPlanckCurrent_dirichlet_eq_zero`, `fokkerPlanckOperator_dirichlet_eq_zero`, and
`IsProbabilityMeasure (dirichletMeasure ω)` are jointly satisfied on the genuine simplex domain with
asymmetric parameters matching Table 1. -/
theorem dirichletDiffusion_nonvacuous_witness_fin_three :
    let b : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 1 / 10 else 3 / 2
    let κ : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 1 / 80 else 3 / 10
    let S : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 5 / 8 else 2 / 5
    let ω : Fin 3 → ℝ := ![5, 2, 3]
    let x : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 1 / 2 else 1 / 5
    x ∈ dirichletChartRegion (2 : Fin 3) ∧
      (dirichletDiffusionCov (2 : Fin 3) κ x).PosDef ∧
      SatisfiesPotentialCondition (dirichletDiffusionDrift (2 : Fin 3) b S)
        (dirichletDiffusionCov (2 : Fin 3) κ) (dirichletChartPDFReal ω 2)
        (dirichletChartRegion 2) ∧
      (∀ α, fokkerPlanckCurrent (dirichletDiffusionDrift (2 : Fin 3) b S)
        (dirichletDiffusionCov (2 : Fin 3) κ) (dirichletChartPDFReal ω 2) x α = 0) ∧
      fokkerPlanckOperator (dirichletDiffusionDrift (2 : Fin 3) b S)
        (dirichletDiffusionCov (2 : Fin 3) κ) (dirichletChartPDFReal ω 2) x = 0 ∧
      IsProbabilityMeasure (dirichletMeasure ω) := by
  intro b κ S ω x
  have hsum : ∑ j : {i : Fin 3 // i ≠ 2}, x j = 7 / 10 := by
    rw [sum_fin_three_ne_two]
    norm_num [x]
  have hx : x ∈ dirichletChartRegion (2 : Fin 3) := by
    refine mem_dirichletChartRegion_iff.mpr ⟨fun j ↦ ?_, by linarith⟩
    fin_cases j <;> norm_num [x]
  have hκ_pos : ∀ α, 0 < κ α := fun α ↦ by fin_cases α <;> norm_num [κ]
  have hκ_ne : ∀ α, κ α ≠ 0 := fun α ↦ (hκ_pos α).ne'
  have hω_pos : ∀ i : Fin 3, 0 < ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hω_ne : ∀ α : {i : Fin 3 // i ≠ 2}, ω α = (b α / κ α) * S α := fun α ↦ by
    fin_cases α <;> norm_num [b, κ, S, ω]
  have hω_self : ∀ α : {i : Fin 3 // i ≠ 2}, ω 2 = (b α / κ α) * (1 - S α) := fun α ↦ by
    fin_cases α <;> norm_num [b, κ, S, ω]
  refine ⟨hx, posDef_dirichletDiffusionCov hκ_pos hx,
    (satisfiesPotentialCondition_dirichlet_iff b hκ_ne S hω_pos).mpr
      (fun α ↦ ⟨hω_ne α, hω_self α⟩),
    fun α ↦ fokkerPlanckCurrent_dirichlet_eq_zero b hκ_ne S hω_pos hω_ne hω_self hx α,
    fokkerPlanckOperator_dirichlet_eq_zero b hκ_ne S hω_pos hω_ne hω_self hx,
    isProbabilityMeasure_dirichletMeasure hω_pos⟩

end Witness

end Papers.arxiv_1303_0217
