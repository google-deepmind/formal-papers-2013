module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Bakosi, J. R. Ristorcelli, "A stochastic
   diffusion process for the Dirichlet distribution", arXiv:1303.0217,
   https://arxiv.org/abs/1303.0217. Original paper copyright (c) 2013 J. Bakosi,
   J. R. Ristorcelli, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Diagonal
public import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# Simplex Chart, Dirichlet SDE Coefficients, Redundancy, and Boundary Drift (`arXiv:1303.0217`)

Formalization of the simplex state space, Dirichlet density formula, stochastic differential
equation coefficients, parameter compatibility, parameter redundancy, and boundary drift behavior
from Sections 2, 3, and 6 of J. Bakosi and J. R. Ristorcelli, *A stochastic diffusion process for
the Dirichlet distribution*, `arXiv:1303.0217` (`md-1.2.tex`, LA-UR-12-26980, *Int. J. Stoch.
Anal.*, 2013):

1. **Simplex chart and Dirichlet density** (`closedSimplexChartRegion`,
   `dirichletChartPDFReal_eq_prod_dirichletChart`, `dirichletChart_unitSum`): connects the paper's
   simplex density $\mathscr{D}(\mathbf{Y}, \boldsymbol{\omega})$ on
   $\{0 \le Y_\alpha, \sum_{\alpha \ne i_0} Y_\alpha \le 1\}$ directly to
   `TauCeti.Probability.dirichletChart`, `TauCeti.Probability.dirichletChartRegion`, and
   `TauCeti.Probability.dirichletChartPDFReal`.
2. **Dirichlet Itô drift, diagonal diffusion covariance, and scalar potential**
   (`dirichletDiffusionDrift`, `dirichletDiffusionVar`, `dirichletDiffusionCov`,
   `dirichletDiffusionRoot`, `dirichletPotential`, `SatisfiesDirichletCompat`,
   `dirichletOrderParams`): defines the drift
   $a_\alpha(\mathbf{Y}) = \frac{b_\alpha}{2}[S_\alpha Y_{i_0} - (1 - S_\alpha) Y_\alpha]$,
   diagonal diffusion covariance $B_{\alpha\beta}(\mathbf{Y}) = \delta_{\alpha\beta} \kappa_\alpha
   Y_\alpha Y_{i_0}$ with square-root matrix $b_{\alpha\beta}$, and scalar potential
   $\phi(\mathbf{Y}) = -\sum_{i \in \iota} (\omega_i - 1) \ln Y_i$.
3. **Parameter redundancy and boundary drift signs**: proves scaling invariance and non-uniqueness
   of $(b_\alpha, \kappa_\alpha, S_\alpha)$ for fixed $\boldsymbol{\omega}$, along with boundary
   diffusion vanishing and drift signs on $\{Y_\alpha = 0\}$ and $\{Y_\alpha = 1\}$ (including the
   $N \ge 3$ corner $Y_\alpha = Y_{i_0} = 0$ where the drift vanishes).

## Main declarations

* `Papers.arxiv_1303_0217.closedSimplexChartRegion`,
  `Papers.arxiv_1303_0217.nonempty_dirichletChartRegion`,
  `Papers.arxiv_1303_0217.isClosed_closedSimplexChartRegion`,
  `Papers.arxiv_1303_0217.convex_closedSimplexChartRegion`,
  `Papers.arxiv_1303_0217.convex_dirichletChartRegion`,
  `Papers.arxiv_1303_0217.dirichletChartPDFReal_eq_prod_dirichletChart`,
  `Papers.arxiv_1303_0217.dirichletChart_unitSum`: closed and open simplex charts and Eqs. (1)/(4)
  link.
* `Papers.arxiv_1303_0217.dirichletDiffusionDrift`,
  `Papers.arxiv_1303_0217.dirichletDiffusionVar`,
  `Papers.arxiv_1303_0217.dirichletDiffusionCov`,
  `Papers.arxiv_1303_0217.dirichletDiffusionRoot`,
  `Papers.arxiv_1303_0217.dirichletPotential`,
  `Papers.arxiv_1303_0217.SatisfiesDirichletCompat`,
  `Papers.arxiv_1303_0217.dirichletOrderParams`: SDE coefficients, compatibility condition, and
  scalar potential.
* `Papers.arxiv_1303_0217.finSuccDropLastEquiv`,
  `Papers.arxiv_1303_0217.dirichletOrderParams_smul_invariant`,
  `Papers.arxiv_1303_0217.exists_distinct_dirichletDiffusionParams_same_omega`: chart index
  equivalence and parameter redundancy.
* `Papers.arxiv_1303_0217.dirichletDiffusionVar_eq_zero_of_zero`,
  `Papers.arxiv_1303_0217.dirichletDiffusionDrift_nonneg_of_zero`,
  `Papers.arxiv_1303_0217.dirichletDiffusionDrift_pos_of_zero_pos`,
  `Papers.arxiv_1303_0217.dirichletDiffusionDrift_neg_of_one`,
  `Papers.arxiv_1303_0217.not_pos_drift_at_zero_corner_fin_three`: boundary diffusion vanishing,
  inward drift signs, and $N = 3$ corner boundary note.

## Source correspondence

Corresponds to `md-1.2.tex` (`arXiv:1303.0217`):
* Section 2, Eq. `(1)` (`\label{eq:D}`, lines 148–158):
  `dirichletChartPDFReal_eq_prod_dirichletChart`.
* Section 2, Eqs. `(2)`–`(4)` (`\label{eq:iSDE}`, lines 159–182) and Section 6, Eqs. `(26)`–`(27)`
  (`\label{eq:sumSDE}`, lines 464–488): `dirichletDiffusionDrift`, `dirichletDiffusionRoot`,
  `SatisfiesDirichletCompat`, `dirichletChart_unitSum`,
  `dirichletDiffusionVar_eq_zero_of_zero`, `dirichletDiffusionDrift_nonneg_of_zero`,
  `dirichletDiffusionDrift_pos_of_zero_pos`, `dirichletDiffusionDrift_neg_of_one`.
* Section 3, Eqs. `(9)`–`(13)`: `dirichletDiffusionVar`, `dirichletDiffusionCov`,
  `dirichletPotential`, `dirichletOrderParams`, `dirichletOrderParams_pos`.
* Section 3, parameter redundancy (lines 327–333): `dirichletOrderParams_smul_invariant`,
  `exists_distinct_dirichletDiffusionParams_same_omega`.
-/

public section

namespace Papers.arxiv_1303_0217

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

section SimplexAndDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed simplex chart region $\{y : (\{i // i \ne i_0\} \to \mathbb{R}) \mid
(\forall j, 0 \le y_j) \land \sum_j y_j \le 1\}$, representing the full closed sample space of the
first $N - 1$ Dirichlet coordinates with $Y_{i_0} = 1 - \sum_{j \ne i_0} y_j \ge 0$. -/
def closedSimplexChartRegion (i₀ : ι) : Set ({i // i ≠ i₀} → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1}

/-- Function-level unfolding of `closedSimplexChartRegion`. -/
lemma closedSimplexChartRegion_def (i₀ : ι) :
    closedSimplexChartRegion i₀ = {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1} := by rfl

/-- Membership unfolding for `closedSimplexChartRegion`. -/
@[simp, grind =] lemma mem_closedSimplexChartRegion_iff {i₀ : ι} {y : {i // i ≠ i₀} → ℝ} :
    y ∈ closedSimplexChartRegion i₀ ↔ (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ 1 := by rfl

/-- The open simplex chart region is contained in `closedSimplexChartRegion`. -/
lemma dirichletChartRegion_subset_closedSimplexChartRegion (i₀ : ι) :
    dirichletChartRegion i₀ ⊆ closedSimplexChartRegion i₀ := fun _ hy ↦ by
  obtain ⟨hy1, hy2⟩ := mem_dirichletChartRegion_iff.mp hy
  exact ⟨fun j ↦ (hy1 j).le, hy2.le⟩

/-- `closedSimplexChartRegion` is closed in `{i // i ≠ i₀} → ℝ`. -/
theorem isClosed_closedSimplexChartRegion (i₀ : ι) :
    IsClosed (closedSimplexChartRegion i₀) := by
  have h1 : IsClosed {y : {i // i ≠ i₀} → ℝ | ∀ j, 0 ≤ y j} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
  rw [closedSimplexChartRegion_def, Set.ofPred_and]
  exact h1.inter (isClosed_le (by fun_prop) continuous_const)

/-- `closedSimplexChartRegion` is convex in `{i // i ≠ i₀} → ℝ` (Sections 2, 4, and 6). -/
theorem convex_closedSimplexChartRegion (i₀ : ι) :
    Convex ℝ (closedSimplexChartRegion i₀) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  rw [mem_closedSimplexChartRegion_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha.le (hx.1 j)) (mul_nonneg hb.le (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx.2, hy.2]

/-- `TauCeti.Probability.dirichletChartRegion` is convex in `{i // i ≠ i₀} → ℝ`. -/
theorem convex_dirichletChartRegion (i₀ : ι) :
    Convex ℝ (dirichletChartRegion i₀) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  rw [mem_dirichletChartRegion_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_pos (mul_pos ha (hx.1 j)) (mul_pos hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx.2, hy.2]

/-- All coordinates reconstructed by `TauCeti.Probability.dirichletChart` are nonnegative on
`closedSimplexChartRegion`. -/
lemma dirichletChart_nonneg_of_mem_closedSimplex {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ closedSimplexChartRegion i₀) (i : ι) :
    0 ≤ dirichletChart i₀ y i := by
  rw [mem_closedSimplexChartRegion_iff] at hy
  by_cases hi : i = i₀
  · simpa [hi] using sub_nonneg.mpr hy.2
  · simpa [dirichletChart_apply_of_ne i₀ y hi] using hy.1 ⟨i, hi⟩

/-- The unit-sum invariant $\sum_{i \in \iota} Y_i = 1$ in the simplex chart (Eq. 4). -/
theorem dirichletChart_unitSum (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) :
    ∑ i : ι, dirichletChart i₀ y i = 1 :=
  sum_dirichletChart i₀ y

/-- The open simplex chart region `TauCeti.Probability.dirichletChartRegion` is always nonempty for
any finite index type `ι` and dropped coordinate `i₀`. -/
theorem nonempty_dirichletChartRegion (i₀ : ι) : (dirichletChartRegion i₀).Nonempty := by
  refine ⟨fun _ ↦ 1 / ((Fintype.card ι : ℝ) + 1), mem_dirichletChartRegion_iff.mpr ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  refine ⟨fun _ ↦ one_div_pos.mpr hcard, ?_⟩
  have hle : (Fintype.card {i : ι // i ≠ i₀} : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le (· ≠ i₀)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one hcard]
  linarith

/-- On `TauCeti.Probability.dirichletChartRegion`, `TauCeti.Probability.dirichletChartPDFReal`
coincides with the paper's symmetric product formula
$\frac{\Gamma(\sum_i \omega_i)}{\prod_i \Gamma(\omega_i)} \prod_{i \in \iota} Y_i^{\omega_i - 1}$
(Eq. 1). -/
theorem dirichletChartPDFReal_eq_prod_dirichletChart (ω : ι → ℝ) {i₀ : ι}
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    dirichletChartPDFReal ω i₀ y =
      (Real.Gamma (∑ i, ω i) / ∏ i, Real.Gamma (ω i)) *
        ∏ i : ι, dirichletChart i₀ y i ^ (ω i - 1) := by
  rw [dirichletChartPDFReal_of_mem ω hy]
  have hprod : ∏ i : ι, dirichletChart i₀ y i ^ (ω i - 1) =
      (1 - ∑ j, y j) ^ (ω i₀ - 1) * ∏ j : {i // i ≠ i₀}, y j ^ (ω j - 1) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ dirichletChart i₀ y i ^ (ω i - 1)) i₀,
      dirichletChart_apply_self]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dirichletChart_apply_coe]
  rw [hprod]
  ring

end SimplexAndDensity

section CoefficientDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Drift vector field of the Dirichlet diffusion process on $\{i // i \ne i_0\} \to \mathbb{R}$
(Eqs. 2 and 10):
$a_\alpha(y) = \frac{b_\alpha}{2}[S_\alpha Y_{i_0}(y) - (1 - S_\alpha) y_\alpha]$. -/
noncomputable def dirichletDiffusionDrift (i₀ : ι) (b S : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) : ℝ :=
  (b α / 2) * (S α * dirichletChart i₀ y i₀ - (1 - S α) * y α)

/-- Function-level unfolding of `dirichletDiffusionDrift`. -/
lemma dirichletDiffusionDrift_def (i₀ : ι) (b S : {i // i ≠ i₀} → ℝ) :
    dirichletDiffusionDrift i₀ b S = fun y α ↦
      (b α / 2) * (S α * dirichletChart i₀ y i₀ - (1 - S α) * y α) := by rfl

/-- Pointwise evaluation of `dirichletDiffusionDrift`. -/
@[simp, grind =] lemma dirichletDiffusionDrift_apply (i₀ : ι) (b S : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    dirichletDiffusionDrift i₀ b S y α =
      (b α / 2) * (S α * dirichletChart i₀ y i₀ - (1 - S α) * y α) := by rfl

/-- Diagonal diffusion variance entry $\kappa_\alpha y_\alpha Y_{i_0}(y)$ of the Dirichlet
diffusion process (Eq. 11). -/
noncomputable def dirichletDiffusionVar (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) : ℝ :=
  κ α * y α * dirichletChart i₀ y i₀

/-- Function-level unfolding of `dirichletDiffusionVar`. -/
lemma dirichletDiffusionVar_def (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ) :
    dirichletDiffusionVar i₀ κ = fun y α ↦ κ α * y α * dirichletChart i₀ y i₀ := by rfl

/-- Pointwise evaluation of `dirichletDiffusionVar`. -/
@[simp, grind =] lemma dirichletDiffusionVar_apply (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    dirichletDiffusionVar i₀ κ y α = κ α * y α * dirichletChart i₀ y i₀ := by rfl

/-- Diagonal diffusion covariance matrix field
$B_{\alpha\beta}(y) = \delta_{\alpha\beta} \kappa_\alpha y_\alpha Y_{i_0}(y)$ (Eq. 11). -/
noncomputable def dirichletDiffusionCov (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) : Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ :=
  Matrix.diagonal (dirichletDiffusionVar i₀ κ y)

/-- Function-level unfolding of `dirichletDiffusionCov`. -/
lemma dirichletDiffusionCov_def (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ) :
    dirichletDiffusionCov i₀ κ = fun y ↦ Matrix.diagonal (dirichletDiffusionVar i₀ κ y) := by rfl

/-- Pointwise evaluation of `dirichletDiffusionCov`. -/
@[simp, grind =] lemma dirichletDiffusionCov_apply (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) :
    dirichletDiffusionCov i₀ κ y = Matrix.diagonal (dirichletDiffusionVar i₀ κ y) := by rfl

/-- Diagonal SDE noise matrix $b_{\alpha\beta}(y) = \delta_{\alpha\beta} \sqrt{\kappa_\alpha
y_\alpha Y_{i_0}(y)}$ for the Itô stochastic differential equation (Eq. 2). -/
noncomputable def dirichletDiffusionRoot (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) : Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ :=
  Matrix.diagonal fun α ↦ Real.sqrt (dirichletDiffusionVar i₀ κ y α)

/-- Function-level unfolding of `dirichletDiffusionRoot`. -/
lemma dirichletDiffusionRoot_def (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ) :
    dirichletDiffusionRoot i₀ κ =
      fun y ↦ Matrix.diagonal fun α ↦ Real.sqrt (dirichletDiffusionVar i₀ κ y α) := by rfl

/-- Pointwise evaluation of `dirichletDiffusionRoot`. -/
@[simp, grind =] lemma dirichletDiffusionRoot_apply (i₀ : ι) (κ : {i // i ≠ i₀} → ℝ)
    (y : {i // i ≠ i₀} → ℝ) :
    dirichletDiffusionRoot i₀ κ y =
      Matrix.diagonal fun α ↦ Real.sqrt (dirichletDiffusionVar i₀ κ y α) := by rfl

/-- Gardiner scalar potential $\phi(y) = -\sum_{i \in \iota} (\omega_i - 1) \ln Y_i(y)$ associated
with the Dirichlet distribution $\mathscr{D}(\mathbf{Y}, \boldsymbol{\omega})$ (Eq. 9). -/
noncomputable def dirichletPotential (ω : ι → ℝ) (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) : ℝ :=
  -(∑ i : ι, (ω i - 1) * Real.log (dirichletChart i₀ y i))

/-- Function-level unfolding of `dirichletPotential`. -/
lemma dirichletPotential_def (ω : ι → ℝ) (i₀ : ι) :
    dirichletPotential ω i₀ = fun y ↦ -(∑ i : ι, (ω i - 1) * Real.log (dirichletChart i₀ y i)) :=
  by rfl

/-- Pointwise evaluation of `dirichletPotential`. -/
@[simp, grind =] lemma dirichletPotential_apply (ω : ι → ℝ) (i₀ : ι)
    (y : {i // i ≠ i₀} → ℝ) :
    dirichletPotential ω i₀ y = -(∑ i : ι, (ω i - 1) * Real.log (dirichletChart i₀ y i)) := by rfl

end CoefficientDefinitions

section OrderParameters

variable {ι : Type*}

/-- Compatibility condition on the Dirichlet SDE parameters (Eqs. 3, 13, and 27): all ratios
$\frac{b_\alpha}{\kappa_\alpha}(1 - S_\alpha)$ coincide across $\alpha \ne i_0$. -/
def SatisfiesDirichletCompat {i₀ : ι} (b κ S : {i // i ≠ i₀} → ℝ) : Prop :=
  ∀ α β : {i // i ≠ i₀}, (b α / κ α) * (1 - S α) = (b β / κ β) * (1 - S β)

/-- Unfolding characterization of `SatisfiesDirichletCompat`. -/
@[simp, grind =] lemma satisfiesDirichletCompat_iff {i₀ : ι} (b κ S : {i // i ≠ i₀} → ℝ) :
    SatisfiesDirichletCompat b κ S ↔
      ∀ α β : {i // i ≠ i₀}, (b α / κ α) * (1 - S α) = (b β / κ β) * (1 - S β) := by rfl

variable [DecidableEq ι]

/-- Construct the Dirichlet parameter vector $\boldsymbol{\omega}$ determined by compatible SDE
coefficients $(b, \kappa, S)$ via Eqs. (12)–(13). When $|\iota| \ge 2$, choose any witness index
$\alpha_0 \ne i_0$ to define $\omega_{i_0} = \frac{b_{\alpha_0}}{\kappa_{\alpha_0}}(1 -
S_{\alpha_0})$. -/
noncomputable def dirichletOrderParams (i₀ : ι) [Nontrivial ι] (b κ S : {i // i ≠ i₀} → ℝ)
    (i : ι) : ℝ :=
  if h : i = i₀ then
    let α₀ : {j // j ≠ i₀} :=
      ⟨(exists_ne i₀).choose, (exists_ne i₀).choose_spec⟩
    (b α₀ / κ α₀) * (1 - S α₀)
  else
    (b ⟨i, h⟩ / κ ⟨i, h⟩) * S ⟨i, h⟩

/-- Function-level unfolding of `dirichletOrderParams`. -/
lemma dirichletOrderParams_def (i₀ : ι) [Nontrivial ι] (b κ S : {i // i ≠ i₀} → ℝ) :
    dirichletOrderParams i₀ b κ S = fun i ↦
      if h : i = i₀ then
        let α₀ : {j // j ≠ i₀} :=
          ⟨(exists_ne i₀).choose, (exists_ne i₀).choose_spec⟩
        (b α₀ / κ α₀) * (1 - S α₀)
      else
        (b ⟨i, h⟩ / κ ⟨i, h⟩) * S ⟨i, h⟩ := by rfl

/-- Evaluation of `dirichletOrderParams` at $\alpha \ne i_0$ gives
$\frac{b_\alpha}{\kappa_\alpha} S_\alpha$ (Eq. 12). -/
@[simp] lemma dirichletOrderParams_of_ne {i₀ : ι} [Nontrivial ι]
    (b κ S : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    dirichletOrderParams i₀ b κ S α = (b α / κ α) * S α := by
  simp [dirichletOrderParams, α.2]

/-- Evaluation of `dirichletOrderParams` at the eliminated index $i_0$ under
`SatisfiesDirichletCompat` gives $\frac{b_\alpha}{\kappa_\alpha}(1 - S_\alpha)$ for every
$\alpha \ne i_0$ (Eq. 13). -/
lemma dirichletOrderParams_self_of_compat {i₀ : ι} [Nontrivial ι]
    {b κ S : {i // i ≠ i₀} → ℝ} (hc : SatisfiesDirichletCompat b κ S) (α : {i // i ≠ i₀}) :
    dirichletOrderParams i₀ b κ S i₀ = (b α / κ α) * (1 - S α) := by
  simp only [dirichletOrderParams, ↓reduceDIte]
  exact hc _ α

/-- Positivity of every Dirichlet shape parameter $\omega_i > 0$ induced by positive SDE
coefficients $b_\alpha > 0$, $\kappa_\alpha > 0$, and $0 < S_\alpha < 1$. -/
theorem dirichletOrderParams_pos {i₀ : ι} [Nontrivial ι] {b κ S : {i // i ≠ i₀} → ℝ}
    (hb : ∀ α, 0 < b α) (hκ : ∀ α, 0 < κ α) (hS : ∀ α, 0 < S α ∧ S α < 1) (i : ι) :
    0 < dirichletOrderParams i₀ b κ S i := by
  by_cases hi : i = i₀
  · simp only [dirichletOrderParams_def, hi, ↓reduceDIte]
    let α₀ : {j // j ≠ i₀} := ⟨(exists_ne i₀).choose, (exists_ne i₀).choose_spec⟩
    exact mul_pos (div_pos (hb α₀) (hκ α₀)) (sub_pos.mpr (hS α₀).2)
  · have hpos := div_pos (hb ⟨i, hi⟩) (hκ ⟨i, hi⟩)
    simpa [dirichletOrderParams_def, hi] using mul_pos hpos (hS ⟨i, hi⟩).1

end OrderParameters

section FinChartEquiv

/-- Canonical `Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n}` equivalence identifying the paper's
indices $\{1, \dots, N - 1\}$ with the chart domain away from $Y_N$. -/
def finSuccDropLastEquiv (n : ℕ) : Fin n ≃ {i : Fin (n + 1) // i ≠ Fin.last n} where
  toFun k := ⟨Fin.castSucc k, Fin.castSucc_lt_last k |>.ne⟩
  invFun i := i.1.castPred i.2
  left_inv _ := Fin.castPred_castSucc
  right_inv i := Subtype.ext (Fin.castSucc_castPred i.1 i.2)

/-- Simplification of `finSuccDropLastEquiv`. -/
@[simp, grind =] lemma finSuccDropLastEquiv_apply (n : ℕ) (k : Fin n) :
    finSuccDropLastEquiv n k = ⟨Fin.castSucc k, (Fin.castSucc_lt_last k).ne⟩ := by rfl

/-- Value simplification of `finSuccDropLastEquiv`. -/
@[grind =] lemma finSuccDropLastEquiv_apply_val (n : ℕ) (k : Fin n) :
    (finSuccDropLastEquiv n k : Fin (n + 1)) = Fin.castSucc k := by rfl

/-- Sum over `{i : Fin 2 // i ≠ 1}` evaluates at index `0`. -/
lemma sum_fin_two_ne_one (f : {i : Fin 2 // i ≠ 1} → ℝ) :
    ∑ j : {i : Fin 2 // i ≠ 1}, f j = f ⟨0, by decide⟩ :=
  (Equiv.sum_comp (finSuccDropLastEquiv 1) f).symm.trans (by rw [Fin.sum_univ_one]; rfl)

/-- Sum over `{i : Fin 3 // i ≠ 2}` evaluates as `f 0 + f 1`. -/
lemma sum_fin_three_ne_two (f : {i : Fin 3 // i ≠ 2} → ℝ) :
    ∑ j : {i : Fin 3 // i ≠ 2}, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  (Equiv.sum_comp (finSuccDropLastEquiv 2) f).symm.trans (by rw [Fin.sum_univ_two]; rfl)

end FinChartEquiv

section RedundancyAndBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Rescaling $b_\alpha \mapsto c_\alpha b_\alpha$ and $\kappa_\alpha \mapsto c_\alpha
\kappa_\alpha$ ($c_\alpha \ne 0$) preserves the invariant Dirichlet parameters
$\boldsymbol{\omega}$ (Sec. 3 non-uniqueness). -/
theorem dirichletOrderParams_smul_invariant {i₀ : ι} [Nontrivial ι]
    {b κ S c : {i // i ≠ i₀} → ℝ} (hc : ∀ α, c α ≠ 0) :
    dirichletOrderParams i₀ (fun α ↦ c α * b α) (fun α ↦ c α * κ α) S =
      dirichletOrderParams i₀ b κ S := by
  ext i
  rw [dirichletOrderParams_def, dirichletOrderParams_def]
  dsimp only
  split_ifs with hi
  · let α₀ : {j // j ≠ i₀} := ⟨(exists_ne i₀).choose, (exists_ne i₀).choose_spec⟩
    rw [mul_div_mul_left _ _ (hc α₀)]
  · rw [mul_div_mul_left _ _ (hc ⟨i, hi⟩)]

omit [Fintype ι] in
/-- Given any Dirichlet parameter vector $\omega > 0$ and any family of positive diffusion rates
$\kappa > 0$, choosing $S_\alpha = \frac{\omega_\alpha}{\omega_\alpha + \omega_{i_0}}$ and
$b_\alpha = \kappa_\alpha(\omega_\alpha + \omega_{i_0})$ produces valid compatible SDE coefficients
realizing $\boldsymbol{\omega}$ (illustrating non-uniqueness of $(b, \kappa, S)$ for fixed
$\boldsymbol{\omega}$, Sec. 3 lines 327–333). -/
theorem exists_distinct_dirichletDiffusionParams_same_omega {i₀ : ι} [Nontrivial ι]
    {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) :
    ∃ (b₁ κ₁ S₁ b₂ κ₂ S₂ : {i // i ≠ i₀} → ℝ),
      b₁ ≠ b₂ ∧ κ₁ ≠ κ₂ ∧
      (∀ α, 0 < b₁ α ∧ 0 < κ₁ α ∧ 0 < S₁ α ∧ S₁ α < 1) ∧
      (∀ α, 0 < b₂ α ∧ 0 < κ₂ α ∧ 0 < S₂ α ∧ S₂ α < 1) ∧
      SatisfiesDirichletCompat b₁ κ₁ S₁ ∧
      SatisfiesDirichletCompat b₂ κ₂ S₂ ∧
      dirichletOrderParams i₀ b₁ κ₁ S₁ = ω ∧
      dirichletOrderParams i₀ b₂ κ₂ S₂ = ω := by
  let S : {i // i ≠ i₀} → ℝ := fun α ↦ ω α / (ω α + ω i₀)
  let b₁ : {i // i ≠ i₀} → ℝ := fun α ↦ ω α + ω i₀
  let κ₁ : {i // i ≠ i₀} → ℝ := fun _ ↦ 1
  let b₂ : {i // i ≠ i₀} → ℝ := fun α ↦ 2 * (ω α + ω i₀)
  let κ₂ : {i // i ≠ i₀} → ℝ := fun _ ↦ 2
  have hS_bounds : ∀ α : {i // i ≠ i₀}, 0 < S α ∧ S α < 1 := fun α ↦ by
    have hden : 0 < ω α + ω i₀ := add_pos (hω α) (hω i₀)
    refine ⟨div_pos (hω α) hden, (div_lt_one hden).mpr ?_⟩
    linarith [hω i₀]
  have hb_kappa_1 : ∀ α : {i // i ≠ i₀},
      (b₁ α / κ₁ α) * S α = ω α ∧ (b₁ α / κ₁ α) * (1 - S α) = ω i₀ := fun α ↦ by
    have hden : ω α + ω i₀ ≠ 0 := (add_pos (hω α) (hω i₀)).ne'
    simp only [b₁, κ₁, S, div_one]
    constructor
    · field_simp
    · field_simp
      ring
  have hb_kappa_2 : ∀ α : {i // i ≠ i₀},
      (b₂ α / κ₂ α) * S α = ω α ∧ (b₂ α / κ₂ α) * (1 - S α) = ω i₀ := fun α ↦ by
    have hden : ω α + ω i₀ ≠ 0 := (add_pos (hω α) (hω i₀)).ne'
    simp only [b₂, κ₂, S]
    constructor
    · field_simp
    · field_simp
      ring
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀
  let α₀ : {i // i ≠ i₀} := ⟨j₀, hj₀⟩
  have hc₁ : SatisfiesDirichletCompat b₁ κ₁ S := fun α β ↦ by
    rw [(hb_kappa_1 α).2, (hb_kappa_1 β).2]
  have hc₂ : SatisfiesDirichletCompat b₂ κ₂ S := fun α β ↦ by
    rw [(hb_kappa_2 α).2, (hb_kappa_2 β).2]
  have hb_ne : b₁ ≠ b₂ := fun heq ↦ by
    have h0 := congrFun heq α₀
    simp only [b₁, b₂] at h0
    linarith [hω α₀, hω i₀]
  have hκ_ne : κ₁ ≠ κ₂ := fun heq ↦ by
    have h0 := congrFun heq α₀
    simp only [κ₁, κ₂] at h0
    norm_num at h0
  refine ⟨b₁, κ₁, S, b₂, κ₂, S, hb_ne, hκ_ne, ?_, ?_, hc₁, hc₂, ?_, ?_⟩
  · intro α
    exact ⟨add_pos (hω α) (hω i₀), one_pos, hS_bounds α⟩
  · intro α
    exact ⟨by linarith [hω α, hω i₀], two_pos, hS_bounds α⟩
  · ext i
    by_cases hi : i = i₀
    · rw [hi, dirichletOrderParams_self_of_compat hc₁ α₀, (hb_kappa_1 α₀).2]
    · exact (dirichletOrderParams_of_ne b₁ κ₁ S ⟨i, hi⟩).trans (hb_kappa_1 ⟨i, hi⟩).1
  · ext i
    by_cases hi : i = i₀
    · rw [hi, dirichletOrderParams_self_of_compat hc₂ α₀, (hb_kappa_2 α₀).2]
    · exact (dirichletOrderParams_of_ne b₂ κ₂ S ⟨i, hi⟩).trans (hb_kappa_2 ⟨i, hi⟩).1

/-- At the boundary $y_\alpha = 0$, the diagonal diffusion coefficient vanishes identically
(Sec. 2, lines 180–181). -/
theorem dirichletDiffusionVar_eq_zero_of_zero {i₀ : ι} (κ : {i // i ≠ i₀} → ℝ)
    {y : {i // i ≠ i₀} → ℝ} {α : {i // i ≠ i₀}} (hy : y α = 0) :
    dirichletDiffusionVar i₀ κ y α = 0 := by
  simp [dirichletDiffusionVar_apply, hy]

/-- At the boundary $y_\alpha = 0$ on the closed simplex, the drift is nonnegative everywhere
(Sec. 2, lines 179–181). -/
theorem dirichletDiffusionDrift_nonneg_of_zero {i₀ : ι} {b S : {i // i ≠ i₀} → ℝ}
    (hb : ∀ γ, 0 < b γ) (hS : ∀ γ, 0 < S γ ∧ S γ < 1) {y : {i // i ≠ i₀} → ℝ}
    (hy_mem : y ∈ closedSimplexChartRegion i₀) {α : {i // i ≠ i₀}} (hyα : y α = 0) :
    0 ≤ dirichletDiffusionDrift i₀ b S y α := by
  rw [dirichletDiffusionDrift_apply, hyα, mul_zero, sub_zero]
  exact mul_nonneg (half_pos (hb α)).le
    (mul_nonneg (hS α).1.le (dirichletChart_nonneg_of_mem_closedSimplex hy_mem i₀))

/-- At the boundary $y_\alpha = 0$, when $Y_{i_0}(y) > 0$, the diffusion vanishes and the drift is
strictly positive toward the interior (Sec. 2, lines 180–181; this holds for every $y_\alpha = 0$
when $N = 2$). -/
theorem dirichletDiffusionDrift_pos_of_zero_pos {i₀ : ι} {b S : {i // i ≠ i₀} → ℝ}
    (hb : ∀ γ, 0 < b γ) (hS : ∀ γ, 0 < S γ ∧ S γ < 1) {y : {i // i ≠ i₀} → ℝ}
    {α : {i // i ≠ i₀}} (hyα : y α = 0) (hy0 : 0 < dirichletChart i₀ y i₀) :
    0 < dirichletDiffusionDrift i₀ b S y α := by
  rw [dirichletDiffusionDrift_apply, hyα, mul_zero, sub_zero]
  exact mul_pos (half_pos (hb α)) (mul_pos (hS α).1 hy0)

/-- At the vertex $y_\alpha = 1$ on the closed simplex, $Y_{i_0}(y) = 0$, the diffusion vanishes,
and the drift is strictly negative toward the interior (Sec. 2, lines 181–182). -/
theorem dirichletDiffusionDrift_neg_of_one {i₀ : ι} (κ : {i // i ≠ i₀} → ℝ)
    {b S : {i // i ≠ i₀} → ℝ} (hb : ∀ γ, 0 < b γ) (hS : ∀ γ, 0 < S γ ∧ S γ < 1)
    {y : {i // i ≠ i₀} → ℝ} (hy_mem : y ∈ closedSimplexChartRegion i₀) {α : {i // i ≠ i₀}}
    (hyα : y α = 1) :
    dirichletDiffusionVar i₀ κ y α = 0 ∧ dirichletDiffusionDrift i₀ b S y α < 0 := by
  have hy0_nonneg : 0 ≤ dirichletChart i₀ y i₀ :=
    dirichletChart_nonneg_of_mem_closedSimplex hy_mem i₀
  rw [mem_closedSimplexChartRegion_iff] at hy_mem
  have hsum_ge : 1 ≤ ∑ j, y j := by
    calc (1 : ℝ) = y α := hyα.symm
      _ ≤ ∑ j, y j := Finset.single_le_sum (fun j _ ↦ hy_mem.1 j) (Finset.mem_univ α)
  have hy0 : dirichletChart i₀ y i₀ = 0 := by
    rw [dirichletChart_apply_self] at hy0_nonneg ⊢
    linarith
  refine ⟨by rw [dirichletDiffusionVar_apply, hy0, mul_zero], ?_⟩
  rw [dirichletDiffusionDrift_apply, hy0, hyα, mul_zero, zero_sub, mul_one]
  have hpos : 0 < (b α / 2) * (1 - S α) := mul_pos (half_pos (hb α)) (sub_pos.mpr (hS α).2)
  linarith

/-- Boundary discrepancy witness for `md-1.2.tex` (Section 2, lines 180–182): when $N = 3$, at the
closed-simplex boundary point $(Y_1, Y_2) = (0, 1)$ (so $Y_1 = 0$ and $Y_3 = 0$), the drift
$a_1(0, 1)$ vanishes rather than being strictly positive, for any SDE coefficients (in particular
those satisfying the standing positivity and compatibility assumptions). -/
theorem not_pos_drift_at_zero_corner_fin_three (b S : {i : Fin 3 // i ≠ 2} → ℝ) :
    let y : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 0 else 1
    y ∈ closedSimplexChartRegion (2 : Fin 3) ∧
      y ⟨0, by decide⟩ = 0 ∧
      dirichletDiffusionDrift (2 : Fin 3) b S y ⟨0, by decide⟩ = 0 := by
  intro y
  have hsum : ∑ j : {i : Fin 3 // i ≠ 2}, y j = 1 := by
    rw [sum_fin_three_ne_two]
    norm_num [y]
  have hmem : y ∈ closedSimplexChartRegion (2 : Fin 3) := by
    rw [mem_closedSimplexChartRegion_iff]
    refine ⟨fun j ↦ by fin_cases j <;> simp [y], by linarith⟩
  have h0 : y ⟨0, by decide⟩ = 0 := by simp [y]
  refine ⟨hmem, h0, ?_⟩
  rw [dirichletDiffusionDrift_apply, dirichletChart_apply_self, hsum, h0]
  norm_num

end RedundancyAndBoundary

end Papers.arxiv_1303_0217
