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

public import Papers.arxiv_1303_0217.DirichletSDE

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Multivariate Wright–Fisher Diffusion and Dirichlet Potential Stationarity (`arXiv:1303.0217`)

Formalization of the multivariate Wright–Fisher diffusion process (Section 5, Eq. 23) of
J. Bakosi and J. R. Ristorcelli, *A stochastic diffusion process for the
Dirichlet distribution*, `arXiv:1303.0217` (`md-1.2.tex`, LA-UR-12-26980, *Int. J. Stoch. Anal.*,
2013):

1. **Drift and full diffusion covariance** (`wrightFisherDrift`, `wrightFisherCov`,
   `wrightFisherCov_isSymm`, `wrightFisherCov_offDiag_neg`): defines the multivariate Wright–Fisher
   drift $a^{\mathrm{WF}}_\alpha(y) = \frac{1}{2}(\omega_\alpha - \omega y_\alpha)$ and full
   covariance matrix $B^{\mathrm{WF}}_{\alpha\beta}(y) = y_\alpha(\delta_{\alpha\beta} - y_\beta)$,
   proving symmetry and strict off-diagonal negativity on the open simplex (contrasting with the
   diagonal covariance `dirichletDiffusionCov`).
2. **Positive semidefiniteness, positive definiteness, and matrix square root**
   (`wrightFisherCov_quadraticForm_eq`, `posSemidef_wrightFisherCov`, `posDef_wrightFisherCov`,
   `det_wrightFisherCov_ne_zero`, `exists_symm_sqrt_wrightFisherCov`): proves the quadratic-form
   decomposition, positive semidefiniteness on `closedSimplexChartRegion`, strict positive
   definiteness and invertibility on `dirichletChartRegion`, and existence of a real symmetric
   square root $b(y) b(y)^\top = B^{\mathrm{WF}}(y)$ via the spectral theorem.
3. **Gardiner potential condition and stationary Fokker–Planck theorem**
   (`diffusionRowDivergence_wrightFisherCov`, `wrightFisherCov_mulVec_gradLog`,
   `satisfiesPotentialCondition_wrightFisher`, `fokkerPlanckCurrent_wrightFisher_eq_zero`,
   `fokkerPlanckOperator_wrightFisher_eq_zero`): proves that `dirichletChartPDFReal ω i₀` satisfies
   Gardiner's potential condition, has identically zero probability current, and solves the
   stationary Fokker–Planck equation throughout `dirichletChartRegion i₀`.
4. **Off-diagonal radicand discrepancy** (`wrightFisherLiteralRoot`,
   `wrightFisher_literal_sqrt_discrepancy`, `wrightFisher_literal_sqrt_counterexample_fin_three`):
   shows that the literal radicand $Y_\alpha(\delta_{\alpha\beta} - Y_\beta)$ printed in Eq. (23)
   is strictly negative off the diagonal whenever $N \ge 3$ on the open simplex.

## Main declarations

* `Papers.arxiv_1303_0217.wrightFisherDrift`, `Papers.arxiv_1303_0217.wrightFisherCov`,
  `Papers.arxiv_1303_0217.wrightFisherCov_isSymm`,
  `Papers.arxiv_1303_0217.wrightFisherCov_offDiag_neg`: Wright–Fisher drift and full covariance.
* `Papers.arxiv_1303_0217.wrightFisherCov_quadraticForm_eq`,
  `Papers.arxiv_1303_0217.posSemidef_wrightFisherCov`,
  `Papers.arxiv_1303_0217.posDef_wrightFisherCov`,
  `Papers.arxiv_1303_0217.det_wrightFisherCov_ne_zero`,
  `Papers.arxiv_1303_0217.exists_symm_sqrt_wrightFisherCov`: quadratic-form definiteness and
  symmetric square root.
* `Papers.arxiv_1303_0217.diffusionRowDivergence_wrightFisherCov`,
  `Papers.arxiv_1303_0217.wrightFisherCov_mulVec_gradLog`,
  `Papers.arxiv_1303_0217.satisfiesPotentialCondition_wrightFisher`,
  `Papers.arxiv_1303_0217.fokkerPlanckCurrent_wrightFisher_eq_zero`,
  `Papers.arxiv_1303_0217.fokkerPlanckOperator_wrightFisher_eq_zero`: potential-solution
  stationarity of `dirichletChartPDFReal`.
* `Papers.arxiv_1303_0217.wrightFisherLiteralRoot`,
  `Papers.arxiv_1303_0217.wrightFisher_literal_sqrt_discrepancy`,
  `Papers.arxiv_1303_0217.wrightFisher_literal_sqrt_counterexample_fin_three`: Eq. (23)
  off-diagonal radicand discrepancy counterexamples.

## Source correspondence

Corresponds to `md-1.2.tex` (`arXiv:1303.0217`):
* Section 5, Eq. `(23)` (`\label{eq:WF}`, lines 418–438): `wrightFisherDrift`, `wrightFisherCov`,
  `posSemidef_wrightFisherCov`, `posDef_wrightFisherCov`, `exists_symm_sqrt_wrightFisherCov`,
  `wrightFisherCov_offDiag_neg`, `satisfiesPotentialCondition_wrightFisher`,
  `fokkerPlanckCurrent_wrightFisher_eq_zero`, `fokkerPlanckOperator_wrightFisher_eq_zero`,
  `wrightFisher_literal_sqrt_discrepancy`, `wrightFisher_literal_sqrt_counterexample_fin_three`.

## Formalization Notes

* Section 5, Eq. `(23)` (`md-1.2.tex`, lines 421–426): the noise term writes
  $\sum_{\beta=1}^{N-1} \sqrt{Y_\alpha(\delta_{\alpha\beta} - Y_\beta)}\,\mathrm{d}W_{\alpha\beta}$;
  for $N \ge 3$ and $\alpha \ne \beta$ on the open simplex, the off-diagonal radicand
  $-Y_\alpha Y_\beta$ is strictly negative (`wrightFisher_literal_sqrt_discrepancy`), whereas any
  real matrix square root $b(y)$ with $b(y) b(y)^\top = B^{\mathrm{WF}}(y)$ (e.g.
  `exists_symm_sqrt_wrightFisherCov` or the $N$-column dispersion in `JacobiBeta.lean`) yields the
  intended Fokker–Planck covariance $B^{\mathrm{WF}}_{\alpha\beta} = Y_\alpha(\delta_{\alpha\beta} -
  Y_\beta)$.
-/

public section

namespace Papers.arxiv_1303_0217

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

section Drift

variable {ι : Type*} [Fintype ι]

/-- Multivariate Wright–Fisher drift vector field on $\{i // i \ne i_0\} \to \mathbb{R}$
(Eq. 23): $a^{\mathrm{WF}}_\alpha(y) = \frac{1}{2}(\omega_\alpha - \omega y_\alpha)$ where
$\omega = \sum_{i \in \iota} \omega_i$. -/
noncomputable def wrightFisherDrift (ω : ι → ℝ) (i₀ : ι) (y : {i // i ≠ i₀} → ℝ)
    (α : {i // i ≠ i₀}) : ℝ :=
  (1 / 2 : ℝ) * (ω α - (∑ i : ι, ω i) * y α)

/-- Function-level unfolding of `wrightFisherDrift`. -/
lemma wrightFisherDrift_def (ω : ι → ℝ) (i₀ : ι) :
    wrightFisherDrift ω i₀ =
      fun (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) ↦
        (1 / 2 : ℝ) * (ω α - (∑ i : ι, ω i) * y α) := by rfl

/-- Pointwise evaluation of `wrightFisherDrift`. -/
@[simp, grind =] lemma wrightFisherDrift_apply (ω : ι → ℝ) (i₀ : ι)
    (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    wrightFisherDrift ω i₀ y α = (1 / 2 : ℝ) * (ω α - (∑ i : ι, ω i) * y α) := by rfl

end Drift

section CovarianceCalculus

variable {ι : Type*} [DecidableEq ι]

/-- Multivariate Wright–Fisher diffusion covariance matrix field on $\{i // i \ne i_0\} \to
\mathbb{R}$ (Eq. 23): $B^{\mathrm{WF}}_{\alpha\beta}(y) = y_\alpha(\delta_{\alpha\beta} -
y_\beta)$. -/
noncomputable def wrightFisherCov (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) :
    Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ :=
  Matrix.of fun α β ↦ y α * ((if α = β then (1 : ℝ) else 0) - y β)

/-- Function-level unfolding of `wrightFisherCov`. -/
lemma wrightFisherCov_def (i₀ : ι) :
    wrightFisherCov i₀ = fun y ↦
      Matrix.of fun α β ↦ y α * ((if α = β then (1 : ℝ) else 0) - y β) := by rfl

/-- Entrywise evaluation of `wrightFisherCov`. -/
@[simp, grind =] lemma wrightFisherCov_apply (i₀ : ι) (y : {i // i ≠ i₀} → ℝ)
    (α β : {i // i ≠ i₀}) :
    wrightFisherCov i₀ y α β = y α * ((if α = β then (1 : ℝ) else 0) - y β) := by rfl

/-- Diagonal entry of `wrightFisherCov`: $y_\alpha(1 - y_\alpha)$. -/
lemma wrightFisherCov_apply_self (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    wrightFisherCov i₀ y α α = y α * (1 - y α) := by
  simp [wrightFisherCov_apply]

/-- Off-diagonal entry of `wrightFisherCov` for $\alpha \ne \beta$: $-y_\alpha y_\beta$. -/
lemma wrightFisherCov_apply_ne (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) {α β : {i // i ≠ i₀}}
    (h : α ≠ β) :
    wrightFisherCov i₀ y α β = -(y α * y β) := by
  simp [wrightFisherCov_apply, h]

/-- Symmetry of the Wright–Fisher diffusion covariance matrix `wrightFisherCov`. -/
theorem wrightFisherCov_isSymm (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) :
    (wrightFisherCov i₀ y).IsSymm := by
  ext α β
  simp only [Matrix.transpose_apply, wrightFisherCov_apply]
  by_cases h : β = α
  · subst h; rfl
  · have h' : α ≠ β := Ne.symm h
    simp only [ite_eq_right h, ite_eq_right h']
    ring

/-- Literal $(N - 1) \times (N - 1)$ entrywise square-root matrix written in Eq. (23) of
`md-1.2.tex`: $b^{\mathrm{lit}}_{\alpha\beta}(y) = \sqrt{y_\alpha(\delta_{\alpha\beta} -
y_\beta)}$. -/
noncomputable def wrightFisherLiteralRoot (i₀ : ι) (y : {i // i ≠ i₀} → ℝ) :
    Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ :=
  Matrix.of fun α β ↦ Real.sqrt (y α * ((if α = β then (1 : ℝ) else 0) - y β))

/-- Function-level unfolding of `wrightFisherLiteralRoot`. -/
lemma wrightFisherLiteralRoot_def (i₀ : ι) :
    wrightFisherLiteralRoot i₀ = fun y ↦
      Matrix.of fun α β ↦ Real.sqrt (y α * ((if α = β then (1 : ℝ) else 0) - y β)) := by rfl

/-- Entrywise evaluation of `wrightFisherLiteralRoot`. -/
@[simp, grind =] lemma wrightFisherLiteralRoot_apply (i₀ : ι) (y : {i // i ≠ i₀} → ℝ)
    (α β : {i // i ≠ i₀}) :
    wrightFisherLiteralRoot i₀ y α β =
      Real.sqrt (y α * ((if α = β then (1 : ℝ) else 0) - y β)) := by rfl

/-- Axis derivative of `wrightFisherCov i₀ (Function.update y γ s) α β` along `s`. -/
lemma hasDerivAt_wrightFisherCov_update (i₀ : ι) (y : {i // i ≠ i₀} → ℝ)
    (α β γ : {i // i ≠ i₀}) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ wrightFisherCov i₀ (Function.update y γ s) α β)
      (if α = γ ∧ β = γ then 1 - 2 * t
       else if α = γ then -y β
       else if β = γ then -y α
       else 0) t := by
  by_cases hαγ : α = γ
  · by_cases hβγ : β = γ
    · have hαβ : α = β := hαγ.trans hβγ.symm
      have heq : (fun s : ℝ ↦ wrightFisherCov i₀ (Function.update y γ s) α β) =
          fun s : ℝ ↦ s * (1 - s) := by
        ext s
        rw [hαβ, wrightFisherCov_apply_self, hβγ, Function.update_self]
      rw [heq, ite_eq_left ⟨hαγ, hβγ⟩]
      have h1 : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 * (1 - t) + t * (-1)) t :=
        (hasDerivAt_id t).mul (((hasDerivAt_id t).neg).const_add 1)
      convert h1 using 1
      ring
    · have hne : α ≠ β := fun h ↦ hβγ (h.symm.trans hαγ)
      have hnot : ¬(α = γ ∧ β = γ) := fun h ↦ hβγ h.2
      have heq : (fun s : ℝ ↦ wrightFisherCov i₀ (Function.update y γ s) α β) =
          fun s : ℝ ↦ s * (-y β) := by
        ext s
        rw [wrightFisherCov_apply_ne i₀ _ hne, hαγ, Function.update_self,
          Function.update_of_ne hβγ]
        ring
      rw [heq, ite_eq_right hnot, ite_eq_left hαγ]
      simpa using (hasDerivAt_id t).mul_const (-y β)
  · by_cases hβγ : β = γ
    · have hne : α ≠ β := fun h ↦ hαγ (h.trans hβγ)
      have hnot : ¬(α = γ ∧ β = γ) := fun h ↦ hαγ h.1
      have heq : (fun s : ℝ ↦ wrightFisherCov i₀ (Function.update y γ s) α β) =
          fun s : ℝ ↦ (-y α) * s := by
        ext s
        rw [wrightFisherCov_apply_ne i₀ _ hne, hβγ, Function.update_self,
          Function.update_of_ne hαγ]
        ring
      rw [heq, ite_eq_right hnot, ite_eq_right hαγ, ite_eq_left hβγ]
      simpa using (hasDerivAt_id t).const_mul (-y α)
    · have hnot : ¬(α = γ ∧ β = γ) := fun h ↦ hαγ h.1
      have heq : (fun s : ℝ ↦ wrightFisherCov i₀ (Function.update y γ s) α β) =
          fun _ ↦ wrightFisherCov i₀ y α β := by
        ext s
        simp only [wrightFisherCov_apply, Function.update_of_ne hαγ, Function.update_of_ne hβγ]
      rw [heq, ite_eq_right hnot, ite_eq_right hαγ, ite_eq_right hβγ]
      exact hasDerivAt_const t _

/-- Exact partial derivative of `wrightFisherCov i₀ z α β` along coordinate axis `β`. -/
lemma coordPartial_wrightFisherCov_axis (i₀ : ι) (z : {i // i ≠ i₀} → ℝ)
    (α β : {i // i ≠ i₀}) :
    coordPartial β (fun w ↦ wrightFisherCov i₀ w α β) z =
      if α = β then 1 - 2 * z β else -(z α) := by
  rw [coordPartial_eq_deriv_update, (hasDerivAt_wrightFisherCov_update i₀ z α β β (z β)).deriv]
  by_cases h : α = β <;> simp [h]

end CovarianceCalculus

section PotentialAndStationarity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the open simplex, every off-diagonal entry ($\alpha \ne \beta$) of `wrightFisherCov` is
strictly negative (confirming that the Wright–Fisher covariance matrix is full, in contrast to the
diagonal Dirichlet diffusion covariance). -/
theorem wrightFisherCov_offDiag_neg {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ dirichletChartRegion i₀) {α β : {i // i ≠ i₀}} (h : α ≠ β) :
    wrightFisherCov i₀ y α β < 0 := by
  obtain ⟨hy1, _⟩ := mem_dirichletChartRegion_iff.mp hy
  rw [wrightFisherCov_apply_ne i₀ y h]
  exact neg_lt_zero.mpr (mul_pos (hy1 α) (hy1 β))

/-- Algebraic quadratic-form identity for `wrightFisherCov`:
$v^\top B^{\mathrm{WF}}(y) v = Y_{i_0}(y) \sum_\alpha y_\alpha v_\alpha^2 +
\frac{1}{2} \sum_{\alpha,\beta} y_\alpha y_\beta (v_\alpha - v_\beta)^2$. -/
theorem wrightFisherCov_quadraticForm_eq (i₀ : ι) (y v : {i // i ≠ i₀} → ℝ) :
    v ⬝ᵥ (wrightFisherCov i₀ y *ᵥ v) =
      dirichletChart i₀ y i₀ * (∑ α : {i // i ≠ i₀}, y α * v α ^ 2) +
        (1 / 2 : ℝ) * ∑ α : {i // i ≠ i₀}, ∑ β : {i // i ≠ i₀},
          y α * y β * (v α - v β) ^ 2 := by
  have hlhs : v ⬝ᵥ (wrightFisherCov i₀ y *ᵥ v) =
      (∑ α, y α * v α ^ 2) - (∑ α, y α * v α) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, wrightFisherCov_apply]
    have hrow : ∀ α : {i // i ≠ i₀},
        v α * ∑ β : {i // i ≠ i₀}, y α * ((if α = β then (1 : ℝ) else 0) - y β) * v β =
          y α * v α ^ 2 - (y α * v α) * ∑ β : {i // i ≠ i₀}, y β * v β := fun α ↦ by
      have hterm : ∀ β : {i // i ≠ i₀},
          y α * ((if α = β then (1 : ℝ) else 0) - y β) * v β =
            (if α = β then y α * v α else 0) - y α * (y β * v β) := fun β ↦ by
        by_cases h : α = β <;> simp [h] <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hrhs_double :
      ∑ α : {i // i ≠ i₀}, ∑ β : {i // i ≠ i₀}, y α * y β * (v α - v β) ^ 2 =
        2 * (∑ β, y β) * (∑ α, y α * v α ^ 2) - 2 * (∑ α, y α * v α) ^ 2 := by
    have hsplit : ∀ α β : {i // i ≠ i₀},
        y α * y β * (v α - v β) ^ 2 =
          ((y α * v α ^ 2) * y β + y α * (y β * v β ^ 2)) - 2 * ((y α * v α) * (y β * v β)) :=
      fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hlhs, hrhs_double, dirichletChart_apply_self]
  ring

/-- On the closed simplex `closedSimplexChartRegion`, the Wright–Fisher covariance matrix
$B^{\mathrm{WF}}(y)$ is symmetric positive semidefinite. -/
theorem posSemidef_wrightFisherCov {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ closedSimplexChartRegion i₀) :
    (wrightFisherCov i₀ y).PosSemidef := by
  have hy_mem := hy
  rw [mem_closedSimplexChartRegion_iff] at hy
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (wrightFisherCov_isSymm i₀ y)) fun v ↦ ?_
  rw [star_trivial, wrightFisherCov_quadraticForm_eq]
  have hY0 : 0 ≤ dirichletChart i₀ y i₀ := dirichletChart_nonneg_of_mem_closedSimplex hy_mem i₀
  have h1 : 0 ≤ ∑ α : {i // i ≠ i₀}, y α * v α ^ 2 :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (hy.1 α) (sq_nonneg _)
  have h2 : 0 ≤ ∑ α : {i // i ≠ i₀}, ∑ β : {i // i ≠ i₀}, y α * y β * (v α - v β) ^ 2 :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦
      mul_nonneg (mul_nonneg (hy.1 α) (hy.1 β)) (sq_nonneg _)
  positivity

/-- On the open simplex `TauCeti.Probability.dirichletChartRegion`, the Wright–Fisher covariance
matrix $B^{\mathrm{WF}}(y)$ is strictly positive definite. -/
theorem posDef_wrightFisherCov {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ dirichletChartRegion i₀) :
    (wrightFisherCov i₀ y).PosDef := by
  obtain ⟨hy1, _⟩ := mem_dirichletChartRegion_iff.mp hy
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (wrightFisherCov_isSymm i₀ y)) fun v hv ↦ ?_
  rw [star_trivial, wrightFisherCov_quadraticForm_eq]
  obtain ⟨α, hα⟩ := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ γ : {i // i ≠ i₀}, y γ * v γ ^ 2 :=
    Finset.sum_pos' (fun γ _ ↦ mul_nonneg (hy1 γ).le (sq_nonneg _))
      ⟨α, Finset.mem_univ α, mul_pos (hy1 α) (sq_pos_of_ne_zero hα)⟩
  have hY0 : 0 < dirichletChart i₀ y i₀ := dirichletChart_pos hy i₀
  have h2 : 0 ≤ ∑ γ : {i // i ≠ i₀}, ∑ β : {i // i ≠ i₀}, y γ * y β * (v γ - v β) ^ 2 :=
    Finset.sum_nonneg fun γ _ ↦ Finset.sum_nonneg fun β _ ↦
      mul_nonneg (mul_nonneg (hy1 γ).le (hy1 β).le) (sq_nonneg _)
  exact add_pos_of_pos_of_nonneg (mul_pos hY0 hsum_pos) (mul_nonneg (by positivity) h2)

/-- On the open simplex `TauCeti.Probability.dirichletChartRegion`,
$\det B^{\mathrm{WF}}(y) \ne 0$, so $B^{\mathrm{WF}}(y)^{-1}$ exists. -/
theorem det_wrightFisherCov_ne_zero {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ dirichletChartRegion i₀) :
    (wrightFisherCov i₀ y).det ≠ 0 :=
  (posDef_wrightFisherCov hy).det_pos.ne'

/-- On the closed simplex `closedSimplexChartRegion`, the Wright–Fisher covariance matrix admits a
symmetric real matrix square root $b(y) = b(y)^\top$ satisfying
$b(y) b(y)^\top = B^{\mathrm{WF}}(y)$ (via the spectral theorem). -/
theorem exists_symm_sqrt_wrightFisherCov {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ closedSimplexChartRegion i₀) :
    ∃ b : Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ,
      b.IsSymm ∧ b * bᵀ = wrightFisherCov i₀ y := by
  have hpsd := posSemidef_wrightFisherCov hy
  have hH : (wrightFisherCov i₀ y).IsHermitian := hpsd.isHermitian
  let U : Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ := hH.eigenvectorUnitary
  let D : Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ :=
    Matrix.diagonal fun i ↦ Real.sqrt (hH.eigenvalues i)
  let b : Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ := U * D * Uᵀ
  have hU_ortho : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hb_symm : b.IsSymm := by
    change bᵀ = b
    simp [b, D, Matrix.mul_assoc]
  have hspec : U * Matrix.diagonal hH.eigenvalues * Uᵀ = wrightFisherCov i₀ y := by
    have hs := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    exact hs.symm
  refine ⟨b, hb_symm, ?_⟩
  rw [hb_symm.eq]
  have hD_sq : D * D = Matrix.diagonal hH.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i)
  calc b * b = (U * D * Uᵀ) * (U * D * Uᵀ) := rfl
    _ = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᵀ := by
      rw [hU_ortho, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by rw [hD_sq]
    _ = wrightFisherCov i₀ y := hspec

/-- **Section 5 Wright–Fisher radicand discrepancy (`md-1.2.tex`, Eq. 23, lines 421–426)**:
whenever $N \ge 3$ (so `{i // i ≠ i₀}` has two distinct indices $\alpha \ne \beta$) and $y$ lies
in the open simplex `dirichletChartRegion i₀`, the off-diagonal radicand $y_\alpha(\delta_{\alpha
\beta} - y_\beta) = -y_\alpha y_\beta$ is strictly negative (so no real square root exists), and
the literal real matrix `b_lit := wrightFisherLiteralRoot i₀ y` is purely diagonal with
$(b_{\mathrm{lit}} b_{\mathrm{lit}}^\top)_{\alpha\beta} = 0 \ne B^{\mathrm{WF}}_{\alpha\beta}(y)
< 0$. -/
theorem wrightFisher_literal_sqrt_discrepancy {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ dirichletChartRegion i₀) {α β : {i // i ≠ i₀}} (h : α ≠ β) :
    y α * ((if α = β then (1 : ℝ) else 0) - y β) < 0 ∧
      wrightFisherLiteralRoot i₀ y α β = 0 ∧
      (wrightFisherLiteralRoot i₀ y * (wrightFisherLiteralRoot i₀ y)ᵀ) α β = 0 ∧
      wrightFisherCov i₀ y α β < 0 ∧
      wrightFisherLiteralRoot i₀ y * (wrightFisherLiteralRoot i₀ y)ᵀ ≠
        wrightFisherCov i₀ y := by
  obtain ⟨hy1, _⟩ := mem_dirichletChartRegion_iff.mp hy
  have hrad : y α * ((if α = β then (1 : ℝ) else 0) - y β) < 0 := by
    simp only [h, ↓reduceIte, zero_sub, mul_neg]
    exact neg_lt_zero.mpr (mul_pos (hy1 α) (hy1 β))
  have hdiag : ∀ γ δ : {i // i ≠ i₀}, γ ≠ δ → wrightFisherLiteralRoot i₀ y γ δ = 0 :=
    fun γ δ hγδ ↦ by
      rw [wrightFisherLiteralRoot_apply, ite_eq_right hγδ, zero_sub, mul_neg]
      exact Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (mul_pos (hy1 γ) (hy1 δ)).le)
  have hprod0 :
      (wrightFisherLiteralRoot i₀ y * (wrightFisherLiteralRoot i₀ y)ᵀ) α β = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases hαγ : α = γ
    · have hβγ : β ≠ γ := hαγ ▸ h.symm
      rw [Matrix.transpose_apply, hdiag β γ hβγ, mul_zero]
    · rw [hdiag α γ hαγ, zero_mul]
  have hcov_neg : wrightFisherCov i₀ y α β < 0 := wrightFisherCov_offDiag_neg hy h
  have hne : wrightFisherLiteralRoot i₀ y * (wrightFisherLiteralRoot i₀ y)ᵀ ≠
      wrightFisherCov i₀ y := fun heq ↦ by
    have h0 := congrArg (fun M ↦ M α β) heq
    rw [hprod0] at h0
    exact hcov_neg.ne h0.symm
  exact ⟨hrad, hdiag α β h, hprod0, hcov_neg, hne⟩

/-- Concrete $N = 3$ Wright–Fisher Eq. (23) counterexample at the Table 1 interior point
$(Y_1, Y_2) = (1/2, 1/5)$ (with $Y_3 = 3/10$). -/
theorem wrightFisher_literal_sqrt_counterexample_fin_three :
    let y : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 1 / 2 else 1 / 5
    let α : {i : Fin 3 // i ≠ 2} := ⟨0, by decide⟩
    let β : {i : Fin 3 // i ≠ 2} := ⟨1, by decide⟩
    y ∈ dirichletChartRegion (2 : Fin 3) ∧
      y α * ((if α = β then (1 : ℝ) else 0) - y β) = -1 / 10 ∧
      (wrightFisherLiteralRoot (2 : Fin 3) y *
        (wrightFisherLiteralRoot (2 : Fin 3) y)ᵀ) α β = 0 ∧
      wrightFisherCov (2 : Fin 3) y α β = -1 / 10 := by
  intro y α β
  have hsum : ∑ j : {i : Fin 3 // i ≠ 2}, y j = 7 / 10 := by
    rw [sum_fin_three_ne_two]
    norm_num [y]
  have hy : y ∈ dirichletChartRegion (2 : Fin 3) := by
    refine mem_dirichletChartRegion_iff.mpr ⟨fun j ↦ ?_, by linarith⟩
    fin_cases j <;> norm_num [y]
  have hne : α ≠ β := by decide
  have hdisc := wrightFisher_literal_sqrt_discrepancy hy hne
  refine ⟨hy, ?_, hdisc.2.2.1, ?_⟩
  · simp [α, β, y, hne]
    norm_num
  · rw [wrightFisherCov_apply_ne 2 y hne]
    simp [α, β, y]
    norm_num

/-- Exact row-wise divergence of `wrightFisherCov`:
$(\nabla \cdot B^{\mathrm{WF}})_\alpha(y) = 1 - \lvert \iota \rvert y_\alpha$. -/
theorem diffusionRowDivergence_wrightFisherCov (i₀ : ι) (y : {i // i ≠ i₀} → ℝ)
    (α : {i // i ≠ i₀}) :
    diffusionRowDivergence (wrightFisherCov i₀) y α = 1 - (Fintype.card ι : ℝ) * y α := by
  rw [diffusionRowDivergence_apply]
  have hterm : ∀ γ : {i // i ≠ i₀},
      coordPartial γ (fun w ↦ wrightFisherCov i₀ w α γ) y =
        (if γ = α then 1 - y α else 0) - y α := fun γ ↦ by
    rw [coordPartial_wrightFisherCov_axis]
    by_cases h : γ = α
    · rw [ite_eq_left h.symm, ite_eq_left h]
      rw [h]
      ring
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_real : (Fintype.card {i : ι // i ≠ i₀} : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    have hsum_one := Fintype.sum_eq_add_sum_subtype_ne (fun _ : ι ↦ (1 : ℝ)) i₀
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_one
    linarith
  rw [hcard_real]
  ring

/-- Matrix-vector verification of Gardiner's potential identity before inversion:
$B^{\mathrm{WF}}(y) \nabla \ln \mathscr{D}(y) = 2 a^{\mathrm{WF}}(y) - (\nabla \cdot
B^{\mathrm{WF}})(y)$ on the open simplex. -/
theorem wrightFisherCov_mulVec_gradLog {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) {i₀ : ι}
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    wrightFisherCov i₀ y *ᵥ
        (fun β ↦ coordPartial β (fun z ↦ Real.log (dirichletChartPDFReal ω i₀ z)) y) =
      fun α ↦ 2 * wrightFisherDrift ω i₀ y α -
        diffusionRowDivergence (wrightFisherCov i₀) y α := by
  obtain ⟨hy1, _⟩ := mem_dirichletChartRegion_iff.mp hy
  have hY0 : 0 < dirichletChart i₀ y i₀ := dirichletChart_pos hy i₀
  ext α
  rw [Matrix.mulVec, dotProduct]
  have hsum_eq :
      ∑ β : {i // i ≠ i₀},
          wrightFisherCov i₀ y α β *
            coordPartial β (fun z ↦ Real.log (dirichletChartPDFReal ω i₀ z)) y =
        (ω α - 1) - y α * ∑ i : ι, (ω i - 1) := by
    have hterm : ∀ β : {i // i ≠ i₀},
        wrightFisherCov i₀ y α β *
            coordPartial β (fun z ↦ Real.log (dirichletChartPDFReal ω i₀ z)) y =
          ((if α = β then ω α - 1 else 0) - y α * (ω β - 1)) -
            y α * ((ω i₀ - 1) / dirichletChart i₀ y i₀) *
              ((if α = β then (1 : ℝ) else 0) - y β) := fun β ↦ by
      rw [coordPartial_log_dirichletChartPDFReal_eq hω hy β, wrightFisherCov_apply]
      have hyβ : y β ≠ 0 := (hy1 β).ne'
      have hY0ne : dirichletChart i₀ y i₀ ≠ 0 := hY0.ne'
      by_cases h : α = β
      · subst h
        simp only [ite_true]
        field_simp
      · simp only [ite_eq_right h]
        field_simp
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    have hsum_one_sub :
        ∑ β : {i // i ≠ i₀}, ((if α = β then (1 : ℝ) else 0) - y β) =
          dirichletChart i₀ y i₀ := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, dirichletChart_apply_self]
    have hsplit : ∑ i : ι, (ω i - 1) = (ω i₀ - 1) + ∑ β : {i // i ≠ i₀}, (ω β - 1) :=
      Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ ω i - 1) i₀
    have hY0ne : dirichletChart i₀ y i₀ ≠ 0 := hY0.ne'
    rw [hsum_one_sub, hsplit]
    field_simp
    ring
  rw [hsum_eq, diffusionRowDivergence_wrightFisherCov, wrightFisherDrift_apply]
  have hsum_sub : ∑ i : ι, (ω i - 1) = (∑ i : ι, ω i) - (Fintype.card ι : ℝ) := by
    simp [Finset.sum_sub_distrib]
  rw [hsum_sub]
  ring

/-- **Gardiner's potential condition for the multivariate Wright–Fisher process (Eq. 23)**: for
any $\omega_i > 0$, `(wrightFisherDrift ω i₀, wrightFisherCov i₀, dirichletChartPDFReal ω i₀)`
satisfies `SatisfiesPotentialCondition` on `dirichletChartRegion i₀`. -/
theorem satisfiesPotentialCondition_wrightFisher {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) (i₀ : ι) :
    SatisfiesPotentialCondition (wrightFisherDrift ω i₀) (wrightFisherCov i₀)
      (dirichletChartPDFReal ω i₀) (dirichletChartRegion i₀) := by
  rw [satisfiesPotentialCondition_iff]
  intro y hy β
  have hdet : IsUnit (wrightFisherCov i₀ y).det :=
    isUnit_iff_ne_zero.mpr (det_wrightFisherCov_ne_zero hy)
  have hinv : (wrightFisherCov i₀ y)⁻¹ * (wrightFisherCov i₀ y) = 1 :=
    Matrix.nonsing_inv_mul (wrightFisherCov i₀ y) hdet
  have hmul := congrArg ((wrightFisherCov i₀ y)⁻¹ *ᵥ ·) (wrightFisherCov_mulVec_gradLog hω hy)
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
  have hforce : fokkerPlanckPotentialForce (wrightFisherDrift ω i₀) (wrightFisherCov i₀) y =
      (wrightFisherCov i₀ y)⁻¹ *ᵥ
        fun α ↦ 2 * wrightFisherDrift ω i₀ y α - diffusionRowDivergence (wrightFisherCov i₀) y α :=
    congrFun (fokkerPlanckPotentialForce_def _ _) y
  rw [hforce]
  exact congrFun hmul β

/-- **Vanishing probability current for the multivariate Wright–Fisher process** (Sec. 5): the
probability current of `dirichletChartPDFReal ω i₀` vanishes identically on `dirichletChartRegion
i₀`. -/
theorem fokkerPlanckCurrent_wrightFisher_eq_zero {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) {i₀ : ι}
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) (α : {i // i ≠ i₀}) :
    fokkerPlanckCurrent (wrightFisherDrift ω i₀) (wrightFisherCov i₀)
      (dirichletChartPDFReal ω i₀) x α = 0 := by
  let C : ℝ := Real.Gamma (∑ i, ω i) / ∏ i, Real.Gamma (ω i)
  have hC : 0 < C := div_pos
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hω i) ⟨i₀, Finset.mem_univ i₀⟩))
    (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hω i))
  rw [fokkerPlanckCurrent_congr_of_eqOn (isOpen_dirichletChartRegion i₀)
    (fun y hy ↦ dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential ω hy) hx α]
  refine fokkerPlanckCurrent_eq_zero_of_exp_neg_potential hC
    (det_wrightFisherCov_ne_zero hx) ?_
    (fun β ↦ differentiableAt_dirichletPotential ω hx β) ?_ α
  · intro γ β
    exact (hasDerivAt_wrightFisherCov_update i₀ x γ β β (x β)).differentiableAt
  · intro β
    have hpot := (satisfiesPotentialCondition_iff _ _ _ _).mp
      (satisfiesPotentialCondition_wrightFisher hω i₀) x hx β
    rw [coordPartial_log_dirichletChartPDFReal_eq hω hx β] at hpot
    rw [coordPartial_dirichletPotential_eq ω hx β, ← hpot]

/-- **Stationary Fokker–Planck theorem for the multivariate Wright–Fisher process (Eq. 23)**: for
every $\omega_i > 0$, `TauCeti.Probability.dirichletChartPDFReal ω i₀` is a classical stationary
solution of the Wright–Fisher Fokker–Planck equation throughout
`TauCeti.Probability.dirichletChartRegion i₀`. -/
theorem fokkerPlanckOperator_wrightFisher_eq_zero {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) {i₀ : ι}
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) :
    fokkerPlanckOperator (wrightFisherDrift ω i₀) (wrightFisherCov i₀)
      (dirichletChartPDFReal ω i₀) x = 0 := by
  let C : ℝ := Real.Gamma (∑ i, ω i) / ∏ i, Real.Gamma (ω i)
  let F_exp : ({i // i ≠ i₀} → ℝ) → ℝ := fun y ↦ C * Real.exp (-dirichletPotential ω i₀ y)
  have hJ_exp : ∀ y ∈ dirichletChartRegion i₀, ∀ α : {i // i ≠ i₀},
      fokkerPlanckCurrent (wrightFisherDrift ω i₀) (wrightFisherCov i₀) F_exp y α = 0 :=
    fun y hy α ↦ by
      rw [← fokkerPlanckCurrent_congr_of_eqOn (isOpen_dirichletChartRegion i₀)
        (fun z hz ↦ dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential ω hz) hy α]
      exact fokkerPlanckCurrent_wrightFisher_eq_zero hω hy α
  have hF_exp_diff : ∀ y ∈ dirichletChartRegion i₀, ∀ α : {i // i ≠ i₀},
      DifferentiableAt ℝ (fun t : ℝ ↦ F_exp (Function.update y α t)) (y α) := fun y hy α ↦
    (((differentiableAt_dirichletPotential ω hy α).neg).exp).const_mul C
  have haF : ∀ α : {i // i ≠ i₀},
      DifferentiableAt ℝ (fun t : ℝ ↦
        wrightFisherDrift ω i₀ (Function.update x α t) α *
          F_exp (Function.update x α t)) (x α) := fun α ↦ by
    have ha_diff : DifferentiableAt ℝ (fun t : ℝ ↦
        wrightFisherDrift ω i₀ (Function.update x α t) α) (x α) := by
      simp only [wrightFisherDrift_apply, Function.update_self]
      exact ((differentiableAt_id.const_mul (∑ i : ι, ω i)).const_sub (ω α)).const_mul (1 / 2 : ℝ)
    exact ha_diff.mul (hF_exp_diff x hx α)
  have hBF : ∀ α β : {i // i ≠ i₀}, DifferentiableAt ℝ (fun t : ℝ ↦
      coordPartial β (fun z ↦ wrightFisherCov i₀ z α β * F_exp z)
        (Function.update x α t)) (x α) := fun α β ↦ by
    have hcont : ContinuousAt (Function.update x α) (x α) :=
      (differentiable_update_coord x α).continuous.continuousAt
    have hmem : ∀ᶠ t in 𝓝 (x α), Function.update x α t ∈ dirichletChartRegion i₀ :=
      hcont.eventually ((isOpen_dirichletChartRegion i₀).mem_nhds
        (by simpa [Function.update_eq_self] using hx))
    have hev_t : ∀ᶠ t in 𝓝 (x α),
        coordPartial β (fun z ↦ wrightFisherCov i₀ z α β * F_exp z) (Function.update x α t) =
        (if α = β then 1 - 2 * Function.update x α t β else -Function.update x α t α) *
            F_exp (Function.update x α t) +
          wrightFisherCov i₀ (Function.update x α t) α β *
            (F_exp (Function.update x α t) *
              ((ω β - 1) / Function.update x α t β -
                (ω i₀ - 1) / dirichletChart i₀ (Function.update x α t) i₀)) := by
      refine hmem.mono fun t ht ↦ ?_
      have hB_diff := (hasDerivAt_wrightFisherCov_update i₀ (Function.update x α t) α β β
        (Function.update x α t β)).differentiableAt
      have hF_diff := hF_exp_diff (Function.update x α t) ht β
      rw [coordPartial_mul_at β hB_diff hF_diff, coordPartial_wrightFisherCov_axis]
      have hcpF : coordPartial β F_exp (Function.update x α t) =
          F_exp (Function.update x α t) *
            ((ω β - 1) / Function.update x α t β -
              (ω i₀ - 1) / dirichletChart i₀ (Function.update x α t) i₀) := by
        have hdp := coordPartial_dirichletPotential_eq ω ht β
        rw [coordPartial_const_mul_exp_neg_at β C (differentiableAt_dirichletPotential ω ht β),
          neg_mul, ← mul_neg, hdp]
      rw [hcpF]
    have hderiv_coord : ∀ γ : {i // i ≠ i₀},
        DifferentiableAt ℝ (fun t : ℝ ↦ Function.update x α t γ) (x α) := fun γ ↦ by
      by_cases h : γ = α
      · subst h; simp only [Function.update_self]; exact differentiableAt_id
      · simp only [Function.update_of_ne h]; exact differentiableAt_const _
    have hderiv_rhs : DifferentiableAt ℝ (fun t : ℝ ↦
        (if α = β then 1 - 2 * Function.update x α t β else -Function.update x α t α) *
            F_exp (Function.update x α t) +
          wrightFisherCov i₀ (Function.update x α t) α β *
            (F_exp (Function.update x α t) *
              ((ω β - 1) / Function.update x α t β -
                (ω i₀ - 1) / dirichletChart i₀ (Function.update x α t) i₀))) (x α) := by
      have h1 : DifferentiableAt ℝ (fun t : ℝ ↦
          if α = β then 1 - 2 * Function.update x α t β else -Function.update x α t α) (x α) := by
        by_cases hαβ : α = β
        · simp only [ite_eq_left hαβ]
          exact ((hderiv_coord β).const_mul 2).const_sub 1
        · simp only [ite_eq_right hαβ]
          exact (hderiv_coord α).neg
      have h2 := (hasDerivAt_wrightFisherCov_update i₀ x α β α (x α)).differentiableAt
      obtain ⟨hx1, _⟩ := mem_dirichletChartRegion_iff.mp hx
      have hβ_ne : Function.update x α (x α) β ≠ 0 := by
        rw [Function.update_eq_self]
        exact (hx1 β).ne'
      have hi₀_ne : dirichletChart i₀ (Function.update x α (x α)) i₀ ≠ 0 := by
        rw [Function.update_eq_self]
        exact (dirichletChart_pos hx i₀).ne'
      have h3 : DifferentiableAt ℝ (fun t : ℝ ↦
          (ω β - 1) / Function.update x α t β -
            (ω i₀ - 1) / dirichletChart i₀ (Function.update x α t) i₀) (x α) :=
        ((differentiableAt_const _).div (hderiv_coord β) hβ_ne).sub
          ((differentiableAt_const _).div
            (differentiableAt_dirichletChart_self i₀ x α (x α)) hi₀_ne)
      exact (h1.mul (hF_exp_diff x hx α)).add (h2.mul ((hF_exp_diff x hx α).mul h3))
    exact hderiv_rhs.congr_of_eventuallyEq hev_t
  rw [fokkerPlanckOperator_congr_of_eqOn (isOpen_dirichletChartRegion i₀)
    (fun y hy ↦ dirichletChartPDFReal_eq_const_mul_exp_neg_dirichletPotential ω hy) hx]
  exact fokkerPlanckOperator_eq_zero_of_current_eq_zero (isOpen_dirichletChartRegion i₀)
    hJ_exp hx haF hBF

end PotentialAndStationarity

end Papers.arxiv_1303_0217
