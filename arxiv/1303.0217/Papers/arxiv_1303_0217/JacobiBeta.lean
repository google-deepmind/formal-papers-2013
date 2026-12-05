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

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_1303_0217.WrightFisher

import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Multivariate Jacobi Diffusion and Univariate Beta Reduction (`arXiv:1303.0217`)

Formalization of the multivariate Jacobi diffusion process (Section 5, Eq. 24)
and the univariate $N = 2$ Pearson / Beta reduction (Section 5, Eq. 25) of
J. Bakosi and J. R. Ristorcelli, *A stochastic diffusion process for the Dirichlet distribution*,
`arXiv:1303.0217` (`md-1.2.tex`, LA-UR-12-26980, *Int. J. Stoch. Anal.*, 2013):

1. **Multivariate Jacobi diffusion (Eq. 24)**: defines `jacobiDrift`, `jacobiDispersion`,
   `jacobiCov`, and simplex-chart reductions `jacobiChartDrift`, `jacobiChartCov`, and
   `jacobiOrderParams`, proving exact drift and column-sum conservation on the simplex, equivalence
   (up to positive scale $c > 0$) with the Wright–Fisher Fokker–Planck operator, an explicit
   $(N - 1) \times N$ real dispersion factorization of `wrightFisherCov`, and stationarity of
   `dirichletChartPDFReal` with shapes $\omega_i = (-2a/c)\pi_i$. Also proves the counterexamples
   showing that truncating the Eq. (24) noise sum at $\beta = N - 1$ breaks unit-sum conservation
   for $N \ge 2$ and yields variance $c Y_1 (1 - Y_1)^2$ when $N = 2$.
2. **Univariate $N = 2$ Beta reduction (Eq. 25)**: defines `betaDiffusionDrift` and
   `betaDiffusionVar`, proves exact $N = 2$ reductions of the Dirichlet, Wright–Fisher, and
   corrected Jacobi diffusions, identifies `dirichletChartPDFReal` and the coordinate pushforward of
   `dirichletMeasure` with `ProbabilityTheory.betaPDFReal` and `ProbabilityTheory.betaMeasure`, and
   proves the 1D stationary Fokker–Planck equation for `betaPDFReal`.

## Main declarations

* `Papers.arxiv_1303_0217.jacobiDrift`, `Papers.arxiv_1303_0217.jacobiDispersion`,
  `Papers.arxiv_1303_0217.jacobiCov`, `Papers.arxiv_1303_0217.jacobiChartDrift`,
  `Papers.arxiv_1303_0217.jacobiChartCov`, `Papers.arxiv_1303_0217.jacobiOrderParams`,
  `Papers.arxiv_1303_0217.jacobiDrift_sum_eq_zero`,
  `Papers.arxiv_1303_0217.jacobiDispersion_col_sum_eq_zero`,
  `Papers.arxiv_1303_0217.jacobiChartCov_eq_smul_wrightFisherCov`,
  `Papers.arxiv_1303_0217.wrightFisherCov_eq_reduced_jacobi_mul_transpose`,
  `Papers.arxiv_1303_0217.satisfiesPotentialCondition_jacobi`,
  `Papers.arxiv_1303_0217.fokkerPlanckCurrent_jacobi_eq_zero`,
  `Papers.arxiv_1303_0217.fokkerPlanckOperator_jacobi_eq_zero`: corrected Jacobi diffusion
  conservation and stationary Dirichlet Fokker–Planck theorem.
* `Papers.arxiv_1303_0217.jacobiLiteralDispersion`,
  `Papers.arxiv_1303_0217.jacobi_literal_sum_discrepancy`,
  `Papers.arxiv_1303_0217.jacobi_literal_chart_discrepancy`,
  `Papers.arxiv_1303_0217.jacobi_literal_fin_two_variance_ne`: Eq. (24) truncated-sum
  counterexamples.
* `Papers.arxiv_1303_0217.betaDiffusionDrift`, `Papers.arxiv_1303_0217.betaDiffusionVar`,
  `Papers.arxiv_1303_0217.finTwoChartFun`,
  `Papers.arxiv_1303_0217.dirichletDiffusionDrift_fin_two_eq_beta`,
  `Papers.arxiv_1303_0217.dirichletDiffusionVar_fin_two_eq_beta`,
  `Papers.arxiv_1303_0217.wrightFisherDrift_fin_two_eq_beta`,
  `Papers.arxiv_1303_0217.wrightFisherCov_fin_two_eq_beta`,
  `Papers.arxiv_1303_0217.jacobiChartDrift_fin_two_eq_beta`,
  `Papers.arxiv_1303_0217.jacobiChartCov_fin_two_eq_beta`,
  `Papers.arxiv_1303_0217.dirichletChartPDFReal_fin_two_eq_betaPDFReal`,
  `Papers.arxiv_1303_0217.betaMeasure_eq_map_dirichletMeasure_fin_two`,
  `Papers.arxiv_1303_0217.betaDiffusion_fokkerPlanckCurrent_eq_zero`,
  `Papers.arxiv_1303_0217.betaDiffusion_fokkerPlanck_eq_zero`: univariate $N = 2$ Beta reduction
  and stationary Fokker–Planck theorem.

## Source correspondence

Corresponds to `md-1.2.tex` (`arXiv:1303.0217`):
* Section 5, Eq. `(24)` (`\label{eq:Jacobi}`, lines 439–449): `jacobiDrift`, `jacobiDispersion`,
  `jacobiCov`, `jacobiChartDrift`, `jacobiChartCov`, `jacobiOrderParams`,
  `jacobiDrift_sum_eq_zero`, `jacobiDispersion_col_sum_eq_zero`,
  `wrightFisherCov_eq_reduced_jacobi_mul_transpose`, `satisfiesPotentialCondition_jacobi`,
  `fokkerPlanckCurrent_jacobi_eq_zero`, `fokkerPlanckOperator_jacobi_eq_zero`,
  `jacobi_literal_sum_discrepancy`, `jacobi_literal_chart_discrepancy`,
  `jacobi_literal_fin_two_variance_ne`.
* Section 5, Eq. `(25)` (`\label{eq:beta}`, lines 450–458): `betaDiffusionDrift`,
  `betaDiffusionVar`, `dirichletDiffusionDrift_fin_two_eq_beta`,
  `dirichletDiffusionVar_fin_two_eq_beta`, `wrightFisherDrift_fin_two_eq_beta`,
  `wrightFisherCov_fin_two_eq_beta`, `jacobiChartDrift_fin_two_eq_beta`,
  `jacobiChartCov_fin_two_eq_beta`, `dirichletChartPDFReal_fin_two_eq_betaPDFReal`,
  `betaMeasure_eq_map_dirichletMeasure_fin_two`, `betaDiffusion_fokkerPlanckCurrent_eq_zero`,
  `betaDiffusion_fokkerPlanck_eq_zero`.

## Formalization Notes

* Section 5, Eq. `(24)` (`md-1.2.tex`, lines 441–446): the noise sum ends at $\beta = N - 1$ rather
  than $\beta = N$ (compare Gourieroux and Jasiak, *J. Econometrics* 131, 2006); on the open simplex
  for $N \ge 2$, omitting $\beta = N$ leaves the $N$-th noise column sum $\sqrt{c Y_N} > 0$
  uncanceled, violating unit-sum invariance (`jacobi_literal_sum_discrepancy`), and produces 1D
  variance $c Y_1 (1 - Y_1)^2 \ne c Y_1(1 - Y_1)$ when $N = 2$
  (`jacobi_literal_fin_two_variance_ne`).
-/

public section

namespace Papers.arxiv_1303_0217

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

section JacobiDiffusion

section DriftAndParams
variable {ι : Type*}

/-- Drift vector field of the multivariate Jacobi process on $\iota \to \mathbb{R}$ (Eq. 24):
$a^{\mathrm{J}}_\alpha(Y) = a (Y_\alpha - \pi_\alpha)$. -/
def jacobiDrift (a : ℝ) (π Y : ι → ℝ) (α : ι) : ℝ :=
  a * (Y α - π α)

/-- Function-level unfolding of `jacobiDrift`. -/
lemma jacobiDrift_def (a : ℝ) (π : ι → ℝ) :
    jacobiDrift a π = fun Y α ↦ a * (Y α - π α) := by rfl

/-- Pointwise evaluation of `jacobiDrift`. -/
@[simp, grind =] lemma jacobiDrift_apply (a : ℝ) (π Y : ι → ℝ) (α : ι) :
    jacobiDrift a π Y α = a * (Y α - π α) := by rfl

/-- Invariant Dirichlet shape parameters $\omega_i = (-2 a / c) \pi_i$ induced by the Jacobi
parameters $(a, c, \boldsymbol{\pi})$ ($a < 0$, $c > 0$, $\pi_i > 0$, $\sum \pi_i = 1$). -/
noncomputable def jacobiOrderParams (a c : ℝ) (π : ι → ℝ) (i : ι) : ℝ :=
  (-2 * a / c) * π i

/-- Function-level unfolding of `jacobiOrderParams`. -/
lemma jacobiOrderParams_def (a c : ℝ) (π : ι → ℝ) :
    jacobiOrderParams a c π = fun i ↦ (-2 * a / c) * π i := by rfl

/-- Pointwise evaluation of `jacobiOrderParams`. -/
@[simp, grind =] lemma jacobiOrderParams_apply (a c : ℝ) (π : ι → ℝ) (i : ι) :
    jacobiOrderParams a c π i = (-2 * a / c) * π i := by rfl

/-- Positivity of `jacobiOrderParams` for $a < 0$, $c > 0$, $\pi_i > 0$. -/
theorem jacobiOrderParams_pos {a c : ℝ} (ha : a < 0) (hc : 0 < c) {π : ι → ℝ}
    (hπ : ∀ i : ι, 0 < π i) (i : ι) :
    0 < jacobiOrderParams a c π i := by
  rw [jacobiOrderParams_apply]
  exact mul_pos (div_pos (by linarith) hc) (hπ i)

end DriftAndParams

section DriftSum
variable {ι : Type*} [Fintype ι]

/-- Exact unit-sum conservation for the Jacobi drift:
$\sum_{\alpha \in \iota} a^{\mathrm{J}}_\alpha(Y) = 0$ whenever $\sum Y_\alpha = 1$ and
$\sum \pi_\alpha = 1$. -/
theorem jacobiDrift_sum_eq_zero {a : ℝ} {π Y : ι → ℝ} (hπ : ∑ i : ι, π i = 1)
    (hY : ∑ i : ι, Y i = 1) :
    ∑ α : ι, jacobiDrift a π Y α = 0 := by
  simp_rw [jacobiDrift_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hY, hπ, sub_self, mul_zero]

end DriftSum

section DispersionDefs
variable {ι : Type*} [DecidableEq ι]

/-- Corrected $N \times N$ dispersion matrix of the multivariate Jacobi process (summing over all
$\beta \in \iota$, repairing the upper limit in Eq. 24):
$\sigma^{\mathrm{J}}_{\alpha\beta}(Y) = \delta_{\alpha\beta} \sqrt{c Y_\alpha} -
Y_\alpha \sqrt{c Y_\beta}$. -/
noncomputable def jacobiDispersion (c : ℝ) (Y : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) -
    Y α * Real.sqrt (c * Y β)

/-- Function-level unfolding of `jacobiDispersion`. -/
lemma jacobiDispersion_def (c : ℝ) :
    jacobiDispersion c = fun (Y : ι → ℝ) ↦
      Matrix.of fun α β ↦ (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) -
        Y α * Real.sqrt (c * Y β) := by rfl

/-- Entrywise evaluation of `jacobiDispersion`. -/
@[simp, grind =] lemma jacobiDispersion_apply (c : ℝ) (Y : ι → ℝ) (α β : ι) :
    jacobiDispersion c Y α β =
      (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) - Y α * Real.sqrt (c * Y β) := by rfl

/-- Literal $N \times N$ dispersion matrix written in Eq. (24) of `md-1.2.tex`, where the second sum
stops at $\beta = N - 1$ (`β ≠ i₀`) instead of summing over all $\beta \in \iota$. -/
noncomputable def jacobiLiteralDispersion (i₀ : ι) (c : ℝ) (Y : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun α β ↦ (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) -
    (if β ≠ i₀ then Y α * Real.sqrt (c * Y β) else 0)

/-- Function-level unfolding of `jacobiLiteralDispersion`. -/
lemma jacobiLiteralDispersion_def (i₀ : ι) (c : ℝ) :
    jacobiLiteralDispersion i₀ c = fun (Y : ι → ℝ) ↦
      Matrix.of fun α β ↦ (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) -
        (if β ≠ i₀ then Y α * Real.sqrt (c * Y β) else 0) := by rfl

/-- Entrywise evaluation of `jacobiLiteralDispersion`. -/
@[simp, grind =] lemma jacobiLiteralDispersion_apply (i₀ : ι) (c : ℝ) (Y : ι → ℝ) (α β : ι) :
    jacobiLiteralDispersion i₀ c Y α β =
      (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) -
        (if β ≠ i₀ then Y α * Real.sqrt (c * Y β) else 0) := by rfl

end DispersionDefs

section CovarianceAndStationarity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ambient $N \times N$ covariance matrix of the corrected multivariate Jacobi diffusion:
$B^{\mathrm{J}}(Y) = \sigma^{\mathrm{J}}(Y) \sigma^{\mathrm{J}}(Y)^\top$. -/
noncomputable def jacobiCov (c : ℝ) (Y : ι → ℝ) : Matrix ι ι ℝ :=
  jacobiDispersion c Y * (jacobiDispersion c Y)ᵀ

/-- Function-level unfolding of `jacobiCov`. -/
lemma jacobiCov_def (c : ℝ) :
    jacobiCov c = fun (Y : ι → ℝ) ↦ jacobiDispersion c Y * (jacobiDispersion c Y)ᵀ := by rfl

/-- Entrywise evaluation of `jacobiCov`. -/
@[simp, grind =] lemma jacobiCov_apply (c : ℝ) (Y : ι → ℝ) (α γ : ι) :
    jacobiCov c Y α γ = (jacobiDispersion c Y * (jacobiDispersion c Y)ᵀ) α γ := by rfl

/-- Entrywise evaluation of `jacobiCov` on the unit-sum hyperplane when $c Y_i \ge 0$:
$B^{\mathrm{J}}_{\alpha\gamma}(Y) = c Y_\alpha (\delta_{\alpha\gamma} - Y_\gamma)$. -/
theorem jacobiCov_apply_of_sum_eq_one {c : ℝ} {Y : ι → ℝ} (hsum : ∑ i : ι, Y i = 1)
    (hnonneg : ∀ i : ι, 0 ≤ c * Y i) (α γ : ι) :
    jacobiCov c Y α γ = c * Y α * ((if α = γ then (1 : ℝ) else 0) - Y γ) := by
  rw [jacobiCov_apply, Matrix.mul_apply]
  have hdisp : ∀ u v : ι,
      jacobiDispersion c Y u v = Real.sqrt (c * Y v) * ((if u = v then (1 : ℝ) else 0) - Y u) :=
    fun u v ↦ by
      rw [jacobiDispersion_apply]
      by_cases h : u = v <;> [subst h; simp [h]] <;> ring
  have hterm : ∀ β : ι,
      jacobiDispersion c Y α β * (jacobiDispersion c Y)ᵀ β γ =
        (if α = β ∧ γ = β then c * Y α else 0) -
          (if α = β then c * Y α * Y γ else 0) -
          (if γ = β then c * Y α * Y γ else 0) +
          Y α * Y γ * (c * Y β) := fun β ↦ by
    rw [Matrix.transpose_apply, hdisp α β, hdisp γ β]
    have hsq : Real.sqrt (c * Y β) * Real.sqrt (c * Y β) = c * Y β :=
      Real.mul_self_sqrt (hnonneg β)
    have hcalc : Real.sqrt (c * Y β) * ((if α = β then (1 : ℝ) else 0) - Y α) *
          (Real.sqrt (c * Y β) * ((if γ = β then (1 : ℝ) else 0) - Y γ)) =
        (c * Y β) * (((if α = β then (1 : ℝ) else 0) - Y α) *
          ((if γ = β then (1 : ℝ) else 0) - Y γ)) := by
      calc _ = (Real.sqrt (c * Y β) * Real.sqrt (c * Y β)) *
              (((if α = β then (1 : ℝ) else 0) - Y α) *
                ((if γ = β then (1 : ℝ) else 0) - Y γ)) := by ring
        _ = _ := by rw [hsq]
    rw [hcalc]
    by_cases hαβ : α = β <;> by_cases hγβ : γ = β
    · subst hαβ hγβ; simp; ring
    · subst hαβ; simp [hγβ]; ring
    · subst hγβ; simp [hαβ]; ring
    · simp [hαβ, hγβ]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
  have h1 : (∑ β : ι, if α = β ∧ γ = β then c * Y α else 0) =
      if α = γ then c * Y α else 0 := by
    by_cases hαγ : α = γ
    · subst hαγ
      simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · have hzero : ∀ β : ι, ¬(α = β ∧ γ = β) := fun β ⟨h1, h2⟩ ↦ hαγ (h1.trans h2.symm)
      simp [hαγ, hzero]
  have h2 : (∑ β : ι, if α = β then c * Y α * Y γ else 0) = c * Y α * Y γ := by
    simp
  have h3 : (∑ β : ι, if γ = β then c * Y α * Y γ else 0) = c * Y α * Y γ := by
    simp
  rw [h1, h2, h3]
  by_cases hαγ : α = γ <;> simp [hαγ] <;> ring

/-- Exact unit-sum conservation for every noise column of the corrected Jacobi dispersion matrix:
$\sum_{\alpha \in \iota} \sigma^{\mathrm{J}}_{\alpha\beta}(Y) = 0$ whenever $\sum Y_\alpha = 1$. -/
theorem jacobiDispersion_col_sum_eq_zero (c : ℝ) {Y : ι → ℝ} (hY : ∑ i : ι, Y i = 1) (β : ι) :
    ∑ α : ι, jacobiDispersion c Y α β = 0 := by
  simp_rw [jacobiDispersion_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, hY, one_mul]
  have hdiag : ∑ α : ι, (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) =
      Real.sqrt (c * Y β) := by
    have hsplit : ∀ α : ι, (if α = β then (1 : ℝ) else 0) * Real.sqrt (c * Y α) =
        if α = β then Real.sqrt (c * Y β) else 0 := fun α ↦ by
      by_cases h : α = β <;> simp [h]
    simp_rw [hsplit]
    simp
  rw [hdiag, sub_self]

/-- **Section 5 Jacobi truncated-sum discrepancy (`md-1.2.tex`, Eq. 24, lines 441–446)**:
omitting the $\beta = i_0$ ($N$-th) term in the noise sum leaves an uncanceled
$\sqrt{c Y_{i_0}} > 0$ in the $i_0$-th column sum and a strictly positive total variance
$c Y_{i_0} > 0$ of $\sum_{\alpha=1}^N Y_\alpha$ throughout the open simplex for every $N \ge 2$ and
$c > 0$. -/
theorem jacobi_literal_sum_discrepancy (i₀ : ι) {c : ℝ} (hc : 0 < c) {Y : ι → ℝ}
    (hY_pos : ∀ i : ι, 0 < Y i) :
    ∑ α : ι, jacobiLiteralDispersion i₀ c Y α i₀ = Real.sqrt (c * Y i₀) ∧
      ∑ α : ι, jacobiLiteralDispersion i₀ c Y α i₀ ≠ 0 ∧
      ∑ α : ι, ∑ γ : ι,
        (jacobiLiteralDispersion i₀ c Y * (jacobiLiteralDispersion i₀ c Y)ᵀ) α γ =
          (∑ α : ι, jacobiLiteralDispersion i₀ c Y α i₀) ^ 2 +
            ∑ β ∈ Finset.univ.erase i₀, (1 - ∑ α : ι, Y α) ^ 2 * (c * Y β) := by
  have hcol : ∑ α : ι, jacobiLiteralDispersion i₀ c Y α i₀ = Real.sqrt (c * Y i₀) := by
    have hterm : ∀ α : ι, jacobiLiteralDispersion i₀ c Y α i₀ =
        if α = i₀ then Real.sqrt (c * Y i₀) else 0 := fun α ↦ by
      rw [jacobiLiteralDispersion_apply]
      by_cases h : α = i₀ <;> simp [h]
    simp_rw [hterm]
    simp
  have hcol_ne : ∑ α : ι, jacobiLiteralDispersion i₀ c Y α i₀ ≠ 0 := by
    rw [hcol]
    exact (Real.sqrt_pos.mpr (mul_pos hc (hY_pos i₀))).ne'
  have hvar :
      ∑ α : ι, ∑ γ : ι,
          (jacobiLiteralDispersion i₀ c Y * (jacobiLiteralDispersion i₀ c Y)ᵀ) α γ =
        (∑ α : ι, jacobiLiteralDispersion i₀ c Y α i₀) ^ 2 +
          ∑ β ∈ Finset.univ.erase i₀, (1 - ∑ α : ι, Y α) ^ 2 * (c * Y β) := by
    have hsum_cols :
        ∑ α : ι, ∑ γ : ι,
            (jacobiLiteralDispersion i₀ c Y * (jacobiLiteralDispersion i₀ c Y)ᵀ) α γ =
          ∑ β : ι, (∑ α : ι, jacobiLiteralDispersion i₀ c Y α β) ^ 2 := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ α : ι, ∑ γ : ι, ∑ x : ι,
              jacobiLiteralDispersion i₀ c Y α x * jacobiLiteralDispersion i₀ c Y γ x
          = ∑ α : ι, ∑ x : ι, ∑ γ : ι,
              jacobiLiteralDispersion i₀ c Y α x * jacobiLiteralDispersion i₀ c Y γ x :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ x : ι, ∑ α : ι, ∑ γ : ι,
              jacobiLiteralDispersion i₀ c Y α x * jacobiLiteralDispersion i₀ c Y γ x :=
            Finset.sum_comm
        _ = ∑ x : ι, (∑ α : ι, jacobiLiteralDispersion i₀ c Y α x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hsum_cols, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβne : β ≠ i₀ := Finset.ne_of_mem_erase hβ
    have hcolβ : ∑ α : ι, jacobiLiteralDispersion i₀ c Y α β =
        (1 - ∑ α : ι, Y α) * Real.sqrt (c * Y β) := by
      have htermβ : ∀ α : ι, jacobiLiteralDispersion i₀ c Y α β =
          (if α = β then Real.sqrt (c * Y β) else 0) - Y α * Real.sqrt (c * Y β) := fun α ↦ by
        rw [jacobiLiteralDispersion_apply, ite_eq_left hβne]
        by_cases h : α = β
        · subst h; simp
        · simp [h]
      simp_rw [htermβ]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hcolβ, mul_pow, Real.sq_sqrt (mul_pos hc (hY_pos β)).le]
  exact ⟨hcol, hcol_ne, hvar⟩

/-- Simplex-chart specialization of `jacobi_literal_sum_discrepancy`: at any point
$Y = \mathrm{dirichletChart}\,i_0\,y$ on the open simplex (satisfying $Y_i > 0$ and
$\sum_i Y_i = 1$), truncating the Eq. (24) sum at $N - 1$ leaves total sum variance
$c Y_{i_0} > 0$. -/
theorem jacobi_literal_chart_discrepancy {i₀ : ι} {c : ℝ} (hc : 0 < c)
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ dirichletChartRegion i₀) :
    let Y := dirichletChart i₀ y
    (∀ i, 0 < Y i) ∧ ∑ i : ι, Y i = 1 ∧
      ∑ α : ι, jacobiLiteralDispersion i₀ c Y α i₀ = Real.sqrt (c * Y i₀) ∧
      ∑ α : ι, ∑ γ : ι,
        (jacobiLiteralDispersion i₀ c Y * (jacobiLiteralDispersion i₀ c Y)ᵀ) α γ = c * Y i₀ ∧
      0 < c * Y i₀ := by
  intro Y
  have hY_pos : ∀ i : ι, 0 < Y i := fun i ↦ dirichletChart_pos hy i
  have hY_sum : ∑ i : ι, Y i = 1 := sum_dirichletChart i₀ y
  have hdisc := jacobi_literal_sum_discrepancy i₀ hc hY_pos
  refine ⟨hY_pos, hY_sum, hdisc.1, ?_, mul_pos hc (hY_pos i₀)⟩
  rw [hdisc.2.2, hY_sum, sub_self, zero_pow two_ne_zero]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, hdisc.1]
  exact Real.sq_sqrt (mul_pos hc (hY_pos i₀)).le

/-- Concrete $N = 2$ discrepancy of Eq. (24) in `md-1.2.tex`: summing only over $\beta = 1$
($\beta \ne 1$) yields 1D diffusion variance $c Y_0 (1 - Y_0)^2 \ne c Y_0 (1 - Y_0)$ throughout
$Y_0 \in (0, 1)$. -/
theorem jacobi_literal_fin_two_variance_ne {c y₀ : ℝ} (hc : 0 < c) (hy0 : 0 < y₀) (hy1 : y₀ < 1) :
    let Y : Fin 2 → ℝ := ![y₀, 1 - y₀]
    (jacobiLiteralDispersion (1 : Fin 2) c Y *
        (jacobiLiteralDispersion (1 : Fin 2) c Y)ᵀ) 0 0 = c * y₀ * (1 - y₀) ^ 2 ∧
      (jacobiLiteralDispersion (1 : Fin 2) c Y *
        (jacobiLiteralDispersion (1 : Fin 2) c Y)ᵀ) 0 0 ≠ c * y₀ * (1 - y₀) := by
  intro Y
  have hval : (jacobiLiteralDispersion (1 : Fin 2) c Y *
      (jacobiLiteralDispersion (1 : Fin 2) c Y)ᵀ) 0 0 = c * y₀ * (1 - y₀) ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, jacobiLiteralDispersion_apply, Y, Matrix.cons_val_zero]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h11 : ¬((1 : Fin 2) ≠ 1) := by decide
    simp only [↓reduceIte, h01, ne_eq, not_false_eq_true, h11, zero_mul, sub_zero, mul_zero]
    have hfact : Real.sqrt (c * y₀) - y₀ * Real.sqrt (c * y₀) =
        (1 - y₀) * Real.sqrt (c * y₀) := by ring
    rw [one_mul, hfact]
    calc ((1 - y₀) * Real.sqrt (c * y₀)) * ((1 - y₀) * Real.sqrt (c * y₀)) + 0
        = (1 - y₀) ^ 2 * (Real.sqrt (c * y₀) * Real.sqrt (c * y₀)) := by ring
      _ = (1 - y₀) ^ 2 * (c * y₀) := by rw [Real.mul_self_sqrt (mul_pos hc hy0).le]
      _ = c * y₀ * (1 - y₀) ^ 2 := by ring
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval] at heq
  have hdiff : c * y₀ * (1 - y₀) * y₀ = 0 := by linarith
  have hpos : 0 < c * y₀ * (1 - y₀) * y₀ :=
    mul_pos (mul_pos (mul_pos hc hy0) (sub_pos.mpr hy1)) hy0
  linarith

/-- Simplex-chart drift of the corrected multivariate Jacobi process on
$\{i // i \ne i_0\} \to \mathbb{R}$. -/
noncomputable def jacobiChartDrift (i₀ : ι) (a : ℝ) (π : ι → ℝ) (y : {i // i ≠ i₀} → ℝ)
    (α : {i // i ≠ i₀}) : ℝ :=
  jacobiDrift a π (dirichletChart i₀ y) α

/-- Function-level unfolding of `jacobiChartDrift`. -/
lemma jacobiChartDrift_def (i₀ : ι) (a : ℝ) (π : ι → ℝ) :
    jacobiChartDrift i₀ a π =
      fun y (α : {i // i ≠ i₀}) ↦ jacobiDrift a π (dirichletChart i₀ y) α := by rfl

/-- Pointwise evaluation of `jacobiChartDrift`. -/
@[simp, grind =] lemma jacobiChartDrift_apply (i₀ : ι) (a : ℝ) (π : ι → ℝ)
    (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    jacobiChartDrift i₀ a π y α = a * (y α - π α) := by
  simp [jacobiChartDrift, jacobiDrift]

/-- Simplex-chart covariance matrix of the corrected multivariate Jacobi process on
$\{i // i \ne i_0\} \to \mathbb{R}$. -/
noncomputable def jacobiChartCov (i₀ : ι) (c : ℝ) (y : {i // i ≠ i₀} → ℝ) :
    Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ :=
  Matrix.of fun α β ↦ jacobiCov c (dirichletChart i₀ y) α β

/-- Function-level unfolding of `jacobiChartCov`. -/
lemma jacobiChartCov_def (i₀ : ι) (c : ℝ) :
    jacobiChartCov i₀ c = fun y ↦
      Matrix.of fun (α β : {i // i ≠ i₀}) ↦ jacobiCov c (dirichletChart i₀ y) α β := by rfl

/-- Pointwise entry of `jacobiChartCov`. -/
@[simp, grind =] lemma jacobiChartCov_apply (i₀ : ι) (c : ℝ) (y : {i // i ≠ i₀} → ℝ)
    (α β : {i // i ≠ i₀}) :
    jacobiChartCov i₀ c y α β = jacobiCov c (dirichletChart i₀ y) α β := by rfl

/-- On the closed simplex `closedSimplexChartRegion`, the corrected Jacobi covariance matrix
equals $c \cdot B^{\mathrm{WF}}(y)$. -/
theorem jacobiChartCov_eq_smul_wrightFisherCov {i₀ : ι} {c : ℝ} (hc : 0 ≤ c)
    {y : {i // i ≠ i₀} → ℝ} (hy : y ∈ closedSimplexChartRegion i₀) :
    jacobiChartCov i₀ c y = c • wrightFisherCov i₀ y := by
  ext α β
  rw [jacobiChartCov_apply, jacobiCov_apply_of_sum_eq_one (sum_dirichletChart i₀ y)
    (fun i ↦ mul_nonneg hc (dirichletChart_nonneg_of_mem_closedSimplex hy i)),
    dirichletChart_apply_coe, dirichletChart_apply_coe, Matrix.smul_apply, smul_eq_mul,
    wrightFisherCov_apply]
  by_cases h : α = β
  · simp [h]; ring
  · have h' : (α : ι) ≠ (β : ι) := fun heq ↦ h (Subtype.ext heq)
    simp [h, h']; ring

/-- Explicit $(N - 1) \times N$ real dispersion factorization of the multivariate Wright–Fisher
covariance matrix (comparing Eq. 23 against the corrected Eq. 24): defining
$b_{\alpha\beta}(y) = \delta_{\alpha\beta}\sqrt{Y_\beta(y)} - Y_\alpha(y)\sqrt{Y_\beta(y)}$
for $\alpha \ne i_0$ and $\beta \in \iota$, we have $b(y) b(y)^\top = B^{\mathrm{WF}}(y)$ on
`closedSimplexChartRegion i₀`. -/
theorem wrightFisherCov_eq_reduced_jacobi_mul_transpose {i₀ : ι} {y : {i // i ≠ i₀} → ℝ}
    (hy : y ∈ closedSimplexChartRegion i₀) :
    let b : Matrix {i // i ≠ i₀} ι ℝ :=
      Matrix.of fun α β ↦ jacobiDispersion (1 : ℝ) (dirichletChart i₀ y) α β
    b * bᵀ = wrightFisherCov i₀ y := by
  intro b
  ext α γ
  have hcov : (b * bᵀ) α γ = jacobiChartCov i₀ 1 y α γ := by
    rw [jacobiChartCov_apply, jacobiCov_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  rw [hcov, jacobiChartCov_eq_smul_wrightFisherCov zero_le_one hy, one_smul]

/-- When $c \ne 0$ and $\sum_{i \in \iota} \pi_i = 1$, the Jacobi chart drift equals
$c \cdot a^{\mathrm{WF}}(y)$ with Dirichlet parameter vector `jacobiOrderParams a c π`. -/
theorem jacobiChartDrift_eq_smul_wrightFisherDrift (i₀ : ι) (a : ℝ) {c : ℝ} (hc : c ≠ 0)
    {π : ι → ℝ} (hπ_sum : ∑ i : ι, π i = 1) (y : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    jacobiChartDrift i₀ a π y α = c * wrightFisherDrift (jacobiOrderParams a c π) i₀ y α := by
  rw [jacobiChartDrift_apply, wrightFisherDrift_apply]
  have hsum : ∑ i : ι, jacobiOrderParams a c π i = -2 * a / c := by
    simp_rw [jacobiOrderParams_apply, ← Finset.mul_sum, hπ_sum, mul_one]
  rw [hsum, jacobiOrderParams_apply]
  field_simp
  ring

private lemma fokkerPlanckPotentialForce_congr_of_eqOn {i₀ : ι}
    {a₁ a₂ : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ)}
    {B₁ B₂ : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ}
    {U : Set ({i // i ≠ i₀} → ℝ)} (hU : IsOpen U)
    (ha : ∀ y ∈ U, ∀ α, a₁ y α = a₂ y α) (hB : ∀ y ∈ U, B₁ y = B₂ y)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ U) (β : {i // i ≠ i₀}) :
    fokkerPlanckPotentialForce a₁ B₁ x β = fokkerPlanckPotentialForce a₂ B₂ x β := by
  have hevB : B₁ =ᶠ[𝓝 x] B₂ := Filter.eventually_of_mem (hU.mem_nhds hx) hB
  rw [fokkerPlanckPotentialForce_apply, fokkerPlanckPotentialForce_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hB x hx, ha x hx]
  congr 2
  rw [diffusionRowDivergence_apply B₁, diffusionRowDivergence_apply B₂]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  exact coordPartial_congr_of_eventuallyEq γ (hevB.mono fun y hy ↦ by dsimp only; rw [hy])

private lemma fokkerPlanckCurrent_congr_field_of_eqOn {i₀ : ι}
    {a₁ a₂ : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ)}
    {B₁ B₂ : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ}
    (F : ({i // i ≠ i₀} → ℝ) → ℝ) {U : Set ({i // i ≠ i₀} → ℝ)} (hU : IsOpen U)
    (ha : ∀ y ∈ U, ∀ α, a₁ y α = a₂ y α) (hB : ∀ y ∈ U, B₁ y = B₂ y)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ U) (α : {i // i ≠ i₀}) :
    fokkerPlanckCurrent a₁ B₁ F x α = fokkerPlanckCurrent a₂ B₂ F x α := by
  have hevB : B₁ =ᶠ[𝓝 x] B₂ := Filter.eventually_of_mem (hU.mem_nhds hx) hB
  simp only [fokkerPlanckCurrent_apply, ha x hx]
  congr 2
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact coordPartial_congr_of_eventuallyEq β (hevB.mono fun y hy ↦ by dsimp only; rw [hy])

private lemma fokkerPlanckOperator_congr_field_of_eqOn {i₀ : ι}
    {a₁ a₂ : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ)}
    {B₁ B₂ : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ}
    (F : ({i // i ≠ i₀} → ℝ) → ℝ) {U : Set ({i // i ≠ i₀} → ℝ)} (hU : IsOpen U)
    (ha : ∀ y ∈ U, ∀ α, a₁ y α = a₂ y α) (hB : ∀ y ∈ U, B₁ y = B₂ y)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ U) :
    fokkerPlanckOperator a₁ B₁ F x = fokkerPlanckOperator a₂ B₂ F x := by
  have heva : a₁ =ᶠ[𝓝 x] a₂ :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ funext (ha y hy)
  have hevB : B₁ =ᶠ[𝓝 x] B₂ := Filter.eventually_of_mem (hU.mem_nhds hx) hB
  simp only [fokkerPlanckOperator_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact coordPartial_congr_of_eventuallyEq α
      (heva.mono fun y hy ↦ by dsimp only; rw [hy])
  · congr 1
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    refine coordPartial_congr_of_eventuallyEq α ?_
    refine Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ ?_
    have hev_y : B₁ =ᶠ[𝓝 y] B₂ := Filter.eventually_of_mem (hU.mem_nhds hy) hB
    exact coordPartial_congr_of_eventuallyEq β (hev_y.mono fun z hz ↦ by dsimp only; rw [hz])

private lemma fokkerPlanckPotentialForce_smul {i₀ : ι}
    (a : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ))
    (B : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ)
    {c : ℝ} (hc : c ≠ 0) {x : {i // i ≠ i₀} → ℝ} (hB : (B x).det ≠ 0) (β : {i // i ≠ i₀}) :
    fokkerPlanckPotentialForce (fun y α ↦ c * a y α) (fun y ↦ c • B y) x β =
      fokkerPlanckPotentialForce a B x β := by
  rw [fokkerPlanckPotentialForce_apply, fokkerPlanckPotentialForce_apply]
  have hdet_B : IsUnit (B x).det := isUnit_iff_ne_zero.mpr hB
  have hinv : (c • B x)⁻¹ = c⁻¹ • (B x)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv (B x) hdet_B]
  have hdiv : ∀ α : {i // i ≠ i₀},
      diffusionRowDivergence (fun y ↦ c • B y) x α = c * diffusionRowDivergence B x α :=
    fun α ↦ by
      rw [diffusionRowDivergence_apply, diffusionRowDivergence_apply]
      have hterm : ∀ γ : {i // i ≠ i₀},
          coordPartial γ (fun y ↦ (c • B y) α γ) x = c * coordPartial γ (fun y ↦ B y α γ) x :=
        fun γ ↦ by
          have heq : (fun y ↦ (c • B y) α γ) = fun y ↦ c * B y α γ := funext fun _ ↦ rfl
          rw [heq, coordPartial_const_mul_at]
      simp_rw [hterm, ← Finset.mul_sum]
  simp_rw [hinv, hdiv, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  calc c⁻¹ * (B x)⁻¹ β α * (2 * (c * a x α) - c * diffusionRowDivergence B x α)
      = (c⁻¹ * c) * ((B x)⁻¹ β α * (2 * a x α - diffusionRowDivergence B x α)) := by ring
    _ = (B x)⁻¹ β α * (2 * a x α - diffusionRowDivergence B x α) := by
      rw [inv_mul_cancel₀ hc, one_mul]

private lemma fokkerPlanckCurrent_smul {i₀ : ι}
    (a : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ))
    (B : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ)
    (c : ℝ) (F : ({i // i ≠ i₀} → ℝ) → ℝ) (x : {i // i ≠ i₀} → ℝ) (α : {i // i ≠ i₀}) :
    fokkerPlanckCurrent (fun y γ ↦ c * a y γ) (fun y ↦ c • B y) F x α =
      c * fokkerPlanckCurrent a B F x α := by
  simp only [fokkerPlanckCurrent_apply]
  have hterm : ∀ β : {i // i ≠ i₀},
      coordPartial β (fun y ↦ (c • B y) α β * F y) x =
        c * coordPartial β (fun y ↦ B y α β * F y) x := fun β ↦ by
    have heq : (fun y ↦ (c • B y) α β * F y) = fun y ↦ c * (B y α β * F y) := funext fun y ↦ by
      simp [Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq, coordPartial_const_mul_at]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private lemma fokkerPlanckOperator_smul {i₀ : ι}
    (a : ({i // i ≠ i₀} → ℝ) → ({i // i ≠ i₀} → ℝ))
    (B : ({i // i ≠ i₀} → ℝ) → Matrix {i // i ≠ i₀} {i // i ≠ i₀} ℝ)
    (c : ℝ) (F : ({i // i ≠ i₀} → ℝ) → ℝ) (x : {i // i ≠ i₀} → ℝ) :
    fokkerPlanckOperator (fun y γ ↦ c * a y γ) (fun y ↦ c • B y) F x =
      c * fokkerPlanckOperator a B F x := by
  simp only [fokkerPlanckOperator_apply]
  have h1 : ∀ α : {i // i ≠ i₀},
      coordPartial α (fun y ↦ c * a y α * F y) x =
        c * coordPartial α (fun y ↦ a y α * F y) x := fun α ↦ by
    have heq : (fun y ↦ c * a y α * F y) = fun y ↦ c * (a y α * F y) := funext fun _ ↦ by ring
    rw [heq, coordPartial_const_mul_at]
  have h2 : ∀ α β : {i // i ≠ i₀},
      coordPartial α (coordPartial β (fun y ↦ (c • B y) α β * F y)) x =
        c * coordPartial α (coordPartial β (fun y ↦ B y α β * F y)) x := fun α β ↦ by
    have heq : coordPartial β (fun y ↦ (c • B y) α β * F y) =
        fun y ↦ c * coordPartial β (fun z ↦ B z α β * F z) y := funext fun y ↦ by
      have hmul : (fun z ↦ (c • B z) α β * F z) = fun z ↦ c * (B z α β * F z) := funext fun _ ↦ by
        simp [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hmul, coordPartial_const_mul_at]
    rw [heq, coordPartial_const_mul_at]
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

/-- **Gardiner's potential condition for the corrected multivariate Jacobi process (Eq. 24)**:
when $a < 0$, $c > 0$, $\pi_i > 0$, and $\sum_{i \in \iota} \pi_i = 1$, the Dirichlet density with
shape parameters $\omega_i = (-2a/c)\pi_i$ satisfies `SatisfiesPotentialCondition` on
`dirichletChartRegion i₀`. -/
theorem satisfiesPotentialCondition_jacobi (i₀ : ι) {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    {π : ι → ℝ} (hπ : ∀ i : ι, 0 < π i) (hπ_sum : ∑ i : ι, π i = 1) :
    SatisfiesPotentialCondition (jacobiChartDrift i₀ a π) (jacobiChartCov i₀ c)
      (dirichletChartPDFReal (jacobiOrderParams a c π) i₀) (dirichletChartRegion i₀) := by
  rw [satisfiesPotentialCondition_iff]
  intro y hy β
  have hcongr := fokkerPlanckPotentialForce_congr_of_eqOn (i₀ := i₀)
    (a₁ := jacobiChartDrift i₀ a π)
    (a₂ := fun z α ↦ c * wrightFisherDrift (jacobiOrderParams a c π) i₀ z α)
    (B₁ := jacobiChartCov i₀ c) (B₂ := fun z ↦ c • wrightFisherCov i₀ z)
    (isOpen_dirichletChartRegion i₀)
    (fun z _ α ↦ jacobiChartDrift_eq_smul_wrightFisherDrift i₀ a hc.ne' hπ_sum z α)
    (fun z hz ↦ jacobiChartCov_eq_smul_wrightFisherCov hc.le
      (dirichletChartRegion_subset_closedSimplexChartRegion i₀ hz))
    hy β
  rw [hcongr, fokkerPlanckPotentialForce_smul _ _ hc.ne' (det_wrightFisherCov_ne_zero hy)]
  exact (satisfiesPotentialCondition_iff _ _ _ _).mp
    (satisfiesPotentialCondition_wrightFisher (jacobiOrderParams_pos ha hc hπ) i₀) y hy β

/-- **Vanishing probability current for the corrected multivariate Jacobi process (Eq. 24)** on
`dirichletChartRegion i₀`. -/
theorem fokkerPlanckCurrent_jacobi_eq_zero {i₀ : ι} {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    {π : ι → ℝ} (hπ : ∀ i : ι, 0 < π i) (hπ_sum : ∑ i : ι, π i = 1)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) (α : {i // i ≠ i₀}) :
    fokkerPlanckCurrent (jacobiChartDrift i₀ a π) (jacobiChartCov i₀ c)
      (dirichletChartPDFReal (jacobiOrderParams a c π) i₀) x α = 0 := by
  have hcongr := fokkerPlanckCurrent_congr_field_of_eqOn (i₀ := i₀)
    (a₁ := jacobiChartDrift i₀ a π)
    (a₂ := fun z γ ↦ c * wrightFisherDrift (jacobiOrderParams a c π) i₀ z γ)
    (B₁ := jacobiChartCov i₀ c) (B₂ := fun z ↦ c • wrightFisherCov i₀ z)
    (dirichletChartPDFReal (jacobiOrderParams a c π) i₀)
    (isOpen_dirichletChartRegion i₀)
    (fun z _ γ ↦ jacobiChartDrift_eq_smul_wrightFisherDrift i₀ a hc.ne' hπ_sum z γ)
    (fun z hz ↦ jacobiChartCov_eq_smul_wrightFisherCov hc.le
      (dirichletChartRegion_subset_closedSimplexChartRegion i₀ hz))
    hx α
  rw [hcongr, fokkerPlanckCurrent_smul,
    fokkerPlanckCurrent_wrightFisher_eq_zero (jacobiOrderParams_pos ha hc hπ) hx α, mul_zero]

/-- **Stationary Fokker–Planck theorem for the corrected multivariate Jacobi process (Eq. 24)**:
when $a < 0$, $c > 0$, $\pi_i > 0$, and $\sum_{i \in \iota} \pi_i = 1$,
`dirichletChartPDFReal (jacobiOrderParams a c π) i₀` is a classical stationary solution of the
Jacobi Fokker–Planck equation throughout `dirichletChartRegion i₀`. -/
theorem fokkerPlanckOperator_jacobi_eq_zero {i₀ : ι} {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    {π : ι → ℝ} (hπ : ∀ i : ι, 0 < π i) (hπ_sum : ∑ i : ι, π i = 1)
    {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) :
    fokkerPlanckOperator (jacobiChartDrift i₀ a π) (jacobiChartCov i₀ c)
      (dirichletChartPDFReal (jacobiOrderParams a c π) i₀) x = 0 := by
  have hcongr := fokkerPlanckOperator_congr_field_of_eqOn (i₀ := i₀)
    (a₁ := jacobiChartDrift i₀ a π)
    (a₂ := fun z γ ↦ c * wrightFisherDrift (jacobiOrderParams a c π) i₀ z γ)
    (B₁ := jacobiChartCov i₀ c) (B₂ := fun z ↦ c • wrightFisherCov i₀ z)
    (dirichletChartPDFReal (jacobiOrderParams a c π) i₀)
    (isOpen_dirichletChartRegion i₀)
    (fun z _ γ ↦ jacobiChartDrift_eq_smul_wrightFisherDrift i₀ a hc.ne' hπ_sum z γ)
    (fun z hz ↦ jacobiChartCov_eq_smul_wrightFisherCov hc.le
      (dirichletChartRegion_subset_closedSimplexChartRegion i₀ hz))
    hx
  rw [hcongr, fokkerPlanckOperator_smul,
    fokkerPlanckOperator_wrightFisher_eq_zero (jacobiOrderParams_pos ha hc hπ) hx, mul_zero]

end CovarianceAndStationarity

end JacobiDiffusion

section BetaReduction

/-- Drift of the univariate Pearson / Beta diffusion process (Eq. 25):
$a^{\mathrm{Beta}}(y) = \frac{b}{2}(S - y)$. -/
noncomputable def betaDiffusionDrift (b S y : ℝ) : ℝ :=
  (b / 2) * (S - y)

/-- Function-level unfolding of `betaDiffusionDrift`. -/
lemma betaDiffusionDrift_def (b S : ℝ) :
    betaDiffusionDrift b S = fun y ↦ (b / 2) * (S - y) := by rfl

/-- Pointwise evaluation of `betaDiffusionDrift`. -/
@[simp, grind =] lemma betaDiffusionDrift_apply (b S y : ℝ) :
    betaDiffusionDrift b S y = (b / 2) * (S - y) := by rfl

/-- Diffusion variance of the univariate Pearson / Beta diffusion process (Eq. 25):
$B^{\mathrm{Beta}}(y) = \kappa y (1 - y)$. -/
def betaDiffusionVar (κ y : ℝ) : ℝ :=
  κ * y * (1 - y)

/-- Function-level unfolding of `betaDiffusionVar`. -/
lemma betaDiffusionVar_def (κ : ℝ) :
    betaDiffusionVar κ = fun y ↦ κ * y * (1 - y) := by rfl

/-- Pointwise evaluation of `betaDiffusionVar`. -/
@[simp, grind =] lemma betaDiffusionVar_apply (κ y : ℝ) :
    betaDiffusionVar κ y = κ * y * (1 - y) := by rfl

/-- One-dimensional chart embedding `ℝ → ({i : Fin 2 // i ≠ 1} → ℝ)` identifying the unique
coordinate $Y_0 = y$ on the $N = 2$ simplex chart. -/
def finTwoChartFun (y : ℝ) : {i : Fin 2 // i ≠ 1} → ℝ := fun _ ↦ y

/-- Function-level unfolding of `finTwoChartFun`. -/
lemma finTwoChartFun_def (y : ℝ) :
    finTwoChartFun y = fun (_ : {i : Fin 2 // i ≠ 1}) ↦ y := by rfl

/-- Pointwise evaluation of `finTwoChartFun`. -/
@[simp, grind =] lemma finTwoChartFun_apply (y : ℝ) (j : {i : Fin 2 // i ≠ 1}) :
    finTwoChartFun y j = y := by rfl

private lemma finTwoNeOne_eq_zero (j : {i : Fin 2 // i ≠ 1}) : j = ⟨0, by decide⟩ := by
  ext
  fin_cases j; rfl

private lemma finTwoChartFun_eval_zero (z : {i : Fin 2 // i ≠ 1} → ℝ) :
    finTwoChartFun (z ⟨0, by decide⟩) = z := by
  ext j
  rw [finTwoNeOne_eq_zero j, finTwoChartFun_apply]

/-- `finTwoChartFun y` lies in the $N = 2$ open simplex chart region iff $y \in (0, 1)$. -/
theorem finTwoChartFun_mem_dirichletChartRegion_iff (y : ℝ) :
    finTwoChartFun y ∈ dirichletChartRegion (1 : Fin 2) ↔ y ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_dirichletChartRegion_iff, Set.mem_Ioo, sum_fin_two_ne_one]
  simp

/-- `N = 2` reduction of the Dirichlet diffusion drift to `betaDiffusionDrift` (Eq. 25). -/
theorem dirichletDiffusionDrift_fin_two_eq_beta (b S y : ℝ) :
    dirichletDiffusionDrift (1 : Fin 2) (fun _ ↦ b) (fun _ ↦ S) (finTwoChartFun y) ⟨0, by decide⟩ =
      betaDiffusionDrift b S y := by
  rw [dirichletDiffusionDrift_apply, dirichletChart_apply_self, sum_fin_two_ne_one,
    finTwoChartFun_apply, betaDiffusionDrift_apply]
  ring

/-- `N = 2` reduction of the Dirichlet diffusion variance to `betaDiffusionVar` (Eq. 25). -/
theorem dirichletDiffusionVar_fin_two_eq_beta (κ y : ℝ) :
    dirichletDiffusionVar (1 : Fin 2) (fun _ ↦ κ) (finTwoChartFun y) ⟨0, by decide⟩ =
      betaDiffusionVar κ y := by
  rw [dirichletDiffusionVar_apply, dirichletChart_apply_self, sum_fin_two_ne_one,
    finTwoChartFun_apply, betaDiffusionVar_apply]

/-- `N = 2` reduction of the Wright–Fisher drift to `betaDiffusionDrift` (with $b = \omega_0 +
\omega_1$ and $S = \omega_0 / (\omega_0 + \omega_1)$). -/
theorem wrightFisherDrift_fin_two_eq_beta {ω : Fin 2 → ℝ} (hω : ω 0 + ω 1 ≠ 0) (y : ℝ) :
    wrightFisherDrift ω (1 : Fin 2) (finTwoChartFun y) ⟨0, by decide⟩ =
      betaDiffusionDrift (ω 0 + ω 1) (ω 0 / (ω 0 + ω 1)) y := by
  rw [wrightFisherDrift_apply, Fin.sum_univ_two, finTwoChartFun_apply, betaDiffusionDrift_apply]
  change (1 / 2 : ℝ) * (ω 0 - (ω 0 + ω 1) * y) = ((ω 0 + ω 1) / 2) * (ω 0 / (ω 0 + ω 1) - y)
  field_simp

/-- `N = 2` reduction of the Wright–Fisher covariance to `betaDiffusionVar` ($\kappa = 1$). -/
theorem wrightFisherCov_fin_two_eq_beta (y : ℝ) :
    wrightFisherCov (1 : Fin 2) (finTwoChartFun y) ⟨0, by decide⟩ ⟨0, by decide⟩ =
      betaDiffusionVar 1 y := by
  rw [wrightFisherCov_apply_self, finTwoChartFun_apply, betaDiffusionVar_apply, one_mul]

/-- `N = 2` reduction of the corrected Jacobi drift to `betaDiffusionDrift` (with $b = -2a$ and
$S = \pi_0$). -/
theorem jacobiChartDrift_fin_two_eq_beta (a : ℝ) {π : Fin 2 → ℝ} (y : ℝ) :
    jacobiChartDrift (1 : Fin 2) a π (finTwoChartFun y) ⟨0, by decide⟩ =
      betaDiffusionDrift (-2 * a) (π 0) y := by
  rw [jacobiChartDrift_apply, finTwoChartFun_apply, betaDiffusionDrift_apply]
  change a * (y - π 0) = ((-2 * a) / 2) * (π 0 - y)
  ring

/-- `N = 2` reduction of the corrected Jacobi covariance on $[0, 1]$ to `betaDiffusionVar`
($\kappa = c$). -/
theorem jacobiChartCov_fin_two_eq_beta {c : ℝ} (hc : 0 ≤ c) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    jacobiChartCov (1 : Fin 2) c (finTwoChartFun y) ⟨0, by decide⟩ ⟨0, by decide⟩ =
      betaDiffusionVar c y := by
  have hy_mem : finTwoChartFun y ∈ closedSimplexChartRegion (1 : Fin 2) := by
    refine mem_closedSimplexChartRegion_iff.mpr ⟨fun _ ↦ by simpa using hy.1, ?_⟩
    rw [sum_fin_two_ne_one, finTwoChartFun_apply]
    exact hy.2
  rw [jacobiChartCov_eq_smul_wrightFisherCov hc hy_mem, Matrix.smul_apply, smul_eq_mul,
    wrightFisherCov_fin_two_eq_beta, betaDiffusionVar_apply, betaDiffusionVar_apply, one_mul]
  ring

/-- For $N = 2$ (`Fin 2`, dropped index $1$), `TauCeti.Probability.dirichletChartPDFReal` agrees
identically with Mathlib's `ProbabilityTheory.betaPDFReal`. -/
theorem dirichletChartPDFReal_fin_two_eq_betaPDFReal (ω : Fin 2 → ℝ) (y : ℝ) :
    dirichletChartPDFReal ω (1 : Fin 2) (finTwoChartFun y) = betaPDFReal (ω 0) (ω 1) y := by
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · have hy_reg : finTwoChartFun y ∈ dirichletChartRegion (1 : Fin 2) :=
      (finTwoChartFun_mem_dirichletChartRegion_iff y).mpr hy
    rw [dirichletChartPDFReal_of_mem ω hy_reg, betaPDFReal, ite_eq_left (Set.mem_Ioo.mp hy),
      Fin.sum_univ_two, Fin.prod_univ_two, sum_fin_two_ne_one, finTwoChartFun_apply,
      show (∏ j : {i : Fin 2 // i ≠ 1}, (finTwoChartFun y j) ^ (ω j - 1)) =
          y ^ (ω 0 - 1) by
        refine (Equiv.prod_comp (finSuccDropLastEquiv 1)
          (fun j ↦ (finTwoChartFun y j) ^ (ω j - 1))).symm.trans ?_
        rw [Fin.prod_univ_one]
        simp]
    rw [beta, one_div_div, mul_right_comm]
  · have hy_not : finTwoChartFun y ∉ dirichletChartRegion (1 : Fin 2) := by
      rwa [finTwoChartFun_mem_dirichletChartRegion_iff]
    have hy_not' : ¬(0 < y ∧ y < 1) := by rwa [← Set.mem_Ioo]
    rw [dirichletChartPDFReal_of_notMem ω hy_not, betaPDFReal, ite_eq_right hy_not']

/-- Distributional $N = 2$ Beta reduction via `TauCeti.Probability.Dirichlet.Marginal`: for any
positive pair $\omega_0, \omega_1 > 0$, the first coordinate pushforward of the $N = 2$ Dirichlet
measure equals Mathlib's `ProbabilityTheory.betaMeasure`. -/
theorem betaMeasure_eq_map_dirichletMeasure_fin_two {ω : Fin 2 → ℝ} (hω : ∀ i : Fin 2, 0 < ω i) :
    (dirichletMeasure ω).map (fun x ↦ x 0) = betaMeasure (ω 0) (ω 1) :=
  map_eval_zero_dirichletMeasure_fin_two hω

private lemma coordPartial_finTwo_eq_deriv (g : ℝ → ℝ) (y : ℝ) :
    coordPartial (⟨0, by decide⟩ : {i : Fin 2 // i ≠ 1}) (fun z ↦ g (z ⟨0, by decide⟩))
      (finTwoChartFun y) = deriv g y := by
  rw [coordPartial_eq_deriv_update]
  have heq : (fun t : ℝ ↦ g (Function.update (finTwoChartFun y) ⟨0, by decide⟩ t ⟨0, by decide⟩)) =
      g := funext fun t ↦ by simp only [Function.update_self]
  rw [heq, finTwoChartFun_apply]

/-- **Univariate stationary Fokker–Planck current vanishing for the Beta distribution (Eq. 25)**:
when $b > 0$, $\kappa > 0$, $0 < S < 1$, $\omega_0 = (b/\kappa)S$, and
$\omega_1 = (b/\kappa)(1 - S)$, the 1D probability current of `betaPDFReal ω₀ ω₁` vanishes for every
$y \in (0, 1)$. -/
theorem betaDiffusion_fokkerPlanckCurrent_eq_zero {b κ S : ℝ} (hb : 0 < b) (hκ : 0 < κ)
    (hS : 0 < S ∧ S < 1) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let ω₀ := (b / κ) * S;
    let ω₁ := (b / κ) * (1 - S);
    betaDiffusionDrift b S y * betaPDFReal ω₀ ω₁ y -
        (1 / 2 : ℝ) * deriv (fun z ↦ betaDiffusionVar κ z * betaPDFReal ω₀ ω₁ z) y = 0 := by
  intro ω₀ ω₁
  let ω : Fin 2 → ℝ := ![ω₀, ω₁]
  have hω : ∀ i : Fin 2, 0 < ω i := fun i ↦ by
    fin_cases i
    · exact mul_pos (div_pos hb hκ) hS.1
    · exact mul_pos (div_pos hb hκ) (sub_pos.mpr hS.2)
  have hω0 : ω 0 = ω₀ := rfl
  have hω1 : ω 1 = ω₁ := rfl
  have hy_reg : finTwoChartFun y ∈ dirichletChartRegion (1 : Fin 2) :=
    (finTwoChartFun_mem_dirichletChartRegion_iff y).mpr hy
  have hJ := fokkerPlanckCurrent_dirichlet_eq_zero (i₀ := (1 : Fin 2))
    (fun _ ↦ b) (fun _ ↦ hκ.ne') (fun _ ↦ S) hω
    (fun α ↦ by rw [finTwoNeOne_eq_zero α]; exact hω0)
    (fun α ↦ hω1) hy_reg ⟨0, by decide⟩
  rw [dirichletDiffusionCov_def, fokkerPlanckCurrent_diagonal] at hJ
  have hev : (fun z : {i : Fin 2 // i ≠ 1} → ℝ ↦
        dirichletDiffusionVar (1 : Fin 2) (fun _ ↦ κ) z ⟨0, by decide⟩ *
          dirichletChartPDFReal ω 1 z) =
      fun z ↦ betaDiffusionVar κ (z ⟨0, by decide⟩) *
        betaPDFReal ω₀ ω₁ (z ⟨0, by decide⟩) := by
    ext z
    conv_lhs => rw [← finTwoChartFun_eval_zero z]
    rw [dirichletDiffusionVar_fin_two_eq_beta, dirichletChartPDFReal_fin_two_eq_betaPDFReal,
      hω0, hω1]
  rw [hev, coordPartial_finTwo_eq_deriv (fun z ↦ betaDiffusionVar κ z * betaPDFReal ω₀ ω₁ z),
    dirichletDiffusionDrift_fin_two_eq_beta, dirichletChartPDFReal_fin_two_eq_betaPDFReal,
    hω0, hω1] at hJ
  exact hJ

/-- **Univariate stationary Fokker–Planck theorem for the Beta distribution (Eq. 25)**: when
$b > 0$, $\kappa > 0$, $0 < S < 1$, $\omega_0 = (b/\kappa)S$, and $\omega_1 = (b/\kappa)(1 - S)$,
`ProbabilityTheory.betaPDFReal ω₀ ω₁` satisfies the stationary 1D Fokker–Planck equation
$-\frac{\mathrm{d}}{\mathrm{d}y}(a^{\mathrm{Beta}} f)(y) +
\frac{1}{2}\frac{\mathrm{d}^2}{\mathrm{d}y^2}(B^{\mathrm{Beta}} f)(y) = 0$ on $(0, 1)$. -/
theorem betaDiffusion_fokkerPlanck_eq_zero {b κ S : ℝ} (hb : 0 < b) (hκ : 0 < κ)
    (hS : 0 < S ∧ S < 1) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let ω₀ := (b / κ) * S;
    let ω₁ := (b / κ) * (1 - S);
    -deriv (fun z ↦ betaDiffusionDrift b S z * betaPDFReal ω₀ ω₁ z) y +
        (1 / 2 : ℝ) * deriv (fun w ↦
          deriv (fun z ↦ betaDiffusionVar κ z * betaPDFReal ω₀ ω₁ z) w) y = 0 := by
  intro ω₀ ω₁
  let ω : Fin 2 → ℝ := ![ω₀, ω₁]
  have hω : ∀ i : Fin 2, 0 < ω i := fun i ↦ by
    fin_cases i
    · exact mul_pos (div_pos hb hκ) hS.1
    · exact mul_pos (div_pos hb hκ) (sub_pos.mpr hS.2)
  have hω0 : ω 0 = ω₀ := rfl
  have hω1 : ω 1 = ω₁ := rfl
  have hy_reg : finTwoChartFun y ∈ dirichletChartRegion (1 : Fin 2) :=
    (finTwoChartFun_mem_dirichletChartRegion_iff y).mpr hy
  have hL := fokkerPlanckOperator_dirichlet_eq_zero (i₀ := (1 : Fin 2))
    (fun _ ↦ b) (fun _ ↦ hκ.ne') (fun _ ↦ S) hω
    (fun α ↦ by rw [finTwoNeOne_eq_zero α]; exact hω0)
    (fun α ↦ hω1) hy_reg
  rw [dirichletDiffusionCov_def, fokkerPlanckOperator_diagonal] at hL
  have hsum1 :
      ∑ α : {i : Fin 2 // i ≠ 1},
          coordPartial α (fun z ↦ dirichletDiffusionDrift 1 (fun _ ↦ b) (fun _ ↦ S) z α *
            dirichletChartPDFReal ω 1 z) (finTwoChartFun y) =
        deriv (fun z ↦ betaDiffusionDrift b S z * betaPDFReal ω₀ ω₁ z) y := by
    rw [sum_fin_two_ne_one]
    have hev1 : (fun z : {i : Fin 2 // i ≠ 1} → ℝ ↦
          dirichletDiffusionDrift 1 (fun _ ↦ b) (fun _ ↦ S) z ⟨0, by decide⟩ *
            dirichletChartPDFReal ω 1 z) =
        fun z ↦ betaDiffusionDrift b S (z ⟨0, by decide⟩) *
          betaPDFReal ω₀ ω₁ (z ⟨0, by decide⟩) := by
      ext z
      conv_lhs => rw [← finTwoChartFun_eval_zero z]
      rw [dirichletDiffusionDrift_fin_two_eq_beta, dirichletChartPDFReal_fin_two_eq_betaPDFReal,
        hω0, hω1]
    rw [hev1, coordPartial_finTwo_eq_deriv (fun z ↦ betaDiffusionDrift b S z * betaPDFReal ω₀ ω₁ z)]
  have hsum2 :
      ∑ α : {i : Fin 2 // i ≠ 1},
          coordPartial α (coordPartial α (fun z ↦ dirichletDiffusionVar 1 (fun _ ↦ κ) z α *
            dirichletChartPDFReal ω 1 z)) (finTwoChartFun y) =
        deriv (fun w ↦ deriv (fun z ↦ betaDiffusionVar κ z * betaPDFReal ω₀ ω₁ z) w) y := by
    rw [sum_fin_two_ne_one]
    have hev2 : (fun z : {i : Fin 2 // i ≠ 1} → ℝ ↦
          dirichletDiffusionVar 1 (fun _ ↦ κ) z ⟨0, by decide⟩ *
            dirichletChartPDFReal ω 1 z) =
        fun z ↦ betaDiffusionVar κ (z ⟨0, by decide⟩) *
          betaPDFReal ω₀ ω₁ (z ⟨0, by decide⟩) := by
      ext z
      conv_lhs => rw [← finTwoChartFun_eval_zero z]
      rw [dirichletDiffusionVar_fin_two_eq_beta, dirichletChartPDFReal_fin_two_eq_betaPDFReal,
        hω0, hω1]
    have hinner : coordPartial (⟨0, by decide⟩ : {i : Fin 2 // i ≠ 1})
          (fun z ↦ dirichletDiffusionVar 1 (fun _ ↦ κ) z ⟨0, by decide⟩ *
            dirichletChartPDFReal ω 1 z) =
        fun z ↦ deriv (fun u ↦ betaDiffusionVar κ u * betaPDFReal ω₀ ω₁ u)
          (z ⟨0, by decide⟩) := by
      ext z
      conv_lhs => rw [← finTwoChartFun_eval_zero z]
      rw [hev2, coordPartial_finTwo_eq_deriv (fun u ↦ betaDiffusionVar κ u * betaPDFReal ω₀ ω₁ u)]
    rw [hinner,
      coordPartial_finTwo_eq_deriv (fun w ↦ deriv (fun z ↦ betaDiffusionVar κ z *
        betaPDFReal ω₀ ω₁ z) w)]
  rw [hsum1, hsum2] at hL
  exact hL

end BetaReduction

end Papers.arxiv_1303_0217
