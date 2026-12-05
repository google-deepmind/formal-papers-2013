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
public import TauCeti.Probability.Distributions.Dirichlet.Moments

/-!
# Three-Variable Potential Formula and Stationary Dirichlet Moments (`arXiv:1303.0217`)

Formalization of the $N = 3$ potential equations from Section 3 (Eqs. 14–19) and the analytical
stationary moments and parameter specifications of Section 4 and Table 1 of
J. Bakosi and J. R. Ristorcelli, *A stochastic diffusion process for the Dirichlet distribution*,
`arXiv:1303.0217` (`md-1.2.tex`, LA-UR-12-26980, *Int. J. Stoch. Anal.*, 2013):

1. **$N = 3$ potential and stationarity specialization**: connects the general-$N$ potential
   `dirichletPotential` and potential-condition characterization to the explicit three-variable
   formulas $(Y_1, Y_2, Y_3 = 1 - Y_1 - Y_2)$ and parameter equations
   $\omega_1 = \frac{b_1}{\kappa_1} S_1$, $\omega_2 = \frac{b_2}{\kappa_2} S_2$, and
   $\omega_3 = \frac{b_1}{\kappa_1}(1 - S_1) = \frac{b_2}{\kappa_2}(1 - S_2)$.
2. **Non-positive covariances and mean unit-sum**: establishes that distinct coordinates of any
   positive-shape Dirichlet distribution have strictly negative covariance
   (`covariance_eval_dirichletMeasure_neg`), and that coordinate means sum to $1$.
3. **Table 1 SDE coefficients and stationary moments**: defines the Table 1 SDE coefficients
   (`dirichletTableOneB`, `dirichletTableOneS`, `dirichletTableOneKappa`) and shape parameters
   $\boldsymbol{\omega} = (5, 2, 3)$ (`dirichletTableOneOmega`), proves SDE compatibility,
   stationarity of the Table 1 Dirichlet density under the Fokker–Planck operator, and verifies all
   nine exact stationary means, variances, and covariances via
   `TauCeti.Probability.Dirichlet.Moments`.

## Main declarations

* `Papers.arxiv_1303_0217.neg_dirichletPotential_fin_three`,
  `Papers.arxiv_1303_0217.fokkerPlanckPotentialForce_dirichlet_fin_three`,
  `Papers.arxiv_1303_0217.fokkerPlanckOperator_dirichlet_fin_three`,
  `Papers.arxiv_1303_0217.dirichletDiffusion_fin_three_eq`: explicit $N = 3$ potential,
  stationary Fokker–Planck, and SDE formulas.
* `Papers.arxiv_1303_0217.sum_integral_eval_dirichletMeasure`,
  `Papers.arxiv_1303_0217.covariance_eval_dirichletMeasure_neg`: mean unit-sum and strict
  negativity of distinct-coordinate Dirichlet covariances.
* `Papers.arxiv_1303_0217.dirichletTableOneB`, `Papers.arxiv_1303_0217.dirichletTableOneS`,
  `Papers.arxiv_1303_0217.dirichletTableOneKappa`,
  `Papers.arxiv_1303_0217.dirichletTableOneOmega`: SDE coefficients and implied Dirichlet shape
  parameters of Table 1.
* `Papers.arxiv_1303_0217.satisfiesDirichletCompat_tableOne`,
  `Papers.arxiv_1303_0217.dirichletOrderParams_tableOne_eq`,
  `Papers.arxiv_1303_0217.fokkerPlanckOperator_dirichlet_tableOne_eq_zero`: compatibility,
  parameter recovery, and Fokker–Planck stationarity for Table 1.
* `Papers.arxiv_1303_0217.dirichletTableOne_means`,
  `Papers.arxiv_1303_0217.dirichletTableOne_variances`,
  `Papers.arxiv_1303_0217.dirichletTableOne_covariances`: exact stationary moments matching
  Table 1.

## Source correspondence

Corresponds to `md-1.2.tex` (`arXiv:1303.0217`):
* Section 3, Eqs. `(14)`–`(19)`:
  `neg_dirichletPotential_fin_three`, `fokkerPlanckPotentialForce_dirichlet_fin_three`,
  `fokkerPlanckOperator_dirichlet_fin_three`.
* Section 4, Eqs. `(20)`–`(22)`:
  `dirichletDiffusion_fin_three_eq`.
* Section 4, line 397 (`\cite{Mosimann_62}`): `sum_integral_eval_dirichletMeasure`,
  `covariance_eval_dirichletMeasure_neg`.
* Section 4, Table 1 (`\label{tab:ic}`, lines 580–602): `dirichletTableOneB`,
  `dirichletTableOneS`, `dirichletTableOneKappa`, `dirichletTableOneOmega`,
  `satisfiesDirichletCompat_tableOne`, `dirichletOrderParams_tableOne_eq`,
  `fokkerPlanckOperator_dirichlet_tableOne_eq_zero`, `dirichletTableOne_means`,
  `dirichletTableOne_variances`, `dirichletTableOne_covariances`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1303_0217

open MeasureTheory ProbabilityTheory TauCeti.Probability

section ThreeVariableExample

/-- Explicit three-variable negated scalar potential
$-\phi(Y_1, Y_2) = (\omega_1 - 1)\ln Y_1 + (\omega_2 - 1)\ln Y_2 +
(\omega_3 - 1)\ln(1 - Y_1 - Y_2)$ (Eq. 14). -/
theorem neg_dirichletPotential_fin_three (ω : Fin 3 → ℝ) (y : {i : Fin 3 // i ≠ 2} → ℝ) :
    -dirichletPotential ω (2 : Fin 3) y =
      (ω 0 - 1) * Real.log (y ⟨0, by decide⟩) +
        (ω 1 - 1) * Real.log (y ⟨1, by decide⟩) +
        (ω 2 - 1) * Real.log (1 - y ⟨0, by decide⟩ - y ⟨1, by decide⟩) := by
  rw [dirichletPotential_apply, neg_neg, Fin.sum_univ_three]
  have h0 : dirichletChart (2 : Fin 3) y 0 = y ⟨0, by decide⟩ :=
    dirichletChart_apply_of_ne 2 y (by decide)
  have h1 : dirichletChart (2 : Fin 3) y 1 = y ⟨1, by decide⟩ :=
    dirichletChart_apply_of_ne 2 y (by decide)
  have h2 : dirichletChart (2 : Fin 3) y 2 = 1 - y ⟨0, by decide⟩ - y ⟨1, by decide⟩ := by
    rw [dirichletChart_apply_self, sum_fin_three_ne_two]
    ring
  rw [h0, h1, h2]

/-- Explicit three-variable Gardiner potential-force equations matching Eqs. (15)–(16) on the open
$2$-simplex. -/
theorem fokkerPlanckPotentialForce_dirichlet_fin_three (b : {i : Fin 3 // i ≠ 2} → ℝ)
    {κ : {i : Fin 3 // i ≠ 2} → ℝ} (hκ : ∀ α, κ α ≠ 0) (S : {i : Fin 3 // i ≠ 2} → ℝ)
    {y : {i : Fin 3 // i ≠ 2} → ℝ} (hy : y ∈ dirichletChartRegion (2 : Fin 3)) :
    let y₀ := y ⟨0, by decide⟩
    let y₁ := y ⟨1, by decide⟩
    let y₂ := 1 - y₀ - y₁
    fokkerPlanckPotentialForce (dirichletDiffusionDrift (2 : Fin 3) b S)
        (dirichletDiffusionCov (2 : Fin 3) κ) y ⟨0, by decide⟩ =
      ((b ⟨0, by decide⟩ / κ ⟨0, by decide⟩) * S ⟨0, by decide⟩ - 1) / y₀ -
        ((b ⟨0, by decide⟩ / κ ⟨0, by decide⟩) * (1 - S ⟨0, by decide⟩) - 1) / y₂ ∧
    fokkerPlanckPotentialForce (dirichletDiffusionDrift (2 : Fin 3) b S)
        (dirichletDiffusionCov (2 : Fin 3) κ) y ⟨1, by decide⟩ =
      ((b ⟨1, by decide⟩ / κ ⟨1, by decide⟩) * S ⟨1, by decide⟩ - 1) / y₁ -
        ((b ⟨1, by decide⟩ / κ ⟨1, by decide⟩) * (1 - S ⟨1, by decide⟩) - 1) / y₂ := by
  have hy2 : dirichletChart (2 : Fin 3) y 2 =
      1 - y ⟨0, by decide⟩ - y ⟨1, by decide⟩ := by
    rw [dirichletChart_apply_self, sum_fin_three_ne_two]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [hy2] using fokkerPlanckPotentialForce_dirichlet_eq b hκ S hy ⟨0, by decide⟩
  · simpa only [hy2] using fokkerPlanckPotentialForce_dirichlet_eq b hκ S hy ⟨1, by decide⟩

/-- Three-variable stationary Fokker–Planck corollary under Eqs. (17)–(19):
$\omega_0 = \frac{b_0}{\kappa_0} S_0$, $\omega_1 = \frac{b_1}{\kappa_1} S_1$, and
$\omega_2 = \frac{b_0}{\kappa_0}(1 - S_0) = \frac{b_1}{\kappa_1}(1 - S_1)$. -/
theorem fokkerPlanckOperator_dirichlet_fin_three (b : {i : Fin 3 // i ≠ 2} → ℝ)
    {κ : {i : Fin 3 // i ≠ 2} → ℝ} (hκ : ∀ α, κ α ≠ 0) (S : {i : Fin 3 // i ≠ 2} → ℝ)
    {ω : Fin 3 → ℝ} (hω : ∀ i, 0 < ω i)
    (h0 : ω 0 = (b ⟨0, by decide⟩ / κ ⟨0, by decide⟩) * S ⟨0, by decide⟩)
    (h1 : ω 1 = (b ⟨1, by decide⟩ / κ ⟨1, by decide⟩) * S ⟨1, by decide⟩)
    (h20 : ω 2 = (b ⟨0, by decide⟩ / κ ⟨0, by decide⟩) * (1 - S ⟨0, by decide⟩))
    (h21 : ω 2 = (b ⟨1, by decide⟩ / κ ⟨1, by decide⟩) * (1 - S ⟨1, by decide⟩))
    {x : {i : Fin 3 // i ≠ 2} → ℝ} (hx : x ∈ dirichletChartRegion (2 : Fin 3)) :
    fokkerPlanckOperator (dirichletDiffusionDrift (2 : Fin 3) b S)
      (dirichletDiffusionCov (2 : Fin 3) κ) (dirichletChartPDFReal ω 2) x = 0 := by
  refine fokkerPlanckOperator_dirichlet_eq_zero b hκ S hω ?_ ?_ hx
  · intro α; fin_cases α <;> [exact h0; exact h1]
  · intro α; fin_cases α <;> [exact h20; exact h21]

/-- Explicit three-variable SDE coefficients (Eqs. 20–22, `\label{eq:Ito1}`–`\label{eq:Ito3}`):
$a_0 = \frac{b_0}{2}[S_0 Y_2 - (1 - S_0) Y_0]$, $a_1 = \frac{b_1}{2}[S_1 Y_2 - (1 - S_1) Y_1]$,
$b_{00} = \sqrt{\kappa_0 Y_0 Y_2}$, $b_{11} = \sqrt{\kappa_1 Y_1 Y_2}$, and
$Y_2 = 1 - Y_0 - Y_1$. -/
theorem dirichletDiffusion_fin_three_eq (b κ S : {i : Fin 3 // i ≠ 2} → ℝ)
    (y : {i : Fin 3 // i ≠ 2} → ℝ) :
    let y₀ := y ⟨0, by decide⟩
    let y₁ := y ⟨1, by decide⟩
    let y₂ := 1 - y₀ - y₁
    dirichletChart (2 : Fin 3) y 2 = y₂ ∧
      dirichletDiffusionDrift (2 : Fin 3) b S y ⟨0, by decide⟩ =
        (b ⟨0, by decide⟩ / 2) * (S ⟨0, by decide⟩ * y₂ - (1 - S ⟨0, by decide⟩) * y₀) ∧
      dirichletDiffusionDrift (2 : Fin 3) b S y ⟨1, by decide⟩ =
        (b ⟨1, by decide⟩ / 2) * (S ⟨1, by decide⟩ * y₂ - (1 - S ⟨1, by decide⟩) * y₁) ∧
      dirichletDiffusionRoot (2 : Fin 3) κ y ⟨0, by decide⟩ ⟨0, by decide⟩ =
        Real.sqrt (κ ⟨0, by decide⟩ * y₀ * y₂) ∧
      dirichletDiffusionRoot (2 : Fin 3) κ y ⟨1, by decide⟩ ⟨1, by decide⟩ =
        Real.sqrt (κ ⟨1, by decide⟩ * y₁ * y₂) := by
  have hy2 : dirichletChart (2 : Fin 3) y 2 =
      1 - y ⟨0, by decide⟩ - y ⟨1, by decide⟩ := by
    rw [dirichletChart_apply_self, sum_fin_three_ne_two]
    ring
  have h1sub : 1 - ∑ j : {i : Fin 3 // i ≠ 2}, y j =
      1 - y ⟨0, by decide⟩ - y ⟨1, by decide⟩ := by
    rw [sum_fin_three_ne_two]
    ring
  refine ⟨hy2, ?_, ?_, ?_, ?_⟩
  · simp [dirichletDiffusionDrift_apply, h1sub]
  · simp [dirichletDiffusionDrift_apply, h1sub]
  · simp [dirichletDiffusionRoot_apply, dirichletDiffusionVar_apply, h1sub]
  · simp [dirichletDiffusionRoot_apply, dirichletDiffusionVar_apply, h1sub]

end ThreeVariableExample

section GeneralDirichletMoments

variable {ι : Type*} [Fintype ι]

/-- The stationary Dirichlet coordinate means sum to one: $\sum_{i \in \iota} \mathbb{E}[Y_i] = 1$.
-/
theorem sum_integral_eval_dirichletMeasure [Nonempty ι] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) :
    ∑ i : ι, ∫ x, x i ∂dirichletMeasure ω = 1 := by
  simp_rw [integral_eval_dirichletMeasure hω, ← Finset.sum_div]
  have hsum : 0 < ∑ j : ι, ω j := Finset.sum_pos (fun j _ ↦ hω j) Finset.univ_nonempty
  exact div_self hsum.ne'

/-- Distinct coordinates of any positive-shape Dirichlet distribution have strictly negative
covariance ($\langle y_\alpha y_\beta \rangle < 0$ for $\alpha \ne \beta$; Sec. 4, line 397). -/
theorem covariance_eval_dirichletMeasure_neg {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) {i j : ι}
    (hij : i ≠ j) :
    cov[fun x ↦ x i, fun x ↦ x j; dirichletMeasure ω] < 0 := by
  let _ : Nonempty ι := ⟨i⟩
  rw [covariance_eval_dirichletMeasure_of_ne hω hij]
  have hnum : -(ω i * ω j) < 0 := neg_lt_zero.mpr (mul_pos (hω i) (hω j))
  have hT : 0 < ∑ k : ι, ω k := Finset.sum_pos (fun k _ ↦ hω k) ⟨i, Finset.mem_univ i⟩
  have hden : 0 < (∑ k : ι, ω k) ^ 2 * ((∑ k : ι, ω k) + 1) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

end GeneralDirichletMoments

section TableOneNumerics

/-- Table 1 drift rates $(b_1, b_2) = (1/10, 3/2)$ from Section 4. -/
noncomputable def dirichletTableOneB (j : {i : Fin 3 // i ≠ 2}) : ℝ :=
  if (j : Fin 3) = 0 then 1 / 10 else 3 / 2

/-- Function-level unfolding of `dirichletTableOneB`. -/
lemma dirichletTableOneB_def :
    dirichletTableOneB = fun j : {i : Fin 3 // i ≠ 2} ↦
      if (j : Fin 3) = 0 then (1 / 10 : ℝ) else 3 / 2 := by rfl

/-- Pointwise evaluation of `dirichletTableOneB`. -/
@[simp, grind =] lemma dirichletTableOneB_apply (j : {i : Fin 3 // i ≠ 2}) :
    dirichletTableOneB j = if (j : Fin 3) = 0 then (1 / 10 : ℝ) else 3 / 2 := by rfl

/-- Table 1 interior equilibrium parameters $(S_1, S_2) = (5/8, 2/5)$ from Section 4. -/
noncomputable def dirichletTableOneS (j : {i : Fin 3 // i ≠ 2}) : ℝ :=
  if (j : Fin 3) = 0 then 5 / 8 else 2 / 5

/-- Function-level unfolding of `dirichletTableOneS`. -/
lemma dirichletTableOneS_def :
    dirichletTableOneS = fun j : {i : Fin 3 // i ≠ 2} ↦
      if (j : Fin 3) = 0 then (5 / 8 : ℝ) else 2 / 5 := by rfl

/-- Pointwise evaluation of `dirichletTableOneS`. -/
@[simp, grind =] lemma dirichletTableOneS_apply (j : {i : Fin 3 // i ≠ 2}) :
    dirichletTableOneS j = if (j : Fin 3) = 0 then (5 / 8 : ℝ) else 2 / 5 := by rfl

/-- Table 1 diffusion constants $(\kappa_1, \kappa_2) = (1/80, 3/10)$ from Section 4. -/
noncomputable def dirichletTableOneKappa (j : {i : Fin 3 // i ≠ 2}) : ℝ :=
  if (j : Fin 3) = 0 then 1 / 80 else 3 / 10

/-- Function-level unfolding of `dirichletTableOneKappa`. -/
lemma dirichletTableOneKappa_def :
    dirichletTableOneKappa = fun j : {i : Fin 3 // i ≠ 2} ↦
      if (j : Fin 3) = 0 then (1 / 80 : ℝ) else 3 / 10 := by rfl

/-- Pointwise evaluation of `dirichletTableOneKappa`. -/
@[simp, grind =] lemma dirichletTableOneKappa_apply (j : {i : Fin 3 // i ≠ 2}) :
    dirichletTableOneKappa j = if (j : Fin 3) = 0 then (1 / 80 : ℝ) else 3 / 10 := by rfl

/-- Table 1 Dirichlet shape parameter vector $\boldsymbol{\omega} = (5, 2, 3)$. -/
def dirichletTableOneOmega : Fin 3 → ℝ := ![5, 2, 3]

/-- Function-level unfolding of `dirichletTableOneOmega`. -/
lemma dirichletTableOneOmega_def : dirichletTableOneOmega = ![5, 2, 3] := by rfl

/-- Coordinate evaluations of `dirichletTableOneOmega`. -/
@[simp] lemma dirichletTableOneOmega_zero : dirichletTableOneOmega 0 = 5 := by rfl

/-- Second coordinate evaluation of `dirichletTableOneOmega`. -/
@[simp] lemma dirichletTableOneOmega_one : dirichletTableOneOmega 1 = 2 := by rfl

/-- Third coordinate evaluation of `dirichletTableOneOmega`. -/
@[simp] lemma dirichletTableOneOmega_two : dirichletTableOneOmega 2 = 3 := by rfl

private lemma dirichletTableOneOmega_pos (i : Fin 3) : 0 < dirichletTableOneOmega i := by
  fin_cases i <;> norm_num

/-- The Table 1 SDE coefficients satisfy the compatibility constraint Eq. (19) with common ratio
$\omega_3 = 3$. -/
theorem satisfiesDirichletCompat_tableOne :
    SatisfiesDirichletCompat dirichletTableOneB dirichletTableOneKappa dirichletTableOneS := by
  rw [satisfiesDirichletCompat_iff]
  intro α β
  fin_cases α <;> fin_cases β <;> norm_num

/-- The Table 1 SDE coefficients generate the exact Dirichlet parameter vector
$\boldsymbol{\omega} = (5, 2, 3)$ via `dirichletOrderParams`. -/
theorem dirichletOrderParams_tableOne_eq :
    dirichletOrderParams (2 : Fin 3)
      dirichletTableOneB dirichletTableOneKappa dirichletTableOneS =
      dirichletTableOneOmega := by
  ext i
  fin_cases i
  · have h : (0 : Fin 3) ≠ 2 := by decide
    change dirichletOrderParams (2 : Fin 3)
        dirichletTableOneB dirichletTableOneKappa dirichletTableOneS
        ((⟨0, h⟩ : {i : Fin 3 // i ≠ 2}) : Fin 3) = dirichletTableOneOmega 0
    rw [dirichletOrderParams_of_ne]
    norm_num
  · have h : (1 : Fin 3) ≠ 2 := by decide
    change dirichletOrderParams (2 : Fin 3)
        dirichletTableOneB dirichletTableOneKappa dirichletTableOneS
        ((⟨1, h⟩ : {i : Fin 3 // i ≠ 2}) : Fin 3) = dirichletTableOneOmega 1
    rw [dirichletOrderParams_of_ne]
    norm_num
  · change dirichletOrderParams (2 : Fin 3)
        dirichletTableOneB dirichletTableOneKappa dirichletTableOneS 2 = dirichletTableOneOmega 2
    rw [dirichletOrderParams_self_of_compat satisfiesDirichletCompat_tableOne ⟨0, by decide⟩]
    norm_num

/-- The Dirichlet density for $\boldsymbol{\omega} = (5, 2, 3)$ is a stationary solution of the
Fokker–Planck equation with the Table 1 SDE coefficients throughout `dirichletChartRegion 2`. -/
theorem fokkerPlanckOperator_dirichlet_tableOne_eq_zero {x : {i : Fin 3 // i ≠ 2} → ℝ}
    (hx : x ∈ dirichletChartRegion (2 : Fin 3)) :
    fokkerPlanckOperator
      (dirichletDiffusionDrift (2 : Fin 3) dirichletTableOneB dirichletTableOneS)
      (dirichletDiffusionCov (2 : Fin 3) dirichletTableOneKappa)
      (dirichletChartPDFReal dirichletTableOneOmega 2) x = 0 := by
  rw [← dirichletOrderParams_tableOne_eq]
  refine fokkerPlanckOperator_dirichlet_of_compat (i₀ := (2 : Fin 3)) ?_ ?_ ?_
    satisfiesDirichletCompat_tableOne hx
  · intro α; fin_cases α <;> norm_num
  · intro α; fin_cases α <;> norm_num
  · intro α; fin_cases α <;> norm_num

/-- Exact stationary means $\langle Y_1 \rangle_\mathrm{s} = 1/2$,
$\langle Y_2 \rangle_\mathrm{s} = 1/5$, and $\langle Y_3 \rangle_\mathrm{s} = 3/10$ for the
Table 1 Dirichlet distribution $\boldsymbol{\omega} = (5, 2, 3)$. -/
theorem dirichletTableOne_means :
    (∫ x, x 0 ∂dirichletMeasure dirichletTableOneOmega = 1 / 2) ∧
    (∫ x, x 1 ∂dirichletMeasure dirichletTableOneOmega = 1 / 5) ∧
    (∫ x, x 2 ∂dirichletMeasure dirichletTableOneOmega = 3 / 10) := by
  simp only [integral_eval_dirichletMeasure dirichletTableOneOmega_pos, Fin.sum_univ_three,
    dirichletTableOneOmega_zero, dirichletTableOneOmega_one, dirichletTableOneOmega_two]
  norm_num

/-- Exact stationary variances $\langle y_1^2 \rangle_\mathrm{s} = 1/44$,
$\langle y_2^2 \rangle_\mathrm{s} = 4/275$, and $\langle y_3^2 \rangle_\mathrm{s} = 21/1100$ for
the Table 1 Dirichlet distribution $\boldsymbol{\omega} = (5, 2, 3)$. -/
theorem dirichletTableOne_variances :
    (Var[fun x ↦ x 0; dirichletMeasure dirichletTableOneOmega] = 1 / 44) ∧
    (Var[fun x ↦ x 1; dirichletMeasure dirichletTableOneOmega] = 4 / 275) ∧
    (Var[fun x ↦ x 2; dirichletMeasure dirichletTableOneOmega] = 21 / 1100) := by
  simp only [variance_eval_dirichletMeasure dirichletTableOneOmega_pos, Fin.sum_univ_three,
    dirichletTableOneOmega_zero, dirichletTableOneOmega_one, dirichletTableOneOmega_two]
  norm_num

/-- Exact stationary covariances $\langle y_1 y_2 \rangle_\mathrm{s} = -1/110$,
$\langle y_1 y_3 \rangle_\mathrm{s} = -3/220$, and $\langle y_2 y_3 \rangle_\mathrm{s} = -3/550$
for the Table 1 Dirichlet distribution $\boldsymbol{\omega} = (5, 2, 3)$. -/
theorem dirichletTableOne_covariances :
    (cov[fun x ↦ x 0, fun x ↦ x 1; dirichletMeasure dirichletTableOneOmega] = -1 / 110) ∧
    (cov[fun x ↦ x 0, fun x ↦ x 2; dirichletMeasure dirichletTableOneOmega] = -3 / 220) ∧
    (cov[fun x ↦ x 1, fun x ↦ x 2; dirichletMeasure dirichletTableOneOmega] = -3 / 550) := by
  rw [covariance_eval_dirichletMeasure_of_ne dirichletTableOneOmega_pos (by decide),
    covariance_eval_dirichletMeasure_of_ne dirichletTableOneOmega_pos (by decide),
    covariance_eval_dirichletMeasure_of_ne dirichletTableOneOmega_pos (by decide)]
  simp only [Fin.sum_univ_three, dirichletTableOneOmega_zero, dirichletTableOneOmega_one,
    dirichletTableOneOmega_two]
  norm_num

end TableOneNumerics

end Papers.arxiv_1303_0217
