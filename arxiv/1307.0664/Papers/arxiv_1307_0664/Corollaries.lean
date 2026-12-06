module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann,
"On the stability of the modified entropy equation", arXiv:1307.0664 (v1),
https://arxiv.org/abs/1307.0664 (DOI: 10.1007/s00025-010-0053-1). Original paper copyright (c)
2013 Eszter Gselmann, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author or copyright
holders is implied. See README.md. -/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_1307_0664.MainResult

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# General Symmetric Solutions, Asymptotic Stability Factors, and Open Problems

This module formalizes Section 4 of Eszter Gselmann, *On the stability of the modified entropy
equation* (`arXiv:1307.0664v1`, lines 824–921), together with canonical exact solution models and
non-degenerate intended-domain joint-satisfiability witnesses:

1. **Exact solution models and non-vacuity witnesses**: constructs canonical exact solutions
   `modifiedEntropyExactSolution` and permutation-symmetric exact models `modifiedEntropySymmModel`
   and `modifiedEntropyZeroSymmModel` on $\mathbb{R}_+^3$, and exhibits for every
   $\alpha \in \mathbb{R}$ a non-exact, non-symmetric function $f : \mathbb{R}^3 \to \mathbb{R}$
   satisfying both hypotheses of the main stability theorem
   (`exists_nontrivial_approx_modifiedEntropyOneDim`).
2. **General symmetric solutions (Corollary 4.1, lines 831–850)**: deduces the exact general
   symmetric solutions of Eq. (1.1) on $\mathbb{R}_+^3$ for $\alpha \notin \{0, 1\}$ and for
   $\alpha = 0$ by specializing $\varepsilon_1 = \varepsilon_2 = 0$, and establishes global
   Hyers–Ulam stability to a symmetric exact solution $h$ (`IsModifiedEntropyOneDim α h ∧
   IsSymmetricTernaryOnNonneg h`) for all $\alpha \le 0$ (lines 852–855).
3. **Divergence of positive-parameter stability factors and open problems (lines 857–921)**: proves
   $\lim_{n \to +\infty} c_n(\alpha) = +\infty$ and $\lim_{n \to +\infty} d_n(\alpha) = +\infty$
   for $0 < \alpha \neq 1$, verifies that omitting permutation symmetry of $h$ trivializes the
   stability problem with $K_1 = 1, K_2 = 0$ (`exists_unsymmetric_modifiedEntropyOneDim_approx`,
   `exists_unsymmetric_modifiedEntropyVec_approx`), and states the two open Hyers–Ulam stability
   problems (Open Problems 4.2–4.3, lines 874–895 and 901–921) as `Prop` predicates with
   unconditional proofs in the resolved nonpositive parameter regime $\alpha \le 0$.

## Main declarations

- `Papers.arxiv_1307_0664.modifiedEntropyExactSolution`,
  `Papers.arxiv_1307_0664.isModifiedEntropyOneDim_modifiedEntropyExactSolution`,
  `Papers.arxiv_1307_0664.modifiedEntropySymmModel`,
  `Papers.arxiv_1307_0664.isSymmetricTernaryOnNonneg_modifiedEntropySymmModel`,
  `Papers.arxiv_1307_0664.isModifiedEntropyOneDim_modifiedEntropySymmModel`,
  `Papers.arxiv_1307_0664.modifiedEntropyZeroSymmModel`,
  `Papers.arxiv_1307_0664.isSymmetricTernaryOnNonneg_modifiedEntropyZeroSymmModel`,
  `Papers.arxiv_1307_0664.isModifiedEntropyOneDim_modifiedEntropyZeroSymmModel`,
  `Papers.arxiv_1307_0664.exists_nontrivial_approx_modifiedEntropyOneDim`.
- `Papers.arxiv_1307_0664.exists_modifiedEntropy_eq_of_ne_zero`,
  `Papers.arxiv_1307_0664.exists_modifiedEntropy_eq_of_zero`,
  `Papers.arxiv_1307_0664.general_solution_modifiedEntropyOneDim`,
  `Papers.arxiv_1307_0664.exists_isModifiedEntropyOneDim_approx_of_nonpos`.
- `Papers.arxiv_1307_0664.tendsto_modifiedEntropyCoeffC_atTop`,
  `Papers.arxiv_1307_0664.tendsto_modifiedEntropyCoeffD_atTop`.
- `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyOneDim_approx`,
  `Papers.arxiv_1307_0664.exists_unsymmetric_modifiedEntropyVec_approx`,
  `Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyOneDim`,
  `Papers.arxiv_1307_0664.ModifiedEntropyPosParamGlobalStabilityProblem`,
  `Papers.arxiv_1307_0664.IsHyersUlamStableModifiedEntropyVec`,
  `Papers.arxiv_1307_0664.ModifiedEntropyVecGlobalStabilityProblem`,
  `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyOneDim_of_nonpos`,
  `Papers.arxiv_1307_0664.isHyersUlamStableModifiedEntropyVec_one_rpow_of_nonpos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0664v1`):
- Section 4, Corollary 4.1 and global Hyers–Ulam stability for $\alpha \le 0$ (lines 831–855):
  `modifiedEntropyExactSolution`, `modifiedEntropySymmModel`, `modifiedEntropyZeroSymmModel`,
  `exists_nontrivial_approx_modifiedEntropyOneDim`,
  `exists_modifiedEntropy_eq_of_ne_zero`, `exists_modifiedEntropy_eq_of_zero`,
  `general_solution_modifiedEntropyOneDim`,
  `exists_isModifiedEntropyOneDim_approx_of_nonpos`,
  `IsHyersUlamStableModifiedEntropyOneDim`,
  `isHyersUlamStableModifiedEntropyOneDim_of_nonpos`.
- Section 4, asymptotic limits of $c_n(\alpha)$ and $d_n(\alpha)$ (lines 857–867):
  `tendsto_modifiedEntropyCoeffC_atTop`, `tendsto_modifiedEntropyCoeffD_atTop`.
- Section 4, Open Problem 4.2 (lines 874–895) and Open Problem 4.3 (lines 901–921):
  `exists_unsymmetric_modifiedEntropyOneDim_approx`,
  `exists_unsymmetric_modifiedEntropyVec_approx`,
  `ModifiedEntropyPosParamGlobalStabilityProblem`,
  `IsHyersUlamStableModifiedEntropyVec`,
  `ModifiedEntropyVecGlobalStabilityProblem`,
  `isHyersUlamStableModifiedEntropyVec_one_rpow_of_nonpos`.

## Formalization notes

In `arXiv:1307.0664v1` (Section 4, Open Problems 4.2–4.3, lines 877, 886, 889–890, 903, 912,
915–916), approximate permutation symmetry of $f$ is formulated on $\mathbb{R}_+^3$ and
$(\mathbb{R}_+^k)^3$, and the approximating exact solution $h$ of Eq. (1.1) / Eq. (1.2)
(which is evaluated at boundary triples in $\mathbb{R}_+^3$ / $(\mathbb{R}_+^k)^3$) is required
to be permutation-symmetric, matching Corollary 4.1 (lines 833–835, 852–855) and `[Gse08]`
(line 124); without symmetry of $h$, unsymmetric solutions exist trivially with $K_1 = 1, K_2 = 0$
(`exists_unsymmetric_modifiedEntropyOneDim_approx`,
`exists_unsymmetric_modifiedEntropyVec_approx`). See `README.md ## Formalization Notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_1307_0664

open Filter Topology

section ExactSolutionsAndNonVacuity

/-- Canonical extension of $(x, y, z) \mapsto a x^\alpha + a y^\alpha + a z^\alpha +
\varphi(x + y + z)$ from $\mathbb{R}_{++}^3$ to an exact solution of `IsModifiedEntropyOneDim α` on
$\mathbb{R}^3$ for arbitrary $\alpha, a \in \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R}$.
-/
@[expose] def modifiedEntropyExactSolution (α a : ℝ) (φ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y ∧ 0 < z then a * x ^ α + a * y ^ α + a * z ^ α + φ (x + y + z)
  else if 0 < x ∧ 0 < y ∧ z = 0 then a * x ^ α + a * y ^ α + φ (x + y)
  else if x = 0 ∧ 0 < y ∧ 0 < z then a * y ^ α + a * z ^ α - a * (y + z) ^ α
  else 0

/-- Definitional unfolding of `modifiedEntropyExactSolution`. -/
lemma modifiedEntropyExactSolution_def (α a : ℝ) (φ : ℝ → ℝ) (x y z : ℝ) :
    modifiedEntropyExactSolution α a φ x y z =
      if 0 < x ∧ 0 < y ∧ 0 < z then a * x ^ α + a * y ^ α + a * z ^ α + φ (x + y + z)
      else if 0 < x ∧ 0 < y ∧ z = 0 then a * x ^ α + a * y ^ α + φ (x + y)
      else if x = 0 ∧ 0 < y ∧ 0 < z then a * y ^ α + a * z ^ α - a * (y + z) ^ α
      else 0 :=
  rfl

/-- Evaluation of `modifiedEntropyExactSolution` on $\mathbb{R}_{++}^3$. -/
@[simp, grind =]
lemma modifiedEntropyExactSolution_of_pos (α a : ℝ) (φ : ℝ → ℝ) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    modifiedEntropyExactSolution α a φ x y z =
      a * x ^ α + a * y ^ α + a * z ^ α + φ (x + y + z) := by
  simp [modifiedEntropyExactSolution_def, hx, hy, hz]

/-- For every $\alpha, a \in \mathbb{R}$ and $\varphi : \mathbb{R} \to \mathbb{R}$,
`modifiedEntropyExactSolution α a φ` satisfies `IsModifiedEntropyOneDim α`. -/
theorem isModifiedEntropyOneDim_modifiedEntropyExactSolution (α a : ℝ) (φ : ℝ → ℝ) :
    IsModifiedEntropyOneDim α (modifiedEntropyExactSolution α a φ) := by
  rw [isModifiedEntropyOneDim_iff]
  intro x y z hx hy hz
  have hyz : 0 < y + z := add_pos hy hz
  have hdiv_y : 0 < y / (y + z) := div_pos hy hyz
  have hdiv_z : 0 < z / (y + z) := div_pos hz hyz
  have h1 : modifiedEntropyExactSolution α a φ x y z =
      a * x ^ α + a * y ^ α + a * z ^ α + φ (x + y + z) :=
    modifiedEntropyExactSolution_of_pos α a φ hx hy hz
  have h2 : modifiedEntropyExactSolution α a φ x (y + z) 0 =
      a * x ^ α + a * (y + z) ^ α + φ (x + (y + z)) := by
    simp [modifiedEntropyExactSolution_def, hx, hyz]
  have h3 : modifiedEntropyExactSolution α a φ 0 (y / (y + z)) (z / (y + z)) =
      a * (y / (y + z)) ^ α + a * (z / (y + z)) ^ α -
        a * (y / (y + z) + z / (y + z)) ^ α := by
    simp [modifiedEntropyExactSolution_def, hdiv_y, hdiv_z]
  have hsum1 : y / (y + z) + z / (y + z) = 1 := by field_simp [hyz.ne']
  have hpy : (y + z) ^ α * (y / (y + z)) ^ α = y ^ α := by
    rw [Real.div_rpow hy.le hyz.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyz α).ne']
  have hpz : (y + z) ^ α * (z / (y + z)) ^ α = z ^ α := by
    rw [Real.div_rpow hz.le hyz.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyz α).ne']
  rw [h1, h2, h3, hsum1, Real.one_rpow, ← add_assoc]
  linear_combination -(a * hpy) - a * hpz

/-- Canonical permutation-symmetric model on $\mathbb{R}_+^3$ extending
$a(x^\alpha + y^\alpha + z^\alpha) + \varphi(x + y + z)$ on $\mathbb{R}_{++}^3$ by replacing
$t^\alpha$ with $0$ at $t \le 0$. -/
@[expose] def modifiedEntropySymmModel (α a : ℝ) (φ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  a * ((if 0 < x then x ^ α else 0) + (if 0 < y then y ^ α else 0) +
    (if 0 < z then z ^ α else 0)) + φ (x + y + z)

/-- Definitional unfolding of `modifiedEntropySymmModel`. -/
lemma modifiedEntropySymmModel_def (α a : ℝ) (φ : ℝ → ℝ) (x y z : ℝ) :
    modifiedEntropySymmModel α a φ x y z =
      a * ((if 0 < x then x ^ α else 0) + (if 0 < y then y ^ α else 0) +
        (if 0 < z then z ^ α else 0)) + φ (x + y + z) :=
  rfl

/-- Evaluation of `modifiedEntropySymmModel` on $\mathbb{R}_{++}^3$. -/
@[simp, grind =]
lemma modifiedEntropySymmModel_of_pos (α a : ℝ) (φ : ℝ → ℝ) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    modifiedEntropySymmModel α a φ x y z =
      a * x ^ α + a * y ^ α + a * z ^ α + φ (x + y + z) := by
  rw [modifiedEntropySymmModel_def, ite_eq_left hx, ite_eq_left hy, ite_eq_left hz]
  ring

/-- `modifiedEntropySymmModel α a φ` is permutation-symmetric on $\mathbb{R}_+^3$. -/
theorem isSymmetricTernaryOnNonneg_modifiedEntropySymmModel (α a : ℝ) (φ : ℝ → ℝ) :
    IsSymmetricTernaryOnNonneg (modifiedEntropySymmModel α a φ) := by
  rw [isSymmetricTernaryOnNonneg_iff]
  intro x y z _ _ _ σ
  let v : Fin 3 → ℝ := ![x, y, z]
  let χ : ℝ → ℝ := fun t ↦ if 0 < t then t ^ α else 0
  have hsum_χ : χ (v (σ 0)) + χ (v (σ 1)) + χ (v (σ 2)) = χ x + χ y + χ z := by
    have hbij := Equiv.sum_comp σ (fun i : Fin 3 ↦ χ (v i))
    simpa [Fin.sum_univ_three, v, add_assoc] using hbij
  have hsum_v : v (σ 0) + v (σ 1) + v (σ 2) = x + y + z := by
    have hbij := Equiv.sum_comp σ v
    simpa [Fin.sum_univ_three, v, add_assoc] using hbij
  change a * (χ (v (σ 0)) + χ (v (σ 1)) + χ (v (σ 2))) + φ (v (σ 0) + v (σ 1) + v (σ 2)) =
    a * (χ x + χ y + χ z) + φ (x + y + z)
  rw [hsum_χ, hsum_v]

/-- Whenever $\varphi(1) = -a$, `modifiedEntropySymmModel α a φ` satisfies
`IsModifiedEntropyOneDim α`. -/
theorem isModifiedEntropyOneDim_modifiedEntropySymmModel {α a : ℝ} {φ : ℝ → ℝ}
    (hφ1 : φ 1 = -a) :
    IsModifiedEntropyOneDim α (modifiedEntropySymmModel α a φ) := by
  rw [isModifiedEntropyOneDim_iff]
  intro x y z hx hy hz
  have hyz : 0 < y + z := add_pos hy hz
  have hdiv_y : 0 < y / (y + z) := div_pos hy hyz
  have hdiv_z : 0 < z / (y + z) := div_pos hz hyz
  have h1 := modifiedEntropySymmModel_of_pos α a φ hx hy hz
  have h2 : modifiedEntropySymmModel α a φ x (y + z) 0 =
      a * (x ^ α + (y + z) ^ α + 0) + φ (x + (y + z) + 0) := by
    simp [modifiedEntropySymmModel_def, hx, hyz]
  have h3 : modifiedEntropySymmModel α a φ 0 (y / (y + z)) (z / (y + z)) =
      a * (0 + (y / (y + z)) ^ α + (z / (y + z)) ^ α) +
        φ (0 + y / (y + z) + z / (y + z)) := by
    simp [modifiedEntropySymmModel_def, hdiv_y, hdiv_z]
  have hsum1 : 0 + y / (y + z) + z / (y + z) = 1 := by field_simp [hyz.ne']; ring
  have hpy : (y + z) ^ α * (y / (y + z)) ^ α = y ^ α := by
    rw [Real.div_rpow hy.le hyz.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyz α).ne']
  have hpz : (y + z) ^ α * (z / (y + z)) ^ α = z ^ α := by
    rw [Real.div_rpow hz.le hyz.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hyz α).ne']
  rw [h1, h2, h3, hsum1, hφ1, add_zero, add_zero, ← add_assoc]
  linear_combination -(a * hpy) - a * hpz

/-- Canonical permutation-symmetric exact solution model at $\alpha = 0$ extending
$(x, y, z) \mapsto \varphi(x + y + z)$ from $\mathbb{R}_{++}^3$ to $\mathbb{R}^3$ by splitting
boundary values according to whether $x + y + z = 1$. -/
@[expose] def modifiedEntropyZeroSymmModel (φ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y ∧ 0 < z then φ (x + y + z)
  else if x + y + z = 1 then (1 / 2) * φ 1
  else φ (x + y + z) - (1 / 2) * φ 1

/-- Definitional unfolding of `modifiedEntropyZeroSymmModel`. -/
lemma modifiedEntropyZeroSymmModel_def (φ : ℝ → ℝ) (x y z : ℝ) :
    modifiedEntropyZeroSymmModel φ x y z =
      if 0 < x ∧ 0 < y ∧ 0 < z then φ (x + y + z)
      else if x + y + z = 1 then (1 / 2) * φ 1
      else φ (x + y + z) - (1 / 2) * φ 1 :=
  rfl

/-- Evaluation of `modifiedEntropyZeroSymmModel` on $\mathbb{R}_{++}^3$. -/
@[simp, grind =]
lemma modifiedEntropyZeroSymmModel_of_pos (φ : ℝ → ℝ) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    modifiedEntropyZeroSymmModel φ x y z = φ (x + y + z) := by
  simp [modifiedEntropyZeroSymmModel_def, hx, hy, hz]

/-- `modifiedEntropyZeroSymmModel φ` is permutation-symmetric on $\mathbb{R}_+^3$. -/
theorem isSymmetricTernaryOnNonneg_modifiedEntropyZeroSymmModel (φ : ℝ → ℝ) :
    IsSymmetricTernaryOnNonneg (modifiedEntropyZeroSymmModel φ) := by
  rw [isSymmetricTernaryOnNonneg_iff]
  intro x y z _ _ _ σ
  let v : Fin 3 → ℝ := ![x, y, z]
  have hv_iff : ∀ u : Fin 3 → ℝ, (0 < u 0 ∧ 0 < u 1 ∧ 0 < u 2) ↔ ∀ i : Fin 3, 0 < u i :=
    fun u ↦ ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  have hpos_iff :
      (0 < v (σ 0) ∧ 0 < v (σ 1) ∧ 0 < v (σ 2)) ↔ (0 < x ∧ 0 < y ∧ 0 < z) := by
    change (0 < (v ∘ σ) 0 ∧ 0 < (v ∘ σ) 1 ∧ 0 < (v ∘ σ) 2) ↔ (0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2)
    rw [hv_iff (v ∘ σ), hv_iff v]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have hsum_v : v (σ 0) + v (σ 1) + v (σ 2) = x + y + z := by
    have hbij := Equiv.sum_comp σ v
    simpa [Fin.sum_univ_three, v, add_assoc] using hbij
  change modifiedEntropyZeroSymmModel φ (v (σ 0)) (v (σ 1)) (v (σ 2)) =
    modifiedEntropyZeroSymmModel φ x y z
  simp only [modifiedEntropyZeroSymmModel_def, hpos_iff, hsum_v]

/-- For every $\varphi : \mathbb{R} \to \mathbb{R}$, `modifiedEntropyZeroSymmModel φ` satisfies
`IsModifiedEntropyOneDim 0`. -/
theorem isModifiedEntropyOneDim_modifiedEntropyZeroSymmModel (φ : ℝ → ℝ) :
    IsModifiedEntropyOneDim 0 (modifiedEntropyZeroSymmModel φ) := by
  rw [isModifiedEntropyOneDim_iff]
  intro x y z hx hy hz
  have hyz : 0 < y + z := add_pos hy hz
  have hsum1 : y / (y + z) + z / (y + z) = 1 := by field_simp [hyz.ne']
  have h1 : modifiedEntropyZeroSymmModel φ x y z = φ (x + y + z) :=
    modifiedEntropyZeroSymmModel_of_pos φ hx hy hz
  have h3 : modifiedEntropyZeroSymmModel φ 0 (y / (y + z)) (z / (y + z)) = (1 / 2) * φ 1 := by
    simp [modifiedEntropyZeroSymmModel_def, hsum1]
  rw [h1, h3, Real.rpow_zero, one_mul]
  by_cases hs1 : x + y + z = 1
  · have h2 : modifiedEntropyZeroSymmModel φ x (y + z) 0 = (1 / 2) * φ 1 := by
      rw [modifiedEntropyZeroSymmModel_def]
      simp only [lt_irrefl, and_false, ↓reduceIte, add_zero, ← add_assoc, hs1]
    rw [h2, hs1]
    ring
  · have h2 : modifiedEntropyZeroSymmModel φ x (y + z) 0 =
        φ (x + y + z) - (1 / 2) * φ 1 := by
      rw [modifiedEntropyZeroSymmModel_def]
      simp only [lt_irrefl, and_false, ↓reduceIte, add_zero, ← add_assoc, hs1]
    rw [h2]
    ring

/-- Non-degenerate intended-domain joint-satisfiability witness: for every $\alpha \in \mathbb{R}$,
there exists $f : \mathbb{R}^3 \to \mathbb{R}$ simultaneously satisfying
`IsApproxModifiedEntropyOneDim α 1 f` and `IsApproxSymmetricTernaryOnNonneg 1 f` while being
neither an exact solution of the modified entropy equation nor permutation-symmetric on
$\mathbb{R}_+^3$. -/
theorem exists_nontrivial_approx_modifiedEntropyOneDim (α : ℝ) :
    ∃ f : ℝ → ℝ → ℝ → ℝ,
      IsApproxModifiedEntropyOneDim α 1 f ∧
      IsApproxSymmetricTernaryOnNonneg 1 f ∧
      ¬ IsModifiedEntropyOneDim α f ∧
      ¬ IsSymmetricTernaryOnNonneg f := by
  let h₀ : ℝ → ℝ → ℝ → ℝ := modifiedEntropySymmModel α 1 (fun s ↦ -s)
  let δ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ x * z / ((x + 1) * (y + z + 1))
  let f : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ h₀ x y z + δ x y z
  have hh₀_eq : IsModifiedEntropyOneDim α h₀ :=
    isModifiedEntropyOneDim_modifiedEntropySymmModel (by ring)
  have hh₀_sym : IsSymmetricTernaryOnNonneg h₀ :=
    isSymmetricTernaryOnNonneg_modifiedEntropySymmModel α 1 (fun s ↦ -s)
  have hδ_bounds : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ δ x y z ∧ δ x y z ≤ 1 := by
    intro x y z hx hy hz
    have hden : 0 < (x + 1) * (y + z + 1) := mul_pos (by linarith) (by linarith)
    refine ⟨div_nonneg (mul_nonneg hx hz) hden.le, (div_le_one hden).mpr (by nlinarith)⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rw [isApproxModifiedEntropyOneDim_iff]
    intro x y z hx hy hz
    have heq₀ := hh₀_eq hx hy hz
    have hδ_z0 : δ x (y + z) 0 = 0 := by simp [δ]
    have hδ_x0 : δ 0 (y / (y + z)) (z / (y + z)) = 0 := by simp [δ]
    have hdiff :
        f x y z - f x (y + z) 0 - (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z)) = δ x y z := by
      dsimp [f]; rw [hδ_z0, hδ_x0]; linear_combination heq₀
    rw [hdiff, abs_of_nonneg (hδ_bounds hx.le hy.le hz.le).1]
    exact (hδ_bounds hx.le hy.le hz.le).2
  · rw [isApproxSymmetricTernaryOnNonneg_iff]
    intro x y z hx hy hz σ
    let v : Fin 3 → ℝ := ![x, y, z]
    have hv_nn : ∀ i : Fin 3, 0 ≤ v i := by intro i; fin_cases i <;> assumption
    have hsym₀ := hh₀_sym hx hy hz σ
    have hb1 := hδ_bounds hx hy hz
    have hb2 := hδ_bounds (hv_nn (σ 0)) (hv_nn (σ 1)) (hv_nn (σ 2))
    have hdiff :
        f x y z - f (v (σ 0)) (v (σ 1)) (v (σ 2)) =
          δ x y z - δ (v (σ 0)) (v (σ 1)) (v (σ 2)) := by
      dsimp [f, v] at hsym₀ ⊢; linarith
    rw [show (![x, y, z] : Fin 3 → ℝ) = v from rfl, hdiff, abs_le]
    constructor <;> linarith
  · intro hf_exact
    have heq := hf_exact (x := 1) (y := 1) (z := 1) zero_lt_one zero_lt_one zero_lt_one
    have heq₀ := hh₀_eq (x := 1) (y := 1) (z := 1) zero_lt_one zero_lt_one zero_lt_one
    have hδ111 : δ 1 1 1 = 0 := by
      have hδ_z0 : δ 1 (1 + 1) 0 = 0 := by simp [δ]
      have hδ_x0 : δ 0 (1 / (1 + 1)) (1 / (1 + 1)) = 0 := by simp [δ]
      dsimp [f] at heq
      rw [hδ_z0, hδ_x0] at heq
      linarith
    dsimp [δ] at hδ111
    norm_num at hδ111
  · intro hf_sym
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hsym := hf_sym (x := 1) (y := 2) (z := 3) (by norm_num) (by norm_num) (by norm_num) σ
    have hsym₀ := hh₀_sym (x := 1) (y := 2) (z := 3) (by norm_num) (by norm_num) (by norm_num) σ
    have h0 : σ 0 = 1 := by decide
    have h1 : σ 1 = 0 := by decide
    have h2 : σ 2 = 2 := by decide
    simp only [h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hsym hsym₀
    have hδ_eq : δ 2 1 3 = δ 1 2 3 := by
      dsimp [f] at hsym
      linarith
    dsimp [δ] at hδ_eq
    norm_num at hδ_eq

/-- General symmetric solution of the one-dimensional modified entropy equation (Corollary 4.1,
`main.tex:831-850`, `arXiv:1307.0664v1`) for $\alpha \notin \{0, 1\}$: if
$f : \mathbb{R}^3 \to \mathbb{R}$ is permutation-symmetric on $\mathbb{R}_+^3$ and satisfies
`IsModifiedEntropyOneDim α f` on $\mathbb{R}_{++}^3$, then there exist $a \in \mathbb{R}$ and
$\varphi_1 : \mathbb{R} \to \mathbb{R}$ such that
$f(x, y, z) = a x^\alpha + a y^\alpha + a z^\alpha + \varphi_1(x + y + z)$ for all $x, y, z > 0$.
-/
theorem exists_modifiedEntropy_eq_of_ne_zero {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {f : ℝ → ℝ → ℝ → ℝ} (hf_sym : IsSymmetricTernaryOnNonneg f)
    (hf_eq : IsModifiedEntropyOneDim α f) :
    ∃ (a : ℝ) (φ₁ : ℝ → ℝ), ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      f x y z = a * x ^ α + a * y ^ α + a * z ^ α + φ₁ (x + y + z) := by
  have hf_eq0 : IsApproxModifiedEntropyOneDim α 0 f :=
    isApproxModifiedEntropyOneDim_zero_iff.mpr hf_eq
  have hf_sym0 : IsApproxSymmetricTernaryOnNonneg 0 f :=
    isApproxSymmetricTernaryOnNonneg_zero_iff.mpr hf_sym
  rcases lt_or_gt_of_ne hα0 with hneg | hpos
  · obtain ⟨a, φ₁, hbound⟩ :=
      exists_modifiedEntropy_approx_of_neg hneg le_rfl hf_eq0 hf_sym0
    refine ⟨a, φ₁, fun x y z hx hy hz ↦ ?_⟩
    have h0 := hbound hx hy hz
    rw [mul_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0
  · obtain ⟨a, hcube⟩ :=
      exists_modifiedEntropy_approx_of_pos hpos hα1 le_rfl le_rfl hf_eq0 hf_sym0
    let φ₁ : ℝ → ℝ := fun s ↦ f (s / 3) (s / 3) (s / 3) - 3 * a * (s / 3) ^ α
    refine ⟨a, φ₁, fun x y z hx hy hz ↦ ?_⟩
    let s : ℝ := x + y + z
    have hs : 0 < s := by dsimp [s]; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt s
    have hn_pos : 0 < n := Nat.cast_pos.mp (lt_trans hs hn)
    obtain ⟨ψ, hψ⟩ := hcube n hn_pos
    have hx_mem : x ∈ Set.Ioc (0 : ℝ) n := ⟨hx, by dsimp [s] at hn; linarith⟩
    have hy_mem : y ∈ Set.Ioc (0 : ℝ) n := ⟨hy, by dsimp [s] at hn; linarith⟩
    have hz_mem : z ∈ Set.Ioc (0 : ℝ) n := ⟨hz, by dsimp [s] at hn; linarith⟩
    have hs3_mem : s / 3 ∈ Set.Ioc (0 : ℝ) n := ⟨by linarith, by linarith⟩
    have hxyz := hψ x hx_mem y hy_mem z hz_mem
    have hs3 := hψ (s / 3) hs3_mem (s / 3) hs3_mem (s / 3) hs3_mem
    rw [mul_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at hxyz hs3
    rw [show s / 3 + s / 3 + s / 3 = s by ring] at hs3
    dsimp [φ₁]
    rw [show x + y + z = s from rfl] at hxyz ⊢
    linarith

/-- General symmetric solution of the one-dimensional modified entropy equation (Corollary 4.1,
`main.tex:831-850`, `arXiv:1307.0664v1`) at $\alpha = 0$: if $f : \mathbb{R}^3 \to \mathbb{R}$ is
permutation-symmetric on $\mathbb{R}_+^3$ and satisfies `IsModifiedEntropyOneDim 0 f` on
$\mathbb{R}_{++}^3$, then there exists $\varphi_2 : \mathbb{R} \to \mathbb{R}$ such that
$f(x, y, z) = \varphi_2(x + y + z)$ for all $x, y, z > 0$. -/
theorem exists_modifiedEntropy_eq_of_zero {f : ℝ → ℝ → ℝ → ℝ}
    (hf_sym : IsSymmetricTernaryOnNonneg f) (hf_eq : IsModifiedEntropyOneDim 0 f) :
    ∃ φ₂ : ℝ → ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → f x y z = φ₂ (x + y + z) := by
  have hf_eq0 : IsApproxModifiedEntropyOneDim 0 0 f :=
    isApproxModifiedEntropyOneDim_zero_iff.mpr hf_eq
  have hf_sym0 : IsApproxSymmetricTernaryOnNonneg 0 f :=
    isApproxSymmetricTernaryOnNonneg_zero_iff.mpr hf_sym
  obtain ⟨φ₂, hbound⟩ := exists_modifiedEntropy_approx_of_zero le_rfl le_rfl hf_eq0 hf_sym0
  refine ⟨φ₂, fun x y z hx hy hz ↦ ?_⟩
  have h0 := hbound hx hy hz
  rw [mul_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at h0
  exact h0

/-- Combined general symmetric solution theorem for the one-dimensional modified entropy equation
(Corollary 4.1, `main.tex:831-850`, `arXiv:1307.0664v1`) across all
$\alpha \in \mathbb{R} \setminus \{1\}$:
- when $\alpha \neq 0$, $f(x, y, z) = a x^\alpha + a y^\alpha + a z^\alpha + \varphi_1(x + y + z)$
  on $\mathbb{R}_{++}^3$ for some $a \in \mathbb{R}$ and $\varphi_1 : \mathbb{R} \to \mathbb{R}$;
- when $\alpha = 0$, $f(x, y, z) = \varphi_2(x + y + z)$ on $\mathbb{R}_{++}^3$ for some
  $\varphi_2 : \mathbb{R} \to \mathbb{R}$. -/
theorem general_solution_modifiedEntropyOneDim {α : ℝ} (hα1 : α ≠ 1)
    {f : ℝ → ℝ → ℝ → ℝ} (hf_sym : IsSymmetricTernaryOnNonneg f)
    (hf_eq : IsModifiedEntropyOneDim α f) :
    (α ≠ 0 → ∃ (a : ℝ) (φ₁ : ℝ → ℝ), ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      f x y z = a * x ^ α + a * y ^ α + a * z ^ α + φ₁ (x + y + z)) ∧
    (α = 0 → ∃ φ₂ : ℝ → ℝ, ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
      f x y z = φ₂ (x + y + z)) := by
  refine ⟨fun hα0 ↦ exists_modifiedEntropy_eq_of_ne_zero hα0 hα1 hf_sym hf_eq, ?_⟩
  rintro rfl
  exact exists_modifiedEntropy_eq_of_zero hf_sym hf_eq

/-- Global Hyers–Ulam stability of the symmetric one-dimensional modified entropy equation for
nonpositive parameters $\alpha \le 0$: every approximate solution on $\mathbb{R}_{++}^3$ with
approximate permutation symmetry on $\mathbb{R}_+^3$ is globally approximated on $\mathbb{R}_{++}^3$
by a permutation-symmetric exact solution $h$ of `IsModifiedEntropyOneDim α`. -/
theorem exists_isModifiedEntropyOneDim_approx_of_nonpos {α ε₁ ε₂ : ℝ} (hα : α ≤ 0)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f)
    (hf_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f) :
    ∃ h : ℝ → ℝ → ℝ → ℝ, IsModifiedEntropyOneDim α h ∧ IsSymmetricTernaryOnNonneg h ∧
      ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
        |f x y z - h x y z| ≤
          (if α < 0 then 2 else 191) * ε₁ + (if α < 0 then 3 else 1263) * ε₂ := by
  rcases lt_or_eq_of_le hα with hneg | rfl
  · obtain ⟨a, φ₁, hφ₁, hbound⟩ :=
      exists_modifiedEntropy_approx_of_neg_apply_one hneg hε₂ hf_eq hf_sym
    refine ⟨modifiedEntropySymmModel α a φ₁,
      isModifiedEntropyOneDim_modifiedEntropySymmModel hφ₁,
      isSymmetricTernaryOnNonneg_modifiedEntropySymmModel α a φ₁, fun x y z hx hy hz ↦ ?_⟩
    simpa [hneg, modifiedEntropySymmModel_of_pos α a φ₁ hx hy hz] using hbound hx hy hz
  · obtain ⟨φ₂, hbound⟩ := exists_modifiedEntropy_approx_of_zero hε₁ hε₂ hf_eq hf_sym
    refine ⟨modifiedEntropyZeroSymmModel φ₂,
      isModifiedEntropyOneDim_modifiedEntropyZeroSymmModel φ₂,
      isSymmetricTernaryOnNonneg_modifiedEntropyZeroSymmModel φ₂, fun x y z hx hy hz ↦ ?_⟩
    simpa [modifiedEntropyZeroSymmModel_of_pos φ₂ hx hy hz] using hbound hx hy hz

end ExactSolutionsAndNonVacuity

section AsymptoticsAndOpenProblems

/-- For every positive parameter $0 < \alpha \neq 1$, the stability coefficient $c_n(\alpha)$
diverges to $+\infty$ as $n \to +\infty$. -/
theorem tendsto_modifiedEntropyCoeffC_atTop {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (fun n : ℕ ↦ modifiedEntropyCoeffC n α) atTop atTop := by
  have hK : 0 < posParamStabilityFactor α := posParamStabilityFactor_pos hα hα1
  have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have hconst : 0 < 7 * (2 : ℝ) ^ α * posParamStabilityFactor α := by positivity
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ 7 * (2 : ℝ) ^ α * posParamStabilityFactor α * (n : ℝ) ^ α)
      atTop atTop := Tendsto.const_mul_atTop hconst hrpow
  have hadd := tendsto_const_nhds (x := (2 : ℝ)).add_atTop hmul
  refine hadd.congr fun n ↦ ?_
  rw [modifiedEntropyCoeffC_def]
  ring

/-- For every positive parameter $0 < \alpha \neq 1$, the stability coefficient $d_n(\alpha)$
diverges to $+\infty$ as $n \to +\infty$. -/
theorem tendsto_modifiedEntropyCoeffD_atTop {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    Tendsto (fun n : ℕ ↦ modifiedEntropyCoeffD n α) atTop atTop := by
  have hK : 0 < posParamStabilityFactor α := posParamStabilityFactor_pos hα hα1
  have h2 : 0 < (2 : ℝ) ^ (α + 2) := Real.rpow_pos_of_pos zero_lt_two (α + 2)
  have hconst : 0 < 7 * (2 : ℝ) ^ (α + 2) * posParamStabilityFactor α := by positivity
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hmul :
      Tendsto (fun n : ℕ ↦ 7 * (2 : ℝ) ^ (α + 2) * posParamStabilityFactor α * (n : ℝ) ^ α)
        atTop atTop := Tendsto.const_mul_atTop hconst hrpow
  have hadd := tendsto_const_nhds (x := (4 : ℝ)).add_atTop hmul
  refine hadd.congr fun n ↦ ?_
  rw [modifiedEntropyCoeffD_def]
  ring

/-- Without permutation symmetry of the approximating solution $h$, every function
$f : \mathbb{R}^3 \to \mathbb{R}$ satisfying `IsApproxModifiedEntropyOneDim α ε₁ f` trivially admits
an exact solution $h$ of `IsModifiedEntropyOneDim α` within $\varepsilon_1$ on $\mathbb{R}_{++}^3$
for arbitrary $\alpha \in \mathbb{R}$, because the left- and right-hand sides of
`IsModifiedEntropyOneDim` evaluate $h$ on disjoint interior and boundary subsets of
$\mathbb{R}_+^3$. -/
theorem exists_unsymmetric_modifiedEntropyOneDim_approx (α ε₁ : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf_eq : IsApproxModifiedEntropyOneDim α ε₁ f) :
    ∃ h : ℝ → ℝ → ℝ → ℝ, IsModifiedEntropyOneDim α h ∧
      ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z → |f x y z - h x y z| ≤ ε₁ := by
  let h : ℝ → ℝ → ℝ → ℝ := fun x y z ↦
    if 0 < x ∧ 0 < y ∧ 0 < z then
      f x (y + z) 0 + (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z))
    else f x y z
  refine ⟨h, ?_, fun x y z hx hy hz ↦ ?_⟩
  · rw [isModifiedEntropyOneDim_iff]
    intro x y z hx hy hz
    simp [h, hx, hy, hz]
  · have hpos : h x y z =
        f x (y + z) 0 + (y + z) ^ α * f 0 (y / (y + z)) (z / (y + z)) := by
      simp [h, hx, hy, hz]
    rw [hpos, ← sub_sub]
    exact hf_eq hx hy hz

/-- Without permutation symmetry of the approximating solution $h$, in every positive dimension
$k > 0$ and for every weight $\mu : \mathbb{R}^k \to \mathbb{R}$, every function
$f : (\mathbb{R}^k)^3 \to \mathbb{R}$ satisfying `IsApproxModifiedEntropyVec k μ ε₁ f` trivially
admits an exact solution $h$ of `IsModifiedEntropyVec k μ` within $\varepsilon_1$ on
$(\mathbb{R}_{++}^k)^3$. -/
theorem exists_unsymmetric_modifiedEntropyVec_approx {k : ℕ} (hk : 0 < k)
    (μ : (Fin k → ℝ) → ℝ) (ε₁ : ℝ)
    {f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hf_eq : IsApproxModifiedEntropyVec k μ ε₁ f) :
    ∃ h : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ,
      IsModifiedEntropyVec k μ h ∧
        ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
          |f x y z - h x y z| ≤ ε₁ := by
  classical
  have hzero_not_mem : (0 : Fin k → ℝ) ∉ posConeVec k := by
    intro h0
    exact lt_irrefl (0 : ℝ) (h0 ⟨0, hk⟩)
  let h : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun x y z ↦
    if x ∈ posConeVec k ∧ y ∈ posConeVec k ∧ z ∈ posConeVec k then
      f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z))
    else f x y z
  refine ⟨h, ?_, fun x y z hx hy hz ↦ ?_⟩
  · rw [isModifiedEntropyVec_iff]
    intro x y z hx hy hz
    simp only [h, hx, hy, hz, hzero_not_mem, and_self, and_false, false_and, ↓reduceIte]
  · have hpos : h x y z =
        f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z)) := by
      simp only [h, hx, hy, hz, and_self, ↓reduceIte]
    rw [hpos, ← sub_sub]
    exact hf_eq hx hy hz

/-- Global Hyers–Ulam stability property for the symmetric one-dimensional modified entropy equation
of degree $\alpha \in \mathbb{R}$: existence of constants $K_1, K_2 \in \mathbb{R}$ such that every
function $f : \mathbb{R}^3 \to \mathbb{R}$ satisfying `IsApproxModifiedEntropyOneDim α ε₁ f` and
`IsApproxSymmetricTernaryOnNonneg ε₂ f` ($\varepsilon_1, \varepsilon_2 \ge 0$) admits a
permutation-symmetric exact solution $h$ of `IsModifiedEntropyOneDim α` with
$|f(x, y, z) - h(x, y, z)| \le K_1 \varepsilon_1 + K_2 \varepsilon_2$ for all $x, y, z > 0$. -/
@[expose] def IsHyersUlamStableModifiedEntropyOneDim (α : ℝ) : Prop :=
  ∃ K₁ K₂ : ℝ, ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → 0 ≤ ε₂ → ∀ f : ℝ → ℝ → ℝ → ℝ,
    IsApproxModifiedEntropyOneDim α ε₁ f → IsApproxSymmetricTernaryOnNonneg ε₂ f →
      ∃ h : ℝ → ℝ → ℝ → ℝ, IsModifiedEntropyOneDim α h ∧ IsSymmetricTernaryOnNonneg h ∧
        ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
          |f x y z - h x y z| ≤ K₁ * ε₁ + K₂ * ε₂

/-- Definitional unfolding of `IsHyersUlamStableModifiedEntropyOneDim`. -/
lemma isHyersUlamStableModifiedEntropyOneDim_def (α : ℝ) :
    IsHyersUlamStableModifiedEntropyOneDim α ↔
      ∃ K₁ K₂ : ℝ, ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → 0 ≤ ε₂ → ∀ f : ℝ → ℝ → ℝ → ℝ,
        IsApproxModifiedEntropyOneDim α ε₁ f → IsApproxSymmetricTernaryOnNonneg ε₂ f →
          ∃ h : ℝ → ℝ → ℝ → ℝ, IsModifiedEntropyOneDim α h ∧ IsSymmetricTernaryOnNonneg h ∧
            ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
              |f x y z - h x y z| ≤ K₁ * ε₁ + K₂ * ε₂ :=
  Iff.rfl

@[simp, grind =]
lemma isHyersUlamStableModifiedEntropyOneDim_iff {α : ℝ} :
    IsHyersUlamStableModifiedEntropyOneDim α ↔
      ∃ K₁ K₂ : ℝ, ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → 0 ≤ ε₂ → ∀ f : ℝ → ℝ → ℝ → ℝ,
        IsApproxModifiedEntropyOneDim α ε₁ f → IsApproxSymmetricTernaryOnNonneg ε₂ f →
          ∃ h : ℝ → ℝ → ℝ → ℝ, IsModifiedEntropyOneDim α h ∧ IsSymmetricTernaryOnNonneg h ∧
            ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
              |f x y z - h x y z| ≤ K₁ * ε₁ + K₂ * ε₂ :=
  Iff.rfl

/-- Unconditional global Hyers–Ulam stability of the symmetric one-dimensional modified entropy
equation in the nonpositive regime $\alpha \le 0$. -/
theorem isHyersUlamStableModifiedEntropyOneDim_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    IsHyersUlamStableModifiedEntropyOneDim α := by
  refine ⟨if α < 0 then 2 else 191, if α < 0 then 3 else 1263,
    fun ε₁ ε₂ hε₁ hε₂ f hf_eq hf_sym ↦
      exists_isModifiedEntropyOneDim_approx_of_nonpos hα hε₁ hε₂ hf_eq hf_sym⟩

/-- Open Problem 4.2 (`main.tex:874-895`, `arXiv:1307.0664v1`, DOI:
`10.1007/s00025-010-0053-1`): global Hyers–Ulam stability problem for the symmetric
one-dimensional modified entropy equation across positive degrees $\alpha > 0$, asking whether
`IsHyersUlamStableModifiedEntropyOneDim α` holds for every $\alpha > 0$. -/
@[expose] def ModifiedEntropyPosParamGlobalStabilityProblem : Prop :=
  ∀ ⦃α : ℝ⦄, 0 < α → IsHyersUlamStableModifiedEntropyOneDim α

/-- Definitional unfolding of `ModifiedEntropyPosParamGlobalStabilityProblem`. -/
lemma modifiedEntropyPosParamGlobalStabilityProblem_def :
    ModifiedEntropyPosParamGlobalStabilityProblem ↔
      ∀ ⦃α : ℝ⦄, 0 < α → IsHyersUlamStableModifiedEntropyOneDim α :=
  Iff.rfl

@[simp, grind =]
lemma modifiedEntropyPosParamGlobalStabilityProblem_iff :
    ModifiedEntropyPosParamGlobalStabilityProblem ↔
      ∀ ⦃α : ℝ⦄, 0 < α →
        ∃ K₁ K₂ : ℝ, ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → 0 ≤ ε₂ → ∀ f : ℝ → ℝ → ℝ → ℝ,
          IsApproxModifiedEntropyOneDim α ε₁ f → IsApproxSymmetricTernaryOnNonneg ε₂ f →
            ∃ h : ℝ → ℝ → ℝ → ℝ, IsModifiedEntropyOneDim α h ∧ IsSymmetricTernaryOnNonneg h ∧
              ∀ ⦃x y z : ℝ⦄, 0 < x → 0 < y → 0 < z →
                |f x y z - h x y z| ≤ K₁ * ε₁ + K₂ * ε₂ :=
  Iff.rfl

/-- Global Hyers–Ulam stability property for the symmetric $k$-dimensional modified entropy equation
associated with $\mu : \mathbb{R}^k \to \mathbb{R}$: existence of constants $K_1, K_2 \in
\mathbb{R}$ such that every function $f : (\mathbb{R}^k)^3 \to \mathbb{R}$ satisfying
`IsApproxModifiedEntropyVec k μ ε₁ f` and `IsApproxSymmetricTernaryOnNonnegVec k ε₂ f`
($\varepsilon_1, \varepsilon_2 \ge 0$) admits a permutation-symmetric exact solution $h$ of
`IsModifiedEntropyVec k μ` with
$|f(x, y, z) - h(x, y, z)| \le K_1 \varepsilon_1 + K_2 \varepsilon_2$ for all
$x, y, z \in \mathbb{R}_{++}^k$. -/
@[expose] def IsHyersUlamStableModifiedEntropyVec (k : ℕ) (μ : (Fin k → ℝ) → ℝ) : Prop :=
  ∃ K₁ K₂ : ℝ, ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → 0 ≤ ε₂ →
    ∀ f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ,
      IsApproxModifiedEntropyVec k μ ε₁ f → IsApproxSymmetricTernaryOnNonnegVec k ε₂ f →
        ∃ h : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ,
          IsModifiedEntropyVec k μ h ∧ IsSymmetricTernaryOnNonnegVec k h ∧
            ∀ ⦃x y z : Fin k → ℝ⦄, x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
              |f x y z - h x y z| ≤ K₁ * ε₁ + K₂ * ε₂

/-- Definitional unfolding of `IsHyersUlamStableModifiedEntropyVec`. -/
lemma isHyersUlamStableModifiedEntropyVec_def (k : ℕ) (μ : (Fin k → ℝ) → ℝ) :
    IsHyersUlamStableModifiedEntropyVec k μ ↔
      ∃ K₁ K₂ : ℝ, ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → 0 ≤ ε₂ →
        ∀ f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ,
          IsApproxModifiedEntropyVec k μ ε₁ f → IsApproxSymmetricTernaryOnNonnegVec k ε₂ f →
            ∃ h : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ,
              IsModifiedEntropyVec k μ h ∧ IsSymmetricTernaryOnNonnegVec k h ∧
                ∀ ⦃x y z : Fin k → ℝ⦄,
                  x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
                    |f x y z - h x y z| ≤ K₁ * ε₁ + K₂ * ε₂ :=
  Iff.rfl

@[simp, grind =]
lemma isHyersUlamStableModifiedEntropyVec_iff {k : ℕ} {μ : (Fin k → ℝ) → ℝ} :
    IsHyersUlamStableModifiedEntropyVec k μ ↔
      ∃ K₁ K₂ : ℝ, ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 ≤ ε₁ → 0 ≤ ε₂ →
        ∀ f : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ,
          IsApproxModifiedEntropyVec k μ ε₁ f → IsApproxSymmetricTernaryOnNonnegVec k ε₂ f →
            ∃ h : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ,
              IsModifiedEntropyVec k μ h ∧ IsSymmetricTernaryOnNonnegVec k h ∧
                ∀ ⦃x y z : Fin k → ℝ⦄,
                  x ∈ posConeVec k → y ∈ posConeVec k → z ∈ posConeVec k →
                    |f x y z - h x y z| ≤ K₁ * ε₁ + K₂ * ε₂ :=
  Iff.rfl

/-- Open Problem 4.3 (`main.tex:901-921`, `arXiv:1307.0664v1`, DOI:
`10.1007/s00025-010-0053-1`): global Hyers–Ulam stability problem for the symmetric
$k$-dimensional modified entropy equation across positive dimensions $k \ge 1$ and
cone-multiplicative functions $\mu : \mathbb{R}^k \to \mathbb{R}$ on $\mathbb{R}_{++}^k$, asking
whether `IsHyersUlamStableModifiedEntropyVec k μ` holds whenever $k > 0$ and
`IsMultiplicativeOnPosCone k μ`. -/
@[expose] def ModifiedEntropyVecGlobalStabilityProblem : Prop :=
  ∀ ⦃k : ℕ⦄, 0 < k → ∀ ⦃μ : (Fin k → ℝ) → ℝ⦄, IsMultiplicativeOnPosCone k μ →
    IsHyersUlamStableModifiedEntropyVec k μ

/-- Definitional unfolding of `ModifiedEntropyVecGlobalStabilityProblem`. -/
lemma modifiedEntropyVecGlobalStabilityProblem_def :
    ModifiedEntropyVecGlobalStabilityProblem ↔
      ∀ ⦃k : ℕ⦄, 0 < k → ∀ ⦃μ : (Fin k → ℝ) → ℝ⦄, IsMultiplicativeOnPosCone k μ →
        IsHyersUlamStableModifiedEntropyVec k μ :=
  Iff.rfl

@[simp, grind =]
lemma modifiedEntropyVecGlobalStabilityProblem_iff :
    ModifiedEntropyVecGlobalStabilityProblem ↔
      ∀ ⦃k : ℕ⦄, 0 < k → ∀ ⦃μ : (Fin k → ℝ) → ℝ⦄, IsMultiplicativeOnPosCone k μ →
        IsHyersUlamStableModifiedEntropyVec k μ :=
  Iff.rfl

/-- In dimension $k = 1$, the multiplicative power weight $\mu(v) = v_0^\alpha$ satisfies
`IsMultiplicativeOnPosCone 1` and `IsHyersUlamStableModifiedEntropyVec 1` unconditionally for all
nonpositive parameters $\alpha \le 0$. -/
theorem isHyersUlamStableModifiedEntropyVec_one_rpow_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    IsMultiplicativeOnPosCone 1 (fun v ↦ (v 0) ^ α) ∧
      IsHyersUlamStableModifiedEntropyVec 1 (fun v ↦ (v 0) ^ α) := by
  refine ⟨isMultiplicativeOnPosCone_one_rpow α, ?_⟩
  obtain ⟨K₁, K₂, hstab⟩ := isHyersUlamStableModifiedEntropyOneDim_of_nonpos hα
  refine ⟨K₁, K₂, fun ε₁ ε₂ hε₁ hε₂ f hf_eq hf_sym ↦ ?_⟩
  let f₁ : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ f (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ z)
  have hf₁_eq : IsApproxModifiedEntropyOneDim α ε₁ f₁ := by
    rw [isApproxModifiedEntropyOneDim_iff]
    intro x y z hx hy hz
    have h := hf_eq (x := fun _ ↦ x) (y := fun _ ↦ y) (z := fun _ ↦ z)
      (fun _ ↦ hx) (fun _ ↦ hy) (fun _ ↦ hz)
    simpa [f₁, Pi.add_def, Pi.zero_def, Pi.div_def] using h
  have hf₁_sym : IsApproxSymmetricTernaryOnNonneg ε₂ f₁ := by
    rw [isApproxSymmetricTernaryOnNonneg_iff]
    intro x y z hx hy hz σ
    let vx : Fin 1 → ℝ := fun _ ↦ x
    let vy : Fin 1 → ℝ := fun _ ↦ y
    let vz : Fin 1 → ℝ := fun _ ↦ z
    have h := hf_sym (x := vx) (y := vy) (z := vz) (fun _ ↦ hx) (fun _ ↦ hy) (fun _ ↦ hz) σ
    have hcoord : ∀ j : Fin 3,
        (fun _ : Fin 1 ↦ (![x, y, z] : Fin 3 → ℝ) (σ j)) =
          (![vx, vy, vz] : Fin 3 → Fin 1 → ℝ) (σ j) := by
      intro j
      rcases σ j with ⟨_ | _ | _ | n, hn⟩
      · rfl
      · rfl
      · rfl
      · omega
    simpa only [f₁, hcoord 0, hcoord 1, hcoord 2] using h
  obtain ⟨h₁, hh₁_eq, hh₁_sym, hh₁_bound⟩ := hstab hε₁ hε₂ f₁ hf₁_eq hf₁_sym
  refine ⟨fun x y z ↦ h₁ (x 0) (y 0) (z 0),
    (isModifiedEntropyVec_one_rpow_iff α h₁).mpr hh₁_eq,
    (isSymmetricTernaryOnNonnegVec_one_iff h₁).mpr hh₁_sym,
    fun x y z hx hy hz ↦ ?_⟩
  have hx_eq : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hy_eq : y = fun _ ↦ y 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hz_eq : z = fun _ ↦ z 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hb := hh₁_bound (hx 0) (hy 0) (hz 0)
  dsimp [f₁] at hb
  rwa [← hx_eq, ← hy_eq, ← hz_eq] at hb

end AsymptoticsAndOpenProblems

end Papers.arxiv_1307_0664

end
