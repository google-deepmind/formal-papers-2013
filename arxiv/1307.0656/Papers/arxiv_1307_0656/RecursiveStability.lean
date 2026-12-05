module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann and Gyula Maksa,
"Stability of the parametric fundamental equation of information for nonpositive parameters",
arXiv:1307.0656 (v1), https://arxiv.org/abs/1307.0656 (DOI: 10.1007/s00010-009-2980-z).
Original paper copyright (c) 2013 Eszter Gselmann, Gyula Maksa, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_1307_0656.MainTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stability of Recursive and Semi-Symmetric Information Measures for Nonpositive Parameters

This module formalizes Theorem 3.2, Remark 3.3, and Remark 3.4 of Eszter Gselmann and Gyula Maksa,
*Stability of the parametric fundamental equation of information for nonpositive parameters*
(`arXiv:1307.0656v1`, Section 3, lines 594–755): the Hyers–Ulam stability theorem for systems of
approximately $\alpha$-recursive, approximately $3$-semi-symmetric information measures
$(I_n)_{n \ge 2}$ on the open probability simplices $\Gamma^\circ_n$
(`Papers.arxiv_1307_0656.openProbSimplex`) for all nonpositive parameters $\alpha \le 0$,
together with the resulting characterization of exact $\alpha$-recursive, $3$-semi-symmetric
information measures:

1. **Simplex characterization and approximate recursivity / $3$-semi-symmetry**: characterizes
   $\Gamma^\circ_n$ for $n \ge 2$ by coordinate positivity and unit coordinate sum, defines
   `Papers.arxiv_1307_0656.IsApproxAlphaRecursive` and
   `Papers.arxiv_1307_0656.IsApproxThreeSemiSymmetric`, proves their zero-error equivalences and
   stability under subtracting exact models, and constructs explicit strict positive-error
   witnesses for every $\alpha \in \mathbb{R}$ and $\delta > 0$.
2. **Degree-$0$ entropy model**: evaluates $H^0_n(p) = n - 1$, defines the degree-$0$ model family
   $J_n(p) = c H^0_n(p) + l(p_0)$ (`Papers.arxiv_1307_0656.zeroDegreeEntropyModel`), and proves
   its exact $0$-recursivity (for $l$ logarithmic on $(0, 1)$) and $3$-semi-symmetry.
3. **Binary trace reduction**: proves that if $(I_n)$ is $\varepsilon$-approximately
   $\alpha$-recursive and $\varepsilon_1$-approximately $3$-semi-symmetric, then
   $f(x) = I_2(1 - x, x)$ is a $(2 \varepsilon_2 + \varepsilon_1)$-approximate solution of the
   parametric fundamental equation of information on $D^\circ$.
4. **System stability for $\alpha \le 0$**: proves by induction on $n \ge 2$ both the sharp
   partial-sum-power bound and the coordinate-power bound approximating $I_n$ on $\Gamma^\circ_n$
   by $c H^\alpha_n(p) + d(p_0^\alpha - 1)$ when $\alpha < 0$, the bound approximating $I_n$ on
   $\Gamma^\circ_n$ by $c H^0_n(p) + l(p_0)$ when $\alpha = 0$, and the unified stability theorems
   for all $\alpha \le 0$.
5. **Exact characterization via $\varepsilon_n = 0$**: specializes the stability bounds to
   $\varepsilon_n = 0$ to classify all $\alpha$-recursive, $3$-semi-symmetric information measures
   on $\Gamma^\circ_n$ ($n \ge 2$) for every $\alpha \le 0$.

## Main declarations

All declarations live in namespace `Papers.arxiv_1307_0656`:

- `mem_openProbSimplex_iff_pos_and_sum_eq_one`.
- `IsApproxAlphaRecursive`, `isApproxAlphaRecursive_def`, `isApproxAlphaRecursive_iff`,
  `IsApproxAlphaRecursive.abs_le_of_mem_openProbSimplex`, `IsApproxAlphaRecursive.mono`,
  `isApproxAlphaRecursive_congr`, `isApproxAlphaRecursive_zero_iff`,
  `IsAlphaRecursive.isApproxAlphaRecursive`, `IsApproxAlphaRecursive.sub_of_isAlphaRecursive`,
  `exists_not_isApproxAlphaRecursive`.
- `IsApproxThreeSemiSymmetric`, `isApproxThreeSemiSymmetric_def`, `isApproxThreeSemiSymmetric_iff`,
  `IsApproxThreeSemiSymmetric.abs_le_of_mem_openProbSimplex`, `IsApproxThreeSemiSymmetric.mono`,
  `isApproxThreeSemiSymmetric_congr`, `isApproxThreeSemiSymmetric_zero_iff`,
  `IsThreeSemiSymmetric.isApproxThreeSemiSymmetric`,
  `IsApproxThreeSemiSymmetric.sub_of_isThreeSemiSymmetric`,
  `exists_not_isApproxThreeSemiSymmetric`, `exists_strict_approx_recursive_and_threeSemiSymmetric`.
- `degreeAlphaEntropy_zero`, `zeroDegreeEntropyModel`, `zeroDegreeEntropyModel_def`,
  `zeroDegreeEntropyModel_zero`, `zeroDegreeEntropyModel_succ`,
  `zeroDegreeEntropyModel_two_vecCons_one_sub`, `isAlphaRecursive_zeroDegreeEntropyModel`,
  `isThreeSemiSymmetric_zeroDegreeEntropyModel`.
- `isApproxParametricInfoSolution_of_approx_recursive`.
- `exists_parametricEntropyModel_abs_sub_le_sharp_of_neg`,
  `exists_parametricEntropyModel_abs_sub_le_of_neg`, `exists_zeroDegreeEntropyModel_abs_sub_le`,
  `exists_approx_recursiveEntropy_of_nonpos`, `stability_recursiveEntropy_openProbSimplex`.
- `exists_eq_zeroDegreeEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric`,
  `isAlphaRecursive_and_isThreeSemiSymmetric_zero_iff_exists_eq`,
  `isAlphaRecursive_and_isThreeSemiSymmetric_iff_of_nonpos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1307.0656v1`, Section 3):
- Eqs. (3.8) and (3.9) (lines 599–618, open simplex characterization and approximate
  $\alpha$-recursivity / $3$-semi-symmetry): `mem_openProbSimplex_iff_pos_and_sum_eq_one`,
  `IsApproxAlphaRecursive`, `isApproxAlphaRecursive_def`, `isApproxAlphaRecursive_iff`,
  `IsApproxAlphaRecursive.abs_le_of_mem_openProbSimplex`, `isApproxAlphaRecursive_zero_iff`,
  `IsAlphaRecursive.isApproxAlphaRecursive`, `IsApproxAlphaRecursive.sub_of_isAlphaRecursive`,
  `IsApproxThreeSemiSymmetric`, `isApproxThreeSemiSymmetric_def`, `isApproxThreeSemiSymmetric_iff`,
  `IsApproxThreeSemiSymmetric.abs_le_of_mem_openProbSimplex`,
  `isApproxThreeSemiSymmetric_zero_iff`, `IsThreeSemiSymmetric.isApproxThreeSemiSymmetric`,
  `IsApproxThreeSemiSymmetric.sub_of_isThreeSemiSymmetric`,
  `exists_strict_approx_recursive_and_threeSemiSymmetric`.
- Eqs. (3.11)–(3.12) and Remark 3.4 (lines 746–754, degree-$0$ entropy $H^0_n$ and exactness of
  the model family $J_n$): `degreeAlphaEntropy_zero`, `zeroDegreeEntropyModel`,
  `zeroDegreeEntropyModel_zero`, `zeroDegreeEntropyModel_succ`,
  `zeroDegreeEntropyModel_two_vecCons_one_sub`, `isAlphaRecursive_zeroDegreeEntropyModel`,
  `isThreeSemiSymmetric_zeroDegreeEntropyModel`.
- Proof of Theorem 3.2 (lines 649–658, reduction to $f(x) = I_2(1 - x, x)$ on $D^\circ$):
  `isApproxParametricInfoSolution_of_approx_recursive`.
- Theorem 3.2 (Eqs. (3.10)–(3.11) and lines 676–737):
  `exists_parametricEntropyModel_abs_sub_le_sharp_of_neg`,
  `exists_parametricEntropyModel_abs_sub_le_of_neg`,
  `exists_zeroDegreeEntropyModel_abs_sub_le`,
  `exists_approx_recursiveEntropy_of_nonpos`,
  `stability_recursiveEntropy_openProbSimplex`.
- Remark 3.3 (lines 740–744, exact $\alpha$-recursive, $3$-semi-symmetric information measures at
  $\varepsilon_n = 0$):
  `exists_eq_zeroDegreeEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric`,
  `isAlphaRecursive_and_isThreeSemiSymmetric_zero_iff_exists_eq`,
  `isAlphaRecursive_and_isThreeSemiSymmetric_iff_of_nonpos`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1307_0656

section ApproxRecursivityAndSemiSymmetry

/-- For $n \ge 2$, a tuple $p \in \mathbb{R}^n$ belongs to the open probability simplex
$\Gamma^\circ_n$ if and only if all coordinates of $p$ are strictly positive and sum to $1$
(the upper bound $p_i < 1$ being automatic from positivity of the remaining coordinates). -/
theorem mem_openProbSimplex_iff_pos_and_sum_eq_one {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ} :
    p ∈ openProbSimplex n ↔ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := by
  rw [mem_openProbSimplex_iff]
  refine ⟨fun ⟨hmem, hsum⟩ ↦ ⟨fun i ↦ (hmem i).1, hsum⟩, fun ⟨hpos, hsum⟩ ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  refine ⟨hpos i, ?_⟩
  obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : (i : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      have hval : 1 = (i : ℕ) := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by omega⟩, fun heq ↦ ?_⟩
      have hval : 0 = (i : ℕ) := congrArg Fin.val heq
      omega
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have herase_pos : 0 < ∑ k ∈ Finset.univ.erase i, p k :=
    lt_of_lt_of_le (hpos j) (Finset.single_le_sum (fun k _ ↦ (hpos k).le) hj_mem)
  have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
  linarith

/-- A sequence of functionals $I_n : \mathbb{R}^n \to \mathbb{R}$ is $\varepsilon$-approximately
$\alpha$-recursive on the open probability simplices if for every $m \in \mathbb{N}$ and every
$p \in \Gamma^\circ_{m + 3}$,
$$|I_{m + 3}(p) - I_{m + 2}(\mathrm{contractFirstTwo}\; p)
  - (p_0 + p_1)^\alpha I_2(\mathrm{normalizeFirstTwo}\; p)| \le \varepsilon_{m + 2}.$$ -/
@[expose] def IsApproxAlphaRecursive (α : ℝ) (ε : ℕ → ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄, p ∈ openProbSimplex (m + 3) →
    |I (m + 3) p - I (m + 2) (contractFirstTwo p) -
      (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p)| ≤ ε (m + 2)

/-- Definitional unfolding of `IsApproxAlphaRecursive`. -/
lemma isApproxAlphaRecursive_def (α : ℝ) (ε : ℕ → ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) :
    IsApproxAlphaRecursive α ε I ↔
      ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄, p ∈ openProbSimplex (m + 3) →
        |I (m + 3) p - I (m + 2) (contractFirstTwo p) -
          (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p)| ≤ ε (m + 2) :=
  Iff.rfl

/-- Unfolded coordinate characterization of `IsApproxAlphaRecursive`. -/
lemma isApproxAlphaRecursive_iff {α : ℝ} {ε : ℕ → ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsApproxAlphaRecursive α ε I ↔
      ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄,
        (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) → ∑ i, p i = 1 →
          |I (m + 3) p - I (m + 2) (contractFirstTwo p) -
            (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p)| ≤ ε (m + 2) := by
  simp [isApproxAlphaRecursive_def, mem_openProbSimplex_iff, and_imp]

/-- Evaluates `IsApproxAlphaRecursive α ε I` at a point `p ∈ openProbSimplex (m + 3)`. -/
lemma IsApproxAlphaRecursive.abs_le_of_mem_openProbSimplex {α : ℝ} {ε : ℕ → ℝ}
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hI : IsApproxAlphaRecursive α ε I) {m : ℕ}
    {p : Fin (m + 3) → ℝ} (hp : p ∈ openProbSimplex (m + 3)) :
    |I (m + 3) p - I (m + 2) (contractFirstTwo p) -
      (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p)| ≤ ε (m + 2) :=
  hI m hp

/-- Monotonicity of `IsApproxAlphaRecursive` in the tolerance sequence $\varepsilon_k$ for
$k \ge 2$. -/
lemma IsApproxAlphaRecursive.mono {α : ℝ} {ε₁ ε₂ : ℕ → ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsApproxAlphaRecursive α ε₁ I) (hε : ∀ k, 2 ≤ k → ε₁ k ≤ ε₂ k) :
    IsApproxAlphaRecursive α ε₂ I :=
  fun m _ hp ↦ (hI m hp).trans (hε (m + 2) (by omega))

/-- Congruence on `openProbSimplex` for `IsApproxAlphaRecursive`. -/
theorem isApproxAlphaRecursive_congr {α : ℝ} {ε : ℕ → ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (h : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n → I n p = J n p) :
    IsApproxAlphaRecursive α ε I ↔ IsApproxAlphaRecursive α ε J := by
  refine forall_congr' fun m ↦ forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
  rw [h (by omega) hp, h (by omega) (contractFirstTwo_mem_openProbSimplex hp),
    h (by omega) (normalizeFirstTwo_mem_openProbSimplex hp)]

/-- Approximate $\alpha$-recursivity with identically zero error tolerance is equivalent to exact
$\alpha$-recursivity. -/
theorem isApproxAlphaRecursive_zero_iff {α : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsApproxAlphaRecursive α (fun _ ↦ 0) I ↔ IsAlphaRecursive α I := by
  rw [isApproxAlphaRecursive_def, isAlphaRecursive_def]
  refine forall_congr' fun m ↦ forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  rw [abs_nonpos_iff]
  constructor <;> intro h <;> linarith

/-- Every exact $\alpha$-recursive family is $\varepsilon$-approximately $\alpha$-recursive whenever
$\varepsilon_k \ge 0$ for all $k \ge 2$. -/
theorem IsAlphaRecursive.isApproxAlphaRecursive {α : ℝ} {ε : ℕ → ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) (hε : ∀ k, 2 ≤ k → 0 ≤ ε k) :
    IsApproxAlphaRecursive α ε I :=
  (isApproxAlphaRecursive_zero_iff.mpr hI).mono hε

/-- Subtracting an exact $\alpha$-recursive family preserves `IsApproxAlphaRecursive α ε`. -/
theorem IsApproxAlphaRecursive.sub_of_isAlphaRecursive {α : ℝ} {ε : ℕ → ℝ}
    {I J : ∀ n, (Fin n → ℝ) → ℝ} (hI : IsApproxAlphaRecursive α ε I) (hJ : IsAlphaRecursive α J) :
    IsApproxAlphaRecursive α ε (fun n p ↦ I n p - J n p) := by
  intro m p hp
  have hJ_eq := hJ.eq_of_mem_openProbSimplex hp
  have hdiff :
      (I (m + 3) p - J (m + 3) p) -
        (I (m + 2) (contractFirstTwo p) - J (m + 2) (contractFirstTwo p)) -
        (p 0 + p 1) ^ α * (I 2 (normalizeFirstTwo p) - J 2 (normalizeFirstTwo p)) =
      I (m + 3) p - I (m + 2) (contractFirstTwo p) -
        (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p) := by
    linarith
  rw [hdiff]
  exact hI m hp

/-- Non-tautology witness: for every $\alpha \in \mathbb{R}$ and sequence $\varepsilon : \mathbb{N}
\to \mathbb{R}$, there exists a family failing `IsApproxAlphaRecursive α ε`. -/
theorem exists_not_isApproxAlphaRecursive (α : ℝ) (ε : ℕ → ℝ) :
    ∃ I : ∀ n, (Fin n → ℝ) → ℝ, ¬ IsApproxAlphaRecursive α ε I := by
  let M : ℝ := |ε 2| + 1
  refine ⟨fun n _ ↦ if n = 3 then M else 0, fun hrec ↦ ?_⟩
  have hp : (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∈ openProbSimplex 3 :=
    uniform_mem_openProbSimplex (by decide)
  have h := hrec 0 hp
  have hM_pos : 0 < M := by positivity
  simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero, mul_zero, abs_of_pos hM_pos] at h
  have hle : ε 2 ≤ |ε 2| := le_abs_self (ε 2)
  dsimp [M] at h
  linarith

/-- A sequence of functionals $I_n : \mathbb{R}^n \to \mathbb{R}$ is $\varepsilon_1$-approximately
$3$-semi-symmetric if $|I_3(p_0, p_1, p_2) - I_3(p_0, p_2, p_1)| \le \varepsilon_1$ for all
$p \in \Gamma^\circ_3$. -/
@[expose] def IsApproxThreeSemiSymmetric (ε₁ : ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → |I 3 p - I 3 (swapSecondThird p)| ≤ ε₁

/-- Definitional unfolding of `IsApproxThreeSemiSymmetric`. -/
lemma isApproxThreeSemiSymmetric_def (ε₁ : ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) :
    IsApproxThreeSemiSymmetric ε₁ I ↔
      ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → |I 3 p - I 3 (swapSecondThird p)| ≤ ε₁ :=
  Iff.rfl

/-- Unfolded coordinate characterization of `IsApproxThreeSemiSymmetric`. -/
lemma isApproxThreeSemiSymmetric_iff {ε₁ : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsApproxThreeSemiSymmetric ε₁ I ↔
      ∀ ⦃p : Fin 3 → ℝ⦄, (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) → ∑ i, p i = 1 →
        |I 3 p - I 3 (swapSecondThird p)| ≤ ε₁ := by
  simp [isApproxThreeSemiSymmetric_def, mem_openProbSimplex_iff, and_imp]

/-- Evaluates `IsApproxThreeSemiSymmetric ε₁ I` at a point `p ∈ openProbSimplex 3`. -/
lemma IsApproxThreeSemiSymmetric.abs_le_of_mem_openProbSimplex {ε₁ : ℝ}
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hI : IsApproxThreeSemiSymmetric ε₁ I) {p : Fin 3 → ℝ}
    (hp : p ∈ openProbSimplex 3) :
    |I 3 p - I 3 (swapSecondThird p)| ≤ ε₁ :=
  hI hp

/-- Monotonicity of `IsApproxThreeSemiSymmetric` in the tolerance $\varepsilon_1$. -/
lemma IsApproxThreeSemiSymmetric.mono {ε₁ ε₂ : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsApproxThreeSemiSymmetric ε₁ I) (hε : ε₁ ≤ ε₂) :
    IsApproxThreeSemiSymmetric ε₂ I :=
  fun _ hp ↦ (hI hp).trans hε

/-- Congruence on `openProbSimplex 3` for `IsApproxThreeSemiSymmetric`. -/
theorem isApproxThreeSemiSymmetric_congr {ε₁ : ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (h : ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → I 3 p = J 3 p) :
    IsApproxThreeSemiSymmetric ε₁ I ↔ IsApproxThreeSemiSymmetric ε₁ J := by
  refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
  rw [h hp, h (swapSecondThird_mem_openProbSimplex hp)]

/-- Approximate $3$-semi-symmetry with zero tolerance is equivalent to exact $3$-semi-symmetry. -/
theorem isApproxThreeSemiSymmetric_zero_iff {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsApproxThreeSemiSymmetric 0 I ↔ IsThreeSemiSymmetric I := by
  rw [isApproxThreeSemiSymmetric_def, isThreeSemiSymmetric_def]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  rw [abs_nonpos_iff, sub_eq_zero]

/-- Every exact $3$-semi-symmetric family is $\varepsilon_1$-approximately $3$-semi-symmetric
whenever $\varepsilon_1 \ge 0$. -/
theorem IsThreeSemiSymmetric.isApproxThreeSemiSymmetric {ε₁ : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) (hε₁ : 0 ≤ ε₁) :
    IsApproxThreeSemiSymmetric ε₁ I :=
  (isApproxThreeSemiSymmetric_zero_iff.mpr hI).mono hε₁

/-- Subtracting an exact $3$-semi-symmetric family preserves `IsApproxThreeSemiSymmetric ε₁`. -/
theorem IsApproxThreeSemiSymmetric.sub_of_isThreeSemiSymmetric {ε₁ : ℝ}
    {I J : ∀ n, (Fin n → ℝ) → ℝ} (hI : IsApproxThreeSemiSymmetric ε₁ I)
    (hJ : IsThreeSemiSymmetric J) :
    IsApproxThreeSemiSymmetric ε₁ (fun n p ↦ I n p - J n p) := by
  intro p hp
  have hJ_eq := hJ.eq_of_mem_openProbSimplex hp
  have hdiff :
      (I 3 p - J 3 p) - (I 3 (swapSecondThird p) - J 3 (swapSecondThird p)) =
        I 3 p - I 3 (swapSecondThird p) := by
    linarith
  rw [hdiff]
  exact hI hp

/-- Non-tautology witness: for every $\varepsilon_1 \in \mathbb{R}$, there exists a family failing
`IsApproxThreeSemiSymmetric ε₁`. -/
theorem exists_not_isApproxThreeSemiSymmetric (ε₁ : ℝ) :
    ∃ I : ∀ n, (Fin n → ℝ) → ℝ, ¬ IsApproxThreeSemiSymmetric ε₁ I := by
  let M : ℝ := 4 * (|ε₁| + 1)
  refine ⟨fun n p ↦ if h : 1 < n then M * p ⟨1, h⟩ else 0, fun hsym ↦ ?_⟩
  have htri : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ openTriangle := by
    rw [mem_openTriangle_iff]; norm_num
  have hp : ![(1 : ℝ) - 1 / 2 - 1 / 4, 1 / 4, 1 / 2] ∈ openProbSimplex 3 :=
    vecCons_mem_openProbSimplex_three_iff.mpr htri
  have h := hsym hp
  simp only [show (1 : ℕ) < 3 by decide, ↓reduceDIte] at h
  change |M * (1 / 4) - M * swapSecondThird ![(1 : ℝ) - 1 / 2 - 1 / 4, 1 / 4, 1 / 2] 1| ≤ ε₁ at h
  rw [swapSecondThird_one] at h
  change |M * (1 / 4) - M * (1 / 2)| ≤ ε₁ at h
  have habs : |M * (1 / 4) - M * (1 / 2)| = |ε₁| + 1 := by
    have hsub : M * (1 / 4) - M * (1 / 2) = -(|ε₁| + 1) := by dsimp [M]; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
  rw [habs] at h
  linarith [le_abs_self ε₁]

/-- Joint intended-domain non-vacuity witness: for every $\alpha \in \mathbb{R}$ and $\delta > 0$,
there exists a family $I_n$ satisfying both `IsApproxAlphaRecursive α (fun _ ↦ δ) I` and
`IsApproxThreeSemiSymmetric δ I` while failing both exact $\alpha$-recursivity and exact
$3$-semi-symmetry. -/
theorem exists_strict_approx_recursive_and_threeSemiSymmetric (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ I : ∀ n, (Fin n → ℝ) → ℝ,
      IsApproxAlphaRecursive α (fun _ ↦ δ) I ∧
      IsApproxThreeSemiSymmetric δ I ∧
      ¬ IsAlphaRecursive α I ∧
      ¬ IsThreeSemiSymmetric I := by
  let E : ∀ n, (Fin n → ℝ) → ℝ := fun n p ↦
    if h : n = 3 then (δ / 2) * p ⟨1, by omega⟩ else 0
  let I : ∀ n, (Fin n → ℝ) → ℝ := fun n p ↦ parametricEntropyModel α 2 1 n p + E n p
  have hE_rec : IsApproxAlphaRecursive α (fun _ ↦ δ) E := by
    intro m p hp
    have hmem := (mem_openProbSimplex_iff.mp hp).1
    have hE2 : E 2 (normalizeFirstTwo p) = 0 := rfl
    rw [hE2, mul_zero, sub_zero]
    match m with
    | 0 =>
      have hp1 : p 1 ∈ Set.Ioo (0 : ℝ) 1 := hmem 1
      have hE3 : E 3 p = (δ / 2) * p 1 := rfl
      have hEc : E 2 (contractFirstTwo p) = 0 := rfl
      rw [hE3, hEc, sub_zero, abs_of_pos (mul_pos (by linarith) hp1.1)]
      nlinarith [hp1.2]
    | 1 =>
      have hp2 : p 2 ∈ Set.Ioo (0 : ℝ) 1 := hmem 2
      have hE4 : E 4 p = 0 := rfl
      have hEc : E 3 (contractFirstTwo p) = (δ / 2) * p 2 := by
        change (δ / 2) * contractFirstTwo p (Fin.succ 0) = (δ / 2) * p 2
        rw [contractFirstTwo_succ]
        rfl
      rw [hE4, hEc, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hp2.1)]
      nlinarith [hp2.2]
    | k + 2 =>
      have hEn : E (k + 5) p = 0 := by simp [E]
      have hEc : E (k + 4) (contractFirstTwo p) = 0 := by simp [E]
      rw [hEn, hEc, sub_zero, abs_zero]
      exact hδ.le
  have hE_sym : IsApproxThreeSemiSymmetric δ E := by
    intro p hp
    have hp1 : p 1 ∈ Set.Ioo (0 : ℝ) 1 := (mem_openProbSimplex_iff.mp hp).1 1
    have hp2 : p 2 ∈ Set.Ioo (0 : ℝ) 1 := (mem_openProbSimplex_iff.mp hp).1 2
    have hdiff : E 3 p - E 3 (swapSecondThird p) = (δ / 2) * (p 1 - p 2) := by
      change (δ / 2) * p 1 - (δ / 2) * swapSecondThird p 1 = (δ / 2) * (p 1 - p 2)
      rw [swapSecondThird_one]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < δ / 2)]
    have habs_sub : |p 1 - p 2| ≤ 1 := abs_le.mpr ⟨by linarith [hp1.1, hp2.2],
      by linarith [hp1.2, hp2.1]⟩
    nlinarith
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · have hEq : I = fun n p ↦ E n p - parametricEntropyModel α (-2) (-1) n p := by
      ext n p
      simp only [I, parametricEntropyModel_apply]
      ring
    rw [hEq]
    exact hE_rec.sub_of_isAlphaRecursive (isAlphaRecursive_parametricEntropyModel α (-2) (-1))
  · have hEq : I = fun n p ↦ E n p - parametricEntropyModel α (-2) (-1) n p := by
      ext n p
      simp only [I, parametricEntropyModel_apply]
      ring
    rw [hEq]
    exact hE_sym.sub_of_isThreeSemiSymmetric
      (isThreeSemiSymmetric_parametricEntropyModel α (-2) (-1))
  · intro hrec
    have hE_exact : IsAlphaRecursive α E := by
      have hsub := hrec.sub (isAlphaRecursive_parametricEntropyModel α 2 1)
      simpa only [I, add_sub_cancel_left] using hsub
    have hp : (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) ∈ openProbSimplex 3 :=
      uniform_mem_openProbSimplex (by decide)
    have heq := hE_exact 0 hp
    have hE3 : E 3 (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) = (δ / 2) * (3 : ℝ)⁻¹ := rfl
    have hEc : E 2 (contractFirstTwo (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹)) = 0 := rfl
    have hEn : E 2 (normalizeFirstTwo (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹)) = 0 := rfl
    rw [hE3, hEc, hEn, mul_zero, add_zero] at heq
    linarith
  · intro hsym
    have hE_exact : IsThreeSemiSymmetric E := by
      have hsub := hsym.sub (isThreeSemiSymmetric_parametricEntropyModel α 2 1)
      simpa only [I, add_sub_cancel_left] using hsub
    have htri : ((1 : ℝ) / 2, (1 : ℝ) / 4) ∈ openTriangle := by
      rw [mem_openTriangle_iff]; norm_num
    have hp : ![(1 : ℝ) - 1 / 2 - 1 / 4, 1 / 4, 1 / 2] ∈ openProbSimplex 3 :=
      vecCons_mem_openProbSimplex_three_iff.mpr htri
    have heq := hE_exact hp
    change (δ / 2) * (1 / 4) =
      (δ / 2) * swapSecondThird ![(1 : ℝ) - 1 / 2 - 1 / 4, 1 / 4, 1 / 2] 1 at heq
    rw [swapSecondThird_one] at heq
    change (δ / 2) * (1 / 4) = (δ / 2) * (1 / 2) at heq
    linarith

end ApproxRecursivityAndSemiSymmetry

section ZeroDegreeEntropyModel

/-- At degree $\alpha = 0$, the Havrda–Charvát–Daróczy entropy simplifies identically to
$H^0_n(p) = n - 1$ for every $n \in \mathbb{N}$ and $p : \mathrm{Fin}\; n \to \mathbb{R}$. -/
theorem degreeAlphaEntropy_zero (n : ℕ) (p : Fin n → ℝ) :
    degreeAlphaEntropy 0 n p = (n : ℝ) - 1 := by
  rw [degreeAlphaEntropy_of_ne_one zero_ne_one]
  simp only [sub_zero, Real.rpow_one, Real.rpow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The degree-$0$ recursive, $3$-semi-symmetric entropy model
$J_n(p) = c H^0_n(p) + l(p_0)$ for $n \ge 1$ (and $0$ for $n = 0$). -/
@[expose] def zeroDegreeEntropyModel (c : ℝ) (l : ℝ → ℝ) : ∀ n, (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | m + 1, p => c * degreeAlphaEntropy 0 (m + 1) p + l (p 0)

/-- Definitional unfolding of `zeroDegreeEntropyModel`. -/
lemma zeroDegreeEntropyModel_def (c : ℝ) (l : ℝ → ℝ) :
    ∀ n (p : Fin n → ℝ),
      zeroDegreeEntropyModel c l n p =
        match n, p with
        | 0, _ => 0
        | m + 1, p => c * degreeAlphaEntropy 0 (m + 1) p + l (p 0)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Value of `zeroDegreeEntropyModel` in dimension `0`. -/
@[simp, grind =]
lemma zeroDegreeEntropyModel_zero (c : ℝ) (l : ℝ → ℝ) (p : Fin 0 → ℝ) :
    zeroDegreeEntropyModel c l 0 p = 0 :=
  rfl

/-- Value of `zeroDegreeEntropyModel` in positive dimension `m + 1`. -/
@[simp, grind =]
lemma zeroDegreeEntropyModel_succ (c : ℝ) (l : ℝ → ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ) :
    zeroDegreeEntropyModel c l (m + 1) p = c * degreeAlphaEntropy 0 (m + 1) p + l (p 0) :=
  rfl

/-- Binary evaluation of `zeroDegreeEntropyModel` on `![1 - x, x]`:
$c H^0_2(1 - x, x) + l(1 - x) = l(1 - x) + c$. -/
theorem zeroDegreeEntropyModel_two_vecCons_one_sub (c : ℝ) (l : ℝ → ℝ) (x : ℝ) :
    zeroDegreeEntropyModel c l 2 ![1 - x, x] = l (1 - x) + c := by
  rw [zeroDegreeEntropyModel_succ, degreeAlphaEntropy_zero]
  simp only [Matrix.cons_val_zero]
  norm_num
  ring

/-- For every logarithmic function $l$ on $(0, 1)$ and constant $c \in \mathbb{R}$,
`zeroDegreeEntropyModel c l` is $0$-recursive on the open probability simplices. -/
theorem isAlphaRecursive_zeroDegreeEntropyModel {l : ℝ → ℝ} (hl : IsLogarithmicOnIoo l) (c : ℝ) :
    IsAlphaRecursive 0 (zeroDegreeEntropyModel c l) := by
  intro m p hp
  have hent := (isAlphaRecursive_degreeAlphaEntropy 0).eq_of_mem_openProbSimplex hp
  have hc_mem : p 0 + p 1 ∈ Set.Ioo (0 : ℝ) 1 :=
    (mem_openProbSimplex_iff.mp (contractFirstTwo_mem_openProbSimplex hp)).1 0
  have hn_mem : p 0 / (p 0 + p 1) ∈ Set.Ioo (0 : ℝ) 1 :=
    (mem_openProbSimplex_iff.mp (normalizeFirstTwo_mem_openProbSimplex hp)).1 0
  have hmul_eq : (p 0 + p 1) * (p 0 / (p 0 + p 1)) = p 0 :=
    mul_div_cancel₀ (p 0) hc_mem.1.ne'
  have hlog : l (p 0) = l (p 0 + p 1) + l (p 0 / (p 0 + p 1)) := by
    calc
      l (p 0) = l ((p 0 + p 1) * (p 0 / (p 0 + p 1))) := by rw [hmul_eq]
      _ = l (p 0 + p 1) + l (p 0 / (p 0 + p 1)) := hl.map_mul hc_mem hn_mem
  rw [zeroDegreeEntropyModel_succ, zeroDegreeEntropyModel_succ, zeroDegreeEntropyModel_succ,
    contractFirstTwo_zero, normalizeFirstTwo_zero, Real.rpow_zero]
  rw [Real.rpow_zero] at hent
  linear_combination c * hent + hlog

/-- For every constant $c \in \mathbb{R}$ and function $l : \mathbb{R} \to \mathbb{R}$,
`zeroDegreeEntropyModel c l` is $3$-semi-symmetric on $\Gamma^\circ_3$. -/
theorem isThreeSemiSymmetric_zeroDegreeEntropyModel (c : ℝ) (l : ℝ → ℝ) :
    IsThreeSemiSymmetric (zeroDegreeEntropyModel c l) := by
  intro p hp
  rw [zeroDegreeEntropyModel_succ, zeroDegreeEntropyModel_succ,
    (isThreeSemiSymmetric_degreeAlphaEntropy 0).eq_of_mem_openProbSimplex hp, swapSecondThird_zero]

end ZeroDegreeEntropyModel

section BinaryTraceReduction

/-- If $(I_n)$ is $\varepsilon$-approximately $\alpha$-recursive and $\varepsilon_1$-approximately
$3$-semi-symmetric on the open probability simplices, then its binary trace
$x \mapsto I_2(1 - x, x)$ is a $(2 \varepsilon_2 + \varepsilon_1)$-approximate solution of the
parametric fundamental equation of information of degree $\alpha$ on the open triangle $D_2$. -/
theorem isApproxParametricInfoSolution_of_approx_recursive {α : ℝ} {ε : ℕ → ℝ}
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hrec : IsApproxAlphaRecursive α ε I)
    (hsym : IsApproxThreeSemiSymmetric (ε 1) I) :
    IsApproxParametricInfoSolution α (2 * ε 2 + ε 1) (fun x ↦ I 2 ![1 - x, x]) := by
  intro x y hxy
  have hyx : (y, x) ∈ openTriangle := swap_mem_openTriangle_of_mem_openTriangle hxy
  have hp : ![1 - x - y, y, x] ∈ openProbSimplex 3 :=
    vecCons_mem_openProbSimplex_three_iff.mpr hxy
  have hp' : ![1 - y - x, x, y] ∈ openProbSimplex 3 :=
    vecCons_mem_openProbSimplex_three_iff.mpr hyx
  have h1 := hrec 0 hp
  have h2 := hrec 0 hp'
  rw [contractFirstTwo_vecCons_three,
    normalizeFirstTwo_vecCons_three (one_sub_fst_ne_zero_of_mem_openTriangle hxy)] at h1
  rw [contractFirstTwo_vecCons_three,
    normalizeFirstTwo_vecCons_three (one_sub_snd_ne_zero_of_mem_openTriangle hxy)] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel] at h1 h2
  have hswap : swapSecondThird ![1 - x - y, y, x] = ![1 - y - x, x, y] := by
    ext i
    fin_cases i
    · rw [Fin.zero_eta, swapSecondThird_zero]
      simp only [Matrix.cons_val_zero]
      ring
    · rfl
    · rfl
  have h3 := hsym hp
  rw [hswap] at h3
  dsimp only
  set A := I 3 ![1 - x - y, y, x] - I 2 ![1 - x, x] -
    (1 - x) ^ α * I 2 ![1 - y / (1 - x), y / (1 - x)]
  set B := I 3 ![1 - y - x, x, y] - I 2 ![1 - y, y] -
    (1 - y) ^ α * I 2 ![1 - x / (1 - y), x / (1 - y)]
  set C := I 3 ![1 - x - y, y, x] - I 3 ![1 - y - x, x, y]
  have hident :
      I 2 ![1 - x, x] + (1 - x) ^ α * I 2 ![1 - y / (1 - x), y / (1 - x)] -
          I 2 ![1 - y, y] - (1 - y) ^ α * I 2 ![1 - x / (1 - y), x / (1 - y)] =
        -A + B + C := by
    dsimp [A, B, C]
    ring
  rw [hident]
  have htri1 := abs_add_le (-A + B) C
  have htri2 := abs_add_le (-A) B
  rw [abs_neg] at htri2
  linarith

end BinaryTraceReduction

section SystemStability

private lemma eq_vecCons_one_sub_of_mem_openProbSimplex_two {p : Fin 2 → ℝ}
    (hp : p ∈ openProbSimplex 2) :
    p = ![1 - p 1, p 1] := by
  have hsum : p 0 + p 1 = 1 := by
    have h := (mem_openProbSimplex_iff.mp hp).2
    rwa [Fin.sum_univ_two] at h
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    linarith
  · rfl

private lemma sum_Icc_two_succ_eq (f : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 2 (m + 1), f k) + f (m + 2) = ∑ k ∈ Finset.Icc 2 (m + 2), f k :=
  (Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2) f).symm

private lemma add_sum_Icc_two_succ_eq (g : ℕ → ℝ) (m : ℕ) :
    g 2 + ∑ k ∈ Finset.Icc 2 (m + 1), g (k + 1) = ∑ k ∈ Finset.Icc 2 (m + 2), g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← sum_Icc_two_succ_eq (fun k ↦ g (k + 1)) m, ← add_assoc, ih, sum_Icc_two_succ_eq g (m + 1)]

private lemma sum_filter_lt_two_eq_add_first_two {m : ℕ} (p : Fin (m + 2) → ℝ) :
    (∑ i : Fin (m + 2) with Fin.val i < 2, p i) = p 0 + p 1 := by
  rw [Finset.sum_filter, sum_fin_succ_succ]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_succ, show (0 : ℕ) < 2 by omega,
    show (1 : ℕ) < 2 by omega, ↓reduceIte]
  have htail : ∑ i : Fin m, (if (i : ℕ) + 1 + 1 < 2 then p i.succ.succ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [show ¬ ((i : ℕ) + 1 + 1 < 2) by omega]
  rw [htail, add_zero]

private lemma sum_contractFirstTwo_filter_lt_eq {m k : ℕ} (hk : 1 ≤ k) (p : Fin (m + 3) → ℝ) :
    (∑ i : Fin (m + 2) with Fin.val i < k, contractFirstTwo p i) =
      ∑ i : Fin (m + 3) with Fin.val i < k + 1, p i := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, sum_fin_succ_succ]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_succ, contractFirstTwo_zero, contractFirstTwo_succ,
    show (0 : ℕ) < k by omega, show (0 : ℕ) < k + 1 by omega, show (1 : ℕ) < k + 1 by omega,
    ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : ((j : ℕ) + 1 < k) ↔ ((j : ℕ) + 1 + 1 < k + 1) := by omega
  simp only [hiff]

/-- Sharp negative-parameter system stability bound: for $\alpha < 0$, any sequence
$\varepsilon_k \ge 0$ ($k \ge 1$), and any sequence $(I_n)$ satisfying
`IsApproxAlphaRecursive α ε I` and `IsApproxThreeSemiSymmetric (ε 1) I`, there exist
$c, d \in \mathbb{R}$ such that for all $n \ge 2$ and $p \in \Gamma^\circ_n$,
$$|I_n(p) - (c H^\alpha_n(p) + d(p_0^\alpha - 1))|
  \le \sum_{k=2}^{n-1} \varepsilon_k + 15(2\varepsilon_2 + \varepsilon_1)
    \left(1 + \sum_{k=2}^{n-1} \left(\sum_{i < k} p_i\right)^\alpha\right).$$ -/
theorem exists_parametricEntropyModel_abs_sub_le_sharp_of_neg {α : ℝ} (hα : α < 0)
    {ε : ℕ → ℝ} (hε : ∀ k, 1 ≤ k → 0 ≤ ε k) {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hrec : IsApproxAlphaRecursive α ε I) (hsym : IsApproxThreeSemiSymmetric (ε 1) I) :
    ∃ c d : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
      |I n p - parametricEntropyModel α c d n p| ≤
        (∑ k ∈ Finset.Icc 2 (n - 1), ε k) +
          15 * (2 * ε 2 + ε 1) *
            (1 + ∑ k ∈ Finset.Icc 2 (n - 1), (∑ i : Fin n with Fin.val i < k, p i) ^ α) := by
  have hε1 : 0 ≤ ε 1 := hε 1 le_rfl
  have hε2 : 0 ≤ ε 2 := hε 2 (by omega)
  have hε21 : 0 ≤ 2 * ε 2 + ε 1 := by linarith
  have hf := isApproxParametricInfoSolution_of_approx_recursive hrec hsym
  obtain ⟨a, b, hab⟩ := exists_parametricInfoModel_abs_sub_le_of_neg hα hε21 hf
  let c : ℝ := (2 ^ (1 - α) - 1) * a
  let d : ℝ := b - a
  have hα1 : α ≠ 1 := by linarith
  have hbase : ∀ ⦃q : Fin 2 → ℝ⦄, q ∈ openProbSimplex 2 →
      |I 2 q - parametricEntropyModel α c d 2 q| ≤ 15 * (2 * ε 2 + ε 1) := by
    intro q hq
    have hq1 : q 1 ∈ Set.Ioo (0 : ℝ) 1 := (mem_openProbSimplex_iff.mp hq).1 1
    have hq_eq := eq_vecCons_one_sub_of_mem_openProbSimplex_two hq
    have hJ2 : parametricEntropyModel α c d 2 ![1 - q 1, q 1] =
        a * q 1 ^ α + b * (1 - q 1) ^ α - b := by
      dsimp only [c, d]
      rw [parametricEntropyModel_two_vecCons_one_sub hα1, parametricInfoModel_apply]
    rw [hq_eq, hJ2]
    exact hab (q 1) hq1
  have hD_rec : IsApproxAlphaRecursive α ε (fun n p ↦ I n p - parametricEntropyModel α c d n p) :=
    hrec.sub_of_isAlphaRecursive (isAlphaRecursive_parametricEntropyModel α c d)
  refine ⟨c, d, ?_⟩
  have hind : ∀ (m : ℕ) ⦃p : Fin (m + 2) → ℝ⦄, p ∈ openProbSimplex (m + 2) →
      |I (m + 2) p - parametricEntropyModel α c d (m + 2) p| ≤
        (∑ k ∈ Finset.Icc 2 (m + 1), ε k) +
          15 * (2 * ε 2 + ε 1) *
            (1 + ∑ k ∈ Finset.Icc 2 (m + 1), (∑ i : Fin (m + 2) with Fin.val i < k, p i) ^ α) := by
    intro m
    induction m with
    | zero =>
      intro p hp
      simpa using hbase hp
    | succ m ih =>
      intro p hp
      have hstep := hD_rec m hp
      have hp01_pos : 0 < p 0 + p 1 := add_first_two_pos_of_mem_openProbSimplex hp
      have hp01_pow_nn : 0 ≤ (p 0 + p 1) ^ α := Real.rpow_nonneg hp01_pos.le α
      have hih := ih (contractFirstTwo_mem_openProbSimplex hp)
      have hn2 := hbase (normalizeFirstTwo_mem_openProbSimplex hp)
      set X := I (m + 3) p - parametricEntropyModel α c d (m + 3) p
      set Y := I (m + 2) (contractFirstTwo p) -
        parametricEntropyModel α c d (m + 2) (contractFirstTwo p)
      set Z := I 2 (normalizeFirstTwo p) - parametricEntropyModel α c d 2 (normalizeFirstTwo p)
      have htri : |X| ≤ |X - Y - (p 0 + p 1) ^ α * Z| + |Y| + (p 0 + p 1) ^ α * |Z| := by
        have ht1 := abs_add_le ((X - Y - (p 0 + p 1) ^ α * Z) + Y) ((p 0 + p 1) ^ α * Z)
        have ht2 := abs_add_le (X - Y - (p 0 + p 1) ^ α * Z) Y
        rw [show (X - Y - (p 0 + p 1) ^ α * Z) + Y + (p 0 + p 1) ^ α * Z = X by ring,
          abs_mul, abs_of_nonneg hp01_pow_nn] at ht1
        linarith
      have hZ_mul : (p 0 + p 1) ^ α * |Z| ≤ 15 * (2 * ε 2 + ε 1) * (p 0 + p 1) ^ α := by
        have hmul := mul_le_mul_of_nonneg_left hn2 hp01_pow_nn
        linarith
      have hsum_shift :
          (p 0 + p 1) ^ α +
              ∑ k ∈ Finset.Icc 2 (m + 1),
                (∑ i : Fin (m + 2) with Fin.val i < k, contractFirstTwo p i) ^ α =
            ∑ k ∈ Finset.Icc 2 (m + 2), (∑ i : Fin (m + 3) with Fin.val i < k, p i) ^ α := by
        have hcongr :
            ∑ k ∈ Finset.Icc 2 (m + 1),
                (∑ i : Fin (m + 2) with Fin.val i < k, contractFirstTwo p i) ^ α =
              ∑ k ∈ Finset.Icc 2 (m + 1),
                (∑ i : Fin (m + 3) with Fin.val i < k + 1, p i) ^ α := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := by
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            omega
          rw [sum_contractFirstTwo_filter_lt_eq hk1]
        have hfirst : (p 0 + p 1) ^ α = (∑ i : Fin (m + 3) with Fin.val i < 2, p i) ^ α := by
          rw [sum_filter_lt_two_eq_add_first_two]
        rw [hcongr, hfirst]
        exact add_sum_Icc_two_succ_eq (fun k ↦ (∑ i : Fin (m + 3) with Fin.val i < k, p i) ^ α) m
      have hε_shift := sum_Icc_two_succ_eq ε m
      calc
        |X| ≤ ε (m + 2) +
            ((∑ k ∈ Finset.Icc 2 (m + 1), ε k) +
              15 * (2 * ε 2 + ε 1) *
                (1 + ∑ k ∈ Finset.Icc 2 (m + 1),
                  (∑ i : Fin (m + 2) with Fin.val i < k, contractFirstTwo p i) ^ α)) +
            15 * (2 * ε 2 + ε 1) * (p 0 + p 1) ^ α := by linarith
        _ = ((∑ k ∈ Finset.Icc 2 (m + 1), ε k) + ε (m + 2)) +
            15 * (2 * ε 2 + ε 1) *
              (1 + ((p 0 + p 1) ^ α +
                ∑ k ∈ Finset.Icc 2 (m + 1),
                  (∑ i : Fin (m + 2) with Fin.val i < k, contractFirstTwo p i) ^ α)) := by ring
        _ = (∑ k ∈ Finset.Icc 2 (m + 2), ε k) +
            15 * (2 * ε 2 + ε 1) *
              (1 + ∑ k ∈ Finset.Icc 2 (m + 2),
                (∑ i : Fin (m + 3) with Fin.val i < k, p i) ^ α) := by
          rw [hε_shift, hsum_shift]
  intro n hn p hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega]
  exact hind m hp

/-- Negative-parameter system stability with coordinate-power upper bound: for $\alpha < 0$, any
sequence $\varepsilon_k \ge 0$ ($k \ge 1$), and any sequence $(I_n)$ satisfying
`IsApproxAlphaRecursive α ε I` and `IsApproxThreeSemiSymmetric (ε 1) I`, there exist
$c, d \in \mathbb{R}$ such that for all $n \ge 2$ and $p \in \Gamma^\circ_n$,
$$|I_n(p) - (c H^\alpha_n(p) + d(p_0^\alpha - 1))|
  \le \sum_{k=2}^{n-1} \varepsilon_k + 15(2\varepsilon_2 + \varepsilon_1)
    \left(1 + \sum_{k=2}^{n-1} \left(\sum_{i < k} p_i^\alpha\right)\right).$$ -/
theorem exists_parametricEntropyModel_abs_sub_le_of_neg {α : ℝ} (hα : α < 0)
    {ε : ℕ → ℝ} (hε : ∀ k, 1 ≤ k → 0 ≤ ε k) {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hrec : IsApproxAlphaRecursive α ε I) (hsym : IsApproxThreeSemiSymmetric (ε 1) I) :
    ∃ c d : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
      |I n p - parametricEntropyModel α c d n p| ≤
        (∑ k ∈ Finset.Icc 2 (n - 1), ε k) +
          15 * (2 * ε 2 + ε 1) *
            (1 + ∑ k ∈ Finset.Icc 2 (n - 1), ∑ i : Fin n with Fin.val i < k, p i ^ α) := by
  obtain ⟨c, d, hsharp⟩ := exists_parametricEntropyModel_abs_sub_le_sharp_of_neg hα hε hrec hsym
  have hε1 : 0 ≤ ε 1 := hε 1 le_rfl
  have hε2 : 0 ≤ ε 2 := hε 2 (by omega)
  have hcoef_nn : 0 ≤ 15 * (2 * ε 2 + ε 1) := by linarith
  refine ⟨c, d, fun n hn p hp ↦ (hsharp hn hp).trans ?_⟩
  have hp_pos : ∀ i : Fin n, 0 < p i := ((mem_openProbSimplex_iff_pos_and_sum_eq_one hn).mp hp).1
  have hsum_le :
      ∑ k ∈ Finset.Icc 2 (n - 1), (∑ i : Fin n with Fin.val i < k, p i) ^ α ≤
        ∑ k ∈ Finset.Icc 2 (n - 1), ∑ i : Fin n with Fin.val i < k, p i ^ α := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    let i₀ : Fin n := ⟨0, by omega⟩
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ Fin.val i < k) := by
      simp [i₀, show (0 : ℕ) < k by omega]
    have hp0_le : p i₀ ≤ ∑ i : Fin n with Fin.val i < k, p i :=
      Finset.single_le_sum (fun i _ ↦ (hp_pos i).le) hi₀_mem
    have hpow_le : (∑ i : Fin n with Fin.val i < k, p i) ^ α ≤ p i₀ ^ α :=
      Real.rpow_le_rpow_of_nonpos (hp_pos i₀) hp0_le hα.le
    have hp0_pow_le : p i₀ ^ α ≤ ∑ i : Fin n with Fin.val i < k, p i ^ α :=
      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hp_pos i).le α) hi₀_mem
    exact hpow_le.trans hp0_pow_le
  have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hsum_le 1) hcoef_nn
  linarith

/-- Zero-parameter system stability: for any sequence $\varepsilon_k \ge 0$ ($k \ge 1$) and any
sequence $(I_n)$ satisfying `IsApproxAlphaRecursive 0 ε I` and
`IsApproxThreeSemiSymmetric (ε 1) I`, there exist a logarithmic function $l$ on $(0, 1)$ and a
constant $c \in \mathbb{R}$ such that for all $n \ge 2$ and $p \in \Gamma^\circ_n$,
$$|I_n(p) - (c H^0_n(p) + l(p_0))|
  \le \sum_{k=2}^{n-1} \varepsilon_k + 63(n - 1)(2\varepsilon_2 + \varepsilon_1).$$ -/
theorem exists_zeroDegreeEntropyModel_abs_sub_le {ε : ℕ → ℝ} (hε : ∀ k, 1 ≤ k → 0 ≤ ε k)
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hrec : IsApproxAlphaRecursive 0 ε I)
    (hsym : IsApproxThreeSemiSymmetric (ε 1) I) :
    ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        |I n p - zeroDegreeEntropyModel c l n p| ≤
          (∑ k ∈ Finset.Icc 2 (n - 1), ε k) + 63 * ((n : ℝ) - 1) * (2 * ε 2 + ε 1) := by
  have hε1 : 0 ≤ ε 1 := hε 1 le_rfl
  have hε2 : 0 ≤ ε 2 := hε 2 (by omega)
  have hε21 : 0 ≤ 2 * ε 2 + ε 1 := by linarith
  have hf := isApproxParametricInfoSolution_of_approx_recursive hrec hsym
  obtain ⟨l, c, hl, hlc⟩ := exists_isLogarithmicOnIoo_abs_sub_le_of_zero hε21 hf
  have hbase : ∀ ⦃q : Fin 2 → ℝ⦄, q ∈ openProbSimplex 2 →
      |I 2 q - zeroDegreeEntropyModel c l 2 q| ≤ 63 * (2 * ε 2 + ε 1) := by
    intro q hq
    have hq1 : q 1 ∈ Set.Ioo (0 : ℝ) 1 := (mem_openProbSimplex_iff.mp hq).1 1
    rw [eq_vecCons_one_sub_of_mem_openProbSimplex_two hq,
      zeroDegreeEntropyModel_two_vecCons_one_sub]
    exact hlc (q 1) hq1
  have hD_rec : IsApproxAlphaRecursive 0 ε (fun n p ↦ I n p - zeroDegreeEntropyModel c l n p) :=
    hrec.sub_of_isAlphaRecursive (isAlphaRecursive_zeroDegreeEntropyModel hl c)
  refine ⟨l, c, hl, ?_⟩
  have hind : ∀ (m : ℕ) ⦃p : Fin (m + 2) → ℝ⦄, p ∈ openProbSimplex (m + 2) →
      |I (m + 2) p - zeroDegreeEntropyModel c l (m + 2) p| ≤
        (∑ k ∈ Finset.Icc 2 (m + 1), ε k) +
          63 * (((m + 2 : ℕ) : ℝ) - 1) * (2 * ε 2 + ε 1) := by
    intro m
    induction m with
    | zero =>
      intro p hp
      have hrhs :
          (∑ k ∈ Finset.Icc 2 (0 + 1), ε k) +
              63 * (((0 + 2 : ℕ) : ℝ) - 1) * (2 * ε 2 + ε 1) =
            63 * (2 * ε 2 + ε 1) := by
        norm_num
      rw [hrhs]
      exact hbase hp
    | succ m ih =>
      intro p hp
      have hstep := hD_rec m hp
      rw [Real.rpow_zero, one_mul] at hstep
      have hih := ih (contractFirstTwo_mem_openProbSimplex hp)
      have hn2 := hbase (normalizeFirstTwo_mem_openProbSimplex hp)
      set X := I (m + 3) p - zeroDegreeEntropyModel c l (m + 3) p
      set Y := I (m + 2) (contractFirstTwo p) -
        zeroDegreeEntropyModel c l (m + 2) (contractFirstTwo p)
      set Z := I 2 (normalizeFirstTwo p) - zeroDegreeEntropyModel c l 2 (normalizeFirstTwo p)
      have htri : |X| ≤ |X - Y - Z| + |Y| + |Z| := by
        have ht1 := abs_add_le ((X - Y - Z) + Y) Z
        have ht2 := abs_add_le (X - Y - Z) Y
        rw [show (X - Y - Z) + Y + Z = X by ring] at ht1
        linarith
      have hε_shift := sum_Icc_two_succ_eq ε m
      have hcast : (((m + 3 : ℕ) : ℝ) - 1) = (((m + 2 : ℕ) : ℝ) - 1) + 1 := by
        push_cast
        ring
      calc
        |X| ≤ ε (m + 2) +
            ((∑ k ∈ Finset.Icc 2 (m + 1), ε k) +
              63 * (((m + 2 : ℕ) : ℝ) - 1) * (2 * ε 2 + ε 1)) +
            63 * (2 * ε 2 + ε 1) := by linarith
        _ = ((∑ k ∈ Finset.Icc 2 (m + 1), ε k) + ε (m + 2)) +
            63 * ((((m + 2 : ℕ) : ℝ) - 1) + 1) * (2 * ε 2 + ε 1) := by ring
        _ = (∑ k ∈ Finset.Icc 2 (m + 2), ε k) +
            63 * (((m + 3 : ℕ) : ℝ) - 1) * (2 * ε 2 + ε 1) := by
          rw [hε_shift, ← hcast]
  intro n hn p hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega]
  exact hind m hp

/-- Unified system stability classification for nonpositive parameters $\alpha \le 0$: if
$\varepsilon_k \ge 0$ for all $k \ge 1$ and $(I_n)$ satisfies `IsApproxAlphaRecursive α ε I` and
`IsApproxThreeSemiSymmetric (ε 1) I`, then either $\alpha < 0$ and $(I_n)$ is approximated on
$\Gamma^\circ_n$ ($n \ge 2$) by `parametricEntropyModel α c d` within the coordinate-power bound,
or $\alpha = 0$ and $(I_n)$ is approximated on $\Gamma^\circ_n$ ($n \ge 2$) by
`zeroDegreeEntropyModel c l` for a logarithmic function $l$ on $(0, 1)$. -/
theorem exists_approx_recursiveEntropy_of_nonpos {α : ℝ} (hα : α ≤ 0) {ε : ℕ → ℝ}
    (hε : ∀ k, 1 ≤ k → 0 ≤ ε k) {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hrec : IsApproxAlphaRecursive α ε I) (hsym : IsApproxThreeSemiSymmetric (ε 1) I) :
    (α < 0 ∧ ∃ c d : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
      |I n p - parametricEntropyModel α c d n p| ≤
        (∑ k ∈ Finset.Icc 2 (n - 1), ε k) +
          15 * (2 * ε 2 + ε 1) *
            (1 + ∑ k ∈ Finset.Icc 2 (n - 1), ∑ i : Fin n with Fin.val i < k, p i ^ α)) ∨
    (α = 0 ∧ ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        |I n p - zeroDegreeEntropyModel c l n p| ≤
          (∑ k ∈ Finset.Icc 2 (n - 1), ε k) + 63 * ((n : ℝ) - 1) * (2 * ε 2 + ε 1)) := by
  rcases hα.lt_or_eq with hneg | rfl
  · exact Or.inl ⟨hneg, exists_parametricEntropyModel_abs_sub_le_of_neg hneg hε hrec hsym⟩
  · exact Or.inr ⟨rfl, exists_zeroDegreeEntropyModel_abs_sub_le hε hrec hsym⟩

/-- Hyers–Ulam stability of approximately $\alpha$-recursive, approximately $3$-semi-symmetric
information measures on the open probability simplices $\Gamma^\circ_n$ for all nonpositive
parameters $\alpha \le 0$ and nonnegative error sequences $(\varepsilon_k)_{k \ge 1}$: if
$$|I_{m + 3}(p) - I_{m + 2}(\mathrm{contractFirstTwo}\; p)
  - (p_0 + p_1)^\alpha I_2(\mathrm{normalizeFirstTwo}\; p)| \le \varepsilon_{m + 2}$$
for all $m \in \mathbb{N}$ and $p \in \Gamma^\circ_{m + 3}$, and
$$|I_3(p) - I_3(\mathrm{swapSecondThird}\; p)| \le \varepsilon_1$$
for all $p \in \Gamma^\circ_3$, then:
- when $\alpha < 0$, there exist $c, d \in \mathbb{R}$ satisfying the coordinate-power stability
  bound on $\Gamma^\circ_n$ for all $n \ge 2$;
- when $\alpha = 0$, there exist a logarithmic function $l$ on $(0, 1)$ and $c \in \mathbb{R}$
  satisfying the linear stability bound on $\Gamma^\circ_n$ for all $n \ge 2$. -/
theorem stability_recursiveEntropy_openProbSimplex {α : ℝ} (hα : α ≤ 0) {ε : ℕ → ℝ}
    (hε : ∀ k, 1 ≤ k → 0 ≤ ε k) {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hrec : ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄, p ∈ openProbSimplex (m + 3) →
      |I (m + 3) p - I (m + 2) (contractFirstTwo p) -
        (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p)| ≤ ε (m + 2))
    (hsym : ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 →
      |I 3 p - I 3 (swapSecondThird p)| ≤ ε 1) :
    (α < 0 → ∃ c d : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
      |I n p - parametricEntropyModel α c d n p| ≤
        (∑ k ∈ Finset.Icc 2 (n - 1), ε k) +
          15 * (2 * ε 2 + ε 1) *
            (1 + ∑ k ∈ Finset.Icc 2 (n - 1), ∑ i : Fin n with Fin.val i < k, p i ^ α)) ∧
    (α = 0 → ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        |I n p - zeroDegreeEntropyModel c l n p| ≤
          (∑ k ∈ Finset.Icc 2 (n - 1), ε k) + 63 * ((n : ℝ) - 1) * (2 * ε 2 + ε 1)) := by
  rcases exists_approx_recursiveEntropy_of_nonpos hα hε
      ((isApproxAlphaRecursive_def α ε I).mpr hrec)
      ((isApproxThreeSemiSymmetric_def (ε 1) I).mpr hsym) with
    ⟨hneg, c, d, hcd⟩ | ⟨rfl, l, c, hl, hlc⟩
  · exact ⟨fun _ ↦ ⟨c, d, hcd⟩, fun h0 ↦ absurd h0 hneg.ne⟩
  · exact ⟨fun hlt ↦ absurd rfl hlt.ne, fun _ ↦ ⟨l, c, hl, hlc⟩⟩

end SystemStability

section ExactCharacterization

/-- Every $0$-recursive, $3$-semi-symmetric family $I_n$ agrees on $\Gamma^\circ_n$ ($n \ge 2$)
with `zeroDegreeEntropyModel c l` for some logarithmic function $l$ on $(0, 1)$ and constant
$c \in \mathbb{R}$, obtained by specializing zero-parameter stability to $\varepsilon_k = 0$. -/
theorem exists_eq_zeroDegreeEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric
    {I : ∀ n, (Fin n → ℝ) → ℝ} (hrec : IsAlphaRecursive 0 I) (hsym : IsThreeSemiSymmetric I) :
    ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        I n p = zeroDegreeEntropyModel c l n p := by
  obtain ⟨l, c, hl, hbound⟩ := exists_zeroDegreeEntropyModel_abs_sub_le (ε := fun _ ↦ 0)
    (fun _ _ ↦ le_rfl) (isApproxAlphaRecursive_zero_iff.mpr hrec)
    (isApproxThreeSemiSymmetric_zero_iff.mpr hsym)
  refine ⟨l, c, hl, fun n hn p hp ↦ ?_⟩
  have h0 := hbound hn hp
  simp only [Finset.sum_const_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at h0
  exact h0

/-- Complete characterization of $0$-recursive, $3$-semi-symmetric information measures on
$\Gamma^\circ_n$ ($n \ge 2$). -/
theorem isAlphaRecursive_and_isThreeSemiSymmetric_zero_iff_exists_eq
    {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsAlphaRecursive 0 I ∧ IsThreeSemiSymmetric I ↔
      ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
          I n p = zeroDegreeEntropyModel c l n p := by
  constructor
  · rintro ⟨hrec, hsym⟩
    exact exists_eq_zeroDegreeEntropyModel_of_isAlphaRecursive_and_isThreeSemiSymmetric hrec hsym
  · rintro ⟨l, c, hl, hI⟩
    exact ⟨(isAlphaRecursive_congr hI).mpr (isAlphaRecursive_zeroDegreeEntropyModel hl c),
      (isThreeSemiSymmetric_congr (fun _ hp ↦ hI (by omega) hp)).mpr
        (isThreeSemiSymmetric_zeroDegreeEntropyModel c l)⟩

/-- Complete characterization of $\alpha$-recursive, $3$-semi-symmetric information measures on
$\Gamma^\circ_n$ ($n \ge 2$) for all nonpositive parameters $\alpha \le 0$, obtained by
specializing system stability to $\varepsilon_k = 0$. -/
theorem isAlphaRecursive_and_isThreeSemiSymmetric_iff_of_nonpos {α : ℝ} (hα : α ≤ 0)
    {I : ∀ n, (Fin n → ℝ) → ℝ} :
    IsAlphaRecursive α I ∧ IsThreeSemiSymmetric I ↔
      (α < 0 ∧ ∃ c d : ℝ, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
        I n p = parametricEntropyModel α c d n p) ∨
      (α = 0 ∧ ∃ (l : ℝ → ℝ) (c : ℝ), IsLogarithmicOnIoo l ∧
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n →
          I n p = zeroDegreeEntropyModel c l n p) := by
  constructor
  · rintro ⟨hrec, hsym⟩
    rcases exists_approx_recursiveEntropy_of_nonpos hα (ε := fun _ ↦ 0) (fun _ _ ↦ le_rfl)
        (isApproxAlphaRecursive_zero_iff.mpr hrec)
        (isApproxThreeSemiSymmetric_zero_iff.mpr hsym) with
      ⟨hneg, c, d, hcd⟩ | ⟨hzero, l, c, hl, hlc⟩
    · refine Or.inl ⟨hneg, c, d, fun n hn p hp ↦ ?_⟩
      have h0 := hcd hn hp
      simp only [Finset.sum_const_zero, mul_zero, zero_mul, add_zero, abs_nonpos_iff,
        sub_eq_zero] at h0
      exact h0
    · refine Or.inr ⟨hzero, l, c, hl, fun n hn p hp ↦ ?_⟩
      have h0 := hlc hn hp
      simp only [Finset.sum_const_zero, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at h0
      exact h0
  · rintro (⟨-, c, d, hI⟩ | ⟨rfl, l, c, hl, hI⟩)
    · exact ⟨(isAlphaRecursive_congr hI).mpr (isAlphaRecursive_parametricEntropyModel α c d),
        (isThreeSemiSymmetric_congr (fun _ hp ↦ hI (by omega) hp)).mpr
          (isThreeSemiSymmetric_parametricEntropyModel α c d)⟩
    · exact (isAlphaRecursive_and_isThreeSemiSymmetric_zero_iff_exists_eq).mpr ⟨l, c, hl, hI⟩

end ExactCharacterization

end Papers.arxiv_1307_0656

end
