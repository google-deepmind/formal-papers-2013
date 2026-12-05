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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Domains, Parametric Fundamental Equation of Information, and Degree-$\alpha$ Entropy

This module defines the geometric domains, exact equation predicates, model families, and
degree-$\alpha$ Havrda–Charvát–Daróczy entropy appearing in Eszter Gselmann and Gyula Maksa,
*Stability of the parametric fundamental equation of information for nonpositive parameters*
(`arXiv:1307.0656v1`, Sections 1 and 3):

- **Section 1 domains and Eq. (1.1)**: the open triangle `openTriangle` ($D^\circ$), the
  half-closed triangle `closedTriangle` ($D$), the exact solution predicates
  `IsParametricInfoSolution` and `IsClosedParametricInfoSolution`, and the model families
  `parametricInfoModel` and `closedParametricInfoModel` ($h_1$).
- **Section 3 probability simplices and Eq. (3.12)**: the open probability simplex
  `openProbSimplex` ($\Gamma^\circ_n$), the simplex operations `contractFirstTwo`,
  `normalizeFirstTwo`, and `swapSecondThird`, the bit-normalized degree-$\alpha$ entropy
  `degreeAlphaEntropy` ($H^\alpha_n$), the model family `parametricEntropyModel`, and the exact
  $\alpha$-recursivity (`IsAlphaRecursive`) and $3$-semi-symmetry (`IsThreeSemiSymmetric`)
  predicates.

## Main declarations

- `Papers.arxiv_1307_0656.openTriangle`, `Papers.arxiv_1307_0656.closedTriangle`,
  `Papers.arxiv_1307_0656.openProbSimplex`, `Papers.arxiv_1307_0656.contractFirstTwo`,
  `Papers.arxiv_1307_0656.normalizeFirstTwo`, `Papers.arxiv_1307_0656.swapSecondThird`.
- `Papers.arxiv_1307_0656.IsParametricInfoSolution`,
  `Papers.arxiv_1307_0656.IsClosedParametricInfoSolution`,
  `Papers.arxiv_1307_0656.parametricInfoModel`,
  `Papers.arxiv_1307_0656.closedParametricInfoModel`.
- `Papers.arxiv_1307_0656.degreeAlphaEntropy`,
  `Papers.arxiv_1307_0656.firstCoordPowerDefect`,
  `Papers.arxiv_1307_0656.parametricEntropyModel`,
  `Papers.arxiv_1307_0656.IsAlphaRecursive`,
  `Papers.arxiv_1307_0656.IsThreeSemiSymmetric`.

## Source correspondence

In `main.tex` (`arXiv:1307.0656v1`):
- Section 1, Eq. (1.1) and definitions of $D$ and $D^\circ$ (lines 67–85):
  `openTriangle`, `closedTriangle`, `IsParametricInfoSolution`,
  `IsClosedParametricInfoSolution`.
- Section 3, Theorem 3.1 model $h_1$ (lines 474–482): `parametricInfoModel`,
  `closedParametricInfoModel`, `isParametricInfoSolution_parametricInfoModel`,
  `isClosedParametricInfoSolution_closedParametricInfoModel`.
- Section 3, Theorem 3.2 simplex $\Gamma^\circ_n$, Eq. (3.12), and exact recursivity /
  $3$-semi-symmetry (lines 599–644): `openProbSimplex`, `contractFirstTwo`, `normalizeFirstTwo`,
  `swapSecondThird`, `degreeAlphaEntropy`, `firstCoordPowerDefect`, `parametricEntropyModel`,
  `IsAlphaRecursive`, `IsThreeSemiSymmetric`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1307_0656

section OpenTriangle

/-- The open planar triangle $D^\circ = \{(x, y) \in \mathbb{R}^2 \mid x > 0,\; y > 0,\;
x + y < 1\}$. -/
@[expose] def openTriangle : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- Definitional unfolding of `openTriangle`. -/
lemma openTriangle_def : openTriangle = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} :=
  rfl

/-- Membership characterization for `openTriangle`. -/
lemma mem_openTriangle_iff {p : ℝ × ℝ} :
    p ∈ openTriangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 :=
  Iff.rfl

/-- The first coordinate of a point in `openTriangle` is strictly less than $1$. -/
lemma fst_lt_one_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : x < 1 := by
  linarith [h.1, h.2.1, h.2.2]

/-- The second coordinate of a point in `openTriangle` is strictly less than $1$. -/
lemma snd_lt_one_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : y < 1 := by
  linarith [h.1, h.2.1, h.2.2]

/-- The first coordinate of a point in `openTriangle` lies in $(0, 1)$. -/
lemma fst_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.1, fst_lt_one_of_mem_openTriangle h⟩

/-- The second coordinate of a point in `openTriangle` lies in $(0, 1)$. -/
lemma snd_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨h.2.1, snd_lt_one_of_mem_openTriangle h⟩

/-- For $(x, y) \in D^\circ$, $1 - x > 0$. -/
lemma one_sub_fst_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : 0 < 1 - x := by
  linarith [fst_lt_one_of_mem_openTriangle h]

/-- For $(x, y) \in D^\circ$, $1 - y > 0$. -/
lemma one_sub_snd_pos_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) : 0 < 1 - y := by
  linarith [snd_lt_one_of_mem_openTriangle h]

/-- For $(x, y) \in D^\circ$, $1 - x \ne 0$. -/
lemma one_sub_fst_ne_zero_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    1 - x ≠ 0 :=
  (one_sub_fst_pos_of_mem_openTriangle h).ne'

/-- For $(x, y) \in D^\circ$, $1 - y \ne 0$. -/
lemma one_sub_snd_ne_zero_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    1 - y ≠ 0 :=
  (one_sub_snd_pos_of_mem_openTriangle h).ne'

/-- For $(x, y) \in D^\circ$, the conditional ratio $y / (1 - x)$ lies in $(0, 1)$. -/
theorem div_one_sub_fst_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    y / (1 - x) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx1 := one_sub_fst_pos_of_mem_openTriangle h
  exact ⟨div_pos h.2.1 hx1, (div_lt_one hx1).mpr (by linarith [h.2.2])⟩

/-- The open triangle $D^\circ$ is closed under swapping coordinates. -/
lemma swap_mem_openTriangle_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    (y, x) ∈ openTriangle :=
  ⟨h.2.1, h.1, by linarith [h.2.2]⟩

/-- For $(x, y) \in D^\circ$, the symmetric conditional ratio $x / (1 - y)$ lies in $(0, 1)$. -/
theorem div_one_sub_snd_mem_Ioo_of_mem_openTriangle {x y : ℝ} (h : (x, y) ∈ openTriangle) :
    x / (1 - y) ∈ Set.Ioo (0 : ℝ) 1 :=
  div_one_sub_fst_mem_Ioo_of_mem_openTriangle (swap_mem_openTriangle_of_mem_openTriangle h)

/-- For $s, u \in (0, 1)$, the pair $(1 - s, s u)$ lies in $D^\circ$. -/
theorem one_sub_smul_mem_openTriangle {s u : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (1 - s, s * u) ∈ openTriangle := by
  refine ⟨by linarith [hs.2], mul_pos hs.1 hu.1, ?_⟩
  have hsu : s * u < s * 1 := mul_lt_mul_of_pos_left hu.2 hs.1
  linarith

/-- The concrete point $(1/4, 1/4)$ belongs to `openTriangle`. -/
theorem quarter_pair_mem_openTriangle : ((1 : ℝ) / 4, (1 : ℝ) / 4) ∈ openTriangle := by
  norm_num [openTriangle_def]

end OpenTriangle

section ClosedTriangle

/-- The half-closed planar triangle
$D = \{(x, y) \in \mathbb{R}^2 \mid x, y \in [0, 1),\; x + y \le 1\}$. -/
@[expose] def closedTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1}

/-- Definitional unfolding of `closedTriangle`. -/
lemma closedTriangle_def :
    closedTriangle = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1} :=
  rfl

/-- Membership characterization for `closedTriangle`. -/
lemma mem_closedTriangle_iff {p : ℝ × ℝ} :
    p ∈ closedTriangle ↔ 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 ≤ p.2 ∧ p.2 < 1 ∧ p.1 + p.2 ≤ 1 :=
  Iff.rfl

/-- The open triangle $D^\circ$ is contained in $D$. -/
theorem openTriangle_subset_closedTriangle : openTriangle ⊆ closedTriangle := fun _ h ↦
  ⟨h.1.le, by linarith [h.2.1, h.2.2], h.2.1.le, by linarith [h.1, h.2.2], h.2.2.le⟩

/-- Swapping coordinates preserves membership in `closedTriangle`. -/
lemma swap_mem_closedTriangle_of_mem_closedTriangle {x y : ℝ} (h : (x, y) ∈ closedTriangle) :
    (y, x) ∈ closedTriangle :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, by linarith [h.2.2.2.2]⟩

/-- For every $x \in [0, 1)$, the boundary point $(x, 0)$ belongs to $D$. -/
lemma mk_zero_mem_closedTriangle {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (x, 0) ∈ closedTriangle :=
  ⟨hx.1, hx.2, le_rfl, zero_lt_one, by linarith [hx.2]⟩

/-- For every $x \in (0, 1)$, the diagonal boundary point $(x, 1 - x)$ belongs to $D$. -/
lemma mk_one_sub_mem_closedTriangle {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (x, 1 - x) ∈ closedTriangle :=
  ⟨hx.1.le, hx.2, by linarith [hx.2], by linarith [hx.1], by linarith⟩

/-- For $(x, y) \in D$, $1 - x > 0$. -/
lemma one_sub_fst_pos_of_mem_closedTriangle {x y : ℝ} (h : (x, y) ∈ closedTriangle) :
    0 < 1 - x := by
  linarith [h.2.1]

/-- For $(x, y) \in D$, the ratio $y / (1 - x)$ lies in $[0, 1]$. -/
theorem div_one_sub_fst_mem_Icc_of_mem_closedTriangle {x y : ℝ} (h : (x, y) ∈ closedTriangle) :
    y / (1 - x) ∈ Set.Icc (0 : ℝ) 1 := by
  have hx1 : 0 < 1 - x := one_sub_fst_pos_of_mem_closedTriangle h
  refine ⟨div_nonneg h.2.2.1 hx1.le, ?_⟩
  rw [div_le_one hx1]
  linarith [h.2.2.2.2]

end ClosedTriangle

section OpenProbSimplex

/-- The open $n$-outcome probability simplex
$\Gamma^\circ_n = \{p \in \mathbb{R}^n \mid p_i \in (0, 1) \text{ for all } i,\;
\sum_i p_i = 1\}$. -/
@[expose] def openProbSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1}

/-- Definitional unfolding of `openProbSimplex`. -/
lemma openProbSimplex_def (n : ℕ) :
    openProbSimplex n = {p | (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1} :=
  rfl

/-- Membership characterization for `openProbSimplex n`. -/
lemma mem_openProbSimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ openProbSimplex n ↔ (∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1 :=
  Iff.rfl

/-- For $n \ge 2$, the uniform distribution $i \mapsto n^{-1}$ belongs to $\Gamma^\circ_n$. -/
theorem uniform_mem_openProbSimplex {n : ℕ} (hn : 2 ≤ n) :
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) ∈ openProbSimplex n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  refine ⟨fun _ ↦ ⟨inv_pos.2 hn_pos, inv_lt_one_of_one_lt₀ hn_gt1⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hn_pos.ne']

/-- The ternary tuple `![1 - x - y, y, x]` lies in $\Gamma^\circ_3$ if and only if
$(x, y) \in D^\circ$. -/
theorem vecCons_mem_openProbSimplex_three_iff {x y : ℝ} :
    ![1 - x - y, y, x] ∈ openProbSimplex 3 ↔ (x, y) ∈ openTriangle := by
  rw [mem_openProbSimplex_iff, mem_openTriangle_iff, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Set.mem_Ioo]
  constructor
  · intro ⟨hi, _⟩
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    exact ⟨h2.1, h1.1, by linarith⟩
  · intro ⟨hx, hy, hxy⟩
    refine ⟨fun i ↦ ?_, by ring⟩
    fin_cases i
    · change 0 < 1 - x - y ∧ 1 - x - y < 1
      exact ⟨by linarith, by linarith⟩
    · change 0 < y ∧ y < 1
      exact ⟨hy, by linarith⟩
    · change 0 < x ∧ x < 1
      exact ⟨hx, by linarith⟩

/-- Contracts the first two coordinates of `p : Fin (m + 3) → ℝ` into `p 0 + p 1`, preserving all
subsequent coordinates. -/
@[expose] def contractFirstTwo {m : ℕ} (p : Fin (m + 3) → ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons (p 0 + p 1) (fun i : Fin (m + 1) ↦ p i.succ.succ)

/-- The zeroth coordinate of `contractFirstTwo p` is `p 0 + p 1`. -/
@[simp, grind =]
lemma contractFirstTwo_zero {m : ℕ} (p : Fin (m + 3) → ℝ) :
    contractFirstTwo p 0 = p 0 + p 1 :=
  rfl

/-- Each successor coordinate of `contractFirstTwo p` shifts the index by two. -/
@[simp, grind =]
lemma contractFirstTwo_succ {m : ℕ} (p : Fin (m + 3) → ℝ) (i : Fin (m + 1)) :
    contractFirstTwo p i.succ = p i.succ.succ :=
  rfl

/-- Contracting the first two coordinates of `![1 - x - y, y, x]` yields `![1 - x, x]`. -/
theorem contractFirstTwo_vecCons_three (x y : ℝ) :
    contractFirstTwo ![1 - x - y, y, x] = ![1 - x, x] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, contractFirstTwo_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change contractFirstTwo ![1 - x - y, y, x] (Fin.succ 0) = ![1 - x, x] 1
    rw [contractFirstTwo_succ]
    rfl

/-- Splits a sum over `Fin (m + 2)` into its first two terms plus the tail sum over `Fin m`. -/
theorem sum_fin_succ_succ {m : ℕ} (p : Fin (m + 2) → ℝ) :
    ∑ i, p i = p 0 + p 1 + ∑ i : Fin m, p i.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

/-- Contracting the first two coordinates preserves the total coordinate sum. -/
theorem sum_contractFirstTwo {m : ℕ} (p : Fin (m + 3) → ℝ) :
    ∑ i, contractFirstTwo p i = ∑ i, p i := by
  rw [Fin.sum_univ_succ, contractFirstTwo_zero]
  simp only [contractFirstTwo_succ]
  rw [sum_fin_succ_succ p]

/-- For $p \in \Gamma^\circ_{m + 3}$, the sum $p_0 + p_1$ of its first two coordinates is positive.
-/
lemma add_first_two_pos_of_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) : 0 < p 0 + p 1 :=
  add_pos (hp.1 0).1 (hp.1 1).1

/-- For $p \in \Gamma^\circ_{m + 3}$, $p_0 + p_1 < 1$. -/
lemma add_first_two_lt_one_of_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) : p 0 + p 1 < 1 := by
  have hsum := sum_fin_succ_succ p
  rw [hp.2] at hsum
  have htail_pos : 0 < ∑ i : Fin (m + 1), p i.succ.succ :=
    Finset.sum_pos (fun i _ ↦ (hp.1 i.succ.succ).1) Finset.univ_nonempty
  linarith

/-- Contracting the first two coordinates maps $\Gamma^\circ_{m + 3}$ into $\Gamma^\circ_{m + 2}$.
-/
theorem contractFirstTwo_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) :
    contractFirstTwo p ∈ openProbSimplex (m + 2) := by
  rw [mem_openProbSimplex_iff]
  refine ⟨fun i ↦ ?_, (sum_contractFirstTwo p).trans hp.2⟩
  refine Fin.cases ?_ ?_ i
  · exact ⟨add_first_two_pos_of_mem_openProbSimplex hp,
      add_first_two_lt_one_of_mem_openProbSimplex hp⟩
  · intro j
    simpa [contractFirstTwo_succ] using hp.1 j.succ.succ

/-- Normalizes the first two coordinates of `p : Fin (m + 3) → ℝ` into the binary distribution
`![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)]`. -/
@[expose] def normalizeFirstTwo {m : ℕ} (p : Fin (m + 3) → ℝ) : Fin 2 → ℝ :=
  ![p 0 / (p 0 + p 1), p 1 / (p 0 + p 1)]

/-- The zeroth coordinate of `normalizeFirstTwo p` is `p 0 / (p 0 + p 1)`. -/
@[simp, grind =]
lemma normalizeFirstTwo_zero {m : ℕ} (p : Fin (m + 3) → ℝ) :
    normalizeFirstTwo p 0 = p 0 / (p 0 + p 1) :=
  rfl

/-- The first coordinate of `normalizeFirstTwo p` is `p 1 / (p 0 + p 1)`. -/
@[simp, grind =]
lemma normalizeFirstTwo_one {m : ℕ} (p : Fin (m + 3) → ℝ) :
    normalizeFirstTwo p 1 = p 1 / (p 0 + p 1) :=
  rfl

/-- Normalizing the first two coordinates of `![1 - x - y, y, x]` yields
`![1 - y / (1 - x), y / (1 - x)]` whenever $1 - x \ne 0$. -/
theorem normalizeFirstTwo_vecCons_three {x y : ℝ} (hx : 1 - x ≠ 0) :
    normalizeFirstTwo ![1 - x - y, y, x] = ![1 - y / (1 - x), y / (1 - x)] := by
  have hden : 1 - x - y + y = 1 - x := by ring
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, normalizeFirstTwo_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, hden]
    rw [sub_div, div_self hx]
  · simp only [Fin.mk_one, normalizeFirstTwo_one, Matrix.cons_val_zero, Matrix.cons_val_one, hden]

/-- Normalizing the first two coordinates maps $\Gamma^\circ_{m + 3}$ into $\Gamma^\circ_2$. -/
theorem normalizeFirstTwo_mem_openProbSimplex {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) :
    normalizeFirstTwo p ∈ openProbSimplex 2 := by
  have h0 : 0 < p 0 := (hp.1 0).1
  have h1 : 0 < p 1 := (hp.1 1).1
  have h01 : 0 < p 0 + p 1 := add_pos h0 h1
  rw [mem_openProbSimplex_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, normalizeFirstTwo_zero, Set.mem_Ioo]
      exact ⟨div_pos h0 h01, (div_lt_one h01).2 (by linarith)⟩
    · simp only [Fin.mk_one, normalizeFirstTwo_one, Set.mem_Ioo]
      exact ⟨div_pos h1 h01, (div_lt_one h01).2 (by linarith)⟩
  · simp only [normalizeFirstTwo_zero, normalizeFirstTwo_one]
    rw [← add_div, div_self h01.ne']

/-- Swaps the second and third coordinates of a ternary vector `p : Fin 3 → ℝ`. -/
@[expose] def swapSecondThird (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 2, p 1]

/-- The zeroth coordinate of `swapSecondThird p` is `p 0`. -/
@[simp, grind =]
lemma swapSecondThird_zero (p : Fin 3 → ℝ) : swapSecondThird p 0 = p 0 :=
  rfl

/-- The first coordinate of `swapSecondThird p` is `p 2`. -/
@[simp, grind =]
lemma swapSecondThird_one (p : Fin 3 → ℝ) : swapSecondThird p 1 = p 2 :=
  rfl

/-- The second coordinate of `swapSecondThird p` is `p 1`. -/
@[simp, grind =]
lemma swapSecondThird_two (p : Fin 3 → ℝ) : swapSecondThird p 2 = p 1 :=
  rfl

/-- Swapping the second and third coordinates preserves membership in $\Gamma^\circ_3$. -/
theorem swapSecondThird_mem_openProbSimplex {p : Fin 3 → ℝ} (hp : p ∈ openProbSimplex 3) :
    swapSecondThird p ∈ openProbSimplex 3 := by
  rw [mem_openProbSimplex_iff, Fin.sum_univ_three]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hp.1 0
    · exact hp.1 2
    · exact hp.1 1
  · have hsum := hp.2
    rw [Fin.sum_univ_three] at hsum
    simp only [swapSecondThird_zero, swapSecondThird_one, swapSecondThird_two]
    linarith

end OpenProbSimplex

section FundamentalEquation

/-- A function $f : \mathbb{R} \to \mathbb{R}$ satisfies Eq. (1.1), the parametric fundamental
equation of information of degree $\alpha$, on the open triangle $D^\circ$ if
$f(x) + (1 - x)^\alpha f(y / (1 - x)) = f(y) + (1 - y)^\alpha f(x / (1 - y))$ for all
$(x, y) \in D^\circ$. -/
@[expose] def IsParametricInfoSolution (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y))

/-- Definitional unfolding of `IsParametricInfoSolution`. -/
lemma isParametricInfoSolution_def (α : ℝ) (f : ℝ → ℝ) :
    IsParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ openTriangle →
        f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) :=
  Iff.rfl

/-- Evaluates a solution `IsParametricInfoSolution α f` at a point `(x, y) ∈ openTriangle`. -/
lemma IsParametricInfoSolution.eq_of_mem_openTriangle {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) {x y : ℝ} (hxy : (x, y) ∈ openTriangle) :
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) :=
  hf hxy

/-- Congruence on $(0, 1)$ for `IsParametricInfoSolution`. -/
theorem isParametricInfoSolution_congr {α : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) :
    IsParametricInfoSolution α f ↔ IsParametricInfoSolution α g := by
  constructor <;> intro hf x y hxy
  · have hfg := hf hxy
    rw [h x (fst_mem_Ioo_of_mem_openTriangle hxy),
      h (y / (1 - x)) (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy),
      h y (snd_mem_Ioo_of_mem_openTriangle hxy),
      h (x / (1 - y)) (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy)] at hfg
    exact hfg
  · have hfg := hf hxy
    rw [← h x (fst_mem_Ioo_of_mem_openTriangle hxy),
      ← h (y / (1 - x)) (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy),
      ← h y (snd_mem_Ioo_of_mem_openTriangle hxy),
      ← h (x / (1 - y)) (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy)] at hfg
    exact hfg

/-- The zero function satisfies `IsParametricInfoSolution α` for every $\alpha \in \mathbb{R}$. -/
lemma isParametricInfoSolution_zero (α : ℝ) : IsParametricInfoSolution α 0 := by
  intro x y _
  simp

/-- Sums of solutions to `IsParametricInfoSolution α` are solutions. -/
lemma IsParametricInfoSolution.add {α : ℝ} {f g : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (hg : IsParametricInfoSolution α g) :
    IsParametricInfoSolution α (f + g) := by
  intro x y hxy
  have h1 := hf hxy
  have h2 := hg hxy
  simp only [Pi.add_apply]
  linarith

/-- Scalar multiples of solutions to `IsParametricInfoSolution α` are solutions. -/
lemma IsParametricInfoSolution.const_mul {α : ℝ} {f : ℝ → ℝ}
    (hf : IsParametricInfoSolution α f) (c : ℝ) :
    IsParametricInfoSolution α (fun x ↦ c * f x) := by
  intro x y hxy
  have h1 := hf hxy
  linear_combination c * h1

/-- A function $f : \mathbb{R} \to \mathbb{R}$ satisfies Eq. (1.1) on the half-closed triangle $D$
if $f(x) + (1 - x)^\alpha f(y / (1 - x)) = f(y) + (1 - y)^\alpha f(x / (1 - y))$ for all
$(x, y) \in D$. -/
@[expose] def IsClosedParametricInfoSolution (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y))

/-- Definitional unfolding of `IsClosedParametricInfoSolution`. -/
lemma isClosedParametricInfoSolution_def (α : ℝ) (f : ℝ → ℝ) :
    IsClosedParametricInfoSolution α f ↔
      ∀ ⦃x y : ℝ⦄, (x, y) ∈ closedTriangle →
        f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) :=
  Iff.rfl

/-- Evaluates `IsClosedParametricInfoSolution α f` at a point `(x, y) ∈ closedTriangle`. -/
lemma IsClosedParametricInfoSolution.eq_of_mem_closedTriangle {α : ℝ} {f : ℝ → ℝ}
    (hf : IsClosedParametricInfoSolution α f) {x y : ℝ} (hxy : (x, y) ∈ closedTriangle) :
    f x + (1 - x) ^ α * f (y / (1 - x)) = f y + (1 - y) ^ α * f (x / (1 - y)) :=
  hf hxy

/-- Congruence on $[0, 1]$ for `IsClosedParametricInfoSolution`. -/
theorem isClosedParametricInfoSolution_congr {α : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x) :
    IsClosedParametricInfoSolution α f ↔ IsClosedParametricInfoSolution α g := by
  have hxy_Icc : ∀ {u v : ℝ}, (u, v) ∈ closedTriangle → u ∈ Set.Icc (0 : ℝ) 1 :=
    fun huv ↦ ⟨(mem_closedTriangle_iff.mp huv).1, (mem_closedTriangle_iff.mp huv).2.1.le⟩
  constructor <;> intro hf x y hxy
  · have hfg := hf hxy
    rw [h x (hxy_Icc hxy),
      h (y / (1 - x)) (div_one_sub_fst_mem_Icc_of_mem_closedTriangle hxy),
      h y (hxy_Icc (swap_mem_closedTriangle_of_mem_closedTriangle hxy)),
      h (x / (1 - y))
        (div_one_sub_fst_mem_Icc_of_mem_closedTriangle
          (swap_mem_closedTriangle_of_mem_closedTriangle hxy))] at hfg
    exact hfg
  · have hfg := hf hxy
    rw [← h x (hxy_Icc hxy),
      ← h (y / (1 - x)) (div_one_sub_fst_mem_Icc_of_mem_closedTriangle hxy),
      ← h y (hxy_Icc (swap_mem_closedTriangle_of_mem_closedTriangle hxy)),
      ← h (x / (1 - y))
        (div_one_sub_fst_mem_Icc_of_mem_closedTriangle
          (swap_mem_closedTriangle_of_mem_closedTriangle hxy))] at hfg
    exact hfg

/-- The zero function satisfies `IsClosedParametricInfoSolution α` for every $\alpha$. -/
lemma isClosedParametricInfoSolution_zero (α : ℝ) : IsClosedParametricInfoSolution α 0 := by
  intro x y _
  simp

/-- The two-parameter degree-$\alpha$ model family $x \mapsto c x^\alpha + d(1 - x)^\alpha - d$. -/
@[expose] def parametricInfoModel (α c d x : ℝ) : ℝ :=
  c * x ^ α + d * (1 - x) ^ α - d

/-- Evaluation form of `parametricInfoModel`. -/
lemma parametricInfoModel_apply (α c d x : ℝ) :
    parametricInfoModel α c d x = c * x ^ α + d * (1 - x) ^ α - d :=
  rfl

/-- Closed-interval extension $h_1$ of `parametricInfoModel` on $[0, 1]$ with $h_1(0) = 0$ and
$h_1(1) = c - d$ (Theorem 3.1). -/
@[expose] def closedParametricInfoModel (α c d x : ℝ) : ℝ :=
  if x = 0 then 0 else if x = 1 then c - d else c * x ^ α + d * (1 - x) ^ α - d

/-- Value of `closedParametricInfoModel` at `0`. -/
@[simp, grind =]
lemma closedParametricInfoModel_zero (α c d : ℝ) :
    closedParametricInfoModel α c d 0 = 0 := by
  simp [closedParametricInfoModel]

/-- Value of `closedParametricInfoModel` at `1`. -/
@[simp, grind =]
lemma closedParametricInfoModel_one (α c d : ℝ) :
    closedParametricInfoModel α c d 1 = c - d := by
  simp [closedParametricInfoModel]

/-- On $(0, 1)$, `closedParametricInfoModel` agrees with `parametricInfoModel`. -/
lemma closedParametricInfoModel_of_mem_Ioo {α c d x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    closedParametricInfoModel α c d x = parametricInfoModel α c d x := by
  simp [closedParametricInfoModel, parametricInfoModel, hx.1.ne', hx.2.ne]

/-- For every $\alpha \in \mathbb{R}$, $x \mapsto x^\alpha$ satisfies Eq. (1.1) on $D^\circ$. -/
theorem isParametricInfoSolution_rpow (α : ℝ) :
    IsParametricInfoSolution α (fun x ↦ x ^ α) := by
  intro x y hxy
  obtain ⟨hx, hy, _⟩ := mem_openTriangle_iff.mp hxy
  have hx1 := one_sub_fst_pos_of_mem_openTriangle hxy
  have hy1 := one_sub_snd_pos_of_mem_openTriangle hxy
  dsimp only
  rw [Real.div_rpow hy.le hx1.le, Real.div_rpow hx.le hy1.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx1 α).ne',
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy1 α).ne', add_comm]

/-- For every $\alpha \in \mathbb{R}$, $x \mapsto (1 - x)^\alpha - 1$ satisfies Eq. (1.1) on
$D^\circ$. -/
theorem isParametricInfoSolution_one_sub_rpow_sub_one (α : ℝ) :
    IsParametricInfoSolution α (fun x ↦ (1 - x) ^ α - 1) := by
  intro x y hxy
  obtain ⟨_, _, hsum⟩ := mem_openTriangle_iff.mp hxy
  have hx1 := one_sub_fst_pos_of_mem_openTriangle hxy
  have hy1 := one_sub_snd_pos_of_mem_openTriangle hxy
  have hxy1 : 0 < 1 - x - y := by linarith
  have hL : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by field_simp [hx1.ne']
  have hR : 1 - x / (1 - y) = (1 - x - y) / (1 - y) := by field_simp [hy1.ne']; ring
  dsimp only
  rw [hL, hR, Real.div_rpow hxy1.le hx1.le, Real.div_rpow hxy1.le hy1.le,
    mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx1 α).ne',
    mul_sub, mul_one, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy1 α).ne']
  ring

/-- For every $\alpha, c, d \in \mathbb{R}$, `parametricInfoModel α c d` solves Eq. (1.1) on
$D^\circ$. -/
theorem isParametricInfoSolution_parametricInfoModel (α c d : ℝ) :
    IsParametricInfoSolution α (parametricInfoModel α c d) := by
  have hsol := ((isParametricInfoSolution_rpow α).const_mul c).add
    ((isParametricInfoSolution_one_sub_rpow_sub_one α).const_mul d)
  intro x y hxy
  simpa only [parametricInfoModel_apply, Pi.add_apply, mul_sub, mul_one, ← add_sub_assoc]
    using hsol hxy

/-- Any function agreeing with `parametricInfoModel α c d` on $(0, 1)$ satisfies
`IsParametricInfoSolution α`. -/
theorem isParametricInfoSolution_of_eq_parametricInfoModel {α c d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = parametricInfoModel α c d x) :
    IsParametricInfoSolution α f :=
  (isParametricInfoSolution_congr hf).mpr (isParametricInfoSolution_parametricInfoModel α c d)

/-- For every $\alpha, c, d \in \mathbb{R}$, `closedParametricInfoModel α c d` solves Eq. (1.1)
on $D$. -/
theorem isClosedParametricInfoSolution_closedParametricInfoModel (α c d : ℝ) :
    IsClosedParametricInfoSolution α (closedParametricInfoModel α c d) := by
  intro x y hxy
  obtain ⟨hx0, hx1, hy0, hy1, hsum⟩ := mem_closedTriangle_iff.mp hxy
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [closedParametricInfoModel_zero]
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp [closedParametricInfoModel_zero]
  rcases hsum.eq_or_lt with hdiag | hstrict
  · have hxe : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx1⟩
    have hye : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy_pos, hy1⟩
    have h1x : 1 - x = y := by linarith
    have h1y : 1 - y = x := by linarith
    have hd1 : y / (1 - x) = 1 := by rw [h1x, div_self hy_pos.ne']
    have hd2 : x / (1 - y) = 1 := by rw [h1y, div_self hx_pos.ne']
    rw [closedParametricInfoModel_of_mem_Ioo hxe, closedParametricInfoModel_of_mem_Ioo hye,
      hd1, hd2, closedParametricInfoModel_one, parametricInfoModel_apply,
      parametricInfoModel_apply, h1x, h1y]
    ring
  · have hopen : (x, y) ∈ openTriangle := mem_openTriangle_iff.mpr ⟨hx_pos, hy_pos, hstrict⟩
    have hsol := isParametricInfoSolution_parametricInfoModel α c d hopen
    rw [closedParametricInfoModel_of_mem_Ioo (fst_mem_Ioo_of_mem_openTriangle hopen),
      closedParametricInfoModel_of_mem_Ioo (div_one_sub_fst_mem_Ioo_of_mem_openTriangle hopen),
      closedParametricInfoModel_of_mem_Ioo (snd_mem_Ioo_of_mem_openTriangle hopen),
      closedParametricInfoModel_of_mem_Ioo (div_one_sub_snd_mem_Ioo_of_mem_openTriangle hopen)]
    exact hsol

/-- Any function agreeing with `closedParametricInfoModel α c d` on $[0, 1]$ satisfies
`IsClosedParametricInfoSolution α`. -/
theorem isClosedParametricInfoSolution_of_eq_closedParametricInfoModel {α c d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = closedParametricInfoModel α c d x) :
    IsClosedParametricInfoSolution α f :=
  (isClosedParametricInfoSolution_congr hf).mpr
    (isClosedParametricInfoSolution_closedParametricInfoModel α c d)

/-- At $\alpha = 0$, every multiplicative-to-additive function $g$ on $(0, 1)$ and constant $c$
yield a solution $x \mapsto g(1 - x) + c$ to Eq. (1.1) of degree $0$ on $D^\circ$. -/
theorem isParametricInfoSolution_zero_of_mul_add {g : ℝ → ℝ}
    (hg : ∀ ⦃u v : ℝ⦄, u ∈ Set.Ioo (0 : ℝ) 1 → v ∈ Set.Ioo (0 : ℝ) 1 → g (u * v) = g u + g v)
    (c : ℝ) :
    IsParametricInfoSolution 0 (fun x ↦ g (1 - x) + c) := by
  intro x y hxy
  have hx : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := fst_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hy : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := snd_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have h1x : 1 - y / (1 - x) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := div_one_sub_fst_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have h1y : 1 - x / (1 - y) ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := div_one_sub_snd_mem_Ioo_of_mem_openTriangle hxy
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hx_ne : 1 - x ≠ 0 := one_sub_fst_ne_zero_of_mem_openTriangle hxy
  have hy_ne : 1 - y ≠ 0 := one_sub_snd_ne_zero_of_mem_openTriangle hxy
  have hL : (1 - x) * (1 - y / (1 - x)) = 1 - x - y := by field_simp [hx_ne]
  have hR : (1 - y) * (1 - x / (1 - y)) = 1 - x - y := by field_simp [hy_ne]; ring
  simp only [Real.rpow_zero, one_mul]
  have hmL := hg hx h1x
  have hmR := hg hy h1y
  rw [hL] at hmL
  rw [hR] at hmR
  linarith

/-- At $\alpha = 0$, $x \mapsto \log(1 - x)$ solves Eq. (1.1) on $D^\circ$. -/
theorem isParametricInfoSolution_zero_log_one_sub :
    IsParametricInfoSolution 0 (fun x ↦ Real.log (1 - x)) := by
  have h := isParametricInfoSolution_zero_of_mul_add
    (fun u v hu hv ↦ Real.log_mul hu.1.ne' hv.1.ne') 0
  simpa only [add_zero] using h

end FundamentalEquation

section DegreeAlphaEntropy

/-- For every $\alpha \ne 1$, the normalization denominator $2^{1 - \alpha} - 1$ is nonzero. -/
theorem two_rpow_one_sub_sub_one_ne_zero {α : ℝ} (hα : α ≠ 1) :
    (2 : ℝ) ^ (1 - α) - 1 ≠ 0 := by
  intro heq
  have hpow : (2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero]
    linarith
  have h0 : 1 - α = 0 := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp hpow
  exact hα (by linarith)

/-- The bit-normalized Havrda–Charvát–Daróczy entropy of degree $\alpha \in \mathbb{R}$
(Eq. (3.12)): for $\alpha \ne 1$,
$$H^\alpha_n(p) = (2^{1 - \alpha} - 1)^{-1}\left(\sum_{i=1}^n p_i^\alpha - 1\right),$$
and at $\alpha = 1$, $H^1_n(p) = -(\log 2)^{-1} \sum_{i=1}^n p_i \log p_i$. -/
@[expose] def degreeAlphaEntropy (α : ℝ) (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  if α = 1 then
    -(Real.log 2)⁻¹ * ∑ i, p i * Real.log (p i)
  else
    ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * ((∑ i, p i ^ α) - 1)

/-- Evaluation of `degreeAlphaEntropy` for $\alpha \ne 1$. -/
@[simp, grind =]
lemma degreeAlphaEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (n : ℕ) (p : Fin n → ℝ) :
    degreeAlphaEntropy α n p = ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * ((∑ i, p i ^ α) - 1) := by
  simp [degreeAlphaEntropy, hα]

/-- Evaluation of `degreeAlphaEntropy` at $\alpha = 1$. -/
@[simp, grind =]
lemma degreeAlphaEntropy_one (n : ℕ) (p : Fin n → ℝ) :
    degreeAlphaEntropy 1 n p = -(Real.log 2)⁻¹ * ∑ i, p i * Real.log (p i) := by
  simp [degreeAlphaEntropy]

/-- Explicit binary evaluation of `degreeAlphaEntropy` on `![x, y]` for $\alpha \ne 1$. -/
theorem degreeAlphaEntropy_two_vecCons {α : ℝ} (hα : α ≠ 1) (x y : ℝ) :
    degreeAlphaEntropy α 2 ![x, y] = ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * (x ^ α + y ^ α - 1) := by
  rw [degreeAlphaEntropy_of_ne_one hα, Fin.sum_univ_two]
  rfl

/-- Full permutation symmetry of `degreeAlphaEntropy` under any bijection `e : Fin n ≃ Fin n`. -/
theorem degreeAlphaEntropy_comp_equiv (α : ℝ) {n : ℕ} (e : Fin n ≃ Fin n) (p : Fin n → ℝ) :
    degreeAlphaEntropy α n (p ∘ e) = degreeAlphaEntropy α n p := by
  by_cases hα : α = 1
  · subst hα
    simp only [degreeAlphaEntropy_one, Function.comp_apply]
    congr 1
    exact Fintype.sum_equiv e (fun i ↦ p (e i) * Real.log (p (e i)))
      (fun j ↦ p j * Real.log (p j)) (fun _ ↦ rfl)
  · simp only [degreeAlphaEntropy_of_ne_one hα, Function.comp_apply]
    congr 2
    exact Fintype.sum_equiv e (fun i ↦ p (e i) ^ α) (fun j ↦ p j ^ α) (fun _ ↦ rfl)

/-- The first-coordinate power defect $p_0^\alpha - 1$ for $n \ge 1$ (and $0$ for $n = 0$). -/
@[expose] def firstCoordPowerDefect (α : ℝ) : ∀ n, (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, p => p 0 ^ α - 1

/-- Value of `firstCoordPowerDefect` in dimension `0`. -/
@[simp, grind =]
lemma firstCoordPowerDefect_zero (α : ℝ) (p : Fin 0 → ℝ) :
    firstCoordPowerDefect α 0 p = 0 :=
  rfl

/-- Value of `firstCoordPowerDefect` in positive dimension `m + 1`. -/
@[simp, grind =]
lemma firstCoordPowerDefect_succ (α : ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ) :
    firstCoordPowerDefect α (m + 1) p = p 0 ^ α - 1 :=
  rfl

/-- The two-parameter $\alpha$-recursive, $3$-semi-symmetric model family
$J_n(p) = a H^\alpha_n(p) + b(p_0^\alpha - 1)$ (Theorem 3.2, Eq. (3.10)). -/
@[expose] def parametricEntropyModel (α a b : ℝ) (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  a * degreeAlphaEntropy α n p + b * firstCoordPowerDefect α n p

/-- Evaluation form of `parametricEntropyModel`. -/
lemma parametricEntropyModel_apply (α a b : ℝ) (n : ℕ) (p : Fin n → ℝ) :
    parametricEntropyModel α a b n p =
      a * degreeAlphaEntropy α n p + b * firstCoordPowerDefect α n p :=
  rfl

/-- Explicit evaluation of `parametricEntropyModel` in positive dimension `m + 1`. -/
lemma parametricEntropyModel_succ (α a b : ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ) :
    parametricEntropyModel α a b (m + 1) p =
      a * degreeAlphaEntropy α (m + 1) p + b * (p 0 ^ α - 1) :=
  rfl

/-- Reparametrization identity linking `parametricEntropyModel` at $n = 2$ to
`parametricInfoModel`: for $\alpha \ne 1$, $a = (2^{1 - \alpha} - 1) c$, and $b = d - c$,
$I_2^{(a,b,\alpha)}(1 - x, x) = c x^\alpha + d(1 - x)^\alpha - d$. -/
theorem parametricEntropyModel_two_vecCons_one_sub {α : ℝ} (hα : α ≠ 1) (c d x : ℝ) :
    parametricEntropyModel α ((2 ^ (1 - α) - 1) * c) (d - c) 2 ![1 - x, x] =
      parametricInfoModel α c d x := by
  rw [parametricEntropyModel_succ, degreeAlphaEntropy_two_vecCons hα, parametricInfoModel_apply]
  simp only [Matrix.cons_val_zero]
  have hne := two_rpow_one_sub_sub_one_ne_zero hα
  calc
    (2 ^ (1 - α) - 1) * c * (((2 : ℝ) ^ (1 - α) - 1)⁻¹ * ((1 - x) ^ α + x ^ α - 1)) +
        (d - c) * ((1 - x) ^ α - 1)
      = ((2 ^ (1 - α) - 1) * ((2 : ℝ) ^ (1 - α) - 1)⁻¹) * c * ((1 - x) ^ α + x ^ α - 1) +
          (d - c) * ((1 - x) ^ α - 1) := by ring
    _ = 1 * c * ((1 - x) ^ α + x ^ α - 1) + (d - c) * ((1 - x) ^ α - 1) := by
          rw [mul_inv_cancel₀ hne]
    _ = c * x ^ α + d * (1 - x) ^ α - d := by ring

/-- A family of functionals $I_n : \mathbb{R}^n \to \mathbb{R}$ is $\alpha$-recursive on the open
probability simplices (Eq. (3.8) with $\varepsilon = 0$) if for every $m \in \mathbb{N}$ and every
$p \in \Gamma^\circ_{m + 3}$,
$I_{m + 3}(p) = I_{m + 2}(\mathrm{contractFirstTwo}\; p) +
(p_0 + p_1)^\alpha I_2(\mathrm{normalizeFirstTwo}\; p)$. -/
@[expose] def IsAlphaRecursive (α : ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄, p ∈ openProbSimplex (m + 3) →
    I (m + 3) p = I (m + 2) (contractFirstTwo p) + (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p)

/-- Definitional unfolding of `IsAlphaRecursive`. -/
lemma isAlphaRecursive_def (α : ℝ) (I : ∀ n, (Fin n → ℝ) → ℝ) :
    IsAlphaRecursive α I ↔
      ∀ (m : ℕ) ⦃p : Fin (m + 3) → ℝ⦄, p ∈ openProbSimplex (m + 3) →
        I (m + 3) p =
          I (m + 2) (contractFirstTwo p) + (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p) :=
  Iff.rfl

/-- Evaluates `IsAlphaRecursive α I` at a point `p ∈ openProbSimplex (m + 3)`. -/
lemma IsAlphaRecursive.eq_of_mem_openProbSimplex {α : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) {m : ℕ} {p : Fin (m + 3) → ℝ}
    (hp : p ∈ openProbSimplex (m + 3)) :
    I (m + 3) p = I (m + 2) (contractFirstTwo p) + (p 0 + p 1) ^ α * I 2 (normalizeFirstTwo p) :=
  hI m hp

/-- Congruence on `openProbSimplex` for `IsAlphaRecursive`. -/
theorem isAlphaRecursive_congr {α : ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (h : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃p : Fin n → ℝ⦄, p ∈ openProbSimplex n → I n p = J n p) :
    IsAlphaRecursive α I ↔ IsAlphaRecursive α J := by
  constructor <;> intro hrec m p hp
  · have heq := hrec m hp
    rw [h (by omega) hp, h (by omega) (contractFirstTwo_mem_openProbSimplex hp),
      h (by omega) (normalizeFirstTwo_mem_openProbSimplex hp)] at heq
    exact heq
  · have heq := hrec m hp
    rw [← h (by omega) hp, ← h (by omega) (contractFirstTwo_mem_openProbSimplex hp),
      ← h (by omega) (normalizeFirstTwo_mem_openProbSimplex hp)] at heq
    exact heq

/-- Sums of $\alpha$-recursive families are $\alpha$-recursive. -/
lemma IsAlphaRecursive.add {α : ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) (hJ : IsAlphaRecursive α J) :
    IsAlphaRecursive α (fun n p ↦ I n p + J n p) := by
  intro m p hp
  have h1 := hI m hp
  have h2 := hJ m hp
  linarith

/-- Differences of $\alpha$-recursive families are $\alpha$-recursive. -/
lemma IsAlphaRecursive.sub {α : ℝ} {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) (hJ : IsAlphaRecursive α J) :
    IsAlphaRecursive α (fun n p ↦ I n p - J n p) := by
  intro m p hp
  have h1 := hI m hp
  have h2 := hJ m hp
  linarith

/-- Scalar multiples of $\alpha$-recursive families are $\alpha$-recursive. -/
lemma IsAlphaRecursive.const_mul {α : ℝ} {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsAlphaRecursive α I) (c : ℝ) :
    IsAlphaRecursive α (fun n p ↦ c * I n p) := by
  intro m p hp
  have h1 := hI m hp
  linear_combination c * h1

/-- A family of functionals $I_n : \mathbb{R}^n \to \mathbb{R}$ is $3$-semi-symmetric
(Eq. (3.9) with $\varepsilon_1 = 0$) if $I_3(p_0, p_1, p_2) = I_3(p_0, p_2, p_1)$ for all
$p \in \Gamma^\circ_3$. -/
@[expose] def IsThreeSemiSymmetric (I : ∀ n, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → I 3 p = I 3 (swapSecondThird p)

/-- Definitional unfolding of `IsThreeSemiSymmetric`. -/
lemma isThreeSemiSymmetric_def (I : ∀ n, (Fin n → ℝ) → ℝ) :
    IsThreeSemiSymmetric I ↔
      ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → I 3 p = I 3 (swapSecondThird p) :=
  Iff.rfl

/-- Evaluates `IsThreeSemiSymmetric I` at a point `p ∈ openProbSimplex 3`. -/
lemma IsThreeSemiSymmetric.eq_of_mem_openProbSimplex {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) {p : Fin 3 → ℝ} (hp : p ∈ openProbSimplex 3) :
    I 3 p = I 3 (swapSecondThird p) :=
  hI hp

/-- Congruence on `openProbSimplex 3` for `IsThreeSemiSymmetric`. -/
theorem isThreeSemiSymmetric_congr {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (h : ∀ ⦃p : Fin 3 → ℝ⦄, p ∈ openProbSimplex 3 → I 3 p = J 3 p) :
    IsThreeSemiSymmetric I ↔ IsThreeSemiSymmetric J := by
  constructor <;> intro hsym p hp
  · have heq := hsym hp
    rw [h hp, h (swapSecondThird_mem_openProbSimplex hp)] at heq
    exact heq
  · have heq := hsym hp
    rw [← h hp, ← h (swapSecondThird_mem_openProbSimplex hp)] at heq
    exact heq

/-- Sums of $3$-semi-symmetric families are $3$-semi-symmetric. -/
lemma IsThreeSemiSymmetric.add {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) (hJ : IsThreeSemiSymmetric J) :
    IsThreeSemiSymmetric (fun n p ↦ I n p + J n p) := by
  intro p hp
  dsimp only
  rw [hI hp, hJ hp]

/-- Differences of $3$-semi-symmetric families are $3$-semi-symmetric. -/
lemma IsThreeSemiSymmetric.sub {I J : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) (hJ : IsThreeSemiSymmetric J) :
    IsThreeSemiSymmetric (fun n p ↦ I n p - J n p) := by
  intro p hp
  dsimp only
  rw [hI hp, hJ hp]

/-- Scalar multiples of $3$-semi-symmetric families are $3$-semi-symmetric. -/
lemma IsThreeSemiSymmetric.const_mul {I : ∀ n, (Fin n → ℝ) → ℝ}
    (hI : IsThreeSemiSymmetric I) (c : ℝ) :
    IsThreeSemiSymmetric (fun n p ↦ c * I n p) := by
  intro p hp
  dsimp only
  rw [hI hp]

/-- Relates the $\alpha$-power sum of `contractFirstTwo p` to the $\alpha$-power sum of `p`. -/
theorem sum_rpow_contractFirstTwo (α : ℝ) {m : ℕ} (p : Fin (m + 3) → ℝ) :
    ∑ i, contractFirstTwo p i ^ α =
      (p 0 + p 1) ^ α + ∑ i : Fin (m + 1), p i.succ.succ ^ α := by
  rw [Fin.sum_univ_succ, contractFirstTwo_zero]
  simp only [contractFirstTwo_succ]

/-- For every $\alpha \in \mathbb{R}$, `degreeAlphaEntropy α` is $\alpha$-recursive on
$\Gamma^\circ$. -/
theorem isAlphaRecursive_degreeAlphaEntropy (α : ℝ) :
    IsAlphaRecursive α (degreeAlphaEntropy α) := by
  intro m p hp
  have hp0 : 0 < p 0 := ((mem_openProbSimplex_iff.mp hp).1 0).1
  have hp1 : 0 < p 1 := ((mem_openProbSimplex_iff.mp hp).1 1).1
  have hp01 : 0 < p 0 + p 1 := add_first_two_pos_of_mem_openProbSimplex hp
  by_cases hα1 : α = 1
  · subst hα1
    have hsum_c :
        ∑ i : Fin (m + 2), contractFirstTwo p i * Real.log (contractFirstTwo p i) =
          (p 0 + p 1) * Real.log (p 0 + p 1) +
            ∑ i : Fin (m + 1), p i.succ.succ * Real.log (p i.succ.succ) := by
      rw [Fin.sum_univ_succ, contractFirstTwo_zero]
      simp only [contractFirstTwo_succ]
    rw [degreeAlphaEntropy_one, degreeAlphaEntropy_one, degreeAlphaEntropy_one,
      Real.rpow_one, hsum_c, sum_fin_succ_succ (fun i ↦ p i * Real.log (p i)), Fin.sum_univ_two,
      normalizeFirstTwo_zero, normalizeFirstTwo_one,
      Real.log_div hp0.ne' hp01.ne', Real.log_div hp1.ne' hp01.ne']
    have hpow01 : p 0 + p 1 ≠ 0 := hp01.ne'
    have hnorm :
        (p 0 + p 1) *
            (-(Real.log 2)⁻¹ *
              (p 0 / (p 0 + p 1) * (Real.log (p 0) - Real.log (p 0 + p 1)) +
                p 1 / (p 0 + p 1) * (Real.log (p 1) - Real.log (p 0 + p 1)))) =
          -(Real.log 2)⁻¹ *
            (p 0 * Real.log (p 0) + p 1 * Real.log (p 1) -
              (p 0 + p 1) * Real.log (p 0 + p 1)) := by
      field_simp [hpow01]
      ring
    rw [hnorm]
    ring
  · have hpow01 : (p 0 + p 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hp01 α).ne'
    rw [degreeAlphaEntropy_of_ne_one hα1, degreeAlphaEntropy_of_ne_one hα1,
      degreeAlphaEntropy_of_ne_one hα1, sum_rpow_contractFirstTwo,
      sum_fin_succ_succ (fun i ↦ p i ^ α), Fin.sum_univ_two, normalizeFirstTwo_zero,
      normalizeFirstTwo_one, Real.div_rpow hp0.le hp01.le, Real.div_rpow hp1.le hp01.le]
    have hnorm :
        (p 0 + p 1) ^ α *
            (((2 : ℝ) ^ (1 - α) - 1)⁻¹ *
              (p 0 ^ α / (p 0 + p 1) ^ α + p 1 ^ α / (p 0 + p 1) ^ α - 1)) =
          ((2 : ℝ) ^ (1 - α) - 1)⁻¹ * (p 0 ^ α + p 1 ^ α - (p 0 + p 1) ^ α) := by
      field_simp [hpow01]
    rw [hnorm]
    ring

/-- For every $\alpha \in \mathbb{R}$, `firstCoordPowerDefect α` is $\alpha$-recursive on
$\Gamma^\circ$. -/
theorem isAlphaRecursive_firstCoordPowerDefect (α : ℝ) :
    IsAlphaRecursive α (firstCoordPowerDefect α) := by
  intro m p hp
  have hp0 : 0 < p 0 := ((mem_openProbSimplex_iff.mp hp).1 0).1
  have hp01 : 0 < p 0 + p 1 := add_first_two_pos_of_mem_openProbSimplex hp
  have hpow01 : (p 0 + p 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hp01 α).ne'
  rw [firstCoordPowerDefect_succ, firstCoordPowerDefect_succ, firstCoordPowerDefect_succ,
    contractFirstTwo_zero, normalizeFirstTwo_zero, Real.div_rpow hp0.le hp01.le, mul_sub, mul_one,
    mul_div_cancel₀ _ hpow01]
  ring

/-- For every $\alpha, a, b \in \mathbb{R}$, `parametricEntropyModel α a b` is
$\alpha$-recursive. -/
theorem isAlphaRecursive_parametricEntropyModel (α a b : ℝ) :
    IsAlphaRecursive α (parametricEntropyModel α a b) :=
  ((isAlphaRecursive_degreeAlphaEntropy α).const_mul a).add
    ((isAlphaRecursive_firstCoordPowerDefect α).const_mul b)

/-- For every $\alpha \in \mathbb{R}$, `degreeAlphaEntropy α` is $3$-semi-symmetric. -/
theorem isThreeSemiSymmetric_degreeAlphaEntropy (α : ℝ) :
    IsThreeSemiSymmetric (degreeAlphaEntropy α) := by
  intro p _
  have heq : swapSecondThird p = p ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i
    fin_cases i <;> rfl
  rw [heq, degreeAlphaEntropy_comp_equiv]

/-- For every $\alpha \in \mathbb{R}$, `firstCoordPowerDefect α` is $3$-semi-symmetric. -/
theorem isThreeSemiSymmetric_firstCoordPowerDefect (α : ℝ) :
    IsThreeSemiSymmetric (firstCoordPowerDefect α) := by
  intro p _
  rw [firstCoordPowerDefect_succ, firstCoordPowerDefect_succ, swapSecondThird_zero]

/-- For every $\alpha, a, b \in \mathbb{R}$, `parametricEntropyModel α a b` is
$3$-semi-symmetric. -/
theorem isThreeSemiSymmetric_parametricEntropyModel (α a b : ℝ) :
    IsThreeSemiSymmetric (parametricEntropyModel α a b) :=
  ((isThreeSemiSymmetric_degreeAlphaEntropy α).const_mul a).add
    ((isThreeSemiSymmetric_firstCoordPowerDefect α).const_mul b)

end DegreeAlphaEntropy

end Papers.arxiv_1307_0656

end
