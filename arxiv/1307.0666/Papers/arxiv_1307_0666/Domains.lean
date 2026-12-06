module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eszter Gselmann, "Stability type results concerning the fundamental equation of information of
multiplicative type", arXiv:1307.0666 (v1), https://arxiv.org/abs/1307.0666 (DOI:
10.4064/cm114-1-4). Original paper copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt

/-!
# Vector Probability Domains and Simplices (`arXiv:1307.0666v1`)

This module formalizes the componentwise vector domains, probability simplices, and simplicial
operations used in Eszter Gselmann's paper *"Stability type results concerning the fundamental
equation of information of multiplicative type"* (`arXiv:1307.0666v1`).

## Main declarations

- `Papers.arxiv_1307_0666.unitBoxVec`, `Papers.arxiv_1307_0666.openUnitBoxVec`,
  `Papers.arxiv_1307_0666.halfOpenUnitBoxVec`, `Papers.arxiv_1307_0666.posOrthantVec`:
  componentwise unit boxes $[0, 1]^k$, $]0, 1[^k$, $[0, 1[^k$ and the positive orthant
  $\mathbb{R}^{k+}$.
- `Papers.arxiv_1307_0666.subsimplexVec`: the 2-variable subsimplex domain
  $D_k = \{(x, y) \in [0, 1[^k \times [0, 1[^k \mid x + y \le \mathbf{1}\}$.
- `Papers.arxiv_1307_0666.probSimplexVec`, `Papers.arxiv_1307_0666.openProbSimplexVec`:
  the $n$-outcome vector probability simplex $\Gamma_n$ and its open interior.
- `Papers.arxiv_1307_0666.contractFirstTwoVec`, `Papers.arxiv_1307_0666.normalizeFirstTwoVec`,
  `Papers.arxiv_1307_0666.swapSecondThirdVec`: simplicial operations appearing in $M$-recursivity
  and 3-semisymmetry of information measures.
- Closure, algebraic, and rational-identity lemmas for the unit boxes, subsimplex $D_k$, and
  probability simplices $\Gamma_n$, together with non-vacuity and non-tautology witnesses.

## Source correspondence

- Section 1 (`main.tex`, lines 69–81): $\Gamma_n$, $D_k$, $\mathbb{R}^{k+}$, and componentwise
  vector notation (`probSimplexVec`, `subsimplexVec`, `posOrthantVec`).
- Section 1 (`main.tex`, lines 129–152, Definitions 1.1–1.2): simplicial contractions,
  normalizations, and coordinate swaps underlying $M$-recursivity and 3-semisymmetry
  (`contractFirstTwoVec`, `normalizeFirstTwoVec`, `swapSecondThirdVec`).
- Section 3 (`main.tex`, lines 207–231, proof of Theorem 3.1): domain substitutions
  $(1 - p, pq) \in D_k$ and rational identities for $r = (1 - p) / (1 - pq)$ and
  $s = (1 - q) / (1 - pq)$.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1307_0666

/-! ### Componentwise Unit Boxes and Positive Orthant -/

/-- The closed componentwise unit box $[0, 1]^k \subseteq \mathbb{R}^k$. -/
@[expose, nolint defsWithUnderscore] def unitBoxVec (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

lemma unitBoxVec_def (k : ℕ) :
    unitBoxVec k = {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
lemma mem_unitBoxVec_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ unitBoxVec k ↔ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The open componentwise unit box $]0, 1[^k \subseteq \mathbb{R}^k$. -/
@[expose, nolint defsWithUnderscore] def openUnitBoxVec (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1}

lemma openUnitBoxVec_def (k : ℕ) :
    openUnitBoxVec k = {x | ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp, grind =]
lemma mem_openUnitBoxVec_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ openUnitBoxVec k ↔ ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

/-- The half-open componentwise unit box $[0, 1[^k \subseteq \mathbb{R}^k$. -/
@[expose, nolint defsWithUnderscore] def halfOpenUnitBoxVec (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ j, x j ∈ Set.Ico (0 : ℝ) 1}

lemma halfOpenUnitBoxVec_def (k : ℕ) :
    halfOpenUnitBoxVec k = {x | ∀ j, x j ∈ Set.Ico (0 : ℝ) 1} := by rfl

@[simp, grind =]
lemma mem_halfOpenUnitBoxVec_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ halfOpenUnitBoxVec k ↔ ∀ j, x j ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

/-- The componentwise positive orthant
$\mathbb{R}^{k+} = \{x \in \mathbb{R}^k \mid x > \mathbf{0}\}$. -/
@[expose, nolint defsWithUnderscore] def posOrthantVec (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ j, 0 < x j}

lemma posOrthantVec_def (k : ℕ) :
    posOrthantVec k = {x | ∀ j, 0 < x j} := by rfl

@[simp, grind =]
lemma mem_posOrthantVec_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ posOrthantVec k ↔ ∀ j, 0 < x j := Iff.rfl

/-- The zero vector belongs to $[0, 1]^k$. -/
lemma zero_mem_unitBoxVec {k : ℕ} : (0 : Fin k → ℝ) ∈ unitBoxVec k := by
  intro j
  simp

/-- The constant-one vector belongs to $[0, 1]^k$. -/
lemma one_mem_unitBoxVec {k : ℕ} : (1 : Fin k → ℝ) ∈ unitBoxVec k := by
  intro j
  simp

/-- The closed unit box $[0, 1]^k$ is closed under componentwise multiplication. -/
lemma mul_mem_unitBoxVec {k : ℕ} {x y : Fin k → ℝ}
    (hx : x ∈ unitBoxVec k) (hy : y ∈ unitBoxVec k) :
    x * y ∈ unitBoxVec k := by
  intro j
  have hxj := hx j
  have hyj := hy j
  simp only [Pi.mul_apply, Set.mem_Icc]
  exact ⟨mul_nonneg hxj.1 hyj.1, by nlinarith [hxj.1, hxj.2, hyj.1, hyj.2]⟩

/-- Reflection $x \mapsto \mathbf{1} - x$ preserves membership in $[0, 1]^k$. -/
lemma one_sub_mem_unitBoxVec_iff {k : ℕ} {x : Fin k → ℝ} :
    1 - x ∈ unitBoxVec k ↔ x ∈ unitBoxVec k := by
  simp only [mem_unitBoxVec_iff, Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
  constructor <;> intro h j <;> constructor <;> linarith [(h j).1, (h j).2]

/-- Componentwise square root preserves membership in $[0, 1]^k$. -/
lemma sqrt_mem_unitBoxVec {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ unitBoxVec k) :
    (fun j ↦ Real.sqrt (x j)) ∈ unitBoxVec k := by
  intro j
  exact ⟨Real.sqrt_nonneg (x j), Real.sqrt_le_one.mpr (hx j).2⟩

/-- The open unit box $]0, 1[^k$ is a subset of the half-open unit box $[0, 1[^k$. -/
lemma openUnitBoxVec_subset_halfOpenUnitBoxVec (k : ℕ) :
    openUnitBoxVec k ⊆ halfOpenUnitBoxVec k :=
  fun _ hx j ↦ Set.Ioo_subset_Ico_self (hx j)

/-- The half-open unit box $[0, 1[^k$ is a subset of the closed unit box $[0, 1]^k$. -/
lemma halfOpenUnitBoxVec_subset_unitBoxVec (k : ℕ) :
    halfOpenUnitBoxVec k ⊆ unitBoxVec k :=
  fun _ hx j ↦ Set.Ico_subset_Icc_self (hx j)

/-- The open unit box $]0, 1[^k$ is a subset of the closed unit box $[0, 1]^k$. -/
lemma openUnitBoxVec_subset_unitBoxVec (k : ℕ) :
    openUnitBoxVec k ⊆ unitBoxVec k :=
  (openUnitBoxVec_subset_halfOpenUnitBoxVec k).trans (halfOpenUnitBoxVec_subset_unitBoxVec k)

/-- The open unit box $]0, 1[^k$ is a subset of the positive orthant $\mathbb{R}^{k+}$. -/
lemma openUnitBoxVec_subset_posOrthantVec (k : ℕ) :
    openUnitBoxVec k ⊆ posOrthantVec k :=
  fun _ hx j ↦ (hx j).1

/-- Reflection $x \mapsto \mathbf{1} - x$ preserves membership in $]0, 1[^k$. -/
lemma one_sub_mem_openUnitBoxVec_iff {k : ℕ} {x : Fin k → ℝ} :
    1 - x ∈ openUnitBoxVec k ↔ x ∈ openUnitBoxVec k := by
  simp only [mem_openUnitBoxVec_iff, Pi.sub_apply, Pi.one_apply, Set.mem_Ioo]
  constructor <;> intro h j <;> constructor <;> linarith [(h j).1, (h j).2]

/-- The open unit box $]0, 1[^k$ is closed under componentwise multiplication. -/
lemma mul_mem_openUnitBoxVec {k : ℕ} {x y : Fin k → ℝ}
    (hx : x ∈ openUnitBoxVec k) (hy : y ∈ openUnitBoxVec k) :
    x * y ∈ openUnitBoxVec k := by
  intro j
  have hxj := hx j
  have hyj := hy j
  simp only [Pi.mul_apply, Set.mem_Ioo]
  refine ⟨mul_pos hxj.1 hyj.1, ?_⟩
  nlinarith [hxj.1, hxj.2, hyj.1, hyj.2]

/-- If $\mathbf{0} \le x \le y$ componentwise, then $x / y \in [0, 1]^k$ (using Lean's convention
$0 / 0 = 0$). -/
lemma div_mem_unitBoxVec_of_le {k : ℕ} {x y : Fin k → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hxy : ∀ j, x j ≤ y j) :
    x / y ∈ unitBoxVec k := by
  intro j
  have hxj := hx j
  have hxyj := hxy j
  have hyj : 0 ≤ y j := le_trans hxj hxyj
  simp only [Pi.div_apply, Set.mem_Icc]
  refine ⟨div_nonneg hxj hyj, ?_⟩
  rcases hyj.eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact (div_le_one hpos).mpr hxyj

/-! ### The Subsimplex Domain $D_k$ and Rational Identities -/

/-- The 2-variable vector subsimplex domain
$D_k = \{(x, y) \in [0, 1[^k \times [0, 1[^k \mid x + y \le \mathbf{1}\}$. -/
@[expose, nolint defsWithUnderscore] def subsimplexVec (k : ℕ) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  {p | (∀ j, p.1 j ∈ Set.Ico (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Set.Ico (0 : ℝ) 1) ∧
    ∀ j, p.1 j + p.2 j ≤ 1}

lemma subsimplexVec_def (k : ℕ) :
    subsimplexVec k = {p | (∀ j, p.1 j ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ j, p.2 j ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j, p.1 j + p.2 j ≤ 1} := by rfl

@[simp, grind =]
lemma mem_subsimplexVec_iff {k : ℕ} {p : (Fin k → ℝ) × (Fin k → ℝ)} :
    p ∈ subsimplexVec k ↔ (∀ j, p.1 j ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ j, p.2 j ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j, p.1 j + p.2 j ≤ 1 := Iff.rfl

/-- The subsimplex domain $D_k$ is symmetric in its two vector arguments. -/
lemma swap_mem_subsimplexVec {k : ℕ} {x y : Fin k → ℝ} (h : (x, y) ∈ subsimplexVec k) :
    (y, x) ∈ subsimplexVec k := by
  refine ⟨h.2.1, h.1, fun j ↦ ?_⟩
  linarith [h.2.2 j]

/-- The first component of a pair in $D_k$ lies in $[0, 1]^k$. -/
lemma fst_mem_unitBoxVec_of_mem_subsimplexVec {k : ℕ} {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : p ∈ subsimplexVec k) :
    p.1 ∈ unitBoxVec k :=
  fun j ↦ Set.Ico_subset_Icc_self (hp.1 j)

/-- The second component of a pair in $D_k$ lies in $[0, 1]^k$. -/
lemma snd_mem_unitBoxVec_of_mem_subsimplexVec {k : ℕ} {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : p ∈ subsimplexVec k) :
    p.2 ∈ unitBoxVec k :=
  fun j ↦ Set.Ico_subset_Icc_self (hp.2.1 j)

/-- For $(x, y) \in D_k$, every coordinate of $\mathbf{1} - x$ is strictly positive. -/
lemma one_sub_fst_pos_of_mem_subsimplexVec {k : ℕ} {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : p ∈ subsimplexVec k) (j : Fin k) :
    0 < 1 - p.1 j := by
  linarith [(hp.1 j).2]

/-- For $(x, y) \in D_k$, the vector $\mathbf{1} - x$ lies in $[0, 1]^k$. -/
lemma one_sub_fst_mem_unitBoxVec_of_mem_subsimplexVec {k : ℕ} {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : p ∈ subsimplexVec k) :
    1 - p.1 ∈ unitBoxVec k :=
  one_sub_mem_unitBoxVec_iff.mpr (fst_mem_unitBoxVec_of_mem_subsimplexVec hp)

/-- For $(x, y) \in D_k$, the componentwise quotient $y / (\mathbf{1} - x)$ lies in $[0, 1]^k$. -/
lemma div_one_sub_fst_mem_unitBoxVec_of_mem_subsimplexVec {k : ℕ} {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : p ∈ subsimplexVec k) :
    p.2 / (1 - p.1) ∈ unitBoxVec k := by
  refine div_mem_unitBoxVec_of_le (fun j ↦ (hp.2.1 j).1) (fun j ↦ ?_)
  simp only [Pi.sub_apply, Pi.one_apply]
  linarith [hp.2.2 j]

/-- For $p \in ]0, 1[^k$ and $q \in [0, 1]^k$, the pair $(\mathbf{1} - p, p q)$ belongs to $D_k$.
-/
lemma one_sub_mul_mem_subsimplexVec {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ unitBoxVec k) :
    (1 - p, p * q) ∈ subsimplexVec k := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hpj := hp j
    simp only [Pi.sub_apply, Pi.one_apply, Set.mem_Ico]
    exact ⟨by linarith [hpj.2], by linarith [hpj.1]⟩
  · have hpj := hp j
    have hqj := hq j
    simp only [Pi.mul_apply, Set.mem_Ico]
    exact ⟨mul_nonneg hpj.1.le hqj.1, by nlinarith [hpj.1, hpj.2, hqj.1, hqj.2]⟩
  · have hpj := hp j
    have hqj := hq j
    simp only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply]
    nlinarith [hpj.1, hqj.2]

/-- For $p \in ]0, 1[^k$ and $q \in [0, 1]^k$, every coordinate of $\mathbf{1} - p q$ is strictly
positive. -/
lemma one_sub_mul_pos {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ unitBoxVec k) (j : Fin k) :
    0 < 1 - p j * q j := by
  have hpj := hp j
  have hqj := hq j
  nlinarith [hpj.1, hpj.2, hqj.1, hqj.2]

/-- For $p, q \in ]0, 1[^k$, the componentwise quotient $(\mathbf{1} - p) / (\mathbf{1} - p q)$
lies in $]0, 1[^k$. -/
lemma one_sub_div_one_sub_mul_mem_openUnitBoxVec {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ openUnitBoxVec k) :
    (fun j ↦ (1 - p j) / (1 - p j * q j)) ∈ openUnitBoxVec k := by
  intro j
  have hpj := hp j
  have hqj := hq j
  have hden : 0 < 1 - p j * q j := one_sub_mul_pos hp (openUnitBoxVec_subset_unitBoxVec k hq) j
  refine ⟨div_pos (by linarith [hpj.2]) hden, (div_lt_one hden).mpr ?_⟩
  nlinarith [hpj.1, hqj.2]

/-- Rational identity $(\mathbf{1} - p q) \cdot r = \mathbf{1} - p$ for
$r = (\mathbf{1} - p) / (\mathbf{1} - p q)$. -/
lemma one_sub_mul_mul_one_sub_div_one_sub_mul {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ unitBoxVec k) :
    (1 - p * q) * ((1 - p) / (1 - p * q)) = 1 - p := by
  funext j
  have hne : 1 - p j * q j ≠ 0 := (one_sub_mul_pos hp hq j).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.div_apply]
  field_simp [hne]

/-- Rational identity $(\mathbf{1} - p q) \cdot s = \mathbf{1} - q$ for
$s = (\mathbf{1} - q) / (\mathbf{1} - p q)$. -/
lemma one_sub_mul_mul_one_sub_snd_div_one_sub_mul {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ unitBoxVec k) :
    (1 - p * q) * ((1 - q) / (1 - p * q)) = 1 - q := by
  funext j
  have hne : 1 - p j * q j ≠ 0 := (one_sub_mul_pos hp hq j).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.div_apply]
  field_simp [hne]

/-- Rational identity $\mathbf{1} - r = p \cdot s$ for
$r = (\mathbf{1} - p) / (\mathbf{1} - p q)$ and $s = (\mathbf{1} - q) / (\mathbf{1} - p q)$. -/
lemma one_sub_one_sub_div_one_sub_mul {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ unitBoxVec k) :
    1 - (1 - p) / (1 - p * q) = p * ((1 - q) / (1 - p * q)) := by
  funext j
  have hne : 1 - p j * q j ≠ 0 := (one_sub_mul_pos hp hq j).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.div_apply]
  field_simp [hne]
  ring

/-- Rational identity $\mathbf{1} - r q = s$ for
$r = (\mathbf{1} - p) / (\mathbf{1} - p q)$ and $s = (\mathbf{1} - q) / (\mathbf{1} - p q)$. -/
lemma one_sub_one_sub_div_one_sub_mul_mul {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ unitBoxVec k) :
    1 - (1 - p) / (1 - p * q) * q = (1 - q) / (1 - p * q) := by
  funext j
  have hne : 1 - p j * q j ≠ 0 := (one_sub_mul_pos hp hq j).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.div_apply]
  field_simp [hne]
  ring

/-- Rational identity $(\mathbf{1} - r) / (\mathbf{1} - r q) = p$ for
$r = (\mathbf{1} - p) / (\mathbf{1} - p q)$ and $p, q \in ]0, 1[^k$. -/
lemma one_sub_div_one_sub_mul_involutive {k : ℕ} {p q : Fin k → ℝ}
    (hp : p ∈ openUnitBoxVec k) (hq : q ∈ openUnitBoxVec k) :
    (1 - (1 - p) / (1 - p * q)) / (1 - (1 - p) / (1 - p * q) * q) = p := by
  have hq_box := openUnitBoxVec_subset_unitBoxVec k hq
  rw [one_sub_one_sub_div_one_sub_mul hp hq_box, one_sub_one_sub_div_one_sub_mul_mul hp hq_box]
  funext j
  have hsne : (1 - q j) / (1 - p j * q j) ≠ 0 :=
    (div_pos (by linarith [(hq j).2]) (one_sub_mul_pos hp hq_box j)).ne'
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.div_apply]
  exact mul_div_cancel_right₀ (p j) hsne

/-! ### Vector Probability Simplices $\Gamma_n$ and Simplicial Operations -/

/-- **Definition 1.1** (`main.tex:70-72`, `main.tex:129-131`): the $n$-outcome $k$-dimensional
vector probability simplex
$\Gamma_n = \{(p_1, \dots, p_n) \in (\mathbb{R}^k)^n \mid p_i \ge \mathbf{0}, \sum_{i=1}^n p_i =
\mathbf{1}\}$, serving as the domain of an information measure $I_n : \Gamma_n \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def probSimplexVec (k n : ℕ) : Set (Fin n → Fin k → ℝ) :=
  {p | (∀ i j, 0 ≤ p i j) ∧ ∑ i, p i = 1}

lemma probSimplexVec_def (k n : ℕ) :
    probSimplexVec k n = {p | (∀ i j, 0 ≤ p i j) ∧ ∑ i, p i = 1} := by rfl

@[simp, grind =]
lemma mem_probSimplexVec_iff {k n : ℕ} {p : Fin n → Fin k → ℝ} :
    p ∈ probSimplexVec k n ↔ (∀ i j, 0 ≤ p i j) ∧ ∑ i, p i = 1 := Iff.rfl

/-- The open $n$-outcome $k$-dimensional vector probability simplex, requiring every coordinate to
lie in $]0, 1[$. -/
@[expose, nolint defsWithUnderscore]
def openProbSimplexVec (k n : ℕ) : Set (Fin n → Fin k → ℝ) :=
  {p | (∀ i j, p i j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1}

lemma openProbSimplexVec_def (k n : ℕ) :
    openProbSimplexVec k n = {p | (∀ i j, p i j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1} := by rfl

@[simp, grind =]
lemma mem_openProbSimplexVec_iff {k n : ℕ} {p : Fin n → Fin k → ℝ} :
    p ∈ openProbSimplexVec k n ↔ (∀ i j, p i j ∈ Set.Ioo (0 : ℝ) 1) ∧ ∑ i, p i = 1 := Iff.rfl

/-- Simplicial contraction merging the first two vector probabilities:
$(p_1, p_2, p_3, \dots, p_n) \mapsto (p_1 + p_2, p_3, \dots, p_n)$. -/
@[nolint defsWithUnderscore]
def contractFirstTwoVec {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) : Fin (m + 2) → Fin k → ℝ :=
  Fin.cons (p 0 + p 1) (fun i ↦ p i.succ.succ)

lemma contractFirstTwoVec_def {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) :
    contractFirstTwoVec p = Fin.cons (p 0 + p 1) (fun i ↦ p i.succ.succ) := by rfl

@[simp, grind =]
lemma contractFirstTwoVec_zero {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) :
    contractFirstTwoVec p 0 = p 0 + p 1 := by rfl

@[simp, grind =]
lemma contractFirstTwoVec_succ {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) (i : Fin (m + 1)) :
    contractFirstTwoVec p i.succ = p i.succ.succ := by rfl

/-- Componentwise normalization of the first two vector probabilities:
$(p_1, \dots, p_n) \mapsto \bigl(p_1 / (p_1 + p_2),\, p_2 / (p_1 + p_2)\bigr)$, following Lean's
convention $0 / (0 + 0) = 0$. -/
@[nolint defsWithUnderscore]
def normalizeFirstTwoVec {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) : Fin 2 → Fin k → ℝ :=
  ![fun j ↦ p 0 j / (p 0 j + p 1 j), fun j ↦ p 1 j / (p 0 j + p 1 j)]

lemma normalizeFirstTwoVec_def {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) :
    normalizeFirstTwoVec p =
      ![fun j ↦ p 0 j / (p 0 j + p 1 j), fun j ↦ p 1 j / (p 0 j + p 1 j)] := by rfl

@[simp, grind =]
lemma normalizeFirstTwoVec_zero {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) (j : Fin k) :
    normalizeFirstTwoVec p 0 j = p 0 j / (p 0 j + p 1 j) := by rfl

@[simp, grind =]
lemma normalizeFirstTwoVec_one {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) (j : Fin k) :
    normalizeFirstTwoVec p 1 j = p 1 j / (p 0 j + p 1 j) := by rfl

/-- Swap of the second and third components of a 3-tuple of vector probabilities:
$(p_1, p_2, p_3) \mapsto (p_1, p_3, p_2)$. -/
@[nolint defsWithUnderscore]
def swapSecondThirdVec {k : ℕ} (p : Fin 3 → Fin k → ℝ) : Fin 3 → Fin k → ℝ :=
  ![p 0, p 2, p 1]

lemma swapSecondThirdVec_def {k : ℕ} (p : Fin 3 → Fin k → ℝ) :
    swapSecondThirdVec p = ![p 0, p 2, p 1] := by rfl

@[simp, grind =]
lemma swapSecondThirdVec_zero {k : ℕ} (p : Fin 3 → Fin k → ℝ) :
    swapSecondThirdVec p 0 = p 0 := by rfl

@[simp, grind =]
lemma swapSecondThirdVec_one {k : ℕ} (p : Fin 3 → Fin k → ℝ) :
    swapSecondThirdVec p 1 = p 2 := by rfl

@[simp, grind =]
lemma swapSecondThirdVec_two {k : ℕ} (p : Fin 3 → Fin k → ℝ) :
    swapSecondThirdVec p 2 = p 1 := by rfl

/-- The open vector probability simplex is contained in the closed vector probability simplex. -/
lemma openProbSimplexVec_subset_probSimplexVec (k n : ℕ) :
    openProbSimplexVec k n ⊆ probSimplexVec k n :=
  fun _ hp ↦ ⟨fun i j ↦ (hp.1 i j).1.le, hp.2⟩

/-- For $n \ge 2$, the uniform vector distribution $(1/n, \dots, 1/n)$ lies in the open simplex. -/
lemma uniform_mem_openProbSimplexVec {k n : ℕ} (hn : 2 ≤ n) :
    (fun _ : Fin n ↦ fun _ : Fin k ↦ (1 : ℝ) / n) ∈ openProbSimplexVec k n := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  refine ⟨fun _ _ ↦ ⟨div_pos one_pos hn_pos, (div_lt_one hn_pos).mpr (by linarith)⟩, ?_⟩
  funext j
  simp [Finset.sum_apply, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']

/-- Every coordinate of a point in $\Gamma_n$ is at most $1$. -/
lemma mem_probSimplexVec_le_one {k n : ℕ} {p : Fin n → Fin k → ℝ}
    (hp : p ∈ probSimplexVec k n) (i : Fin n) (j : Fin k) :
    p i j ≤ 1 := by
  have hsum : (∑ i' : Fin n, p i' j) = 1 := by
    have h := congr_fun hp.2 j
    simpa [Finset.sum_apply] using h
  calc
    p i j ≤ ∑ i' : Fin n, p i' j :=
      Finset.single_le_sum (fun i' _ ↦ hp.1 i' j) (Finset.mem_univ i)
    _ = 1 := hsum

/-- Each vector component $p_i$ of a point $p \in \Gamma_n$ lies in $[0, 1]^k$. -/
lemma mem_probSimplexVec_unitBoxVec {k n : ℕ} {p : Fin n → Fin k → ℝ}
    (hp : p ∈ probSimplexVec k n) (i : Fin n) :
    p i ∈ unitBoxVec k :=
  fun j ↦ ⟨hp.1 i j, mem_probSimplexVec_le_one hp i j⟩

/-- Contracting the first two components preserves the total sum of a vector tuple. -/
private lemma sum_contractFirstTwoVec {k m : ℕ} (p : Fin (m + 3) → Fin k → ℝ) :
    ∑ i, contractFirstTwoVec p i = ∑ i, p i := by
  rw [Fin.sum_univ_succ, contractFirstTwoVec_zero]
  simp only [contractFirstTwoVec_succ]
  rw [add_assoc, ← Fin.succ_zero_eq_one,
    ← Fin.sum_univ_succ (fun i : Fin (m + 2) ↦ p i.succ), ← Fin.sum_univ_succ]

/-- Swapping the second and third components of a 3-tuple preserves the total sum. -/
private lemma sum_swapSecondThirdVec {k : ℕ} (p : Fin 3 → Fin k → ℝ) :
    ∑ i, swapSecondThirdVec p i = ∑ i, p i := by
  simp only [Fin.sum_univ_three, swapSecondThirdVec_zero, swapSecondThirdVec_one,
    swapSecondThirdVec_two]
  exact add_right_comm (p 0) (p 2) (p 1)

/-- Simplicial contraction maps $\Gamma_{m + 3}$ into $\Gamma_{m + 2}$. -/
lemma contractFirstTwoVec_mem_probSimplexVec {k m : ℕ} {p : Fin (m + 3) → Fin k → ℝ}
    (hp : p ∈ probSimplexVec k (m + 3)) :
    contractFirstTwoVec p ∈ probSimplexVec k (m + 2) := by
  refine ⟨fun i j ↦ ?_, by rw [sum_contractFirstTwoVec, hp.2]⟩
  refine Fin.cases ?_ (fun i' ↦ hp.1 i'.succ.succ j) i
  exact add_nonneg (hp.1 0 j) (hp.1 1 j)

/-- Normalization of the first two vector probabilities maps $\Gamma_{m + 3}$ into $\Gamma_2$
whenever every coordinate of $p_1 + p_2$ is nonzero. -/
lemma normalizeFirstTwoVec_mem_probSimplexVec {k m : ℕ} {p : Fin (m + 3) → Fin k → ℝ}
    (hp : p ∈ probSimplexVec k (m + 3)) (hne : ∀ j, p 0 j + p 1 j ≠ 0) :
    normalizeFirstTwoVec p ∈ probSimplexVec k 2 := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ Fin.elim0 i'') i') i
    · exact div_nonneg (hp.1 0 j) (add_nonneg (hp.1 0 j) (hp.1 1 j))
    · exact div_nonneg (hp.1 1 j) (add_nonneg (hp.1 0 j) (hp.1 1 j))
  · funext j
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, normalizeFirstTwoVec_zero,
      normalizeFirstTwoVec_one]
    rw [← add_div, div_self (hne j)]

/-- Swapping the second and third entries preserves $\Gamma_3$. -/
lemma swapSecondThirdVec_mem_probSimplexVec {k : ℕ} {p : Fin 3 → Fin k → ℝ}
    (hp : p ∈ probSimplexVec k 3) :
    swapSecondThirdVec p ∈ probSimplexVec k 3 := by
  refine ⟨fun i j ↦ ?_, by rw [sum_swapSecondThirdVec, hp.2]⟩
  refine Fin.cases (hp.1 0 j) (fun i' ↦ Fin.cases (hp.1 2 j)
    (fun i'' ↦ Fin.cases (hp.1 1 j) (fun i''' ↦ Fin.elim0 i''') i'') i') i

/-- Simplicial contraction maps the open simplex of length $m + 3$ into the open simplex of length
$m + 2$. -/
lemma contractFirstTwoVec_mem_openProbSimplexVec {k m : ℕ} {p : Fin (m + 3) → Fin k → ℝ}
    (hp : p ∈ openProbSimplexVec k (m + 3)) :
    contractFirstTwoVec p ∈ openProbSimplexVec k (m + 2) := by
  refine ⟨fun i j ↦ ?_, by rw [sum_contractFirstTwoVec, hp.2]⟩
  refine Fin.cases ?_ (fun i' ↦ hp.1 i'.succ.succ j) i
  simp only [contractFirstTwoVec_zero, Pi.add_apply, Set.mem_Ioo]
  refine ⟨add_pos (hp.1 0 j).1 (hp.1 1 j).1, ?_⟩
  have hsum : (∑ i' : Fin (m + 3), p i' j) = 1 := by
    have h := congr_fun hp.2 j
    simpa [Finset.sum_apply] using h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hsum
  have htail : 0 ≤ ∑ i' : Fin m, p i'.succ.succ.succ j :=
    Finset.sum_nonneg (fun i' _ ↦ (hp.1 i'.succ.succ.succ j).1.le)
  have hp2 : 0 < p (Fin.succ 0).succ j := (hp.1 (Fin.succ 0).succ j).1
  linarith

/-- Normalization of the first two vector probabilities maps the open simplex of length $m + 3$
into the open 2-simplex. -/
lemma normalizeFirstTwoVec_mem_openProbSimplexVec {k m : ℕ} {p : Fin (m + 3) → Fin k → ℝ}
    (hp : p ∈ openProbSimplexVec k (m + 3)) :
    normalizeFirstTwoVec p ∈ openProbSimplexVec k 2 := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have h0 := (hp.1 0 j).1
    have h1 := (hp.1 1 j).1
    have hsum_pos : 0 < p 0 j + p 1 j := add_pos h0 h1
    refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun i'' ↦ Fin.elim0 i'') i') i
    · exact ⟨div_pos h0 hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩
    · exact ⟨div_pos h1 hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩
  · funext j
    have hne : p 0 j + p 1 j ≠ 0 := (add_pos (hp.1 0 j).1 (hp.1 1 j).1).ne'
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, normalizeFirstTwoVec_zero,
      normalizeFirstTwoVec_one]
    rw [← add_div, div_self hne]

/-- Swapping the second and third entries preserves the open 3-simplex. -/
lemma swapSecondThirdVec_mem_openProbSimplexVec {k : ℕ} {p : Fin 3 → Fin k → ℝ}
    (hp : p ∈ openProbSimplexVec k 3) :
    swapSecondThirdVec p ∈ openProbSimplexVec k 3 := by
  refine ⟨fun i j ↦ ?_, by rw [sum_swapSecondThirdVec, hp.2]⟩
  refine Fin.cases (hp.1 0 j) (fun i' ↦ Fin.cases (hp.1 2 j)
    (fun i'' ↦ Fin.cases (hp.1 1 j) (fun i''' ↦ Fin.elim0 i''') i'') i') i

/-- Characterization of membership of a 2-tuple `![x, y]` in $\Gamma_2$. -/
lemma vecCons_two_mem_probSimplexVec_iff {k : ℕ} {x y : Fin k → ℝ} :
    ![x, y] ∈ probSimplexVec k 2 ↔ (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ y j) ∧ x + y = 1 := by
  simp only [mem_probSimplexVec_iff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro ⟨hnn, hsum⟩
    exact ⟨hnn 0, hnn 1, hsum⟩
  · intro ⟨hx, hy, hsum⟩
    refine ⟨fun i j ↦ ?_, hsum⟩
    exact Fin.cases (hx j) (fun i' ↦ Fin.cases (hy j) (fun i'' ↦ Fin.elim0 i'') i') i

/-- Characterization of membership of a 3-tuple `![x, y, z]` in $\Gamma_3$. -/
lemma vecCons_three_mem_probSimplexVec_iff {k : ℕ} {x y z : Fin k → ℝ} :
    ![x, y, z] ∈ probSimplexVec k 3 ↔
      (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ y j) ∧ (∀ j, 0 ≤ z j) ∧ x + y + z = 1 := by
  simp only [mem_probSimplexVec_iff, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · intro ⟨hnn, hsum⟩
    exact ⟨hnn 0, hnn 1, hnn 2, hsum⟩
  · intro ⟨hx, hy, hz, hsum⟩
    refine ⟨fun i j ↦ ?_, hsum⟩
    exact Fin.cases (hx j) (fun i' ↦ Fin.cases (hy j)
      (fun i'' ↦ Fin.cases (hz j) (fun i''' ↦ Fin.elim0 i''') i'') i') i

/-- Characterization of membership of a 2-tuple `![x, y]` in the open 2-simplex. -/
lemma vecCons_two_mem_openProbSimplexVec_iff {k : ℕ} {x y : Fin k → ℝ} :
    ![x, y] ∈ openProbSimplexVec k 2 ↔
      x ∈ openUnitBoxVec k ∧ y ∈ openUnitBoxVec k ∧ x + y = 1 := by
  simp only [mem_openProbSimplexVec_iff, mem_openUnitBoxVec_iff, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro ⟨hmem, hsum⟩
    exact ⟨hmem 0, hmem 1, hsum⟩
  · intro ⟨hx, hy, hsum⟩
    refine ⟨fun i j ↦ ?_, hsum⟩
    exact Fin.cases (hx j) (fun i' ↦ Fin.cases (hy j) (fun i'' ↦ Fin.elim0 i'') i') i

/-- Characterization of membership of a 3-tuple `![x, y, z]` in the open 3-simplex. -/
lemma vecCons_three_mem_openProbSimplexVec_iff {k : ℕ} {x y z : Fin k → ℝ} :
    ![x, y, z] ∈ openProbSimplexVec k 3 ↔
      x ∈ openUnitBoxVec k ∧ y ∈ openUnitBoxVec k ∧ z ∈ openUnitBoxVec k ∧ x + y + z = 1 := by
  simp only [mem_openProbSimplexVec_iff, mem_openUnitBoxVec_iff, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  constructor
  · intro ⟨hmem, hsum⟩
    exact ⟨hmem 0, hmem 1, hmem 2, hsum⟩
  · intro ⟨hx, hy, hz, hsum⟩
    refine ⟨fun i j ↦ ?_, hsum⟩
    exact Fin.cases (hx j) (fun i' ↦ Fin.cases (hy j)
      (fun i'' ↦ Fin.cases (hz j) (fun i''' ↦ Fin.elim0 i''') i'') i') i

/-- Action of `contractFirstTwoVec` on a 3-tuple `![x, y, z]`. -/
lemma contractFirstTwoVec_vecCons_three {k : ℕ} (x y z : Fin k → ℝ) :
    contractFirstTwoVec ![x, y, z] = ![x + y, z] := by
  funext i
  exact Fin.cases rfl (fun i' ↦ Fin.cases rfl (fun i'' ↦ Fin.elim0 i'') i') i

/-- Action of `normalizeFirstTwoVec` on a 3-tuple `![x, y, z]`. -/
lemma normalizeFirstTwoVec_vecCons_three {k : ℕ} (x y z : Fin k → ℝ) :
    normalizeFirstTwoVec ![x, y, z] =
      ![fun j ↦ x j / (x j + y j), fun j ↦ y j / (x j + y j)] := by rfl

/-- Action of `swapSecondThirdVec` on a 3-tuple `![x, y, z]`. -/
lemma swapSecondThirdVec_vecCons_three {k : ℕ} (x y z : Fin k → ℝ) :
    swapSecondThirdVec ![x, y, z] = ![x, z, y] := by rfl

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- The open unit box $]0, 1[^k$ is nonempty for every $k \in \mathbb{N}$. -/
lemma nonempty_openUnitBoxVec (k : ℕ) : (openUnitBoxVec k).Nonempty :=
  ⟨fun _ ↦ (1 / 2 : ℝ), fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- The subsimplex domain $D_k$ is nonempty for every $k \in \mathbb{N}$. -/
lemma nonempty_subsimplexVec (k : ℕ) : (subsimplexVec k).Nonempty :=
  ⟨(fun _ ↦ (1 / 4 : ℝ), fun _ ↦ (1 / 4 : ℝ)),
    ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by norm_num⟩⟩

/-- The open vector probability simplex is nonempty whenever $n \ge 2$. -/
lemma nonempty_openProbSimplexVec {k n : ℕ} (hn : 2 ≤ n) :
    (openProbSimplexVec k n).Nonempty :=
  ⟨_, uniform_mem_openProbSimplexVec hn⟩

/-- For $k > 0$, the pair $(\mathbf{1}, \mathbf{1})$ does not belong to $D_k$. -/
lemma one_pair_notMem_subsimplexVec {k : ℕ} (hk : 0 < k) :
    ((1 : Fin k → ℝ), (1 : Fin k → ℝ)) ∉ subsimplexVec k := by
  intro h
  have hlt := (h.1 ⟨0, hk⟩).2
  simp at hlt

/-- For $k > 0$, the zero tuple does not belong to $\Gamma_{n + 1}$. -/
lemma zero_notMem_probSimplexVec_succ {k n : ℕ} (hk : 0 < k) :
    (0 : Fin (n + 1) → Fin k → ℝ) ∉ probSimplexVec k (n + 1) := by
  intro h
  have hsum := congr_fun h.2 ⟨0, hk⟩
  simp [Finset.sum_apply] at hsum

end Papers.arxiv_1307_0666
end
end
