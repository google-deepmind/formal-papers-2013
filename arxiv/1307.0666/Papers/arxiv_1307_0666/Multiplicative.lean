module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eszter Gselmann, "Stability type results concerning the fundamental equation of information of
multiplicative type", arXiv:1307.0666 (v1), https://arxiv.org/abs/1307.0666 (DOI:
10.4064/cm114-1-4). Original paper copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1307_0666.Domains

import Mathlib.Tactic.FinCases

/-!
# Multiplicative and Additive Functions on Vector Unit Boxes (`arXiv:1307.0666v1`)

This module formalizes multiplicative functions on the componentwise unit boxes $[0, 1]$ and
$[0, 1]^k$, functions additive on the subsimplex domain $D_k$, and the structural characterizations
in Section 1 and Remark 3.2 of Eszter Gselmann's paper *"Stability type results concerning the
fundamental equation of information of multiplicative type"* (`arXiv:1307.0666v1`).

## Main declarations

- `Papers.arxiv_1307_0666.IsMultOnUnitInterval`,
  `Papers.arxiv_1307_0666.isMultOnUnitInterval_def`,
  `Papers.arxiv_1307_0666.isMultOnUnitInterval_iff`: multiplicativity on $[0, 1]$.
- `Papers.arxiv_1307_0666.IsMultOnBox`, `Papers.arxiv_1307_0666.isMultOnBox_def`,
  `Papers.arxiv_1307_0666.isMultOnBox_iff`: componentwise multiplicativity on $[0, 1]^k$.
- `Papers.arxiv_1307_0666.IsAddOnSubsimplex`, `Papers.arxiv_1307_0666.isAddOnSubsimplex_def`,
  `Papers.arxiv_1307_0666.isAddOnSubsimplex_iff`: additivity on the subsimplex domain $D_k$.
- `Papers.arxiv_1307_0666.isMultOnUnitInterval_zero`,
  `Papers.arxiv_1307_0666.isMultOnUnitInterval_one`,
  `Papers.arxiv_1307_0666.isMultOnUnitInterval_id`,
  `Papers.arxiv_1307_0666.IsMultOnUnitInterval.mul`,
  `Papers.arxiv_1307_0666.isMultOnBox_zero`, `Papers.arxiv_1307_0666.isMultOnBox_one`,
  `Papers.arxiv_1307_0666.isMultOnBox_proj`, `Papers.arxiv_1307_0666.IsMultOnBox.mul`,
  `Papers.arxiv_1307_0666.isMultOnBox_prod`,
  `Papers.arxiv_1307_0666.IsMultOnBox.apply_one_eq_zero_or_one`,
  `Papers.arxiv_1307_0666.IsMultOnBox.eq_zero_of_apply_one_eq_zero`,
  `Papers.arxiv_1307_0666.IsMultOnBox.apply_zero_eq_zero_or_one`,
  `Papers.arxiv_1307_0666.IsMultOnBox.eq_one_of_apply_zero_eq_one`,
  `Papers.arxiv_1307_0666.isAddOnSubsimplex_zero`,
  `Papers.arxiv_1307_0666.isAddOnSubsimplex_proj`,
  `Papers.arxiv_1307_0666.IsAddOnSubsimplex.add`,
  `Papers.arxiv_1307_0666.IsAddOnSubsimplex.apply_zero`:
  closure and boundary-evaluation lemmas.
- `Papers.arxiv_1307_0666.IsMultOnUnitInterval.nonneg`,
  `Papers.arxiv_1307_0666.IsMultOnBox.nonneg`:
  nonnegativity of multiplicative functions on $[0, 1]$ and $[0, 1]^k$.
- `Papers.arxiv_1307_0666.IsMultOnBox.exists_prod_eq_of_apply_one_eq_one`,
  `Papers.arxiv_1307_0666.IsMultOnBox.exists_prod_eq`,
  `Papers.arxiv_1307_0666.not_exists_prod_eq_zero_dim`:
  coordinatewise product factorization on $[0, 1]^k$ for $k > 0$ and dimension-$0$ sharpness.
- `Papers.arxiv_1307_0666.IsMultOnBox.eq_zero_or_eq_proj_of_isAddOnSubsimplex`: classification of
  functions both multiplicative on $[0, 1]^k$ and additive on $D_k$ as either identically zero or
  a coordinate projection.
- `Papers.arxiv_1307_0666.not_lemma_const_zero`,
  `Papers.arxiv_1307_0666.isAddOnSubsimplex_iff_add_one_sub_eq_one`: counterexample to the
  unguarded equivalence for $M = 0$ and the sharp characterization under $M(\mathbf{1}) = 1$.
- `Papers.arxiv_1307_0666.exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one`,
  `Papers.arxiv_1307_0666.exists_mult_not_add_no_open_witness_two`,
  `Papers.arxiv_1307_0666.proj_add_one_sub_eq_one`: 1D open-interval witness existence versus a
  2D multiplicative non-additive counterexample satisfying $M(q) + M(\mathbf{1} - q) = 1$ on all of
  $]0, 1[^2$, and the failure identity for coordinate projections.

## Source correspondence

- Section 1 (`main.tex`, lines 84–95, equations `(1)`–`(2)`): `IsMultOnUnitInterval`,
  `IsMultOnBox`, `IsAddOnSubsimplex`.
- Section 1 (`main.tex`, lines 97–103, Lemma 1.1, equation `(3)`):
  `IsMultOnBox.eq_zero_or_eq_proj_of_isAddOnSubsimplex`.
- Section 1 (`main.tex`, lines 105–111, Lemma 1.2): `not_lemma_const_zero` and
  `isAddOnSubsimplex_iff_add_one_sub_eq_one`.
- Section 1 (`main.tex`, lines 113–119, Lemma 1.3): `IsMultOnBox.nonneg`.
- Section 1 (`main.tex`, lines 121–127, Lemma 1.4, equation `(4)`): `IsMultOnBox.exists_prod_eq`.
- Section 3 (`main.tex`, lines 242–245, equation `(12)` in proof of Theorem 3.1):
  `exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one` and
  `exists_mult_not_add_no_open_witness_two`.
- Section 3 (`main.tex`, lines 502–505, Remark 3.2): `proj_add_one_sub_eq_one`.

## Formalization notes

- In Section 1 (`main.tex`, lines 105–111, Lemma 1.2), the stated equivalence between additivity of
  a multiplicative function $M : [0, 1]^k \to \mathbb{R}$ on $D_k$ and
  $M(x) + M(\mathbf{1} - x) = 1$ on $[0, 1]^k$ omits the condition $M(\mathbf{1}) = 1$: the
  identically zero function `0` satisfies `IsMultOnBox k 0` and `IsAddOnSubsimplex k 0` while
  failing `0 x + 0 (1 - x) = 1` (`not_lemma_const_zero`). Adding `M 1 = 1` yields the valid
  equivalence `isAddOnSubsimplex_iff_add_one_sub_eq_one`.
- In Section 3 (`main.tex`, lines 242–245, proof of Theorem 3.1), the argument asserts that for any
  multiplicative function $M : [0, 1]^k \to \mathbb{R}$ that is not additive on $D_k$, there
  exists $q^* \in ]0, 1[^k$ with $M(q^*) + M(\mathbf{1} - q^*) \neq 1$. While this holds for
  $k = 1$ (`exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one`), for $k = 2$ the
  multiplicative function $M(x_0, x_1) = x_0 \cdot \mathbf{1}_{x_1 \neq 0}$ is not additive on
  $D_2$ yet satisfies $M(q) + M(\mathbf{1} - q) = 1$ for all $q \in ]0, 1[^2$
  (`exists_mult_not_add_no_open_witness_two`).
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1307_0666

/-! ### Multiplicativity and Subsimplex Additivity Predicates -/

/-- A function $m : \mathbb{R} \to \mathbb{R}$ is multiplicative on $[0, 1]$ if
$m(a b) = m(a) m(b)$ for all $a, b \in [0, 1]$. -/
@[expose, nolint defsWithUnderscore]
def IsMultOnUnitInterval (m : ℝ → ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → m (a * b) = m a * m b

lemma isMultOnUnitInterval_def (m : ℝ → ℝ) :
    IsMultOnUnitInterval m ↔
      ∀ ⦃a b : ℝ⦄, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → m (a * b) = m a * m b :=
  Iff.rfl

@[simp, grind =]
lemma isMultOnUnitInterval_iff {m : ℝ → ℝ} :
    IsMultOnUnitInterval m ↔
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → m (a * b) = m a * m b := by
  simp only [isMultOnUnitInterval_def, Set.mem_Icc, and_imp]

/-- A function $M : \mathbb{R}^k \to \mathbb{R}$ is multiplicative on $[0, 1]^k$ if
$M(x \cdot y) = M(x) M(y)$ for all $x, y \in [0, 1]^k$, where multiplication is componentwise. -/
@[expose, nolint defsWithUnderscore]
def IsMultOnBox (k : ℕ) (M : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin k → ℝ⦄, x ∈ unitBoxVec k → y ∈ unitBoxVec k → M (x * y) = M x * M y

lemma isMultOnBox_def (k : ℕ) (M : (Fin k → ℝ) → ℝ) :
    IsMultOnBox k M ↔
      ∀ ⦃x y : Fin k → ℝ⦄, x ∈ unitBoxVec k → y ∈ unitBoxVec k → M (x * y) = M x * M y :=
  Iff.rfl

@[simp, grind =]
lemma isMultOnBox_iff {k : ℕ} {M : (Fin k → ℝ) → ℝ} :
    IsMultOnBox k M ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (∀ j, 0 ≤ x j ∧ x j ≤ 1) → (∀ j, 0 ≤ y j ∧ y j ≤ 1) →
        M (x * y) = M x * M y := by
  simp only [isMultOnBox_def, mem_unitBoxVec_iff, Set.mem_Icc]

/-- A function $A : \mathbb{R}^k \to \mathbb{R}$ is additive on the subsimplex $D_k$ if
$A(x + y) = A(x) + A(y)$ for all $(x, y) \in D_k$. -/
@[expose, nolint defsWithUnderscore]
def IsAddOnSubsimplex (k : ℕ) (A : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin k → ℝ⦄, (x, y) ∈ subsimplexVec k → A (x + y) = A x + A y

lemma isAddOnSubsimplex_def (k : ℕ) (A : (Fin k → ℝ) → ℝ) :
    IsAddOnSubsimplex k A ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (x, y) ∈ subsimplexVec k → A (x + y) = A x + A y :=
  Iff.rfl

@[simp, grind =]
lemma isAddOnSubsimplex_iff {k : ℕ} {A : (Fin k → ℝ) → ℝ} :
    IsAddOnSubsimplex k A ↔
      ∀ ⦃x y : Fin k → ℝ⦄, (∀ j, 0 ≤ x j ∧ x j < 1) → (∀ j, 0 ≤ y j ∧ y j < 1) →
        (∀ j, x j + y j ≤ 1) → A (x + y) = A x + A y := by
  simp only [isAddOnSubsimplex_def, mem_subsimplexVec_iff, Set.mem_Ico, and_imp]

/-! ### Basic Closure and Boundary Evaluation Lemmas -/

/-- The identically zero function is multiplicative on $[0, 1]$. -/
lemma isMultOnUnitInterval_zero : IsMultOnUnitInterval 0 := by
  intro _ _ _ _
  simp

/-- The constant-one function is multiplicative on $[0, 1]$. -/
lemma isMultOnUnitInterval_one : IsMultOnUnitInterval 1 := by
  intro _ _ _ _
  simp

/-- The identity function is multiplicative on $[0, 1]$. -/
lemma isMultOnUnitInterval_id : IsMultOnUnitInterval id := by
  intro _ _ _ _
  rfl

/-- Pointwise products of functions multiplicative on $[0, 1]$ are multiplicative on $[0, 1]$. -/
lemma IsMultOnUnitInterval.mul {m₁ m₂ : ℝ → ℝ}
    (h₁ : IsMultOnUnitInterval m₁) (h₂ : IsMultOnUnitInterval m₂) :
    IsMultOnUnitInterval (m₁ * m₂) := by
  intro a b ha hb
  simp only [Pi.mul_apply, h₁ ha hb, h₂ ha hb]
  ring

/-- The identically zero function is multiplicative on $[0, 1]^k$. -/
lemma isMultOnBox_zero (k : ℕ) : IsMultOnBox k 0 := by
  intro _ _ _ _
  simp

/-- The constant-one function is multiplicative on $[0, 1]^k$. -/
lemma isMultOnBox_one (k : ℕ) : IsMultOnBox k 1 := by
  intro _ _ _ _
  simp

/-- Each coordinate projection $x \mapsto x_j$ is multiplicative on $[0, 1]^k$. -/
lemma isMultOnBox_proj {k : ℕ} (j : Fin k) : IsMultOnBox k (fun x ↦ x j) := by
  intro _ _ _ _
  simp

/-- Pointwise products of functions multiplicative on $[0, 1]^k$ are multiplicative on
$[0, 1]^k$. -/
lemma IsMultOnBox.mul {k : ℕ} {M₁ M₂ : (Fin k → ℝ) → ℝ}
    (h₁ : IsMultOnBox k M₁) (h₂ : IsMultOnBox k M₂) :
    IsMultOnBox k (M₁ * M₂) := by
  intro x y hx hy
  simp only [Pi.mul_apply, h₁ hx hy, h₂ hx hy]
  ring

/-- A product of scalar functions multiplicative on $[0, 1]$ is multiplicative on $[0, 1]^k$. -/
lemma isMultOnBox_prod {k : ℕ} {m : Fin k → ℝ → ℝ} (hm : ∀ i, IsMultOnUnitInterval (m i)) :
    IsMultOnBox k (fun x ↦ ∏ i, m i (x i)) := by
  intro x y hx hy
  simp only [Pi.mul_apply]
  calc
    ∏ i, m i (x i * y i) = ∏ i, (m i (x i) * m i (y i)) :=
      Finset.prod_congr rfl fun i _ ↦
        hm i (mem_unitBoxVec_iff.mp hx i) (mem_unitBoxVec_iff.mp hy i)
    _ = (∏ i, m i (x i)) * ∏ i, m i (y i) := Finset.prod_mul_distrib

/-- For $M$ multiplicative on $[0, 1]^k$, $M(\mathbf{1}) \in \{0, 1\}$. -/
lemma IsMultOnBox.apply_one_eq_zero_or_one {k : ℕ} {M : (Fin k → ℝ) → ℝ} (hM : IsMultOnBox k M) :
    M 1 = 0 ∨ M 1 = 1 := by
  have h := hM one_mem_unitBoxVec one_mem_unitBoxVec
  rw [mul_one] at h
  have hfac : M 1 * (M 1 - 1) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).imp_right sub_eq_zero.mp

/-- If $M$ is multiplicative on $[0, 1]^k$ and $M(\mathbf{1}) = 0$, then $M$ vanishes on
$[0, 1]^k$. -/
lemma IsMultOnBox.eq_zero_of_apply_one_eq_zero {k : ℕ} {M : (Fin k → ℝ) → ℝ}
    (hM : IsMultOnBox k M) (h1 : M 1 = 0) {x : Fin k → ℝ} (hx : x ∈ unitBoxVec k) :
    M x = 0 := by
  have h := hM hx one_mem_unitBoxVec
  simpa [h1] using h

/-- For $M$ multiplicative on $[0, 1]^k$, $M(\mathbf{0}) \in \{0, 1\}$. -/
lemma IsMultOnBox.apply_zero_eq_zero_or_one {k : ℕ} {M : (Fin k → ℝ) → ℝ} (hM : IsMultOnBox k M) :
    M 0 = 0 ∨ M 0 = 1 := by
  have h := hM zero_mem_unitBoxVec zero_mem_unitBoxVec
  rw [mul_zero] at h
  have hfac : M 0 * (M 0 - 1) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).imp_right sub_eq_zero.mp

/-- If $M$ is multiplicative on $[0, 1]^k$ and $M(\mathbf{0}) = 1$, then $M$ is identically $1$ on
$[0, 1]^k$. -/
lemma IsMultOnBox.eq_one_of_apply_zero_eq_one {k : ℕ} {M : (Fin k → ℝ) → ℝ}
    (hM : IsMultOnBox k M) (h0 : M 0 = 1) {x : Fin k → ℝ} (hx : x ∈ unitBoxVec k) :
    M x = 1 := by
  have h := hM hx zero_mem_unitBoxVec
  rw [mul_zero, h0, mul_one] at h
  exact h.symm

/-- The identically zero function is additive on $D_k$. -/
lemma isAddOnSubsimplex_zero (k : ℕ) : IsAddOnSubsimplex k 0 := by
  intro _ _ _
  simp

/-- Each coordinate projection $x \mapsto x_j$ is additive on $D_k$. -/
lemma isAddOnSubsimplex_proj {k : ℕ} (j : Fin k) : IsAddOnSubsimplex k (fun x ↦ x j) := by
  intro _ _ _
  simp

/-- Pointwise sums of functions additive on $D_k$ are additive on $D_k$. -/
lemma IsAddOnSubsimplex.add {k : ℕ} {A₁ A₂ : (Fin k → ℝ) → ℝ}
    (h₁ : IsAddOnSubsimplex k A₁) (h₂ : IsAddOnSubsimplex k A₂) :
    IsAddOnSubsimplex k (A₁ + A₂) := by
  intro x y hxy
  simp only [Pi.add_apply, h₁ hxy, h₂ hxy]
  ring

/-- Any function additive on $D_k$ vanishes at $\mathbf{0}$. -/
lemma IsAddOnSubsimplex.apply_zero {k : ℕ} {A : (Fin k → ℝ) → ℝ} (hA : IsAddOnSubsimplex k A) :
    A 0 = 0 := by
  have h00 : ((0 : Fin k → ℝ), (0 : Fin k → ℝ)) ∈ subsimplexVec k := by
    rw [mem_subsimplexVec_iff]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp
  have h := hA h00
  rw [add_zero] at h
  linarith

/-! ### Nonnegativity and Product Factorization -/

/-- Any function multiplicative on $[0, 1]$ is nonnegative on $[0, 1]$. -/
theorem IsMultOnUnitInterval.nonneg {m : ℝ → ℝ} (hm : IsMultOnUnitInterval m)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ m a := by
  have hs : Real.sqrt a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg a, Real.sqrt_le_one.mpr ha.2⟩
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.1
  have h := hm hs hs
  rw [hsq] at h
  rw [h]
  exact mul_self_nonneg (m (Real.sqrt a))

/-- **Lemma 1.3** (`main.tex:113-119`): any function multiplicative on $[0, 1]^k$ is nonnegative
on $[0, 1]^k$. -/
theorem IsMultOnBox.nonneg {k : ℕ} {M : (Fin k → ℝ) → ℝ} (hM : IsMultOnBox k M)
    {x : Fin k → ℝ} (hx : x ∈ unitBoxVec k) :
    0 ≤ M x := by
  let s : Fin k → ℝ := fun j ↦ Real.sqrt (x j)
  have hs : s ∈ unitBoxVec k := sqrt_mem_unitBoxVec hx
  have hsq : s * s = x := by
    funext j
    exact Real.mul_self_sqrt (mem_unitBoxVec_iff.mp hx j).1
  have h := hM hs hs
  rw [hsq] at h
  rw [h]
  exact mul_self_nonneg (M s)

private def overrideSet {k : ℕ} (s : Finset (Fin k)) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun j ↦ if j ∈ s then x j else 1

private lemma overrideSet_mem_unitBoxVec {k : ℕ} (s : Finset (Fin k)) {x : Fin k → ℝ}
    (hx : x ∈ unitBoxVec k) :
    overrideSet s x ∈ unitBoxVec k := by
  rw [mem_unitBoxVec_iff]
  intro j
  by_cases hj : j ∈ s
  · simp [overrideSet, hj, mem_unitBoxVec_iff.mp hx j]
  · simp [overrideSet, hj]

private lemma update_one_mem_unitBoxVec {k : ℕ} (i : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.update (1 : Fin k → ℝ) i t ∈ unitBoxVec k := by
  rw [mem_unitBoxVec_iff]
  intro j
  by_cases hj : j = i
  · subst hj
    simp [ht]
  · simp [hj]

/-- Coordinatewise product factorization for multiplicative functions on $[0, 1]^k$ satisfying
$M(\mathbf{1}) = 1$, valid for all dimensions $k \in \mathbb{N}$. -/
theorem IsMultOnBox.exists_prod_eq_of_apply_one_eq_one {k : ℕ} {M : (Fin k → ℝ) → ℝ}
    (hM : IsMultOnBox k M) (h1 : M 1 = 1) :
    ∃ m : Fin k → ℝ → ℝ, (∀ i, IsMultOnUnitInterval (m i)) ∧
      ∀ ⦃x : Fin k → ℝ⦄, x ∈ unitBoxVec k → M x = ∏ i, m i (x i) := by
  let m : Fin k → ℝ → ℝ := fun i t ↦ M (Function.update (1 : Fin k → ℝ) i t)
  refine ⟨m, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · intro a b ha hb
    have hmul :
        Function.update (1 : Fin k → ℝ) i (a * b) =
          Function.update (1 : Fin k → ℝ) i a * Function.update (1 : Fin k → ℝ) i b := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    change M (Function.update (1 : Fin k → ℝ) i (a * b)) =
      M (Function.update (1 : Fin k → ℝ) i a) * M (Function.update (1 : Fin k → ℝ) i b)
    rw [hmul]
    exact hM (update_one_mem_unitBoxVec i ha) (update_one_mem_unitBoxVec i hb)
  · have hind : ∀ s : Finset (Fin k), M (overrideSet s x) = ∏ i ∈ s, m i (x i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have hov : overrideSet (∅ : Finset (Fin k)) x = 1 := by
          funext j
          simp [overrideSet]
        rw [hov, h1, Finset.prod_empty]
      | insert i s hi ih =>
        have hov :
            overrideSet (insert i s) x =
              Function.update (1 : Fin k → ℝ) i (x i) * overrideSet s x := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [overrideSet, hi]
          · simp [overrideSet, hj]
        rw [hov, hM (update_one_mem_unitBoxVec i (mem_unitBoxVec_iff.mp hx i))
          (overrideSet_mem_unitBoxVec s hx), ih, Finset.prod_insert hi]
    have huniv : overrideSet (Finset.univ : Finset (Fin k)) x = x := by
      funext j
      simp [overrideSet]
    simpa [huniv] using hind Finset.univ

/-- **Lemma 1.4** (`main.tex:121-127`): any function multiplicative on $[0, 1]^k$ with $k > 0$
factors as a product of coordinatewise multiplicative functions on $[0, 1]$. -/
theorem IsMultOnBox.exists_prod_eq {k : ℕ} {M : (Fin k → ℝ) → ℝ}
    (hM : IsMultOnBox k M) (hk : 0 < k) :
    ∃ m : Fin k → ℝ → ℝ, (∀ i, IsMultOnUnitInterval (m i)) ∧
      ∀ ⦃x : Fin k → ℝ⦄, x ∈ unitBoxVec k → M x = ∏ i, m i (x i) := by
  rcases hM.apply_one_eq_zero_or_one with h0 | h1
  · let i₀ : Fin k := ⟨0, hk⟩
    refine ⟨fun i ↦ if i = i₀ then 0 else 1, fun i ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]
        exact isMultOnUnitInterval_zero
      · simp only [hi, ↓reduceIte]
        exact isMultOnUnitInterval_one
    · rw [hM.eq_zero_of_apply_one_eq_zero h0 hx]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  · exact hM.exists_prod_eq_of_apply_one_eq_one h1

/-- Sharpness witness for the positivity hypothesis $0 < k$ in the product factorization theorem:
for $k = 0$, the zero function is multiplicative on $[0, 1]^0$, yet every empty product equals $1$.
-/
theorem not_exists_prod_eq_zero_dim :
    ∃ M : (Fin 0 → ℝ) → ℝ, IsMultOnBox 0 M ∧
      ¬ ∃ m : Fin 0 → ℝ → ℝ, (∀ i, IsMultOnUnitInterval (m i)) ∧
        ∀ ⦃x : Fin 0 → ℝ⦄, x ∈ unitBoxVec 0 → M x = ∏ i, m i (x i) := by
  refine ⟨0, isMultOnBox_zero 0, ?_⟩
  rintro ⟨m, _, hm⟩
  have h := hm (zero_mem_unitBoxVec (k := 0))
  simp at h

/-! ### Classification of Functions Multiplicative on $[0, 1]^k$ and Additive on $D_k$ -/

private def coordVec {k : ℕ} (j : Fin k) (t : ℝ) : Fin k → ℝ :=
  fun i ↦ if i = j then t else 0

private lemma coordVec_zero {k : ℕ} (j : Fin k) : coordVec j 0 = 0 := by
  funext i
  simp [coordVec]

private lemma coordVec_mem_unitBoxVec {k : ℕ} (j : Fin k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    coordVec j t ∈ unitBoxVec k := by
  rw [mem_unitBoxVec_iff]
  intro i
  by_cases hi : i = j
  · subst hi
    simpa [coordVec] using ht
  · simp [coordVec, hi]

private lemma coordVec_mul_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j) (s t : ℝ) :
    coordVec i s * coordVec j t = 0 := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp [coordVec, hij]
  · simp [coordVec, hli]

private lemma coordVec_add_self {k : ℕ} (j : Fin k) (s t : ℝ) :
    coordVec j s + coordVec j t = coordVec j (s + t) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [coordVec]
  · simp [coordVec, hi]

private lemma coordVec_pair_mem_subsimplexVec {k : ℕ} (j : Fin k) {s t : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1) (hst : s + t ≤ 1) :
    (coordVec j s, coordVec j t) ∈ subsimplexVec k := by
  rw [mem_subsimplexVec_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = j
    · subst hi
      simpa [coordVec] using hs
    · simp [coordVec, hi]
  · by_cases hi : i = j
    · subst hi
      simpa [coordVec] using ht
    · simp [coordVec, hi]
  · by_cases hi : i = j
    · subst hi
      simpa [coordVec] using hst
    · simp [coordVec, hi]

private def truncSet {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ if i ∈ S then y i else 0

private lemma sum_coordVec_of_mem_halfOpenUnitBoxVec {k : ℕ} {A : (Fin k → ℝ) → ℝ}
    (hA : IsAddOnSubsimplex k A) {y : Fin k → ℝ} (hy : y ∈ halfOpenUnitBoxVec k) :
    A y = ∑ j : Fin k, A (coordVec j (y j)) := by
  have hind : ∀ S : Finset (Fin k), A (truncSet S y) = ∑ j ∈ S, A (coordVec j (y j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have htr : truncSet (∅ : Finset (Fin k)) y = 0 := by
        funext i
        simp [truncSet]
      rw [htr, hA.apply_zero, Finset.sum_empty]
    | insert j S hj ih =>
      have htr : truncSet (insert j S) y = truncSet S y + coordVec j (y j) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp [truncSet, coordVec, hj]
        · simp [truncSet, coordVec, hi]
      have hmem : (truncSet S y, coordVec j (y j)) ∈ subsimplexVec k := by
        have hy' := mem_halfOpenUnitBoxVec_iff.mp hy
        rw [mem_subsimplexVec_iff]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · by_cases hi : i ∈ S
          · simpa [truncSet, hi] using hy' i
          · simp [truncSet, hi]
        · by_cases hi : i = j
          · subst hi
            simpa [coordVec] using hy' i
          · simp [coordVec, hi]
        · by_cases hi : i = j
          · subst hi
            simp only [truncSet, coordVec, hj, ↓reduceIte, zero_add]
            exact (hy' i).2.le
          · by_cases his : i ∈ S
            · simp only [truncSet, coordVec, hi, his, ↓reduceIte, add_zero]
              exact (hy' i).2.le
            · simp [truncSet, coordVec, hi, his]
      rw [htr, hA hmem, ih, Finset.sum_insert hj, add_comm]
  have huniv : truncSet (Finset.univ : Finset (Fin k)) y = y := by
    funext i
    simp [truncSet]
  simpa [huniv] using hind Finset.univ

private lemma coord_eq_id_of_unit_add {g : ℝ → ℝ}
    (hnonneg : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ g t)
    (hadd : ∀ ⦃s t : ℝ⦄, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 → s + t ≤ 1 →
      g (s + t) = g s + g t)
    (h0 : g 0 = 0) (h1 : g 1 = 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g t = t := by
  have hmul_nat : ∀ (p : ℕ) {s : ℝ}, 0 ≤ s → s < 1 → (p : ℝ) * s ≤ 1 →
      g ((p : ℝ) * s) = (p : ℝ) * g s := by
    intro p
    induction p with
    | zero =>
      intro s _ _ _
      simp [h0]
    | succ p ih =>
      intro s hs0 hs1 hps
      have hps' : (p : ℝ) * s + s ≤ 1 := by
        push_cast at hps
        linarith
      have hp0 : 0 ≤ (p : ℝ) * s := mul_nonneg (Nat.cast_nonneg p) hs0
      have hp1 : (p : ℝ) * s < 1 := by
        rcases hs0.eq_or_lt with rfl | hs_pos
        · simp
        · linarith
      have hrec := ih hs0 hs1 (by linarith)
      have hsum := hadd ⟨hp0, hp1⟩ ⟨hs0, hs1⟩ hps'
      have hcast : ((p + 1 : ℕ) : ℝ) * s = (p : ℝ) * s + s := by
        push_cast
        ring
      rw [hcast, hsum, hrec]
      push_cast
      ring
  have hdiv_nat : ∀ (p n : ℕ), 0 < n → p ≤ n → g ((p : ℝ) / n) = (p : ℝ) / n := by
    intro p n hn hpn
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hn) with hn2 | hn1
    · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn2
      have hinv0 : (0 : ℝ) ≤ 1 / n := by positivity
      have hinv1 : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr hn_gt1
      have hinv_eq : g (1 / n) = 1 / n := by
        have hm := hmul_nat n hinv0 hinv1 (by
          rw [mul_one_div, div_self hn_pos.ne'])
        rw [mul_one_div, div_self hn_pos.ne', h1] at hm
        have hdiv : g (1 / n) = 1 / n := by
          apply eq_div_of_mul_eq hn_pos.ne'
          linarith
        exact hdiv
      have hpn_real : (p : ℝ) ≤ n := by exact_mod_cast hpn
      have hp_le : (p : ℝ) * (1 / n) ≤ 1 := by
        rw [mul_one_div]
        exact (div_le_one hn_pos).mpr hpn_real
      have hm := hmul_nat p hinv0 hinv1 hp_le
      rw [mul_one_div] at hm
      rw [hm, hinv_eq, mul_one_div]
    · have hn_eq : n = 1 := hn1.symm
      subst hn_eq
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpn with rfl | rfl
      · simp [h0]
      · simp [h1]
  have hrat : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → g (q : ℝ) = (q : ℝ) := by
    intro q hq0 hq1
    have hq_nonneg : (0 : ℚ) ≤ q := by exact_mod_cast hq0
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
    have hden_pos : 0 < q.den := q.pos
    have hden_real_pos : (0 : ℝ) < q.den := by exact_mod_cast hden_pos
    let p : ℕ := q.num.toNat
    have hp_int : (p : ℤ) = q.num := Int.toNat_of_nonneg hnum_nonneg
    have hnum_cast : (q.num : ℝ) = (p : ℝ) := by
      rw [← hp_int, Int.cast_natCast]
    have hcast : (q : ℝ) = (p : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, hnum_cast]
    have hnum_le_den : p ≤ q.den := by
      rw [hcast] at hq1
      have hreal : (p : ℝ) ≤ q.den := (div_le_one hden_real_pos).mp hq1
      exact_mod_cast hreal
    rw [hcast]
    exact hdiv_nat p q.den hden_pos hnum_le_den
  have hmono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 → g s ≤ g t := by
    intro s t hs0 hst ht1
    rcases ht1.eq_or_lt with rfl | ht_lt1
    · rcases hs0.eq_or_lt with rfl | hs_pos
      · rw [h0, h1]
        norm_num
      · rcases hst.eq_or_lt with rfl | hs_lt1
        · exact le_rfl
        · have hsub_mem : 1 - s ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hsum := hadd ⟨hs_pos.le, hs_lt1⟩ hsub_mem (by linarith)
          have hsub_nn : 0 ≤ g (1 - s) := hnonneg ⟨by linarith, by linarith⟩
          rw [show s + (1 - s) = (1 : ℝ) by ring, h1] at hsum
          linarith
    · have hsub_mem : t - s ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hsum := hadd ⟨hs0, lt_of_le_of_lt hst ht_lt1⟩ hsub_mem (by linarith)
      have hsub_nn : 0 ≤ g (t - s) := hnonneg ⟨by linarith, by linarith⟩
      rw [show s + (t - s) = t by ring] at hsum
      linarith
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact h0
  · rcases ht.2.eq_or_lt with rfl | ht1
    · exact h1
    · refine le_antisymm ?_ ?_
      · by_contra hlt
        have hgt : t < g t := lt_of_not_ge hlt
        obtain ⟨q, hqt, hqg⟩ := exists_rat_btwn (lt_min hgt ht1)
        have hq0 : 0 ≤ (q : ℝ) := le_trans ht0.le hqt.le
        have hq1 : (q : ℝ) ≤ 1 := le_trans hqg.le (min_le_right _ _)
        have hmono_q : g t ≤ g (q : ℝ) := hmono ht0.le hqt.le hq1
        rw [hrat q hq0 hq1] at hmono_q
        have hq_lt_g : (q : ℝ) < g t := lt_of_lt_of_le hqg (min_le_left _ _)
        linarith
      · by_contra hlt
        have hgt : g t < t := lt_of_not_ge hlt
        obtain ⟨q, hqg, hqt⟩ := exists_rat_btwn hgt
        have hq0 : 0 ≤ (q : ℝ) := le_trans (hnonneg ht) hqg.le
        have hq1 : (q : ℝ) ≤ 1 := le_trans hqt.le ht1.le
        have hmono_q : g (q : ℝ) ≤ g t := hmono hq0 hqt.le ht1.le
        rw [hrat q hq0 hq1] at hmono_q
        linarith

/-- **Lemma 1.1** (`main.tex:97-103`): any function $M$ that is multiplicative on $[0, 1]^k$ and
additive on $D_k$ is either identically zero on $[0, 1]^k$ or equals a coordinate projection
$x \mapsto x_j$ on $[0, 1]^k$. -/
theorem IsMultOnBox.eq_zero_or_eq_proj_of_isAddOnSubsimplex {k : ℕ} {M : (Fin k → ℝ) → ℝ}
    (hM : IsMultOnBox k M) (hA : IsAddOnSubsimplex k M) :
    (∀ ⦃x : Fin k → ℝ⦄, x ∈ unitBoxVec k → M x = 0) ∨
      ∃ j : Fin k, ∀ ⦃x : Fin k → ℝ⦄, x ∈ unitBoxVec k → M x = x j := by
  rcases hM.apply_one_eq_zero_or_one with h1 | h1
  · exact Or.inl fun _ hx ↦ hM.eq_zero_of_apply_one_eq_zero h1 hx
  · refine Or.inr ?_
    have h0 : M 0 = 0 := hA.apply_zero
    let halfVec : Fin k → ℝ := fun _ ↦ (1 / 2 : ℝ)
    have hhalf_sub : (halfVec, halfVec) ∈ subsimplexVec k := by
      rw [mem_subsimplexVec_iff]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> norm_num [halfVec]
    have hhalf_sum_one : halfVec + halfVec = 1 := by
      funext i
      simp only [Pi.add_apply, Pi.one_apply, halfVec]
      norm_num
    have hM_half : M halfVec = 1 / 2 := by
      have h := hA hhalf_sub
      rw [hhalf_sum_one, h1] at h
      linarith
    have hhalf_ho : halfVec ∈ halfOpenUnitBoxVec k := by
      rw [mem_halfOpenUnitBoxVec_iff]
      intro i
      norm_num [halfVec]
    have hsum_half : ∑ j : Fin k, M (coordVec j (1 / 2)) = 1 / 2 := by
      have h := sum_coordVec_of_mem_halfOpenUnitBoxVec hA hhalf_ho
      rw [hM_half] at h
      simpa [halfVec] using h.symm
    have hj0 : ∃ j₀ : Fin k, M (coordVec j₀ (1 / 2)) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ j : Fin k, M (coordVec j (1 / 2)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hnone j
      rw [hsum_half] at hzero
      norm_num at hzero
    obtain ⟨j₀, hj₀_ne⟩ := hj0
    have hother : ∀ ⦃j : Fin k⦄, j ≠ j₀ → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        M (coordVec j t) = 0 := by
      intro j hj t ht
      have hmul0 : coordVec j t * coordVec j₀ (1 / 2) = 0 := coordVec_mul_ne hj t (1 / 2)
      have hprod := hM (coordVec_mem_unitBoxVec j ht)
        (coordVec_mem_unitBoxVec j₀ (t := 1 / 2) ⟨by norm_num, by norm_num⟩)
      rw [hmul0, h0] at hprod
      exact (mul_eq_zero.mp hprod.symm).resolve_right hj₀_ne
    let g : ℝ → ℝ := fun t ↦ M (coordVec j₀ t)
    have hg_half : g (1 / 2) = 1 / 2 := by
      have hsingle :
          ∑ j : Fin k, M (coordVec j (1 / 2)) = M (coordVec j₀ (1 / 2)) :=
        Finset.sum_eq_single j₀
          (fun j _ hj ↦ hother hj ⟨by norm_num, by norm_num⟩)
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀)))
      rw [hsingle] at hsum_half
      exact hsum_half
    have hg0 : g 0 = 0 := by
      simpa [g, coordVec_zero] using h0
    have hg1 : g 1 = 1 := by
      have hpair := coordVec_pair_mem_subsimplexVec j₀ (s := 1 / 2) (t := 1 / 2)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      have hsum := hA hpair
      rw [coordVec_add_self, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsum
      change g 1 = g (1 / 2) + g (1 / 2) at hsum
      linarith
    have hg_nonneg : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ g t :=
      fun _ ht ↦ hM.nonneg (coordVec_mem_unitBoxVec j₀ ht)
    have hg_add : ∀ ⦃s t : ℝ⦄, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 → s + t ≤ 1 →
        g (s + t) = g s + g t := by
      intro s t hs ht hst
      have h := hA (coordVec_pair_mem_subsimplexVec j₀ hs ht hst)
      rwa [coordVec_add_self] at h
    have hg_id : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 → g t = t :=
      fun _ ht ↦ coord_eq_id_of_unit_add hg_nonneg hg_add hg0 hg1 ht
    refine ⟨j₀, fun x hx ↦ ?_⟩
    let y : Fin k → ℝ := fun i ↦ x i / 2
    have hy_ho : y ∈ halfOpenUnitBoxVec k := by
      rw [mem_halfOpenUnitBoxVec_iff]
      intro i
      have hxi := mem_unitBoxVec_iff.mp hx i
      simp only [y, Set.mem_Ico]
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    have hy_eq : halfVec * x = y := by
      funext i
      simp only [Pi.mul_apply, halfVec, y]
      ring
    have hM_mul : (1 / 2 : ℝ) * M x = M y := by
      rw [← hM_half, ← hM (halfOpenUnitBoxVec_subset_unitBoxVec k hhalf_ho) hx, hy_eq]
    have hM_sum : M y = ∑ j : Fin k, M (coordVec j (y j)) :=
      sum_coordVec_of_mem_halfOpenUnitBoxVec hA hy_ho
    have hM_single : ∑ j : Fin k, M (coordVec j (y j)) = g (y j₀) := by
      refine Finset.sum_eq_single j₀ ?_ ?_
      · intro j _ hj
        exact hother hj (Set.Ico_subset_Icc_self (mem_halfOpenUnitBoxVec_iff.mp hy_ho j))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
    have hyj₀_id : g (y j₀) = y j₀ :=
      hg_id (Set.Ico_subset_Icc_self (mem_halfOpenUnitBoxVec_iff.mp hy_ho j₀))
    rw [hM_sum, hM_single, hyj₀_id] at hM_mul
    change (1 / 2 : ℝ) * M x = x j₀ / 2 at hM_mul
    linarith

/-! ### Additivity Equivalence on $D_k$, Counterexample, and Open-Box Witness -/

/-- Counterexample showing that the unguarded equivalence between additivity on $D_k$ and
$M(x) + M(\mathbf{1} - x) = 1$ fails for the identically zero function in every dimension
$k \in \mathbb{N}$. -/
theorem not_lemma_const_zero (k : ℕ) :
    IsMultOnBox k 0 ∧ IsAddOnSubsimplex k 0 ∧
      ¬ (∀ x ∈ unitBoxVec k, (0 : (Fin k → ℝ) → ℝ) x + (0 : (Fin k → ℝ) → ℝ) (1 - x) = 1) := by
  refine ⟨isMultOnBox_zero k, isAddOnSubsimplex_zero k, fun h ↦ ?_⟩
  have h0 := h 0 zero_mem_unitBoxVec
  norm_num at h0

/-- **Lemma 1.2** (`main.tex:105-111`): sharp characterization of subsimplex
additivity for multiplicative functions satisfying $M(\mathbf{1}) = 1$: $M$ is additive on $D_k$ if
and only if $M(x) + M(\mathbf{1} - x) = 1$ for all $x \in [0, 1]^k$. -/
theorem isAddOnSubsimplex_iff_add_one_sub_eq_one {k : ℕ} {M : (Fin k → ℝ) → ℝ}
    (hM : IsMultOnBox k M) (h1 : M 1 = 1) :
    IsAddOnSubsimplex k M ↔ ∀ ⦃x : Fin k → ℝ⦄, x ∈ unitBoxVec k → M x + M (1 - x) = 1 := by
  constructor
  · intro hA x hx
    rcases hM.eq_zero_or_eq_proj_of_isAddOnSubsimplex hA with hzero | ⟨j, hproj⟩
    · have h10 := hzero one_mem_unitBoxVec
      linarith
    · have hx' : 1 - x ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hx
      rw [hproj hx, hproj hx']
      simp
  · intro hadd x y hxy
    have hx : x ∈ unitBoxVec k := fst_mem_unitBoxVec_of_mem_subsimplexVec hxy
    have hy : y ∈ unitBoxVec k := snd_mem_unitBoxVec_of_mem_subsimplexVec hxy
    have hsum : x + y ∈ unitBoxVec k := by
      rw [mem_unitBoxVec_iff]
      intro j
      exact ⟨add_nonneg (mem_unitBoxVec_iff.mp hx j).1 (mem_unitBoxVec_iff.mp hy j).1,
        (mem_subsimplexVec_iff.mp hxy).2.2 j⟩
    let u : Fin k → ℝ := x / (x + y)
    have hu : u ∈ unitBoxVec k :=
      div_mem_unitBoxVec_of_le (fun j ↦ (mem_unitBoxVec_iff.mp hx j).1)
        (fun j ↦ le_add_of_nonneg_right (mem_unitBoxVec_iff.mp hy j).1)
    have h1u : 1 - u ∈ unitBoxVec k := one_sub_mem_unitBoxVec_iff.mpr hu
    have hmul_u : (x + y) * u = x := by
      funext j
      simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, u]
      have hxj := mem_unitBoxVec_iff.mp hx j
      have hyj := mem_unitBoxVec_iff.mp hy j
      rcases (add_nonneg hxj.1 hyj.1).eq_or_lt with h0 | hpos
      · have hxj0 : x j = 0 := by linarith [hxj.1, hyj.1]
        have hyj0 : y j = 0 := by linarith [hxj.1, hyj.1]
        simp [hxj0, hyj0]
      · exact mul_div_cancel₀ (x j) hpos.ne'
    have hmul_1u : (x + y) * (1 - u) = y := by
      funext j
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.add_apply, Pi.div_apply, u]
      have hxj := mem_unitBoxVec_iff.mp hx j
      have hyj := mem_unitBoxVec_iff.mp hy j
      rcases (add_nonneg hxj.1 hyj.1).eq_or_lt with h0 | hpos
      · have hxj0 : x j = 0 := by linarith [hxj.1, hyj.1]
        have hyj0 : y j = 0 := by linarith [hxj.1, hyj.1]
        simp [hxj0, hyj0]
      · have hne : x j + y j ≠ 0 := hpos.ne'
        field_simp [hne]
        ring
    have h1eq := hadd hu
    calc
      M (x + y) = M (x + y) * (M u + M (1 - u)) := by rw [h1eq, mul_one]
      _ = M (x + y) * M u + M (x + y) * M (1 - u) := mul_add _ _ _
      _ = M ((x + y) * u) + M ((x + y) * (1 - u)) := by rw [hM hsum hu, hM hsum h1u]
      _ = M x + M y := by rw [hmul_u, hmul_1u]

/-- In dimension $k = 1$, every multiplicative function on $[0, 1]$ that is not additive on $D_1$
admits an interior witness $q \in ]0, 1[^1$ with $M(q) + M(\mathbf{1} - q) \neq 1$. -/
theorem exists_open_add_one_sub_ne_one_of_not_isAddOnSubsimplex_one {M : (Fin 1 → ℝ) → ℝ}
    (hM : IsMultOnBox 1 M) (hnot : ¬ IsAddOnSubsimplex 1 M) :
    ∃ q ∈ openUnitBoxVec 1, M q + M (1 - q) ≠ 1 := by
  have h1 : M 1 = 1 := by
    rcases hM.apply_one_eq_zero_or_one with h0 | h1
    · exfalso
      apply hnot
      intro x y hxy
      have hx := hM.eq_zero_of_apply_one_eq_zero h0 (fst_mem_unitBoxVec_of_mem_subsimplexVec hxy)
      have hy := hM.eq_zero_of_apply_one_eq_zero h0 (snd_mem_unitBoxVec_of_mem_subsimplexVec hxy)
      have hxy_box : x + y ∈ unitBoxVec 1 := by
        rw [mem_unitBoxVec_iff]
        have hxy' := mem_subsimplexVec_iff.mp hxy
        intro j
        exact ⟨add_nonneg (hxy'.1 j).1 (hxy'.2.1 j).1, hxy'.2.2 j⟩
      have hsum := hM.eq_zero_of_apply_one_eq_zero h0 hxy_box
      linarith
    · exact h1
  rcases hM.apply_zero_eq_zero_or_one with h0 | h0
  · have hnot_all : ¬ ∀ ⦃x : Fin 1 → ℝ⦄, x ∈ unitBoxVec 1 → M x + M (1 - x) = 1 := by
      rwa [← isAddOnSubsimplex_iff_add_one_sub_eq_one hM h1]
    push Not at hnot_all
    obtain ⟨q, hq, hq_ne⟩ := hnot_all
    refine ⟨q, mem_openUnitBoxVec_iff.mpr fun j ↦ ?_, hq_ne⟩
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    have hq0 := mem_unitBoxVec_iff.mp hq 0
    refine ⟨lt_of_le_of_ne hq0.1 (fun hqz ↦ hq_ne ?_),
      lt_of_le_of_ne hq0.2 (fun hqo ↦ hq_ne ?_)⟩
    · have hqz_vec : q = 0 := by
        funext i
        fin_cases i
        exact hqz.symm
      rw [hqz_vec, sub_zero, h0, h1, zero_add]
    · have hqo_vec : q = 1 := by
        funext i
        fin_cases i
        exact hqo
      rw [hqo_vec, sub_self, h1, h0, add_zero]
  · refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_openUnitBoxVec_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
      ?_⟩
    have hq_box : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ unitBoxVec 1 :=
      openUnitBoxVec_subset_unitBoxVec 1 (mem_openUnitBoxVec_iff.mpr fun _ ↦
        ⟨by norm_num, by norm_num⟩)
    have hq1_box : (1 - fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ unitBoxVec 1 :=
      one_sub_mem_unitBoxVec_iff.mpr hq_box
    rw [hM.eq_one_of_apply_zero_eq_one h0 hq_box, hM.eq_one_of_apply_zero_eq_one h0 hq1_box]
    norm_num

/-- In dimension $k = 2$, there exists a function $M$ multiplicative on $[0, 1]^2$ and not
additive on $D_2$ that nonetheless satisfies $M(q) + M(\mathbf{1} - q) = 1$ at every interior point
$q \in ]0, 1[^2$. -/
theorem exists_mult_not_add_no_open_witness_two :
    ∃ M : (Fin 2 → ℝ) → ℝ, IsMultOnBox 2 M ∧ ¬ IsAddOnSubsimplex 2 M ∧
      ∀ q ∈ openUnitBoxVec 2, M q + M (1 - q) = 1 := by
  classical
  let M : (Fin 2 → ℝ) → ℝ := fun x ↦ if x 1 = 0 then 0 else x 0
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x y _ _
    by_cases hx1 : x 1 = 0 <;> by_cases hy1 : y 1 = 0 <;>
      simp [M, hx1, hy1, mul_eq_zero]
  · intro hA
    let x : Fin 2 → ℝ := ![1 / 2, 0]
    let y : Fin 2 → ℝ := ![0, 1 / 2]
    have hxy : (x, y) ∈ subsimplexVec 2 := by
      rw [mem_subsimplexVec_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> norm_num [x, y]
    have heq := hA hxy
    have hx_val : M x = 0 := by simp [M, x]
    have hy_val : M y = 0 := by simp [M, y]
    have hxy_val : M (x + y) = 1 / 2 := by
      have h1 : (x + y) 1 = 1 / 2 := by norm_num [x, y]
      have h0 : (x + y) 0 = 1 / 2 := by norm_num [x, y]
      simp [M, h1, h0]
    linarith
  · intro q hq
    have hq' := mem_openUnitBoxVec_iff.mp hq
    have hq1_ne : q 1 ≠ 0 := (hq' 1).1.ne'
    have h1q1_ne : 1 - q 1 ≠ 0 := by linarith [(hq' 1).2]
    simp only [M, Pi.sub_apply, Pi.one_apply, hq1_ne, h1q1_ne, ↓reduceIte]
    ring

/-- **Remark 3.2** (`main.tex:502-505`): every coordinate projection satisfies
$M(q) + M(\mathbf{1} - q) = 1$ identically, so no point $q$ (on either the closed or open box)
satisfies $M(q) + M(\mathbf{1} - q) \neq 1$. -/
theorem proj_add_one_sub_eq_one {k : ℕ} (j : Fin k) (q : Fin k → ℝ) :
    (fun x ↦ x j) q + (fun x ↦ x j) (1 - q) = 1 := by
  simp only [Pi.sub_apply, Pi.one_apply]
  ring

end Papers.arxiv_1307_0666
end
end
