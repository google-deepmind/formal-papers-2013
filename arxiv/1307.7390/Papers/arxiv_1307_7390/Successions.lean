module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, and
   Mark C. Wilson, "Congruence successions in compositions", arXiv:1307.7390 (v1),
   https://arxiv.org/abs/1307.7390. Original paper copyright (c) 2013 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Nat.ModEq

/-!
# Congruence Successions in Integer Compositions (`arXiv:1307.7390v1`)

Foundational definitions, structural recurrences, and exact enumeration counts for
`(m, r)`-congruence successions in integer compositions (`Composition n`), establishing the
combinatorial framework of Mansour, Shattuck, and Wilson.

An `(m, r)`-congruence succession in a composition `c : Composition n` is an index `i` with
`i + 1 < c.length` such that `c.blocks[i + 1] ≡ c.blocks[i] + r [MOD m]`. Specializing to
`r = 0` yields `m`-congruence successions, and specializing further to `m = 2` yields parity
successions (`paritySuccessions`). Compositions with zero parity successions are
parity-alternating (`IsParityAlternating`), while compositions with no equal adjacent parts
are Carlitz (`IsCarlitz`).

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-1307.7390»`:

- **List-level statistic**: `listCongrSuccessions` together with `@[simp]` unfolding lemmas,
  `listCongrSuccessions_append`, `listCongrSuccessions_drop_succ`,
  `listCongrSuccessions_eq_card_filter`, and `listCongrSuccessions_reverse_zero`.
- **Composition statistics and predicates**: `congrSuccessions`, `congrSuccessions_eq_card_filter`,
  `congrSuccessions_le_length_sub_one`, `mCongrSuccessions`, `paritySuccessions`,
  `IsParityAlternating`, `isParityAlternating_iff_adjacent`, `IsCarlitz`, and
  `mCongrSuccessions_eq_zero_iff_isCarlitz_of_lt`.
- **Counting functions**: `countCongr`, `countCongrFirst`, `countMCongr`, `countParity`,
  `parityAltCount`, `noMCongrCount`, `carlitzCount`, `card_composition_length_eq`,
  `card_composition_length_eq_choose`, and vanishing lemmas.
- **Structural recurrences, bounds, and small values**: `sum_countCongrFirst_eq_countCongr`,
  `countCongrFirst_add_mod`, `countCongrFirst_one_length`, `countCongrFirst_succ_length`,
  `sum_countParity_eq_parityAltCount`, `sum_countMCongr_eq_noMCongrCount`,
  `countMCongr_eq_carlitzCount_of_lt`, `noMCongrCount_eq_sum_carlitzCount_of_lt`,
  `one_le_noMCongrCount`, `noMCongrCount_le_two_pow`, and concrete checks for
  `parityAltCount 0..3`.

## Source correspondence

Formalizes the definitions and structural decomposition identities of `arXiv:1307.7390v1`
(`main.tex`, Sections 1–3, lines 65–185 and 260–285):
- Section 1 (lines 67–81): `(m, r)`-congruence successions, `m`-congruence successions, parity
  successions, parity-alternating compositions, and Carlitz compositions.
- Section 2 (lines 85–148): `countCongrFirst`, `countCongr`, first-part shift recurrence
  `countCongrFirst_add_mod`, base case `countCongrFirst_one_length`, step recurrence
  `countCongrFirst_succ_length`, and the Carlitz reduction when `n < m`.
- Section 3 (lines 266–276): `parityAltCount`, length-sum decomposition
  `sum_countParity_eq_parityAltCount`, and initial values `parityAltCount 0..3`.
-/

public section

open scoped Finset

namespace Papers.arxiv_1307_7390

open Composition

/-! ### Congruence successions on lists -/

/-- The number of `(m, r)`-congruence successions in a list `l : List ℕ`, i.e., indices `i` with
`i + 1 < l.length` such that `l[i + 1] ≡ l[i] + r [MOD m]`. -/
@[expose] def listCongrSuccessions (m r : ℕ) : List ℕ → ℕ
  | [] | [_] => 0
  | a :: b :: t =>
      (if b ≡ a + r [MOD m] then 1 else 0) + listCongrSuccessions m r (b :: t)

/-- Unfolding lemma for `listCongrSuccessions`. -/
theorem listCongrSuccessions_def (m r : ℕ) (l : List ℕ) :
    listCongrSuccessions m r l =
      match l with
      | [] | [_] => 0
      | a :: b :: t =>
          (if b ≡ a + r [MOD m] then 1 else 0) + listCongrSuccessions m r (b :: t) := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> rfl

/-- The empty list has `0` congruence successions. -/
@[simp]
theorem listCongrSuccessions_nil (m r : ℕ) :
    listCongrSuccessions m r [] = 0 :=
  rfl

/-- A singleton list has `0` congruence successions. -/
@[simp]
theorem listCongrSuccessions_singleton (m r a : ℕ) :
    listCongrSuccessions m r [a] = 0 :=
  rfl

/-- Unfolding `listCongrSuccessions` on a list with at least two elements. -/
@[simp]
theorem listCongrSuccessions_cons_cons (m r a b : ℕ) (t : List ℕ) :
    listCongrSuccessions m r (a :: b :: t) =
      (if b ≡ a + r [MOD m] then 1 else 0) + listCongrSuccessions m r (b :: t) :=
  rfl

/-- Prepending `a` to `l` adds `1` succession iff `l` has head `b` with `b ≡ a + r [MOD m]`. -/
theorem listCongrSuccessions_cons_head? (m r a : ℕ) (l : List ℕ) :
    listCongrSuccessions m r (a :: l) =
      (match l.head? with
      | some b => if b ≡ a + r [MOD m] then 1 else 0
      | none => 0) + listCongrSuccessions m r l := by
  cases l with
  | nil => simp
  | cons b t => simp

/-- Prepending `a` to a nonempty list `l` adds `1` succession iff `l.head hl ≡ a + r [MOD m]`. -/
theorem listCongrSuccessions_cons_of_ne_nil (m r a : ℕ) {l : List ℕ} (hl : l ≠ []) :
    listCongrSuccessions m r (a :: l) =
      (if l.head hl ≡ a + r [MOD m] then 1 else 0) + listCongrSuccessions m r l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b t => rfl

/-- Congruence successions of an appended list `l₁ ++ l₂` decompose into the successions of `l₁`,
the successions of `l₂`, and a boundary term comparing `l₂.head?` with `l₁.getLast?`. -/
theorem listCongrSuccessions_append (m r : ℕ) (l₁ l₂ : List ℕ) :
    listCongrSuccessions m r (l₁ ++ l₂) =
      listCongrSuccessions m r l₁ + listCongrSuccessions m r l₂ +
        match l₁.getLast?, l₂.head? with
        | some a, some b => if b ≡ a + r [MOD m] then 1 else 0
        | _, _ => 0 := by
  match l₁ with
  | [] => simp
  | [a] =>
    cases l₂ with
    | nil => simp
    | cons b t =>
      simp only [List.singleton_append, listCongrSuccessions_cons_cons,
        listCongrSuccessions_singleton, List.getLast?_singleton, List.head?_cons, zero_add]
      omega
  | a :: b :: t =>
    have ih := listCongrSuccessions_append m r (b :: t) l₂
    simp only [List.cons_append, listCongrSuccessions_cons_cons] at ih ⊢
    have hlast : (a :: b :: t).getLast? = (b :: t).getLast? := rfl
    rw [hlast, ih]
    omega

/-- Append decomposition of `listCongrSuccessions` for two nonempty lists. -/
theorem listCongrSuccessions_append_of_ne_nil (m r : ℕ) {l₁ l₂ : List ℕ}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listCongrSuccessions m r (l₁ ++ l₂) =
      listCongrSuccessions m r l₁ +
        (if l₂.head h₂ ≡ l₁.getLast h₁ + r [MOD m] then 1 else 0) +
        listCongrSuccessions m r l₂ := by
  rw [listCongrSuccessions_append, List.getLast?_eq_some_getLast h₁,
    List.head?_eq_some_head h₂]
  dsimp only
  omega

/-- Congruence successions after appending a single element `b` on the right. -/
theorem listCongrSuccessions_append_singleton (m r : ℕ) (l : List ℕ) (b : ℕ) :
    listCongrSuccessions m r (l ++ [b]) =
      listCongrSuccessions m r l +
        match l.getLast? with
        | some a => if b ≡ a + r [MOD m] then 1 else 0
        | none => 0 := by
  rw [listCongrSuccessions_append, listCongrSuccessions_singleton, List.head?_cons, add_zero]
  cases l.getLast? <;> rfl

/-- Congruence successions of `l.drop k` peel off the index-`k` comparison when `k + 1 < l.length`.
-/
theorem listCongrSuccessions_drop_succ (m r : ℕ) {l : List ℕ} {k : ℕ} (hk : k + 1 < l.length) :
    listCongrSuccessions m r (l.drop k) =
      (if l[k + 1] ≡ l[k] + r [MOD m] then 1 else 0) +
        listCongrSuccessions m r (l.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hk]
  simp only [listCongrSuccessions_cons_cons]

/-- Splitting a list `l` at an interior position `0 < k < l.length` decomposes
`listCongrSuccessions m r l` into the prefix, the crossing pair `(l[k - 1], l[k])`, and the
suffix. -/
theorem listCongrSuccessions_eq_take_add_drop (m r : ℕ) {l : List ℕ} {k : ℕ}
    (hk0 : 0 < k) (hkl : k < l.length) :
    listCongrSuccessions m r l =
      listCongrSuccessions m r (l.take k) +
        (if l[k] ≡ l[k - 1] + r [MOD m] then 1 else 0) +
        listCongrSuccessions m r (l.drop k) := by
  have hsplit : l.take k ++ l.drop k = l := List.take_append_drop k l
  have h1 : l.take k ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_take]
    omega
  have h2 : l.drop k ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, List.length_drop]
    omega
  have hlast : (l.take k).getLast h1 = l[k - 1] := by
    rw [List.getLast_eq_getElem, List.getElem_take]
    congr 1
    simp only [List.length_take]
    omega
  have hhead : (l.drop k).head h2 = l[k] := by
    rw [List.head_eq_getElem, List.getElem_drop]
    simp only [Nat.add_zero]
  conv_lhs => rw [← hsplit]
  rw [listCongrSuccessions_append_of_ne_nil m r h1 h2, hlast, hhead]

/-- Dropping any prefix cannot increase the number of congruence successions. -/
theorem listCongrSuccessions_drop_le (m r : ℕ) (l : List ℕ) (k : ℕ) :
    listCongrSuccessions m r (l.drop k) ≤ listCongrSuccessions m r l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rcases lt_or_ge k l.length with hkl | hkl
    · have h := listCongrSuccessions_eq_take_add_drop m r hk0 hkl
      omega
    · rw [List.drop_of_length_le hkl, listCongrSuccessions_nil]
      exact Nat.zero_le _

/-- Taking any prefix cannot increase the number of congruence successions. -/
theorem listCongrSuccessions_take_le (m r : ℕ) (l : List ℕ) (k : ℕ) :
    listCongrSuccessions m r (l.take k) ≤ listCongrSuccessions m r l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rcases lt_or_ge k l.length with hkl | hkl
    · have h := listCongrSuccessions_eq_take_add_drop m r hk0 hkl
      omega
    · rw [List.take_of_length_le hkl]

/-- Changing the first element of a list to a congruent value modulo `m` preserves
`listCongrSuccessions`. -/
theorem listCongrSuccessions_cons_modEq (m r : ℕ) {a a' : ℕ} (h : a' ≡ a [MOD m])
    (l : List ℕ) :
    listCongrSuccessions m r (a' :: l) = listCongrSuccessions m r (a :: l) := by
  cases l with
  | nil => simp
  | cons b t =>
    simp only [listCongrSuccessions_cons_cons]
    have heq : (b ≡ a' + r [MOD m]) ↔ (b ≡ a + r [MOD m]) := by
      have had : a' + r ≡ a + r [MOD m] := h.add_right r
      exact ⟨fun hb ↦ hb.trans had, fun hb ↦ hb.trans had.symm⟩
    simp [heq]

/-- Changing the last element of `l ++ [b]` to a congruent value modulo `m` preserves
`listCongrSuccessions`. -/
theorem listCongrSuccessions_append_singleton_modEq (m r : ℕ) (l : List ℕ) {b b' : ℕ}
    (h : b' ≡ b [MOD m]) :
    listCongrSuccessions m r (l ++ [b']) = listCongrSuccessions m r (l ++ [b]) := by
  simp only [listCongrSuccessions_append_singleton]
  cases l.getLast? with
  | none => rfl
  | some a =>
    have heq : (b' ≡ a + r [MOD m]) ↔ (b ≡ a + r [MOD m]) :=
      ⟨fun hb ↦ h.symm.trans hb, fun hb ↦ h.trans hb⟩
    simp [heq]

/-- `listCongrSuccessions m r l` equals the cardinality of the set of indices
`i : Fin (l.length - 1)` satisfying `l[i.1 + 1] ≡ l[i.1] + r [MOD m]`. -/
theorem listCongrSuccessions_eq_card_filter (m r : ℕ) (l : List ℕ) :
    listCongrSuccessions m r l =
      #((Finset.univ : Finset (Fin (l.length - 1))).filter
        fun i ↦ l[i.1 + 1] ≡ l[i.1] + r [MOD m]) := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    have ih := listCongrSuccessions_eq_card_filter m r (b :: t)
    simp only [listCongrSuccessions_cons_cons, Finset.card_filter] at ih ⊢
    rw [ih]
    have hlen : (a :: b :: t).length - 1 = t.length + 1 := by simp
    have hlen' : (b :: t).length - 1 = t.length := by simp
    have hsum := Fin.sum_univ_succ (f := fun i : Fin (t.length + 1) ↦
      if (a :: b :: t)[i.1 + 1] ≡ (a :: b :: t)[i.1] + r [MOD m] then 1 else 0)
    let e₁ : Fin ((a :: b :: t).length - 1) ≃ Fin (t.length + 1) :=
      ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩
    have hsum' : ∑ i : Fin ((a :: b :: t).length - 1),
        (if (a :: b :: t)[i.1 + 1] ≡ (a :: b :: t)[i.1] + r [MOD m] then 1 else 0) =
        ∑ i : Fin (t.length + 1),
          (if (a :: b :: t)[i.1 + 1] ≡ (a :: b :: t)[i.1] + r [MOD m] then 1 else 0) :=
      Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl
    rw [hsum', hsum]
    simp only [Fin.val_zero, zero_add, List.getElem_cons_succ, List.getElem_cons_zero,
      Fin.val_succ]
    congr 1

/-- The number of congruence successions in `l` is at most `l.length - 1`. -/
theorem listCongrSuccessions_le_length_sub_one (m r : ℕ) (l : List ℕ) :
    listCongrSuccessions m r l ≤ l.length - 1 := by
  rw [listCongrSuccessions_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- A list has zero `(m, r)`-congruence successions iff no adjacent pair satisfies the congruence.
-/
theorem listCongrSuccessions_eq_zero_iff (m r : ℕ) (l : List ℕ) :
    listCongrSuccessions m r l = 0 ↔
      ∀ i : ℕ, (hi : i + 1 < l.length) → ¬ l[i + 1] ≡ l[i] + r [MOD m] := by
  rw [listCongrSuccessions_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hi
    have h' := h (Finset.mem_univ (⟨i, by omega⟩ : Fin (l.length - 1)))
    simpa using h'
  · intro h ⟨i, hi⟩ _
    exact h i (by omega)

/-- Reversing a list preserves the number of `m`-congruence successions (`r = 0`). -/
theorem listCongrSuccessions_reverse_zero (m : ℕ) (l : List ℕ) :
    listCongrSuccessions m 0 l.reverse = listCongrSuccessions m 0 l := by
  rw [listCongrSuccessions_eq_card_filter, listCongrSuccessions_eq_card_filter]
  have hlen : l.reverse.length = l.length := List.length_reverse
  refine Finset.card_bij
    (fun (i : Fin (l.reverse.length - 1)) _ ↦ ⟨l.length - 2 - i.1, by
      have hi := i.isLt
      omega⟩) ?_ ?_ ?_
  · intro ⟨i, hi⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hmem ⊢
    have hrev₁ : l.reverse[i + 1]'(by omega) = l[l.length - 2 - i]'(by omega) := by
      rw [List.getElem_reverse]
      congr 1
      omega
    have hrev₀ : l.reverse[i]'(by omega) = l[l.length - 2 - i + 1]'(by omega) := by
      rw [List.getElem_reverse]
      congr 1
      omega
    rw [hrev₁, hrev₀] at hmem
    exact hmem.symm
  · intro i _ j _ h
    simp only [Fin.ext_iff] at h ⊢
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro ⟨j, hj⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hmem
    refine ⟨⟨l.length - 2 - j, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
      have hrev₁ : l.reverse[l.length - 2 - j + 1]'(by omega) = l[j]'(by omega) := by
        rw [List.getElem_reverse]
        congr 1
        omega
      have hrev₀ : l.reverse[l.length - 2 - j]'(by omega) = l[j + 1]'(by omega) := by
        rw [List.getElem_reverse]
        congr 1
        omega
      rw [hrev₁, hrev₀]
      exact hmem.symm
    · ext
      dsimp
      omega

/-! ### Congruence successions on `Composition n` -/

/-- The number of `(m, r)`-congruence successions in a composition `c : Composition n`, i.e., the
number of indices `i` with `i + 1 < c.length` such that
`c.blocks[i + 1] ≡ c.blocks[i] + r [MOD m]`. -/
@[expose] def congrSuccessions (m r : ℕ) {n : ℕ} (c : Composition n) : ℕ :=
  listCongrSuccessions m r c.blocks

/-- Unfolding lemma for `congrSuccessions`. -/
theorem congrSuccessions_def (m r : ℕ) {n : ℕ} (c : Composition n) :
    congrSuccessions m r c = listCongrSuccessions m r c.blocks :=
  rfl

/-- Casting a composition preserves its `(m, r)`-congruence succession count. -/
@[simp]
theorem congrSuccessions_cast (m r : ℕ) {n₁ n₂ : ℕ} (c : Composition n₁) (h : n₁ = n₂) :
    congrSuccessions m r (c.cast h) = congrSuccessions m r c :=
  rfl

/-- A single-part composition has `0` congruence successions. -/
@[simp]
theorem congrSuccessions_single (m r n : ℕ) (hn : 0 < n) :
    congrSuccessions m r (single n hn) = 0 :=
  rfl

/-- Any composition of `0` has `0` congruence successions. -/
theorem congrSuccessions_zero (m r : ℕ) (c : Composition 0) :
    congrSuccessions m r c = 0 := by
  rw [congrSuccessions_def, (blocks_eq_nil c).mpr rfl, listCongrSuccessions_nil]

/-- Any composition with at most one block has `0` congruence successions. -/
theorem congrSuccessions_eq_zero_of_length_le_one (m r : ℕ) {n : ℕ} (c : Composition n)
    (hlen : c.length ≤ 1) :
    congrSuccessions m r c = 0 := by
  rw [congrSuccessions_def]
  cases hb : c.blocks with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b u =>
      have hlen' := c.blocks_length
      rw [hb] at hlen'
      simp only [List.length_cons] at hlen'
      omega

/-- `congrSuccessions m r c` equals the cardinality of the filtered `Fin (c.length - 1)` of
indices `i` satisfying `c.blocks[i.1 + 1] ≡ c.blocks[i.1] + r [MOD m]`. -/
theorem congrSuccessions_eq_card_filter (m r : ℕ) {n : ℕ} (c : Composition n) :
    congrSuccessions m r c =
      #((Finset.univ : Finset (Fin (c.length - 1))).filter fun i ↦
        c.blocks[i.1 + 1]'(by rw [c.blocks_length]; omega) ≡
          c.blocks[i.1]'(by rw [c.blocks_length]; omega) + r [MOD m]) :=
  listCongrSuccessions_eq_card_filter m r c.blocks

/-- The number of `(m, r)`-congruence successions in `c` is at most `c.length - 1`. -/
theorem congrSuccessions_le_length_sub_one (m r : ℕ) {n : ℕ} (c : Composition n) :
    congrSuccessions m r c ≤ c.length - 1 :=
  listCongrSuccessions_le_length_sub_one m r c.blocks

/-- A composition `c` has zero `(m, r)`-congruence successions iff no adjacent pair of blocks
satisfies `c.blocks[i + 1] ≡ c.blocks[i] + r [MOD m]`. -/
theorem congrSuccessions_eq_zero_iff (m r : ℕ) {n : ℕ} (c : Composition n) :
    congrSuccessions m r c = 0 ↔
      ∀ i : ℕ, (hi : i + 1 < c.length) →
        ¬ c.blocks[i + 1]'(c.blocks_length.symm ▸ hi) ≡
            c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi) + r [MOD m] :=
  listCongrSuccessions_eq_zero_iff m r c.blocks

/-- Appending two compositions adds their `(m, r)`-congruence successions plus the boundary
comparison between the last part of `c₁` and the first part of `c₂`. -/
theorem congrSuccessions_append (m r : ℕ) {n₁ n₂ : ℕ}
    (c₁ : Composition n₁) (c₂ : Composition n₂) :
    congrSuccessions m r (c₁.append c₂) =
      congrSuccessions m r c₁ + congrSuccessions m r c₂ +
        match c₁.blocks.getLast?, c₂.blocks.head? with
        | some a, some b => if b ≡ a + r [MOD m] then 1 else 0
        | _, _ => 0 :=
  listCongrSuccessions_append m r c₁.blocks c₂.blocks

/-- The number of `m`-congruence successions (`r = 0`) in a composition `c`. -/
@[expose] def mCongrSuccessions (m : ℕ) {n : ℕ} (c : Composition n) : ℕ :=
  congrSuccessions m 0 c

/-- Unfolding lemma for `mCongrSuccessions`. -/
theorem mCongrSuccessions_def (m : ℕ) {n : ℕ} (c : Composition n) :
    mCongrSuccessions m c = congrSuccessions m 0 c :=
  rfl

/-- Casting a composition preserves its `m`-congruence succession count. -/
@[simp]
theorem mCongrSuccessions_cast (m : ℕ) {n₁ n₂ : ℕ} (c : Composition n₁) (h : n₁ = n₂) :
    mCongrSuccessions m (c.cast h) = mCongrSuccessions m c :=
  rfl

/-- A single-part composition has `0` `m`-congruence successions. -/
@[simp]
theorem mCongrSuccessions_single (m n : ℕ) (hn : 0 < n) :
    mCongrSuccessions m (single n hn) = 0 :=
  rfl

/-- Any composition of `0` has `0` `m`-congruence successions. -/
theorem mCongrSuccessions_zero (m : ℕ) (c : Composition 0) :
    mCongrSuccessions m c = 0 :=
  congrSuccessions_zero m 0 c

/-- `mCongrSuccessions m c` equals the number of indices `i : Fin (c.length - 1)` with
`c.blocks[i.1 + 1] ≡ c.blocks[i.1] [MOD m]`. -/
theorem mCongrSuccessions_eq_card_filter (m : ℕ) {n : ℕ} (c : Composition n) :
    mCongrSuccessions m c =
      #((Finset.univ : Finset (Fin (c.length - 1))).filter fun i ↦
        c.blocks[i.1 + 1]'(by rw [c.blocks_length]; omega) ≡
          c.blocks[i.1]'(by rw [c.blocks_length]; omega) [MOD m]) := by
  rw [mCongrSuccessions_def, congrSuccessions_eq_card_filter]
  simp only [add_zero]

/-- The number of `m`-congruence successions in `c` is at most `c.length - 1`. -/
theorem mCongrSuccessions_le_length_sub_one (m : ℕ) {n : ℕ} (c : Composition n) :
    mCongrSuccessions m c ≤ c.length - 1 :=
  congrSuccessions_le_length_sub_one m 0 c

/-- Reversing a composition preserves its `m`-congruence succession count. -/
theorem mCongrSuccessions_reverse (m : ℕ) {n : ℕ} (c : Composition n) :
    mCongrSuccessions m c.reverse = mCongrSuccessions m c :=
  listCongrSuccessions_reverse_zero m c.blocks

/-- The number of parity successions (`m = 2, r = 0`) in a composition `c`. -/
@[expose] def paritySuccessions {n : ℕ} (c : Composition n) : ℕ :=
  mCongrSuccessions 2 c

/-- Unfolding lemma for `paritySuccessions`. -/
theorem paritySuccessions_def {n : ℕ} (c : Composition n) :
    paritySuccessions c = mCongrSuccessions 2 c :=
  rfl

/-- Casting a composition preserves its parity succession count. -/
@[simp]
theorem paritySuccessions_cast {n₁ n₂ : ℕ} (c : Composition n₁) (h : n₁ = n₂) :
    paritySuccessions (c.cast h) = paritySuccessions c :=
  rfl

/-- A single-part composition has `0` parity successions. -/
@[simp]
theorem paritySuccessions_single (n : ℕ) (hn : 0 < n) :
    paritySuccessions (single n hn) = 0 :=
  rfl

/-- Any composition of `0` has `0` parity successions. -/
theorem paritySuccessions_zero (c : Composition 0) :
    paritySuccessions c = 0 :=
  mCongrSuccessions_zero 2 c

/-- `paritySuccessions c` equals the number of indices `i : Fin (c.length - 1)` with
`c.blocks[i.1 + 1] ≡ c.blocks[i.1] [MOD 2]`. -/
theorem paritySuccessions_eq_card_filter {n : ℕ} (c : Composition n) :
    paritySuccessions c =
      #((Finset.univ : Finset (Fin (c.length - 1))).filter fun i ↦
        c.blocks[i.1 + 1]'(by rw [c.blocks_length]; omega) ≡
          c.blocks[i.1]'(by rw [c.blocks_length]; omega) [MOD 2]) :=
  mCongrSuccessions_eq_card_filter 2 c

/-- The number of parity successions in `c` is at most `c.length - 1`. -/
theorem paritySuccessions_le_length_sub_one {n : ℕ} (c : Composition n) :
    paritySuccessions c ≤ c.length - 1 :=
  mCongrSuccessions_le_length_sub_one 2 c

/-- Reversing a composition preserves its parity succession count. -/
theorem paritySuccessions_reverse {n : ℕ} (c : Composition n) :
    paritySuccessions c.reverse = paritySuccessions c :=
  mCongrSuccessions_reverse 2 c

/-! ### Parity-alternating and Carlitz compositions -/

/-- A composition is parity-alternating if it has no parity successions. -/
@[expose] def IsParityAlternating {n : ℕ} (c : Composition n) : Prop :=
  paritySuccessions c = 0

/-- Computable decidability of `IsParityAlternating`. -/
instance instDecidableIsParityAlternating {n : ℕ} (c : Composition n) :
    Decidable (IsParityAlternating c) :=
  inferInstanceAs (Decidable (paritySuccessions c = 0))

/-- Unfolding lemma for `IsParityAlternating`. -/
theorem isParityAlternating_def {n : ℕ} (c : Composition n) :
    IsParityAlternating c ↔ paritySuccessions c = 0 :=
  Iff.rfl

/-- Simplification characterization of `IsParityAlternating`. -/
@[simp]
theorem isParityAlternating_iff {n : ℕ} {c : Composition n} :
    IsParityAlternating c ↔ paritySuccessions c = 0 :=
  Iff.rfl

/-- A composition is parity-alternating iff adjacent blocks have different remainders modulo `2`.
-/
theorem isParityAlternating_iff_adjacent {n : ℕ} (c : Composition n) :
    IsParityAlternating c ↔
      ∀ i : ℕ, (hi : i + 1 < c.length) →
        c.blocks[i + 1]'(c.blocks_length.symm ▸ hi) % 2 ≠
          c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi) % 2 := by
  rw [isParityAlternating_def, paritySuccessions_def, mCongrSuccessions_def,
    congrSuccessions_eq_zero_iff]
  simp [Nat.ModEq]

/-- Reversal preserves the property of being parity-alternating. -/
theorem isParityAlternating_reverse_iff {n : ℕ} (c : Composition n) :
    IsParityAlternating c.reverse ↔ IsParityAlternating c := by
  simp [paritySuccessions_reverse]

/-- Every single-part composition is parity-alternating. -/
theorem isParityAlternating_single (n : ℕ) (hn : 0 < n) :
    IsParityAlternating (single n hn) :=
  paritySuccessions_single n hn

/-- A composition is Carlitz if no two adjacent blocks are equal. -/
@[expose] def IsCarlitz {n : ℕ} (c : Composition n) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < c.length) →
    c.blocks[i + 1]'(c.blocks_length.symm ▸ hi) ≠
      c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi)

/-- Computable decidability of `IsCarlitz`. -/
instance instDecidableIsCarlitz {n : ℕ} (c : Composition n) : Decidable (IsCarlitz c) :=
  decidable_of_iff
    (∀ i : Fin (c.length - 1),
      c.blocks[i.1 + 1]'(by rw [c.blocks_length]; omega) ≠
        c.blocks[i.1]'(by rw [c.blocks_length]; omega))
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by omega)⟩

/-- Unfolding lemma for `IsCarlitz`. -/
theorem isCarlitz_def {n : ℕ} (c : Composition n) :
    IsCarlitz c ↔
      ∀ i : ℕ, (hi : i + 1 < c.length) →
        c.blocks[i + 1]'(c.blocks_length.symm ▸ hi) ≠
          c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi) :=
  Iff.rfl

/-- Simplification characterization of `IsCarlitz`. -/
@[simp]
theorem isCarlitz_iff {n : ℕ} {c : Composition n} :
    IsCarlitz c ↔
      ∀ i : ℕ, (hi : i + 1 < c.length) →
        c.blocks[i + 1]'(c.blocks_length.symm ▸ hi) ≠
          c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi) :=
  Iff.rfl

/-- Reversal preserves the Carlitz property. -/
theorem isCarlitz_reverse_iff {n : ℕ} (c : Composition n) :
    IsCarlitz c.reverse ↔ IsCarlitz c := by
  have hlen : c.reverse.length = c.length := by
    dsimp [Composition.length]
    rw [c.reverse_blocks, List.length_reverse]
  simp only [isCarlitz_iff, hlen, reverse_blocks]
  constructor
  · intro h i hi
    have h' := h (c.length - 2 - i) (by omega)
    have hrev₁ : c.blocks.reverse[c.length - 2 - i + 1]'(by
        rw [List.length_reverse, c.blocks_length]; omega) =
        c.blocks[i]'(by rw [c.blocks_length]; omega) := by
      rw [List.getElem_reverse]
      congr 1
      rw [c.blocks_length]
      omega
    have hrev₀ : c.blocks.reverse[c.length - 2 - i]'(by
        rw [List.length_reverse, c.blocks_length]; omega) =
        c.blocks[i + 1]'(by rw [c.blocks_length]; omega) := by
      rw [List.getElem_reverse]
      congr 1
      rw [c.blocks_length]
      omega
    rw [hrev₁, hrev₀] at h'
    exact h'.symm
  · intro h i hi
    have h' := h (c.length - 2 - i) (by omega)
    have hrev₁ : c.blocks.reverse[i + 1]'(by
        rw [List.length_reverse, c.blocks_length]; omega) =
        c.blocks[c.length - 2 - i]'(by rw [c.blocks_length]; omega) := by
      rw [List.getElem_reverse]
      congr 1
      rw [c.blocks_length]
      omega
    have hrev₀ : c.blocks.reverse[i]'(by
        rw [List.length_reverse, c.blocks_length]; omega) =
        c.blocks[c.length - 2 - i + 1]'(by rw [c.blocks_length]; omega) := by
      rw [List.getElem_reverse]
      congr 1
      rw [c.blocks_length]
      omega
    rw [hrev₁, hrev₀]
    exact h'.symm

/-- Every single-part composition is Carlitz. -/
theorem isCarlitz_single (n : ℕ) (hn : 0 < n) :
    IsCarlitz (single n hn) := by
  intro i hi
  simp at hi

/-- When `n < m`, a composition of `n` has zero `m`-congruence successions iff it is Carlitz. -/
theorem mCongrSuccessions_eq_zero_iff_isCarlitz_of_lt {m n : ℕ} (c : Composition n)
    (hn : n < m) :
    mCongrSuccessions m c = 0 ↔ IsCarlitz c := by
  rw [mCongrSuccessions_def, congrSuccessions_eq_zero_iff, isCarlitz_def]
  refine forall₂_congr fun i hi ↦ ?_
  have h1 : c.blocks[i + 1]'(c.blocks_length.symm ▸ hi) < m :=
    lt_of_le_of_lt (c.blocks_le (List.getElem_mem _)) hn
  have h0 : c.blocks[i]'(c.blocks_length.symm ▸ Nat.lt_of_succ_lt hi) < m :=
    lt_of_le_of_lt (c.blocks_le (List.getElem_mem _)) hn
  simp [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h0]

/-! ### Counting functions on `Composition n` -/

/-- Number of compositions of `n` having `d` parts and `a` `(m, r)`-congruence successions. -/
@[expose] def countCongr (m r n d a : ℕ) : ℕ :=
  #{c : Composition n | c.length = d ∧ congrSuccessions m r c = a}

/-- Number of compositions of `n` with first part `fp`, `d` parts, and `a` `(m, r)`-congruence
successions. -/
@[expose] def countCongrFirst (m r fp n d a : ℕ) : ℕ :=
  #{c : Composition n | c.blocks.head? = some fp ∧ c.length = d ∧ congrSuccessions m r c = a}

/-- Number of compositions of `n` having `d` parts and `a` `m`-congruence successions. -/
@[expose] def countMCongr (m n d a : ℕ) : ℕ :=
  countCongr m 0 n d a

/-- Number of compositions of `n` having `d` parts and `a` parity successions. -/
@[expose] def countParity (n d a : ℕ) : ℕ :=
  countMCongr 2 n d a

/-- Number of parity-alternating compositions of `n`. -/
@[expose] def parityAltCount (n : ℕ) : ℕ :=
  #{c : Composition n | paritySuccessions c = 0}

/-- Number of compositions of `n` having zero `m`-congruence successions. -/
@[expose] def noMCongrCount (m n : ℕ) : ℕ :=
  #{c : Composition n | mCongrSuccessions m c = 0}

/-- Number of Carlitz compositions of `n` having `d` parts. -/
@[expose] def carlitzCount (n d : ℕ) : ℕ :=
  #{c : Composition n | c.length = d ∧ IsCarlitz c}

/-- Unfolding lemma for `countCongr`. -/
theorem countCongr_def (m r n d a : ℕ) :
    countCongr m r n d a = #{c : Composition n | c.length = d ∧ congrSuccessions m r c = a} :=
  rfl

/-- Unfolding lemma for `countCongrFirst`. -/
theorem countCongrFirst_def (m r fp n d a : ℕ) :
    countCongrFirst m r fp n d a =
      #{c : Composition n |
        c.blocks.head? = some fp ∧ c.length = d ∧ congrSuccessions m r c = a} :=
  rfl

/-- Unfolding lemma for `countMCongr`. -/
theorem countMCongr_def (m n d a : ℕ) :
    countMCongr m n d a = countCongr m 0 n d a :=
  rfl

/-- Unfolding lemma for `countParity`. -/
theorem countParity_def (n d a : ℕ) :
    countParity n d a = countMCongr 2 n d a :=
  rfl

/-- Unfolding lemma for `parityAltCount`. -/
theorem parityAltCount_def (n : ℕ) :
    parityAltCount n = #{c : Composition n | paritySuccessions c = 0} :=
  rfl

/-- Unfolding lemma for `noMCongrCount`. -/
theorem noMCongrCount_def (m n : ℕ) :
    noMCongrCount m n = #{c : Composition n | mCongrSuccessions m c = 0} :=
  rfl

/-- Unfolding lemma for `carlitzCount`. -/
theorem carlitzCount_def (n d : ℕ) :
    carlitzCount n d = #{c : Composition n | c.length = d ∧ IsCarlitz c} :=
  rfl

/-- For `n = 0`, `countCongr m r 0 d a` equals `1` if `d = 0 ∧ a = 0` and `0` otherwise. -/
theorem countCongr_zero_left (m r d a : ℕ) :
    countCongr m r 0 d a = if d = 0 ∧ a = 0 then 1 else 0 := by
  rw [countCongr_def]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have huniv : ({c : Composition 0 | c.length = 0 ∧ congrSuccessions m r c = 0} :
        Finset (Composition 0)) = Finset.univ := by
      ext c
      simp [congrSuccessions_zero m r c]
    rw [huniv, Finset.card_univ, composition_card]
    rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    exact h ⟨(c.length_eq_zero.mpr rfl) ▸ hc.1.symm, (congrSuccessions_zero m r c) ▸ hc.2.symm⟩

/-- For `d = 0`, `countCongr m r n 0 a` equals `1` if `n = 0 ∧ a = 0` and `0` otherwise. -/
theorem countCongr_zero_length (m r n a : ℕ) :
    countCongr m r n 0 a = if n = 0 ∧ a = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using countCongr_zero_left m r 0 a
  · have hne : n ≠ 0 := hn.ne'
    simp only [hne, false_and, ↓reduceIte]
    rw [countCongr_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have hpos := c.length_pos_of_pos hn
    omega

/-- No composition of `n` has length strictly greater than `n`. -/
theorem countCongr_eq_zero_of_length_gt {m r n d a : ℕ} (h : n < d) :
    countCongr m r n d a = 0 := by
  rw [countCongr_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hle := c.length_le
  omega

/-- No composition of length `d` can have more than `d - 1` congruence successions. -/
theorem countCongr_eq_zero_of_congr_gt {m r n d a : ℕ} (h : d - 1 < a) :
    countCongr m r n d a = 0 := by
  rw [countCongr_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hle := congrSuccessions_le_length_sub_one m r c
  omega

/-- For `1 ≤ n`, there is a unique composition of `n` of length `1`, which has `0` successions. -/
theorem countCongr_one_length (m r : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    countCongr m r n 1 a = if a = 0 then 1 else 0 := by
  rw [countCongr_def]
  split_ifs with ha
  · subst ha
    have hsing : ({c : Composition n | c.length = 1 ∧ congrSuccessions m r c = 0} :
        Finset (Composition n)) = {single n hn} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hc
        exact (eq_single_iff_length hn).mpr hc.1
      · rintro rfl
        simp
    rw [hsing, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have hle := congrSuccessions_le_length_sub_one m r c
    omega

/-- No composition has first part `0`. -/
theorem countCongrFirst_eq_zero_of_zero (m r n d a : ℕ) :
    countCongrFirst m r 0 n d a = 0 := by
  rw [countCongrFirst_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hpos := c.blocks_pos (List.mem_of_mem_head? hc.1)
  omega

/-- No composition of `0` has a first part. -/
theorem countCongrFirst_eq_zero_of_size_zero (m r fp d a : ℕ) :
    countCongrFirst m r fp 0 d a = 0 := by
  rw [countCongrFirst_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hnil := (blocks_eq_nil c).mpr rfl
  rw [hnil] at hc
  simp at hc

/-- No composition of length `0` has a first part. -/
theorem countCongrFirst_eq_zero_of_length_zero (m r fp n a : ℕ) :
    countCongrFirst m r fp n 0 a = 0 := by
  rw [countCongrFirst_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hnil : c.blocks = [] := List.length_eq_zero_iff.mp hc.2.1
  rw [hnil] at hc
  simp at hc

/-- No composition of `n` has a first part strictly exceeding `n`. -/
theorem countCongrFirst_eq_zero_of_lt {m r fp n d a : ℕ} (h : n < fp) :
    countCongrFirst m r fp n d a = 0 := by
  rw [countCongrFirst_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hle := c.blocks_le (List.mem_of_mem_head? hc.1)
  omega

/-- No composition of `n` with fixed first part has length strictly greater than `n`. -/
theorem countCongrFirst_eq_zero_of_length_gt {m r fp n d a : ℕ} (h : n < d) :
    countCongrFirst m r fp n d a = 0 := by
  rw [countCongrFirst_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hle := c.length_le
  omega

/-- No composition of length `d` with fixed first part can have more than `d - 1` successions. -/
theorem countCongrFirst_eq_zero_of_congr_gt {m r fp n d a : ℕ} (h : d - 1 < a) :
    countCongrFirst m r fp n d a = 0 := by
  rw [countCongrFirst_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hle := congrSuccessions_le_length_sub_one m r c
  omega

/-- For `n = 0`, `carlitzCount 0 d` equals `1` if `d = 0` and `0` otherwise. -/
theorem carlitzCount_zero_left (d : ℕ) :
    carlitzCount 0 d = if d = 0 then 1 else 0 := by
  rw [carlitzCount_def]
  split_ifs with hd
  · subst hd
    have huniv : ({c : Composition 0 | c.length = 0 ∧ IsCarlitz c} :
        Finset (Composition 0)) = Finset.univ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨c.length_eq_zero.mpr rfl, fun i hi ↦ ?_⟩
      rw [c.length_eq_zero.mpr rfl] at hi
      omega
    rw [huniv, Finset.card_univ, composition_card]
    rfl
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    exact hd ((c.length_eq_zero.mpr rfl) ▸ hc.1.symm)

/-- No Carlitz composition of `n` has length strictly greater than `n`. -/
theorem carlitzCount_eq_zero_of_length_gt {n d : ℕ} (h : n < d) :
    carlitzCount n d = 0 := by
  rw [carlitzCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hle := c.length_le
  omega

/-! ### Core structural recurrences, bounds, and concrete values -/

private lemma blocks_eq_cons_tail_of_head? {n fp : ℕ} {c : Composition n}
    (hhead : c.blocks.head? = some fp) : c.blocks = fp :: c.blocks.tail := by
  cases hb : c.blocks with
  | nil => rw [hb] at hhead; simp at hhead
  | cons x xs =>
    rw [hb, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rfl

private lemma head?_getD_mem_Icc {n : ℕ} (c : Composition n) (hne : c.blocks ≠ []) :
    c.blocks.head?.getD 0 ∈ Finset.Icc 1 n := by
  obtain ⟨fp, _, hblocks⟩ := List.exists_cons_of_ne_nil hne
  have hhead : c.blocks.head? = some fp := by rw [hblocks]; rfl
  rw [hhead, Option.getD_some, Finset.mem_Icc]
  have hmem : fp ∈ c.blocks := hblocks ▸ List.mem_cons_self
  exact ⟨c.one_le_blocks hmem, c.blocks_le hmem⟩

private lemma tail_length_of_head? {n fp : ℕ} {c : Composition n}
    (hhead : c.blocks.head? = some fp) : c.blocks.tail.length + 1 = c.length := by
  have hcons := blocks_eq_cons_tail_of_head? hhead
  dsimp only [length]
  conv_rhs => rw [hcons, List.length_cons]

private lemma head?_eq_some_of_getD_eq {n t : ℕ} {c : Composition n}
    (hne : c.blocks ≠ []) (hgetD : c.blocks.head?.getD 0 = t) :
    c.blocks.head? = some t := by
  obtain ⟨b, _, hblocks⟩ := List.exists_cons_of_ne_nil hne
  have hhead : c.blocks.head? = some b := by rw [hblocks]; rfl
  rw [hhead, Option.getD_some] at hgetD
  subst hgetD
  exact hhead

/-- For `1 ≤ n` and `1 ≤ d`, partitioning compositions by their first part `fp ∈ {1, ..., n}`
sums `countCongrFirst` to `countCongr`. -/
theorem sum_countCongrFirst_eq_countCongr (m r : ℕ) {n d : ℕ} (a : ℕ)
    (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∑ fp ∈ Finset.Icc 1 n, countCongrFirst m r fp n d a = countCongr m r n d a := by
  let S : Finset (Composition n) :=
    Finset.univ.filter fun c ↦ c.length = d ∧ congrSuccessions m r c = a
  have hmem : ∀ c ∈ S, c.blocks.head?.getD 0 ∈ Finset.Icc 1 n := fun c _ ↦
    head?_getD_mem_Icc c
      (by rw [← List.length_pos_iff_ne_nil, blocks_length]; exact c.length_pos_of_pos hn)
  have hpart :=
    Finset.card_eq_sum_card_fiberwise (f := fun c : Composition n ↦ c.blocks.head?.getD 0) hmem
  rw [← countCongr_def] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun fp _ ↦ ?_
  rw [countCongrFirst_def]
  congr 1
  ext c
  dsimp only [S]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hhead, hlen, hcong⟩
    exact ⟨⟨hlen, hcong⟩, by rw [hhead]; rfl⟩
  · rintro ⟨⟨hlen, hcong⟩, hheadD⟩
    have hne : c.blocks ≠ [] := by rw [← List.length_pos_iff_ne_nil, blocks_length]; omega
    exact ⟨head?_eq_some_of_getD_eq hne hheadD, hlen, hcong⟩

/-- Adding `m` to the first part gives an exact bijection on compositions counted by
`countCongrFirst` (for `1 ≤ m` and `1 ≤ fp`). -/
theorem countCongrFirst_add_mod {m : ℕ} (r : ℕ) {fp : ℕ} (n d a : ℕ)
    (hm : 1 ≤ m) (hfp : 1 ≤ fp) :
    countCongrFirst m r (m + fp) (n + m) d a = countCongrFirst m r fp n d a := by
  rw [countCongrFirst_def, countCongrFirst_def]
  refine Finset.card_bij
    (fun (c : Composition (n + m)) (hc : c ∈ Finset.univ.filter fun c : Composition (n + m) ↦
        c.blocks.head? = some (m + fp) ∧ c.length = d ∧ congrSuccessions m r c = a) ↦
      ({ blocks := fp :: c.blocks.tail
         blocks_pos := fun hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ by omega)
           (fun h ↦ c.blocks_pos (List.mem_of_mem_tail h))
         blocks_sum := by
           have hcons := blocks_eq_cons_tail_of_head? (Finset.mem_filter.mp hc).2.1
           have hsum := c.blocks_sum
           rw [hcons, List.sum_cons] at hsum
           rw [List.sum_cons]
           omega } : Composition n)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨hhead, hlen, hcong⟩
    have hcons := blocks_eq_cons_tail_of_head? hhead
    refine ⟨rfl, ?_, ?_⟩
    · change (fp :: c.blocks.tail).length = d
      rw [List.length_cons, tail_length_of_head? hhead, hlen]
    · rw [congrSuccessions_def]
      change listCongrSuccessions m r (fp :: c.blocks.tail) = a
      have hmod : fp ≡ m + fp [MOD m] := by
        simpa only [mul_one] using (Nat.ModEq.modulus_mul_add (m := m) (a := 1) (b := fp)).symm
      rw [listCongrSuccessions_cons_modEq m r hmod c.blocks.tail, ← hcons, ← congrSuccessions_def]
      exact hcong
  · intro c₁ hc₁ c₂ hc₂ heq
    have htail : c₁.blocks.tail = c₂.blocks.tail := (List.cons.inj (congrArg blocks heq)).2
    have hcons₁ := blocks_eq_cons_tail_of_head? (Finset.mem_filter.mp hc₁).2.1
    have hcons₂ := blocks_eq_cons_tail_of_head? (Finset.mem_filter.mp hc₂).2.1
    ext1
    rw [hcons₁, hcons₂, htail]
  · intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    rcases hc' with ⟨hhead', hlen', hcong'⟩
    have hcons' := blocks_eq_cons_tail_of_head? hhead'
    let c : Composition (n + m) :=
      { blocks := (m + fp) :: c'.blocks.tail
        blocks_pos := fun hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ by omega)
          (fun h ↦ c'.blocks_pos (List.mem_of_mem_tail h))
        blocks_sum := by
          have hsum := c'.blocks_sum
          rw [hcons', List.sum_cons] at hsum
          rw [List.sum_cons]
          omega }
    refine ⟨c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨rfl, ?_, ?_⟩
      · change ((m + fp) :: c'.blocks.tail).length = d
        rw [List.length_cons, tail_length_of_head? hhead', hlen']
      · rw [congrSuccessions_def]
        change listCongrSuccessions m r ((m + fp) :: c'.blocks.tail) = a
        have hmod : m + fp ≡ fp [MOD m] := by
          simpa only [mul_one] using (Nat.ModEq.modulus_mul_add (m := m) (a := 1) (b := fp))
        rw [listCongrSuccessions_cons_modEq m r hmod c'.blocks.tail, ← hcons',
          ← congrSuccessions_def]
        exact hcong'
    · ext1
      simpa [c] using hcons'.symm

/-- Base case for `countCongrFirst` at length `1`. -/
theorem countCongrFirst_one_length (m r fp n a : ℕ) :
    countCongrFirst m r fp n 1 a = if 1 ≤ fp ∧ n = fp ∧ a = 0 then 1 else 0 := by
  rw [countCongrFirst_def]
  split_ifs with h
  · rcases h with ⟨hfp, hnf, rfl⟩
    subst n
    have hsing : ({c : Composition fp |
        c.blocks.head? = some fp ∧ c.length = 1 ∧ congrSuccessions m r c = 0} :
        Finset (Composition fp)) = {single fp hfp} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hc ↦ (eq_single_iff_length hfp).mpr hc.2.1, fun h ↦ by subst h; simp⟩
    rw [hsing, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    rcases hc with ⟨hhead, hlen, hcong⟩
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have hxfp : x = fp := by rw [hx] at hhead; simpa using hhead
    subst hxfp
    have hpos : 1 ≤ x := c.one_le_blocks (hx ▸ List.mem_cons_self)
    have hsum : n = x := by
      have := c.blocks_sum
      rw [hx, List.sum_singleton] at this
      exact this.symm
    have hcz : a = 0 := by
      rw [← hcong, congrSuccessions_def, hx, listCongrSuccessions_singleton]
    exact h ⟨hpos, hsum, hcz⟩

/-- Step recurrence for `countCongrFirst` at length `d + 1` (`1 ≤ fp ≤ n`, `1 ≤ d`):
splitting off the first part `fp` expresses `countCongrFirst m r fp n (d + 1) a` as a sum over
the second part `t ∈ {1, ..., n - fp}`. -/
theorem countCongrFirst_succ_length (m r : ℕ) {fp n d : ℕ} (a : ℕ)
    (hfp : 1 ≤ fp) (hfpn : fp ≤ n) (hd : 1 ≤ d) :
    countCongrFirst m r fp n (d + 1) a =
      (∑ t ∈ (Finset.Icc 1 (n - fp)).filter (fun t ↦ ¬ t ≡ fp + r [MOD m]),
        countCongrFirst m r t (n - fp) d a) +
      (if 1 ≤ a then
        ∑ t ∈ (Finset.Icc 1 (n - fp)).filter (fun t ↦ t ≡ fp + r [MOD m]),
          countCongrFirst m r t (n - fp) d (a - 1)
       else 0) := by
  let T : Finset (Composition (n - fp)) :=
    Finset.univ.filter fun c' ↦
      c'.length = d ∧
        c'.blocks.head?.map
          (fun t ↦ (if t ≡ fp + r [MOD m] then 1 else 0) + congrSuccessions m r c') = some a
  have hbij : countCongrFirst m r fp n (d + 1) a = #T := by
    rw [countCongrFirst_def]
    refine Finset.card_bij
      (fun (c : Composition n) (hc : c ∈ Finset.univ.filter fun c : Composition n ↦
          c.blocks.head? = some fp ∧ c.length = d + 1 ∧ congrSuccessions m r c = a) ↦
        ({ blocks := c.blocks.tail
           blocks_pos := fun hx ↦ c.blocks_pos (List.mem_of_mem_tail hx)
           blocks_sum := by
             have hcons := blocks_eq_cons_tail_of_head? (Finset.mem_filter.mp hc).2.1
             have hsum := c.blocks_sum
             rw [hcons, List.sum_cons] at hsum
             omega } : Composition (n - fp))) ?_ ?_ ?_
    · intro c hc
      dsimp only [T]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rcases hc with ⟨hhead, hlen, hcong⟩
      have hcons := blocks_eq_cons_tail_of_head? hhead
      have hlen' : c.blocks.tail.length = d := by
        have := tail_length_of_head? hhead
        omega
      refine ⟨hlen', ?_⟩
      have hne' : c.blocks.tail ≠ [] := by rw [← List.length_pos_iff_ne_nil]; omega
      obtain ⟨t, rest, htail⟩ := List.exists_cons_of_ne_nil hne'
      change c.blocks.tail.head?.map
        (fun s ↦ (if s ≡ fp + r [MOD m] then 1 else 0) +
          listCongrSuccessions m r c.blocks.tail) = some a
      rw [htail, List.head?_cons, Option.map_some, Option.some.injEq]
      rw [← hcong, congrSuccessions_def, hcons, htail, listCongrSuccessions_cons_cons]
    · intro c₁ hc₁ c₂ hc₂ heq
      have htail : c₁.blocks.tail = c₂.blocks.tail := congrArg blocks heq
      have hcons₁ := blocks_eq_cons_tail_of_head? (Finset.mem_filter.mp hc₁).2.1
      have hcons₂ := blocks_eq_cons_tail_of_head? (Finset.mem_filter.mp hc₂).2.1
      ext1
      rw [hcons₁, hcons₂, htail]
    · intro c' hc'
      dsimp only [T] at hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      rcases hc' with ⟨hlen', hmatch⟩
      have hne' : c'.blocks ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, blocks_length]
        omega
      obtain ⟨t, rest, hblocks'⟩ := List.exists_cons_of_ne_nil hne'
      rw [hblocks', List.head?_cons, Option.map_some, Option.some.injEq] at hmatch
      let c : Composition n :=
        { blocks := fp :: c'.blocks
          blocks_pos := fun hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ by omega)
            (fun h ↦ c'.blocks_pos h)
          blocks_sum := by rw [List.sum_cons, c'.blocks_sum]; omega }
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨rfl, ?_, ?_⟩
        · dsimp only [length, c]
          rw [List.length_cons]
          dsimp only [length] at hlen'
          omega
        · rw [congrSuccessions_def]
          change listCongrSuccessions m r (fp :: c'.blocks) = a
          rw [hblocks', listCongrSuccessions_cons_cons]
          simpa [congrSuccessions_def, hblocks'] using hmatch
      · ext1
        rfl
  have hmem : ∀ c' ∈ T, c'.blocks.head?.getD 0 ∈ Finset.Icc 1 (n - fp) := by
    intro c' hc'
    dsimp only [T] at hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    exact head?_getD_mem_Icc c' (by rw [← List.length_pos_iff_ne_nil, blocks_length]; omega)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun c' : Composition (n - fp) ↦ c'.blocks.head?.getD 0) hmem
  rw [hbij, hpart]
  rw [← Finset.sum_filter_not_add_sum_filter (Finset.Icc 1 (n - fp))
    (fun t ↦ t ≡ fp + r [MOD m])]
  congr 1
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    rw [countCongrFirst_def]
    congr 1
    ext c'
    dsimp only [T]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hlen', hmatch⟩, hgetD⟩
      have hhead' := head?_eq_some_of_getD_eq
        (by rw [← List.length_pos_iff_ne_nil, blocks_length]; omega) hgetD
      rw [hhead'] at hmatch
      simp only [Option.map_some, Option.some.injEq, ht.2, ↓reduceIte, zero_add] at hmatch
      exact ⟨hhead', hlen', hmatch⟩
    · rintro ⟨hhead', hlen', hcong'⟩
      refine ⟨⟨hlen', ?_⟩, by rw [hhead']; rfl⟩
      rw [hhead']
      simp [ht.2, hcong']
  · split_ifs with ha
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [countCongrFirst_def]
      congr 1
      ext c'
      dsimp only [T]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hlen', hmatch⟩, hgetD⟩
        have hhead' := head?_eq_some_of_getD_eq
          (by rw [← List.length_pos_iff_ne_nil, blocks_length]; omega) hgetD
        rw [hhead'] at hmatch
        simp only [Option.map_some, Option.some.injEq, ht.2, ↓reduceIte] at hmatch
        exact ⟨hhead', hlen', by omega⟩
      · rintro ⟨hhead', hlen', hcong'⟩
        refine ⟨⟨hlen', ?_⟩, by rw [hhead']; rfl⟩
        rw [hhead']
        simp only [Option.map_some, Option.some.injEq, ht.2, ↓reduceIte]
        omega
    · rw [Finset.sum_eq_zero]
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c' hc' hgetD
      dsimp only [T] at hc'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      rcases hc' with ⟨_, hmatch⟩
      have hne' : c'.blocks ≠ [] := by intro hnil; rw [hnil] at hmatch; simp at hmatch
      have hhead' := head?_eq_some_of_getD_eq hne' hgetD
      rw [hhead'] at hmatch
      simp only [Option.map_some, Option.some.injEq, ht.2, ↓reduceIte] at hmatch
      omega

/-- Summing `countMCongr m n d 0` over `0 ≤ d ≤ n` yields `noMCongrCount m n`. -/
theorem sum_countMCongr_eq_noMCongrCount (m n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), countMCongr m n d 0 = noMCongrCount m n := by
  let S : Finset (Composition n) := Finset.univ.filter fun c ↦ mCongrSuccessions m c = 0
  have hmem : ∀ c ∈ S, c.length ∈ Finset.range (n + 1) := by
    intro c _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le c.length_le
  have hpart := Finset.card_eq_sum_card_fiberwise (f := Composition.length) hmem
  rw [← noMCongrCount_def] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [countMCongr_def, countCongr_def]
  congr 1
  ext c
  dsimp only [S]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mCongrSuccessions_def]
  tauto

/-- Summing `countParity n d 0` over `0 ≤ d ≤ n` yields `parityAltCount n`. -/
theorem sum_countParity_eq_parityAltCount (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), countParity n d 0 = parityAltCount n :=
  sum_countMCongr_eq_noMCongrCount 2 n

/-- When `n < m`, `countMCongr m n d 0` equals `carlitzCount n d`. -/
theorem countMCongr_eq_carlitzCount_of_lt {m n : ℕ} (hn : n < m) (d : ℕ) :
    countMCongr m n d 0 = carlitzCount n d := by
  rw [countMCongr_def, countCongr_def, carlitzCount_def]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq := mCongrSuccessions_eq_zero_iff_isCarlitz_of_lt c hn
  rw [mCongrSuccessions_def] at heq
  exact and_congr_right fun _ ↦ heq

/-- When `n < m`, `noMCongrCount m n` equals the sum of `carlitzCount n d` over `0 ≤ d ≤ n`. -/
theorem noMCongrCount_eq_sum_carlitzCount_of_lt {m n : ℕ} (hn : n < m) :
    noMCongrCount m n = ∑ d ∈ Finset.range (n + 1), carlitzCount n d := by
  rw [← sum_countMCongr_eq_noMCongrCount m n]
  exact Finset.sum_congr rfl fun d _ ↦ countMCongr_eq_carlitzCount_of_lt hn d

/-- For all `m` and `n`, there is at least one composition of `n` with zero `m`-congruence
successions (namely the empty composition for `n = 0` or the single-part composition for `1 ≤ n`).
-/
theorem one_le_noMCongrCount (m n : ℕ) : 1 ≤ noMCongrCount m n := by
  rw [noMCongrCount_def, Finset.one_le_card]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨ones 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mCongrSuccessions_zero m (ones 0)⟩⟩
  · exact ⟨single n hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mCongrSuccessions_single m n hn⟩⟩

/-- The number of compositions of `n` with zero `m`-congruence successions is at most
`2 ^ (n - 1)`. -/
theorem noMCongrCount_le_two_pow (m n : ℕ) : noMCongrCount m n ≤ 2 ^ (n - 1) := by
  rw [noMCongrCount_def, ← composition_card n, ← Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- For every `n`, there is at least one parity-alternating composition of `n`. -/
theorem one_le_parityAltCount (n : ℕ) : 1 ≤ parityAltCount n :=
  one_le_noMCongrCount 2 n

/-- The number of parity-alternating compositions of `n` is at most `2 ^ (n - 1)`. -/
theorem parityAltCount_le_two_pow (n : ℕ) : parityAltCount n ≤ 2 ^ (n - 1) :=
  noMCongrCount_le_two_pow 2 n

/-! ### Concrete checks and edge values -/

/-- `parityAltCount 0 = 1`. -/
theorem parityAltCount_zero : parityAltCount 0 = 1 := by
  rw [← sum_countParity_eq_parityAltCount, Finset.sum_range_one, countParity_def,
    countMCongr_def, countCongr_zero_left]
  decide

/-- `parityAltCount 1 = 1`. -/
theorem parityAltCount_one : parityAltCount 1 = 1 := by
  rw [← sum_countParity_eq_parityAltCount, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [countParity_def, countMCongr_def]
  rw [countCongr_zero_length, countCongr_one_length 2 0 le_rfl 0]
  decide

private theorem countParity_two_two_zero : countParity 2 2 0 = 0 := by
  rw [countParity_def, countMCongr_def,
    ← sum_countCongrFirst_eq_countCongr 2 0 0 (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h1 : countCongrFirst 2 0 1 2 2 0 = 0 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    have hfilt : (Finset.Icc 1 (2 - 1)).filter (fun t ↦ ¬ t ≡ 1 + 0 [MOD 2]) = ∅ := by decide
    simp [hfilt]
  have h2 : countCongrFirst 2 0 2 2 2 0 = 0 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    simp
  rw [h1, h2]

/-- `parityAltCount 2 = 1`. -/
theorem parityAltCount_two : parityAltCount 2 = 1 := by
  rw [← sum_countParity_eq_parityAltCount, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, countParity_two_two_zero, add_zero]
  simp only [countParity_def, countMCongr_def]
  rw [countCongr_zero_length, countCongr_one_length 2 0 (by decide : 1 ≤ 2) 0]
  decide

/-- `countParity 3 2 0 = 2`. -/
theorem countParity_three_two_zero : countParity 3 2 0 = 2 := by
  rw [countParity_def, countMCongr_def,
    ← sum_countCongrFirst_eq_countCongr 2 0 0 (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h1 : countCongrFirst 2 0 1 3 2 0 = 1 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    have hfilt : (Finset.Icc 1 (3 - 1)).filter (fun t ↦ ¬ t ≡ 1 + 0 [MOD 2]) = {2} := by decide
    simp only [hfilt, Finset.sum_singleton, show ¬ 1 ≤ (0 : ℕ) by decide, ↓reduceIte, add_zero,
      countCongrFirst_one_length]
    decide
  have h2 : countCongrFirst 2 0 2 3 2 0 = 1 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    have hfilt : (Finset.Icc 1 (3 - 2)).filter (fun t ↦ ¬ t ≡ 2 + 0 [MOD 2]) = {1} := by decide
    simp only [hfilt, Finset.sum_singleton, show ¬ 1 ≤ (0 : ℕ) by decide, ↓reduceIte, add_zero,
      countCongrFirst_one_length]
    decide
  have h3 : countCongrFirst 2 0 3 3 2 0 = 0 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    simp
  rw [h1, h2, h3]
  rfl

private theorem countParity_three_three_zero : countParity 3 3 0 = 0 := by
  rw [countParity_def, countMCongr_def,
    ← sum_countCongrFirst_eq_countCongr 2 0 0 (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h1 : countCongrFirst 2 0 1 3 3 0 = 0 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    have hfilt : (Finset.Icc 1 (3 - 1)).filter (fun t ↦ ¬ t ≡ 1 + 0 [MOD 2]) = {2} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp only [show ¬ 1 ≤ (0 : ℕ) by decide, ↓reduceIte, add_zero]
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    simp
  have h2 : countCongrFirst 2 0 2 3 3 0 = 0 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    have hfilt : (Finset.Icc 1 (3 - 2)).filter (fun t ↦ ¬ t ≡ 2 + 0 [MOD 2]) = {1} := by decide
    rw [hfilt, Finset.sum_singleton]
    simp only [show ¬ 1 ≤ (0 : ℕ) by decide, ↓reduceIte, add_zero]
    exact countCongrFirst_eq_zero_of_length_gt (by decide : 3 - 2 < 2)
  have h3 : countCongrFirst 2 0 3 3 3 0 = 0 := by
    rw [countCongrFirst_succ_length 2 0 0 (by decide) (by decide) (by decide)]
    simp
  rw [h1, h2, h3]
  rfl

/-- `parityAltCount 3 = 3`. -/
theorem parityAltCount_three : parityAltCount 3 = 3 := by
  rw [← sum_countParity_eq_parityAltCount, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, countParity_three_three_zero, add_zero,
    countParity_three_two_zero]
  simp only [countParity_def, countMCongr_def]
  rw [countCongr_zero_length, countCongr_one_length 2 0 (by decide : 1 ≤ 3) 0]
  decide

/-- Edge check: `countCongr m r 0 0 0 = 1`. -/
theorem countCongr_zero_zero (m r : ℕ) : countCongr m r 0 0 0 = 1 := by
  simp [countCongr_zero_left]

/-- Edge check: `countCongr m r 1 1 0 = 1`. -/
theorem countCongr_one_one_zero (m r : ℕ) : countCongr m r 1 1 0 = 1 := by
  simp [countCongr_one_length m r le_rfl]

/-- Edge check: `countParity 2 2 1 = 1` (unique composition `[1, 1]` of `2` with `2` parts and `1`
parity succession). -/
theorem countParity_two_two_one : countParity 2 2 1 = 1 := by
  rw [countParity_def, countMCongr_def,
    ← sum_countCongrFirst_eq_countCongr 2 0 1 (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h1 : countCongrFirst 2 0 1 2 2 1 = 1 := by
    rw [countCongrFirst_succ_length 2 0 1 (by decide) (by decide) (by decide)]
    have hfilt1 : (Finset.Icc 1 (2 - 1)).filter (fun t ↦ ¬ t ≡ 1 + 0 [MOD 2]) = ∅ := by decide
    have hfilt2 : (Finset.Icc 1 (2 - 1)).filter (fun t ↦ t ≡ 1 + 0 [MOD 2]) = {1} := by decide
    simp only [hfilt1, hfilt2, Finset.sum_empty, zero_add, le_refl, ↓reduceIte,
      Finset.sum_singleton, Nat.sub_self, countCongrFirst_one_length]
    decide
  have h2 : countCongrFirst 2 0 2 2 2 1 = 0 := by
    rw [countCongrFirst_succ_length 2 0 1 (by decide) (by decide) (by decide)]
    simp
  rw [h1, h2]

/-! ### Exact $k$-block enumeration on `Composition n` -/

private theorem card_internalBoundaries_add_one {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    #(compositionAsSetEquiv n c.toCompositionAsSet) + 1 = c.length := by
  let emb : Fin (n - 1) ↪ Fin (n + 1) :=
    ⟨fun j ↦ ⟨(j : ℕ) + 1, by omega⟩, fun a b h ↦ by
      apply Fin.ext
      have h' : (a : ℕ) + 1 = (b : ℕ) + 1 := Fin.mk.inj h
      omega⟩
  have hbd : c.boundaries =
      insert 0 (insert (Fin.last n)
        ((compositionAsSetEquiv n c.toCompositionAsSet).map emb)) := by
    have heq := (compositionAsSetEquiv n).left_inv c.toCompositionAsSet
    have h1 : c.boundaries = ((compositionAsSetEquiv n).symm
        (compositionAsSetEquiv n c.toCompositionAsSet)).boundaries :=
      congrArg CompositionAsSet.boundaries heq.symm
    rw [h1]
    ext x
    have hmem : x ∈ ((compositionAsSetEquiv n).symm
        (compositionAsSetEquiv n c.toCompositionAsSet)).boundaries ↔
        x = 0 ∨ x = Fin.last n ∨
          ∃ j ∈ compositionAsSetEquiv n c.toCompositionAsSet, (x : ℕ) = (j : ℕ) + 1 := by
      simp [compositionAsSetEquiv]
    rw [hmem]
    simp only [Finset.mem_insert, Finset.mem_map, emb, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    constructor
    · rintro (h | h | ⟨j, hj, hxj⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, hxj.symm⟩)
    · rintro (h | h | ⟨j, hj, hxj⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, hxj.symm⟩)
  have h0 : (0 : Fin (n + 1)) ∉
      insert (Fin.last n) ((compositionAsSetEquiv n c.toCompositionAsSet).map emb) := by
    simp only [Finset.mem_insert, Finset.mem_map, emb, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    rintro (h | ⟨j, _, hj⟩)
    · omega
    · change (j : ℕ) + 1 = 0 at hj; omega
  have hlast : Fin.last n ∉
      (compositionAsSetEquiv n c.toCompositionAsSet).map emb := by
    simp only [Finset.mem_map, emb, Fin.ext_iff, Fin.val_last]
    rintro ⟨j, _, hj⟩
    have hjlt := j.isLt
    change (j : ℕ) + 1 = n at hj; omega
  have hcard := congrArg Finset.card hbd
  rw [c.card_boundaries_eq_succ_length, Finset.card_insert_of_notMem h0,
    Finset.card_insert_of_notMem hlast, Finset.card_map] at hcard
  omega

/-- Exact count of compositions of `n` into `k` blocks: `1` when `n = k = 0`, `0` when exactly one
of `n, k` is `0`, and `(n - 1).choose (k - 1)` when `n ≥ 1` and `k ≥ 1`. -/
theorem card_composition_length_eq (n k : ℕ) :
    #{c : Composition n | c.length = k} =
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else (n - 1).choose (k - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have huniv : ({c : Composition 0 | c.length = 0} : Finset (Composition 0)) = Finset.univ := by
        ext c; simp
      rw [huniv, Finset.card_univ, composition_card]; rfl
    · simp only [hk.ne', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _; rw [c.length_eq_zero.mpr rfl]; exact hk.ne
  · simp only [hn.ne', ↓reduceIte]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _; exact (c.length_pos_of_pos hn).ne'
    · simp only [hk.ne', ↓reduceIte]
      let e : Composition n ≃ Finset (Fin (n - 1)) :=
        (compositionEquiv n).trans (compositionAsSetEquiv n)
      calc
        #{c : Composition n | c.length = k}
            = #{s : Finset (Fin (n - 1)) | #s = k - 1} := by
          refine Finset.card_bij (fun c _ ↦ e c) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have hlen := card_internalBoundaries_add_one hn c
            change #(compositionAsSetEquiv n c.toCompositionAsSet) = k - 1
            omega
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hlen := card_internalBoundaries_add_one hn (e.symm s)
            have he : compositionAsSetEquiv n (e.symm s).toCompositionAsSet = s :=
              e.apply_symm_apply s
            rw [he] at hlen; omega
        _ = #((Finset.univ : Finset (Fin (n - 1))).powersetCard (k - 1)) := by
          congr 1; ext s; simp [Finset.mem_powersetCard]
        _ = (n - 1).choose (k - 1) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ n` and `1 ≤ k`, the number of compositions of `n` of length `k` equals
`(n - 1).choose (k - 1)`. -/
theorem card_composition_length_eq_choose {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    #{c : Composition n | c.length = k} = (n - 1).choose (k - 1) := by
  simp [card_composition_length_eq, show n ≠ 0 by omega, show k ≠ 0 by omega]

end Papers.arxiv_1307_7390
