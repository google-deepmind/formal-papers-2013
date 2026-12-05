module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh,
   "An improvement of the Beck-Fiala theorem", arXiv:1306.6081v1 (2013-06-25),
   https://arxiv.org/abs/1306.6081. Original paper copyright (c) 2013 Boris Bukh,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   legalcode: https://creativecommons.org/licenses/by/3.0/legalcode), provided without
   warranties (Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_1306_6081.Correctness

/-!
# Coordinate-Update Formulas and Well-Formedness Preservation (`arXiv:1306.6081v1`)

This module provides the coordinate-freezing `Function.update` formulas for `floatSize`, `colorSum`,
`frozenSum`, `floatSum`, `thPos`, and `thNeg`, monotonicity under frozen-coordinate extensions, and
structural well-formedness preservation (`WellFormed`) across Steps 1–9 of Bukh's algorithm.

## Main declarations

- `Papers.«arxiv-1306.6081».floatSize_update`, `Papers.«arxiv-1306.6081».colorSum_update`,
  `Papers.«arxiv-1306.6081».frozenSum_update`, `Papers.«arxiv-1306.6081».floatSum_update`,
  `Papers.«arxiv-1306.6081».thPos_update_one`, `Papers.«arxiv-1306.6081».thNeg_update_one`,
  `Papers.«arxiv-1306.6081».thNeg_update_neg_one`, `Papers.«arxiv-1306.6081».thPos_update_neg_one`:
  `Function.update` formulas for single-coordinate freezing to `±1`.
- `Papers.«arxiv-1306.6081».one_le_floatSize_of_mem`,
  `Papers.«arxiv-1306.6081».isFrozenAt_update_of_ne`,
  `Papers.«arxiv-1306.6081».abs_update_le_one`, `Papers.«arxiv-1306.6081».frozen_eq_of_update`,
  `Papers.«arxiv-1306.6081».floatSize_add_one_le_of_frozen_mono`,
  `Papers.«arxiv-1306.6081».thNeg_add_two_le_of_frozen_mono`,
  `Papers.«arxiv-1306.6081».thPos_add_two_le_of_frozen_mono`,
  `Papers.«arxiv-1306.6081».floatSize_le_of_frozen_mono`: monotonicity and size-drop lemmas.
- `Papers.«arxiv-1306.6081».mem_append_cons_cases`, `Papers.«arxiv-1306.6081».wellFormed_step1`,
  `Papers.«arxiv-1306.6081».wellFormed_step2`, `Papers.«arxiv-1306.6081».wellFormed_step4`,
  `Papers.«arxiv-1306.6081».wellFormed_step5`, `Papers.«arxiv-1306.6081».wellFormed_step6`,
  `Papers.«arxiv-1306.6081».wellFormed_step7`, `Papers.«arxiv-1306.6081».wellFormed_step9`:
  structural `AlgoState.WellFormed` preservation lemmas for each step.

## Source correspondence

From `bf2.tex`:
- Section 4, invariant verification (`\label{verif:i:frozen}` .. `\label{verif:i:Dbound}`,
  lines 690–914).
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section CoordinateUpdate

variable {X : Type*}

/-- Any set `S` containing a floating element `x` has `1 ≤ floatSize χ S`. -/
lemma one_le_floatSize_of_mem {χ : X → ℝ} {x : X} {S : Finset X}
    (hx : ¬ isFrozenAt χ x) (hxS : x ∈ S) : 1 ≤ floatSize χ S := by
  classical
  rw [floatSize_def]
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hx⟩⟩

variable [DecidableEq X]

/-- Freezing status at `y ≠ x` is preserved by `Function.update χ x c`. -/
lemma isFrozenAt_update_of_ne {χ : X → ℝ} {x y : X} {c : ℝ} (hxy : y ≠ x) :
    isFrozenAt (Function.update χ x c) y ↔ isFrozenAt χ y := by
  simp only [isFrozenAt_iff, Function.update_of_ne hxy]

/-- Updating `χ` at `x` to `c` with `|c| ≤ 1` preserves the `[-1, 1]` range bound. -/
lemma abs_update_le_one {χ : X → ℝ} (hχ : ∀ y : X, |χ y| ≤ 1) {x : X} {c : ℝ}
    (hc : |c| ≤ 1) : ∀ y : X, |Function.update χ x c y| ≤ 1 := by
  intro y
  by_cases hy : y = x
  · subst hy; simpa using hc
  · simpa [Function.update_of_ne hy] using hχ y

/-- Updating `χ` at a floating element `x` agrees with `χ` on all already-frozen coordinates. -/
lemma frozen_eq_of_update {χ : X → ℝ} {x : X} (hx : ¬ isFrozenAt χ x) (c : ℝ) :
    ∀ y : X, isFrozenAt χ y → Function.update χ x c y = χ y := by
  intro y hy
  have hyx : y ≠ x := fun heq ↦ hx (heq ▸ hy)
  exact Function.update_of_ne hyx c χ

/-- Freezing a floating element `x` to `±1` decrements `floatSize` on sets containing `x`. -/
lemma floatSize_update {χ : X → ℝ} {x : X} {c : ℝ} (hx : ¬ isFrozenAt χ x)
    (hc : c = 1 ∨ c = -1) (S : Finset X) :
    floatSize (Function.update χ x c) S =
      if x ∈ S then floatSize χ S - 1 else floatSize χ S := by
  classical
  rw [floatSize_def, floatSize_def]
  by_cases hxS : x ∈ S
  · simp only [hxS, ↓reduceIte]
    have hfilt : (S.filter fun y ↦ ¬ isFrozenAt (Function.update χ x c) y) =
        (S.filter fun y ↦ ¬ isFrozenAt χ y).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      by_cases hyx : y = x
      · subst hyx
        simp [hc]
      · simp [hyx]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hxS, hx⟩)]
  · simp only [hxS, ↓reduceIte]
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hyS, hy⟩ <;> refine ⟨hyS, ?_⟩
    · have hyx : y ≠ x := fun h ↦ hxS (h ▸ hyS)
      rwa [← isFrozenAt_update_of_ne hyx]
    · have hyx : y ≠ x := fun h ↦ hxS (h ▸ hyS)
      rwa [isFrozenAt_update_of_ne hyx]

/-- Updating `χ` at `x` to `c` adds `c - χ x` to `colorSum` on sets containing `x`. -/
lemma colorSum_update (χ : X → ℝ) (x : X) (c : ℝ) (S : Finset X) :
    colorSum (Function.update χ x c) S =
      if x ∈ S then colorSum χ S + (c - χ x) else colorSum χ S := by
  rw [colorSum_def, colorSum_def]
  by_cases hxS : x ∈ S
  · simp only [hxS, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ hxS, ← Finset.add_sum_erase _ χ hxS]
    simp only [Function.update_self]
    have hsum : ∑ y ∈ S.erase x, Function.update χ x c y = ∑ y ∈ S.erase x, χ y :=
      Finset.sum_congr rfl fun y hy ↦ Function.update_of_ne (Finset.ne_of_mem_erase hy) c χ
    rw [hsum]
    ring
  · simp only [hxS, ↓reduceIte]
    refine Finset.sum_congr rfl fun y hy ↦ Function.update_of_ne ?_ c χ
    intro h; subst h; exact hxS hy

/-- Freezing a floating element `x` to `±1` adds `c` to `frozenSum` on sets containing `x`. -/
lemma frozenSum_update {χ : X → ℝ} {x : X} {c : ℝ} (hx : ¬ isFrozenAt χ x)
    (hc : c = 1 ∨ c = -1) (S : Finset X) :
    frozenSum (Function.update χ x c) S =
      if x ∈ S then frozenSum χ S + c else frozenSum χ S := by
  classical
  rw [frozenSum_def, frozenSum_def]
  by_cases hxS : x ∈ S
  · simp only [hxS, ↓reduceIte]
    have hfilt : (S.filter fun y ↦ isFrozenAt (Function.update χ x c) y) =
        insert x (S.filter fun y ↦ isFrozenAt χ y) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases hyx : y = x
      · subst hyx
        simp [hxS, hc]
      · simp [hyx]
    have hx_not : x ∉ S.filter fun y ↦ isFrozenAt χ y := fun h ↦ hx (Finset.mem_filter.mp h).2
    rw [hfilt, Finset.sum_insert hx_not, Function.update_self]
    have hsum : ∑ y ∈ S.filter fun y ↦ isFrozenAt χ y, Function.update χ x c y =
        ∑ y ∈ S.filter fun y ↦ isFrozenAt χ y, χ y := by
      refine Finset.sum_congr rfl fun y hy ↦ Function.update_of_ne ?_ c χ
      intro h; subst h; exact hx (Finset.mem_filter.mp hy).2
    rw [hsum]
    ring
  · simp only [hxS, ↓reduceIte]
    have hfilt : (S.filter fun y ↦ isFrozenAt (Function.update χ x c) y) =
        S.filter fun y ↦ isFrozenAt χ y := by
      ext y
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hyS, hy⟩ <;> refine ⟨hyS, ?_⟩
      · have hyx : y ≠ x := fun h ↦ hxS (h ▸ hyS)
        rwa [← isFrozenAt_update_of_ne hyx]
      · have hyx : y ≠ x := fun h ↦ hxS (h ▸ hyS)
        rwa [isFrozenAt_update_of_ne hyx]
    rw [hfilt]
    refine Finset.sum_congr rfl fun y hy ↦ Function.update_of_ne ?_ c χ
    intro h; subst h; exact hxS (Finset.mem_filter.mp hy).1

/-- Freezing a floating element `x` to `±1` removes `χ x` from `floatSum` on sets containing
`x`. -/
lemma floatSum_update {χ : X → ℝ} {x : X} {c : ℝ} (hx : ¬ isFrozenAt χ x)
    (hc : c = 1 ∨ c = -1) (S : Finset X) :
    floatSum (Function.update χ x c) S =
      if x ∈ S then floatSum χ S - χ x else floatSum χ S := by
  have h1 := frozenSum_add_floatSum (Function.update χ x c) S
  have h2 := frozenSum_add_floatSum χ S
  rw [frozenSum_update hx hc S, colorSum_update] at h1
  split_ifs at h1 ⊢ <;> linarith

/-- Freezing a floating element `x` to `1` leaves `thPos` unchanged on every set. -/
lemma thPos_update_one {χ : X → ℝ} {x : X} (hx : ¬ isFrozenAt χ x) (S : Finset X) :
    thPos (Function.update χ x 1) S = thPos χ S := by
  rw [thPos_def, thPos_def, floatSize_update hx (Or.inl rfl) S,
    frozenSum_update hx (Or.inl rfl) S]
  by_cases hxS : x ∈ S
  · have hle := one_le_floatSize_of_mem hx hxS
    simp only [hxS, ↓reduceIte, Nat.cast_sub hle, Nat.cast_one]
    ring
  · simp [hxS]

/-- Freezing a floating element `x` to `1` decreases `thNeg` by `2` on sets containing `x`. -/
lemma thNeg_update_one {χ : X → ℝ} {x : X} (hx : ¬ isFrozenAt χ x) (S : Finset X) :
    thNeg (Function.update χ x 1) S =
      if x ∈ S then thNeg χ S - 2 else thNeg χ S := by
  rw [thNeg_def, thNeg_def, floatSize_update hx (Or.inl rfl) S,
    frozenSum_update hx (Or.inl rfl) S]
  by_cases hxS : x ∈ S
  · have hle := one_le_floatSize_of_mem hx hxS
    simp only [hxS, ↓reduceIte, Nat.cast_sub hle, Nat.cast_one]
    ring
  · simp [hxS]

/-- Freezing a floating element `x` to `-1` leaves `thNeg` unchanged on every set. -/
lemma thNeg_update_neg_one {χ : X → ℝ} {x : X} (hx : ¬ isFrozenAt χ x) (S : Finset X) :
    thNeg (Function.update χ x (-1)) S = thNeg χ S := by
  rw [thNeg_def, thNeg_def, floatSize_update hx (Or.inr rfl) S,
    frozenSum_update hx (Or.inr rfl) S]
  by_cases hxS : x ∈ S
  · have hle := one_le_floatSize_of_mem hx hxS
    simp only [hxS, ↓reduceIte, Nat.cast_sub hle, Nat.cast_one]
    ring
  · simp [hxS]

/-- Freezing a floating element `x` to `-1` decreases `thPos` by `2` on sets containing `x`. -/
lemma thPos_update_neg_one {χ : X → ℝ} {x : X} (hx : ¬ isFrozenAt χ x) (S : Finset X) :
    thPos (Function.update χ x (-1)) S =
      if x ∈ S then thPos χ S - 2 else thPos χ S := by
  rw [thPos_def, thPos_def, floatSize_update hx (Or.inr rfl) S,
    frozenSum_update hx (Or.inr rfl) S]
  by_cases hxS : x ∈ S
  · have hle := one_le_floatSize_of_mem hx hxS
    simp only [hxS, ↓reduceIte, Nat.cast_sub hle, Nat.cast_one]
    ring
  · simp [hxS]

end CoordinateUpdate

section FrozenMonotonicity

variable {X : Type*}

/-- If `χ₂` extends the frozen coordinates of `χ₁` and freezes a previously floating `b ∈ S`,
then `floatSize χ₂ S + 1 ≤ floatSize χ₁ S`. -/
lemma floatSize_add_one_le_of_frozen_mono {χ₁ χ₂ : X → ℝ} {S : Finset X} {b : X}
    (hfr : ∀ x : X, isFrozenAt χ₁ x → χ₂ x = χ₁ x)
    (hbS : b ∈ S) (hb1 : ¬ isFrozenAt χ₁ b) (hb2 : isFrozenAt χ₂ b) :
    floatSize χ₂ S + 1 ≤ floatSize χ₁ S := by
  classical
  rw [floatSize_def, floatSize_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩)
  · obtain ⟨hyS, hy2⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyS, fun hy1 ↦ hy2 ?_⟩
    rw [isFrozenAt_iff, hfr y hy1]
    exact hy1
  · have hb_mem : b ∈ S.filter fun y ↦ ¬ isFrozenAt χ₁ y := Finset.mem_filter.mpr ⟨hbS, hb1⟩
    rw [← heq] at hb_mem
    exact (Finset.mem_filter.mp hb_mem).2 hb2

/-- Freezing a previously floating `b ∈ S` to `1` reduces `thNeg` by at least `2`. -/
lemma thNeg_add_two_le_of_frozen_mono {χ₁ χ₂ : X → ℝ} {S : Finset X}
    {b : X} (hfr : ∀ x : X, isFrozenAt χ₁ x → χ₂ x = χ₁ x) (hχ₂ : ∀ x : X, |χ₂ x| ≤ 1)
    (hbS : b ∈ S) (hb1 : ¬ isFrozenAt χ₁ b) (hb2 : χ₂ b = 1) :
    thNeg χ₂ S + 2 ≤ thNeg χ₁ S := by
  classical
  have hfr' : ∀ x : X, isFrozenAt (Function.update χ₁ b 1) x →
      χ₂ x = Function.update χ₁ b 1 x := by
    intro x hx
    by_cases hxb : x = b
    · subst hxb; simp [hb2]
    · rw [isFrozenAt_update_of_ne hxb] at hx
      rw [Function.update_of_ne hxb]
      exact hfr x hx
  have h1 := thNeg_anti_of_frozen_mono S hfr' hχ₂
  have h2 := thNeg_update_one hb1 S
  simp only [hbS, ↓reduceIte] at h2
  linarith

/-- Freezing a previously floating `b ∈ S` to `-1` reduces `thPos` by at least `2`. -/
lemma thPos_add_two_le_of_frozen_mono {χ₁ χ₂ : X → ℝ} {S : Finset X}
    {b : X} (hfr : ∀ x : X, isFrozenAt χ₁ x → χ₂ x = χ₁ x) (hχ₂ : ∀ x : X, |χ₂ x| ≤ 1)
    (hbS : b ∈ S) (hb1 : ¬ isFrozenAt χ₁ b) (hb2 : χ₂ b = -1) :
    thPos χ₂ S + 2 ≤ thPos χ₁ S := by
  classical
  have hfr' : ∀ x : X, isFrozenAt (Function.update χ₁ b (-1)) x →
      χ₂ x = Function.update χ₁ b (-1) x := by
    intro x hx
    by_cases hxb : x = b
    · subst hxb; simp [hb2]
    · rw [isFrozenAt_update_of_ne hxb] at hx
      rw [Function.update_of_ne hxb]
      exact hfr x hx
  have h1 := thPos_anti_of_frozen_mono S hfr' hχ₂
  have h2 := thPos_update_neg_one hb1 S
  simp only [hbS, ↓reduceIte] at h2
  linarith

/-- Under frozen-coordinate monotonicity, `floatSize` is non-increasing. -/
lemma floatSize_le_of_frozen_mono {χ₁ χ₂ : X → ℝ} (S : Finset X)
    (hfr : ∀ x : X, isFrozenAt χ₁ x → χ₂ x = χ₁ x) :
    floatSize χ₂ S ≤ floatSize χ₁ S := by
  classical
  rw [floatSize_def, floatSize_def]
  refine Finset.card_le_card fun y hy ↦ ?_
  obtain ⟨hyS, hy2⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨hyS, fun hy1 ↦ hy2 ?_⟩
  rw [isFrozenAt_iff, hfr y hy1]
  exact hy1

end FrozenMonotonicity

section WellFormedPreservation

variable {X : Type*}

private lemma foldr_sets_append_cons [DecidableEq X] (pre post : List (Cohort X))
    (C : Cohort X) :
    (pre ++ C :: post).foldr (fun D (acc : Finset (Finset X)) ↦ D.sets ∪ acc) ∅ =
      C.sets ∪ (pre ++ post).foldr (fun D (acc : Finset (Finset X)) ↦ D.sets ∪ acc) ∅ := by
  ext S
  simp only [Finset.mem_union, mem_foldr_sets_iff, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨D, hD | rfl | hD, hSD⟩
    · exact Or.inr ⟨D, Or.inl hD, hSD⟩
    · exact Or.inl hSD
    · exact Or.inr ⟨D, Or.inr hD, hSD⟩
  · rintro (hSC | ⟨D, hD | hD, hSD⟩)
    · exact ⟨C, Or.inr (Or.inl rfl), hSC⟩
    · exact ⟨D, Or.inl hD, hSD⟩
    · exact ⟨D, Or.inr (Or.inr hD), hSD⟩

private lemma foldr_sets_append_singleton [DecidableEq X] (L : List (Cohort X))
    (C : Cohort X) :
    (L ++ [C]).foldr (fun D (acc : Finset (Finset X)) ↦ D.sets ∪ acc) ∅ =
      C.sets ∪ L.foldr (fun D (acc : Finset (Finset X)) ↦ D.sets ∪ acc) ∅ := by
  ext S
  simp only [Finset.mem_union, mem_foldr_sets_iff, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨D, hD | rfl, hSD⟩
    · exact Or.inr ⟨D, hD, hSD⟩
    · exact Or.inl hSD
  · rintro (hSC | ⟨D, hD, hSD⟩)
    · exact ⟨C, Or.inr rfl, hSC⟩
    · exact ⟨D, Or.inl hD, hSD⟩

private lemma pairwise_append_drop {α : Type*} {R : α → α → Prop} {pre post : List α} {a : α}
    (h : (pre ++ a :: post).Pairwise R) : (pre ++ post).Pairwise R := by
  rw [List.pairwise_append] at h ⊢
  refine ⟨h.1, (List.pairwise_cons.mp h.2.1).2, fun x hx y hy ↦ h.2.2 x hx y (by simp [hy])⟩

private lemma mem_append_disjoint_of_pairwise {pre post : List (Cohort X)}
    {C : Cohort X} (h : (pre ++ C :: post).Pairwise fun A B ↦ Disjoint A.sets B.sets)
    {D : Cohort X} (hD : D ∈ pre ++ post) : Disjoint D.sets C.sets := by
  rw [List.pairwise_append] at h
  rcases List.mem_append.mp hD with hpre | hpost
  · exact h.2.2 D hpre C (by simp)
  · exact ((List.pairwise_cons.mp h.2.1).1 D hpost).symm

private lemma pairwise_replace_subset {pre post : List (Cohort X)}
    {C C' : Cohort X} (h : (pre ++ C :: post).Pairwise fun A B ↦ Disjoint A.sets B.sets)
    (hsub : C'.sets ⊆ C.sets) :
    (pre ++ C' :: post).Pairwise fun A B ↦ Disjoint A.sets B.sets := by
  rw [List.pairwise_append] at h ⊢
  have hcons := List.pairwise_cons.mp h.2.1
  refine ⟨h.1, List.pairwise_cons.mpr ⟨fun D hD ↦ (hcons.1 D hD).mono_left hsub, hcons.2⟩, ?_⟩
  intro A hA B hB
  rcases List.mem_cons.mp hB with rfl | hpost
  · exact (h.2.2 A hA C (by simp)).mono_right hsub
  · exact h.2.2 A hA B (by simp [hpost])

/-- Case split on membership in `pre ++ C' :: post`. -/
lemma mem_append_cons_cases {α : Type*} {pre post : List α} {C' D : α}
    (hD : D ∈ pre ++ C' :: post) : D ∈ pre ++ post ∨ D = C' := by
  rcases List.mem_append.mp hD with h | h
  · exact Or.inl (List.mem_append.mpr (Or.inl h))
  · rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inr rfl
    · exact Or.inl (List.mem_append.mpr (Or.inr h'))

private lemma wellFormed_replace_cohort [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {pre post : List (Cohort X)}
    {C C' : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    {benign' : Finset (Finset X)}
    (hsub : C'.sets ⊆ C.sets) (hr : C'.r = C.r)
    (hB_mem : ∀ T ∈ benign', T ∈ st.benign ∨ T ∈ C.sets \ C'.sets)
    (hB_sub : st.benign ⊆ benign')
    (hBC_union : benign' ∪ C'.sets = st.benign ∪ C.sets)
    (hmnd : ∀ e ∈ C'.matching, ¬ e.IsDiag)
    (hmm : ∀ e ∈ C'.matching, ∀ T ∈ e, T ∈ C'.sets)
    (hmd : (C'.matching : Set (Sym2 (Finset X))).Pairwise fun e₁ e₂ ↦
      Disjoint (e₁ : Set (Finset X)) (e₂ : Set (Finset X))) :
    ({ st with benign := benign', cohorts := pre ++ C' :: post } :
      AlgoState X).WellFormed F delta := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hmem_old : ∀ D ∈ pre ++ post, D ∈ st.cohorts := fun D hD ↦ by
    rw [hL]
    rcases List.mem_append.mp hD with hp | hq
    · exact List.mem_append.mpr (Or.inl hp)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
  have hpw_old : (pre ++ C :: post).Pairwise fun A B ↦ Disjoint A.sets B.sets := by
    simpa [← hL] using hwf.cohorts_pairwise_disj
  have hcover_old :
      st.cohorts.foldr (fun D (acc : Finset (Finset X)) ↦ D.sets ∪ acc) ∅ =
        C.sets ∪ (pre ++ post).foldr (fun D (acc : Finset (Finset X)) ↦ D.sets ∪ acc) ∅ := by
    rw [hL]; exact foldr_sets_append_cons pre post C
  refine
    { chi_bound := hwf.chi_bound
      benign_general_disj := by
        rw [Finset.disjoint_left]
        intro T hTB hTG
        rcases hB_mem T hTB with hB | hCdiff
        · exact Finset.disjoint_left.mp hwf.benign_general_disj hB hTG
        · exact Finset.disjoint_right.mp (hwf.general_cohort_disj C hC)
            (Finset.mem_sdiff.mp hCdiff).1 hTG
      benign_cohort_disj := fun D hD ↦ by
        rw [Finset.disjoint_left]
        intro T hTB hTD
        rcases mem_append_cons_cases hD with hDold | rfl
        · have hDC := mem_append_disjoint_of_pairwise hpw_old hDold
          rcases hB_mem T hTB with hB | hCdiff
          · exact Finset.disjoint_left.mp (hwf.benign_cohort_disj D (hmem_old D hDold)) hB hTD
          · exact Finset.disjoint_left.mp hDC hTD (Finset.mem_sdiff.mp hCdiff).1
        · rcases hB_mem T hTB with hB | hCdiff
          · exact Finset.disjoint_left.mp (hwf.benign_cohort_disj C hC) hB (hsub hTD)
          · exact (Finset.mem_sdiff.mp hCdiff).2 hTD
      general_cohort_disj := fun D hD ↦ by
        rcases mem_append_cons_cases hD with hDold | rfl
        · exact hwf.general_cohort_disj D (hmem_old D hDold)
        · exact (hwf.general_cohort_disj C hC).mono_right hsub
      cohorts_pairwise_disj := pairwise_replace_subset hpw_old hsub
      cover := by
        have h1 := foldr_sets_append_cons pre post C'
        rw [hwf.cover, hcover_old, h1]
        ext T
        simp only [Finset.mem_union]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl (hB_sub h))
          · exact Or.inl (Or.inr h)
          · have : T ∈ benign' ∪ C'.sets := hBC_union ▸ Finset.mem_union.mpr (Or.inr h)
            rcases Finset.mem_union.mp this with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | (h | h))
          · have : T ∈ st.benign ∪ C.sets := hBC_union ▸ Finset.mem_union.mpr (Or.inl h)
            rcases Finset.mem_union.mp this with h' | h'
            · exact Or.inl (Or.inl h')
            · exact Or.inr (Or.inl h')
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (hsub h))
          · exact Or.inr (Or.inr h)
      cohort_r_lt := fun D hD ↦ by
        rcases mem_append_cons_cases hD with hDold | rfl
        · exact hwf.cohort_r_lt D (hmem_old D hDold)
        · exact hr.symm ▸ hwf.cohort_r_lt C hC
      matching_non_diag := fun D hD ↦ by
        rcases mem_append_cons_cases hD with hDold | rfl
        · exact hwf.matching_non_diag D (hmem_old D hDold)
        · exact hmnd
      matching_mem_sets := fun D hD ↦ by
        rcases mem_append_cons_cases hD with hDold | rfl
        · exact hwf.matching_mem_sets D (hmem_old D hDold)
        · exact hmm
      matching_disjoint := fun D hD ↦ by
        rcases mem_append_cons_cases hD with hDold | rfl
        · exact hwf.matching_disjoint D (hmem_old D hDold)
        · exact hmd }

/-- Step 1 preserves `AlgoState.WellFormed`. -/
lemma wellFormed_step1 [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {S : Finset X} (hS : S ∈ st.general) :
    ({ st with benign := insert S st.benign, general := st.general.erase S } :
      AlgoState X).WellFormed F delta := by
  refine
    { chi_bound := hwf.chi_bound
      benign_general_disj := by
        rw [Finset.disjoint_left]
        intro T hTB hTG
        rcases Finset.mem_insert.mp hTB with rfl | hT
        · exact (Finset.mem_erase.mp hTG).1 rfl
        · exact Finset.disjoint_left.mp hwf.benign_general_disj hT (Finset.mem_erase.mp hTG).2
      benign_cohort_disj := fun C hC ↦ by
        rw [Finset.disjoint_left]
        intro T hTB hTC
        rcases Finset.mem_insert.mp hTB with rfl | hT
        · exact Finset.disjoint_left.mp (hwf.general_cohort_disj C hC) hS hTC
        · exact Finset.disjoint_left.mp (hwf.benign_cohort_disj C hC) hT hTC
      general_cohort_disj := fun C hC ↦
        (hwf.general_cohort_disj C hC).mono_left (Finset.erase_subset _ _)
      cohorts_pairwise_disj := hwf.cohorts_pairwise_disj
      cover := by
        have hbg : insert S st.benign ∪ st.general.erase S = st.benign ∪ st.general := by
          ext T
          by_cases hTS : T = S
          · subst hTS; simp [hS]
          · simp [hTS]
        rw [hwf.cover, hbg]
      cohort_r_lt := hwf.cohort_r_lt
      matching_non_diag := hwf.matching_non_diag
      matching_mem_sets := hwf.matching_mem_sets
      matching_disjoint := hwf.matching_disjoint }

/-- Step 2 preserves `AlgoState.WellFormed`. -/
lemma wellFormed_step2 [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {pre post : List (Cohort X)}
    {C : Cohort X} (hL : st.cohorts = pre ++ C :: post) (hEmpty : C.sets = ∅) :
    ({ st with cohorts := pre ++ post } : AlgoState X).WellFormed F delta := by
  have hmem : ∀ D ∈ pre ++ post, D ∈ st.cohorts := by
    intro D hD; rw [hL]
    rcases List.mem_append.mp hD with hp | hq
    · exact List.mem_append.mpr (Or.inl hp)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
  have hpw_old : (pre ++ C :: post).Pairwise fun A B ↦ Disjoint A.sets B.sets := by
    simpa [← hL] using hwf.cohorts_pairwise_disj
  refine
    { chi_bound := hwf.chi_bound
      benign_general_disj := hwf.benign_general_disj
      benign_cohort_disj := fun D hD ↦ hwf.benign_cohort_disj D (hmem D hD)
      general_cohort_disj := fun D hD ↦ hwf.general_cohort_disj D (hmem D hD)
      cohorts_pairwise_disj := pairwise_append_drop hpw_old
      cover := by
        have hfold := foldr_sets_append_cons pre post C
        rw [← hL, hEmpty, Finset.empty_union] at hfold
        rw [hwf.cover, hfold]
      cohort_r_lt := fun D hD ↦ hwf.cohort_r_lt D (hmem D hD)
      matching_non_diag := fun D hD ↦ hwf.matching_non_diag D (hmem D hD)
      matching_mem_sets := fun D hD ↦ hwf.matching_mem_sets D (hmem D hD)
      matching_disjoint := fun D hD ↦ hwf.matching_disjoint D (hmem D hD) }

/-- Step 4 preserves `AlgoState.WellFormed`. -/
lemma wellFormed_step4 [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {pre post : List (Cohort X)}
    {C : Cohort X} (hL : st.cohorts = pre ++ C :: post) {S : Finset X} (hS : S ∈ C.sets)
    (hunm : ¬ C.isMatched S) :
    ({ st with
      benign := insert S st.benign
      cohorts := pre ++ { C with sets := C.sets.erase S } :: post } :
      AlgoState X).WellFormed F delta := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  refine wellFormed_replace_cohort hwf hL (Finset.erase_subset S C.sets) rfl ?_
    (Finset.subset_insert _ _) ?_ (hwf.matching_non_diag C hC) ?_ (hwf.matching_disjoint C hC)
  · intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hTB
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hS, fun h ↦ (Finset.mem_erase.mp h).1 rfl⟩)
    · exact Or.inl hTB
  · ext T; by_cases hTS : T = S <;> simp [hTS, hS]
  · intro e he T hT
    refine Finset.mem_erase.mpr ⟨fun hTS ↦ hunm ?_, hwf.matching_mem_sets C hC e he T hT⟩
    rw [Cohort.isMatched_iff]
    exact ⟨e, he, hTS ▸ hT⟩

/-- Step 5 preserves `AlgoState.WellFormed`. -/
lemma wellFormed_step5 [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {pre post : List (Cohort X)}
    {C : Cohort X} (hL : st.cohorts = pre ++ C :: post) :
    ({ st with general := st.general ∪ C.sets, cohorts := pre ++ post } :
      AlgoState X).WellFormed F delta := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hmem : ∀ D ∈ pre ++ post, D ∈ st.cohorts := by
    intro D hD; rw [hL]
    rcases List.mem_append.mp hD with hp | hq
    · exact List.mem_append.mpr (Or.inl hp)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
  have hpw_old : (pre ++ C :: post).Pairwise fun A B ↦ Disjoint A.sets B.sets := by
    simpa [← hL] using hwf.cohorts_pairwise_disj
  refine
    { chi_bound := hwf.chi_bound
      benign_general_disj :=
        Finset.disjoint_union_right.mpr ⟨hwf.benign_general_disj, hwf.benign_cohort_disj C hC⟩
      benign_cohort_disj := fun D hD ↦ hwf.benign_cohort_disj D (hmem D hD)
      general_cohort_disj := fun D hD ↦
        Finset.disjoint_union_left.mpr ⟨hwf.general_cohort_disj D (hmem D hD),
          (mem_append_disjoint_of_pairwise hpw_old hD).symm⟩
      cohorts_pairwise_disj := pairwise_append_drop hpw_old
      cover := by
        have hfold := foldr_sets_append_cons pre post C
        rw [← hL] at hfold
        rw [hwf.cover, hfold]
        ext T; simp only [Finset.mem_union]; tauto
      cohort_r_lt := fun D hD ↦ hwf.cohort_r_lt D (hmem D hD)
      matching_non_diag := fun D hD ↦ hwf.matching_non_diag D (hmem D hD)
      matching_mem_sets := fun D hD ↦ hwf.matching_mem_sets D (hmem D hD)
      matching_disjoint := fun D hD ↦ hwf.matching_disjoint D (hmem D hD) }

/-- Step 6 preserves `AlgoState.WellFormed`. -/
lemma wellFormed_step6 [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {pre post : List (Cohort X)}
    {C : Cohort X} (hL : st.cohorts = pre ++ C :: post) {e : Sym2 (Finset X)}
    (he : e ∈ C.matching) {S S' : Finset X} (he_eq : e = s(S, S')) (cond : Prop) [Decidable cond] :
    ({ st with
      benign := if cond then insert S (insert S' st.benign) else insert S' st.benign
      cohorts := pre ++ { C with
        sets := if cond then (C.sets.erase S').erase S else C.sets.erase S'
        matching := C.matching.erase e
        defeats := fun T ↦ if T = S then C.defeats S + 1 else C.defeats T } :: post } :
      AlgoState X).WellFormed F delta := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hS : S ∈ C.sets := hwf.matching_mem_sets C hC e he S (he_eq ▸ Sym2.mem_mk_left S S')
  have hS' : S' ∈ C.sets := hwf.matching_mem_sets C hC e he S' (he_eq ▸ Sym2.mem_mk_right S S')
  refine wellFormed_replace_cohort hwf hL ?_ rfl ?_ ?_ ?_
    (fun e' he' ↦ hwf.matching_non_diag C hC e' (Finset.mem_erase.mp he').2) ?_
    ((hwf.matching_disjoint C hC).mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
  · split_ifs <;> intro T hT
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    · exact (Finset.mem_erase.mp hT).2
  · intro T hT
    split_ifs at hT with hc
    · rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hS, fun h ↦ by simp [hc] at h⟩)
      · rcases Finset.mem_insert.mp hT' with rfl | hTB
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hS', fun h ↦ by simp [hc] at h⟩)
        · exact Or.inl hTB
    · rcases Finset.mem_insert.mp hT with rfl | hTB
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hS', fun h ↦ by simp [hc] at h⟩)
      · exact Or.inl hTB
  · split_ifs
    · exact (Finset.subset_insert S' _).trans (Finset.subset_insert S _)
    · exact Finset.subset_insert S' _
  · ext T
    split_ifs
    · by_cases hTS : T = S <;> by_cases hTS' : T = S' <;> simp [hTS, hTS', hS, hS']
    · by_cases hTS' : T = S' <;> simp [hTS', hS']
  · intro e' he' T hT
    obtain ⟨hne_e, he'in⟩ := Finset.mem_erase.mp he'
    have hdisj := hwf.matching_disjoint C hC he'in he hne_e
    have hT_ne_S : T ≠ S := fun hTS ↦ Set.disjoint_left.mp hdisj
      (hTS ▸ hT) (he_eq ▸ Sym2.mem_mk_left S S')
    have hT_ne_S' : T ≠ S' := fun hTS' ↦ Set.disjoint_left.mp hdisj
      (hTS' ▸ hT) (he_eq ▸ Sym2.mem_mk_right S S')
    have hTC := hwf.matching_mem_sets C hC e' he'in T hT
    split_ifs <;> simp [hT_ne_S, hT_ne_S', hTC]

/-- Step 7 preserves `AlgoState.WellFormed`. -/
lemma wellFormed_step7 [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {pre post : List (Cohort X)}
    {C : Cohort X} (hL : st.cohorts = pre ++ C :: post) {S S' : Finset X}
    (hS : S ∈ C.sets) (hS' : S' ∈ C.sets) (hne : S ≠ S')
    (hunm : ¬ C.isMatched S) (hunm' : ¬ C.isMatched S') :
    ({ st with cohorts := pre ++ { C with matching := insert s(S, S') C.matching } :: post } :
      AlgoState X).WellFormed F delta := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  refine wellFormed_replace_cohort hwf hL le_rfl rfl (fun _ h ↦ Or.inl h) le_rfl rfl ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heC
    · simpa [Sym2.mk_isDiag_iff] using hne
    · exact hwf.matching_non_diag C hC e heC
  · intro e he T hT
    rcases Finset.mem_insert.mp he with rfl | heC
    · rcases Sym2.mem_iff.mp hT with rfl | rfl <;> assumption
    · exact hwf.matching_mem_sets C hC e heC T hT
  · have hdisj_new : ∀ e ∈ C.matching,
        Disjoint (s(S, S') : Set (Finset X)) (e : Set (Finset X)) := by
      intro e he
      rw [Set.disjoint_left]
      intro T hT1 hT2
      rcases Sym2.mem_iff.mp hT1 with rfl | rfl
      · exact hunm ((Cohort.isMatched_iff C T).mpr ⟨e, he, hT2⟩)
      · exact hunm' ((Cohort.isMatched_iff C T).mpr ⟨e, he, hT2⟩)
    intro e₁ he₁ e₂ he₂ hne'
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | he₁C <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | he₂C
    · exact absurd rfl hne'
    · exact hdisj_new e₂ he₂C
    · exact (hdisj_new e₁ he₁C).symm
    · exact hwf.matching_disjoint C hC he₁C he₂C hne'

/-- Step 9 preserves `AlgoState.WellFormed`. -/
lemma wellFormed_step9 [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {b : X} {D : Finset (Finset X)}
    {r : ℕ} {sign : Bool} (hr : r < delta) (hD_sub : D ⊆ st.general) :
    ({ st with
      general := st.general \ D
      cohorts := st.cohorts ++ [{
        sets := D, banner := b, sign := sign, r := r,
        matching := ∅, defeats := fun _ ↦ 0 }] } :
      AlgoState X).WellFormed F delta := by
  refine
    { chi_bound := hwf.chi_bound
      benign_general_disj := hwf.benign_general_disj.mono_right Finset.sdiff_subset
      benign_cohort_disj := fun C hC ↦ by
        rcases List.mem_append.mp hC with hCold | hCnew
        · exact hwf.benign_cohort_disj C hCold
        · rw [List.mem_singleton.mp hCnew]
          exact hwf.benign_general_disj.mono_right hD_sub
      general_cohort_disj := fun C hC ↦ by
        rcases List.mem_append.mp hC with hCold | hCnew
        · exact (hwf.general_cohort_disj C hCold).mono_left Finset.sdiff_subset
        · rw [List.mem_singleton.mp hCnew]
          exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 h2
      cohorts_pairwise_disj := by
        rw [List.pairwise_append]
        refine ⟨hwf.cohorts_pairwise_disj, List.pairwise_singleton _ _, fun C₁ h₁ C₂ h₂ ↦ ?_⟩
        rw [List.mem_singleton.mp h₂]
        exact (hwf.general_cohort_disj C₁ h₁).symm.mono_right hD_sub
      cover := by
        rw [hwf.cover, foldr_sets_append_singleton]
        have hun : (st.general \ D) ∪ D = st.general := Finset.sdiff_union_of_subset hD_sub
        ext T
        simp only [Finset.mem_union]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl (Or.inl h)
          · rcases Finset.mem_union.mp (hun.symm ▸ h) with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h)
        · rintro ((h | h) | (h | h))
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Finset.sdiff_subset h))
          · exact Or.inl (Or.inr (hD_sub h))
          · exact Or.inr h
      cohort_r_lt := fun C hC ↦ by
        rcases List.mem_append.mp hC with hCold | hCnew
        · exact hwf.cohort_r_lt C hCold
        · rw [List.mem_singleton.mp hCnew]; exact hr
      matching_non_diag := fun C hC e he ↦ by
        rcases List.mem_append.mp hC with hCold | hCnew
        · exact hwf.matching_non_diag C hCold e he
        · rw [List.mem_singleton.mp hCnew] at he; simp at he
      matching_mem_sets := fun C hC e he T hT ↦ by
        rcases List.mem_append.mp hC with hCold | hCnew
        · exact hwf.matching_mem_sets C hCold e he T hT
        · rw [List.mem_singleton.mp hCnew] at he; simp at he
      matching_disjoint := fun C hC ↦ by
        rcases List.mem_append.mp hC with hCold | hCnew
        · exact hwf.matching_disjoint C hCold
        · rw [List.mem_singleton.mp hCnew]; simp }

end WellFormedPreservation

end Papers.arxiv_1306_6081
