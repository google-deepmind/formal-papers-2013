module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Abraham, Gal Amram, "On the Mailbox
   Problem", arXiv:1307.5619, https://arxiv.org/abs/1307.5619. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Linear Mailbox Specification and Tarskian System Executions

Formalizes the linear mailbox specification of Figure `FL` (Section 1) and the abstract Tarskian
system execution axioms `PL` (Section 4) from Uri Abraham and Gal Amram, *On the Mailbox Problem*
(`arXiv:1307.5619`).

## Main definitions

* `OpKind`: partition of mailbox operation executions into `deliver`, `check`, and `remove`.
* `remNum`, `delNum`, `delivOrderIdx`, `remOrderIdx`: counting functions along a linear order.
* `SatisfiesCoreLinearMailbox`, `SatisfiesLinearMailbox`: Figure `FL` items 1–3 and items 1–4.
* `TarskianExecution`: abstract Tarskian system execution satisfying axioms `PL` 1–9 of Section 4.

## Main results

* `isIntervalOrder_iff_russellWiener`: equivalence between `Cslib`'s `Relation.IsIntervalOrder`
  and the Russell–Wiener interval-order axiom of Section 4 (`PL` 1a).
* `rank_strictOrder_iff`, `orderIso_fin_of_finite`, `orderIso_nat_of_infinite`: any strict total
  order with finite predecessor sets has order type `Fin n` (if finite) or `ℕ` (if infinite),
  witnessing Figure `FL` item 1.
* `exists_rho_of_linearization`: converse remark of Section 4 — any execution admitting a
  linearization satisfying Figure `FL` admits a witness function `ρ` satisfying `PL` items 7 and 9.
-/

public section

namespace Papers.arxiv_1307_5619

open Relation

/-- The three kinds of mailbox operation executions (Section 1, Figure `FL`). -/
inductive OpKind where
  /-- A `deliver` operation executed by the postman. -/
  | deliver
  /-- A `check` operation executed by the homeowner. -/
  | check
  /-- A `remove` operation executed by the homeowner. -/
  | remove
  deriving DecidableEq, Repr

/-- Predicate characterizing homeowner operations (`check` or `remove`). -/
@[expose]
def OpKind.isHomeowner : OpKind → Prop
  | .deliver => False
  | .check => True
  | .remove => True

@[simp]
theorem OpKind.isHomeowner_deliver : OpKind.deliver.isHomeowner ↔ False := Iff.rfl

@[simp]
theorem OpKind.isHomeowner_check : OpKind.check.isHomeowner ↔ True := Iff.rfl

@[simp]
theorem OpKind.isHomeowner_remove : OpKind.remove.isHomeowner ↔ True := Iff.rfl

/-- `k.isHomeowner` holds iff `k ≠ .deliver`. -/
theorem OpKind.isHomeowner_iff_ne_deliver (k : OpKind) : k.isHomeowner ↔ k ≠ .deliver := by
  cases k <;> simp

/-- `k.isHomeowner` holds iff `k = .check ∨ k = .remove`. -/
theorem OpKind.isHomeowner_iff_check_or_remove (k : OpKind) :
    k.isHomeowner ↔ k = .check ∨ k = .remove := by
  cases k <;> simp

/-! ### Interval orders and the Russell–Wiener property -/

/-- The Russell–Wiener interval-order property of Section 4 (`PL` 1a): if `x₁ < x₂`, `x₃ < x₄`,
and `x₂, x₃` are incomparable in `<`, then `x₁ < x₄`. -/
def RussellWiener {E : Type*} (lt : E → E → Prop) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : E, lt x₁ x₂ → lt x₃ x₄ → ¬ lt x₂ x₃ → ¬ lt x₃ x₂ → lt x₁ x₄

/-- `Cslib`'s `Relation.IsIntervalOrder` is equivalent to being a strict order satisfying the
Russell–Wiener property (`PL` 1a). -/
theorem isIntervalOrder_iff_russellWiener {E : Type*} (lt : E → E → Prop) :
    Relation.IsIntervalOrder lt ↔ IsStrictOrder E lt ∧ RussellWiener lt := by
  constructor
  · rintro ⟨hstrict, hint⟩
    refine ⟨hstrict, ?_⟩
    intro x₁ x₂ x₃ x₄ h₁₂ h₃₄ _ hnot₃₂
    rcases hint x₁ x₂ x₃ x₄ ⟨h₁₂, h₃₄⟩ with h₁₄ | h₃₂
    · exact h₁₄
    · exact (hnot₃₂ h₃₂).elim
  · rintro ⟨hstrict, hrw⟩
    refine ⟨hstrict, ?_⟩
    intro a₁ b₁ a₂ b₂ ⟨hab₁, hab₂⟩
    by_cases h₂₁ : lt a₂ b₁
    · exact Or.inr h₂₁
    · left
      by_cases h₁₂ : lt b₁ a₂
      · exact hstrict.toIsTrans.trans _ _ _ (hstrict.toIsTrans.trans _ _ _ hab₁ h₁₂) hab₂
      · exact hrw a₁ b₁ a₂ b₂ hab₁ hab₂ h₁₂ h₂₁

/-! ### Order type of strict total orders with finite predecessor sets -/

section OrderType

variable {E : Type*} {prec : E → E → Prop}

/-- The number of strict `prec`-predecessors of `x`. -/
noncomputable def precRank (prec : E → E → Prop) (x : E) : ℕ :=
  (Relation.predecessors prec x).ncard

/-- Explicit trichotomy for an `IsStrictTotalOrder`. -/
private theorem strictTotal_trichotomy {E : Type*} {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (x y : E) : prec x y ∨ x = y ∨ prec y x := by
  by_cases h₁ : prec x y
  · exact Or.inl h₁
  · by_cases h₂ : prec y x
    · exact Or.inr (Or.inr h₂)
    · exact Or.inr (Or.inl (hsto.toTrichotomous.trichotomous x y h₁ h₂))

/-- If `prec` is a strict total order with finite predecessor sets, `prec x y` holds iff
`precRank prec x < precRank prec y`. -/
theorem precRank_lt_iff (hsto : IsStrictTotalOrder E prec)
    (hfin : ∀ x : E, (Relation.predecessors prec x).Finite) (x y : E) :
    precRank prec x < precRank prec y ↔ prec x y := by
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  have hmono : ∀ a b, prec a b → precRank prec a < precRank prec b := by
    intro a b hab
    apply Set.ncard_lt_ncard _ (hfin b)
    refine ⟨fun z hz ↦ htr z a b hz hab, ?_⟩
    intro hsub
    exact hirr a (hsub hab)
  constructor
  · intro hlt
    rcases strictTotal_trichotomy hsto x y with hxy | rfl | hyx
    · exact hxy
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hmono y x hyx)).elim
  · exact hmono x y

/-- `precRank` is injective on a strict total order with finite predecessor sets. -/
theorem precRank_injective (hsto : IsStrictTotalOrder E prec)
    (hfin : ∀ x : E, (Relation.predecessors prec x).Finite) :
    Function.Injective (precRank prec) := by
  intro x y hxy
  rcases strictTotal_trichotomy hsto x y with hlt | heq | hgt
  · exact (lt_irrefl _ (hxy ▸ (precRank_lt_iff hsto hfin x y).2 hlt)).elim
  · exact heq
  · exact (lt_irrefl _ (hxy.symm ▸ (precRank_lt_iff hsto hfin y x).2 hgt)).elim

/-- Every nonempty `Finset` in a strict total order has a maximal element. -/
private theorem exists_maximal_in_finset {E : Type*} {prec : E → E → Prop}
    (hsto : IsStrictTotalOrder E prec) (S : Finset E) (hSne : S.Nonempty) :
    ∃ m ∈ S, ∀ z ∈ S, ¬ prec m z := by
  classical
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | @insert a T _ ihT =>
    by_cases hT : T.Nonempty
    · obtain ⟨m, hmT, hmmax⟩ := ihT hT
      rcases strictTotal_trichotomy hsto a m with ham | hEq | hma
      · refine ⟨m, Finset.mem_insert_of_mem hmT, ?_⟩
        intro z hz
        rcases Finset.mem_insert.1 hz with hzEq | hzT
        · subst hzEq
          exact fun hma' ↦ hirr z (htr z m z ham hma')
        · exact hmmax z hzT
      · refine ⟨m, Finset.mem_insert_of_mem hmT, ?_⟩
        intro z hz
        rcases Finset.mem_insert.1 hz with hzEq | hzT
        · rw [hzEq, hEq]
          exact hirr m
        · exact hmmax z hzT
      · refine ⟨a, Finset.mem_insert_self a T, ?_⟩
        intro z hz
        rcases Finset.mem_insert.1 hz with hzEq | hzT
        · rw [hzEq]
          exact hirr a
        · exact fun haz ↦ hmmax z hzT (htr m a z hma haz)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      intro z hz
      rw [Finset.mem_singleton.1 hz]
      exact hirr a

/-- Every natural number strictly below `precRank prec x` is realized as `precRank prec y` for
some `y` with `prec y x`. -/
theorem exists_precRank_eq_of_lt (hsto : IsStrictTotalOrder E prec)
    (hfin : ∀ x : E, (Relation.predecessors prec x).Finite)
    {x : E} {k : ℕ} (hk : k < precRank prec x) :
    ∃ y : E, prec y x ∧ precRank prec y = k := by
  classical
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  have hsub : ∀ n : ℕ, ∀ x : E, precRank prec x = n →
      ∀ k < n, ∃ y : E, prec y x ∧ precRank prec y = k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx k hk
      have hne : (Relation.predecessors prec x).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hzero : precRank prec x = 0 := by
          unfold precRank
          rw [hemp, Set.ncard_empty]
        omega
      let S : Finset E := (hfin x).toFinset
      have hSne : S.Nonempty := by
        rcases hne with ⟨a, ha⟩
        exact ⟨a, (hfin x).mem_toFinset.2 ha⟩
      obtain ⟨m, hmS, hmmax⟩ := exists_maximal_in_finset hsto S hSne
      have hmx : prec m x := (hfin x).mem_toFinset.1 hmS
      have hpredm : Relation.predecessors prec m = Relation.predecessors prec x \ {m} := by
        ext z
        change prec z m ↔ prec z x ∧ z ≠ m
        constructor
        · intro hzm
          exact ⟨htr z m x hzm hmx, fun hEq ↦ hirr m (hEq ▸ hzm)⟩
        · rintro ⟨hzx, hzne⟩
          rcases strictTotal_trichotomy hsto z m with hzm | hEq | hmz
          · exact hzm
          · exact (hzne hEq).elim
          · exact (hmmax z ((hfin x).mem_toFinset.2 hzx) hmz).elim
      have hrankm : precRank prec m + 1 = n := by
        unfold precRank at hx ⊢
        have hm_mem : m ∈ Relation.predecessors prec x := hmx
        rw [hpredm, Set.ncard_sdiff_singleton_of_mem hm_mem]
        have hpos : 0 < (Relation.predecessors prec x).ncard := by omega
        omega
      by_cases hkm : k = precRank prec m
      · exact ⟨m, hmx, hkm.symm⟩
      · have hklt : k < precRank prec m := by omega
        obtain ⟨y, hym, hyk⟩ := ih (precRank prec m) (by omega) m rfl k hklt
        exact ⟨y, htr y m x hym hmx, hyk⟩
  exact hsub (precRank prec x) x rfl k hk

/-- If `E` is infinite and `prec` is a strict total order with finite predecessor sets, then
`precRank prec` is an order-preserving bijection `E ≃ ℕ` (the order type of `ℕ`). -/
theorem exists_equiv_nat_of_infinite [Infinite E] (hsto : IsStrictTotalOrder E prec)
    (hfin : ∀ x : E, (Relation.predecessors prec x).Finite) :
    ∃ e : E ≃ ℕ, ∀ x y : E, prec x y ↔ e x < e y := by
  have hinj := precRank_injective hsto hfin
  have hsurj : Function.Surjective (precRank prec) := by
    intro k
    have hfinImage : {x : E | precRank prec x ≤ k}.Finite := by
      have hsub : {x : E | precRank prec x ≤ k} ⊆ (precRank prec) ⁻¹' Set.Iic k := fun _ hx ↦ hx
      exact ((Set.finite_Iic k).preimage hinj.injOn).subset hsub
    obtain ⟨x, hx⟩ := (Set.infinite_univ.sdiff hfinImage).nonempty
    have hgt : k < precRank prec x := by
      have hnot : ¬ precRank prec x ≤ k := hx.2
      omega
    obtain ⟨y, _, hyk⟩ := exists_precRank_eq_of_lt hsto hfin hgt
    exact ⟨y, hyk⟩
  refine ⟨Equiv.ofBijective (precRank prec) ⟨hinj, hsurj⟩, ?_⟩
  intro x y
  exact (precRank_lt_iff hsto hfin x y).symm

/-- If `E` is finite and `prec` is a strict total order, then `(E, prec)` is order-preservingly
bijective with `Fin (Nat.card E)`. -/
theorem exists_equiv_fin_of_finite [Finite E] (hsto : IsStrictTotalOrder E prec) :
    ∃ e : E ≃ Fin (Nat.card E), ∀ x y : E, prec x y ↔ e x < e y := by
  have hfin : ∀ x : E, (Relation.predecessors prec x).Finite := fun _ ↦ Set.toFinite _
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have hlt : ∀ x : E, precRank prec x < Nat.card E := by
    intro x
    unfold precRank
    have hsub : Relation.predecessors prec x ⊂ Set.univ := by
      refine ⟨Set.subset_univ _, ?_⟩
      intro h
      exact hirr x (h (Set.mem_univ x))
    simpa [Set.ncard_univ] using Set.ncard_lt_ncard hsub (Set.toFinite Set.univ)
  let f : E → Fin (Nat.card E) := fun x ↦ ⟨precRank prec x, hlt x⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    exact precRank_injective hsto hfin (congrArg Fin.val hxy)
  have hbij : Function.Bijective f :=
    ⟨hinj, (Finite.injective_iff_surjective_of_equiv (Finite.equivFin E)).1 hinj⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro x y
  change prec x y ↔ precRank prec x < precRank prec y
  exact (precRank_lt_iff hsto hfin x y).symm

end OrderType

/-! ### Counting functions and Linear Mailbox Specification (Figure `FL`) -/

/-- `remNum prec kind C` is the number of `remove` events `R` with `prec R C` (`removal_num(C)`
in Figure `FL` item 3). -/
noncomputable def remNum {E : Type*} (prec : E → E → Prop) (kind : E → OpKind) (C : E) : ℕ :=
  {R : E | kind R = .remove ∧ prec R C}.ncard

/-- Cardinality formula for `remNum`. -/
theorem remNum_eq_ncard {E : Type*} (prec : E → E → Prop) (kind : E → OpKind) (C : E) :
    remNum prec kind C = {R : E | kind R = .remove ∧ prec R C}.ncard := by rfl

/-- `delNum prec kind C` is the number of `deliver` events `D` with `prec D C` (`deliver_num(C)`
in Figure `FL` item 3). -/
noncomputable def delNum {E : Type*} (prec : E → E → Prop) (kind : E → OpKind) (C : E) : ℕ :=
  {D : E | kind D = .deliver ∧ prec D C}.ncard

/-- Cardinality formula for `delNum`. -/
theorem delNum_eq_ncard {E : Type*} (prec : E → E → Prop) (kind : E → OpKind) (C : E) :
    delNum prec kind C = {D : E | kind D = .deliver ∧ prec D C}.ncard := by rfl

/-- 1-based index of a `deliver` event `D` in the linear order `prec` (counting `deliver` events
`D' ≼ D`). -/
noncomputable def delivOrderIdx {E : Type*} (prec : E → E → Prop) (kind : E → OpKind)
    (D : E) : ℕ :=
  {D' : E | kind D' = .deliver ∧ (prec D' D ∨ D' = D)}.ncard

/-- Cardinality formula for `delivOrderIdx`. -/
theorem delivOrderIdx_eq_ncard {E : Type*} (prec : E → E → Prop) (kind : E → OpKind) (D : E) :
    delivOrderIdx prec kind D = {D' : E | kind D' = .deliver ∧ (prec D' D ∨ D' = D)}.ncard := by rfl

/-- 1-based index of a `remove` event `R` in the linear order `prec` (counting `remove` events
`R' ≼ R`). -/
noncomputable def remOrderIdx {E : Type*} (prec : E → E → Prop) (kind : E → OpKind)
    (R : E) : ℕ :=
  {R' : E | kind R' = .remove ∧ (prec R' R ∨ R' = R)}.ncard

/-- Cardinality formula for `remOrderIdx`. -/
theorem remOrderIdx_eq_ncard {E : Type*} (prec : E → E → Prop) (kind : E → OpKind) (R : E) :
    remOrderIdx prec kind R = {R' : E | kind R' = .remove ∧ (prec R' R ∨ R' = R)}.ncard := by rfl

/-- Core linear mailbox specification (Figure `FL`, items 1–3, without queue letters; matches the
abstract Tarskian model of Section 4). -/
structure SatisfiesCoreLinearMailbox {E : Type*} (kind : E → OpKind) (checkVal : E → Bool)
    (prec : E → E → Prop) : Prop where
  /-- Figure `FL` item 1a: `prec` is a strict total order on all events. -/
  prec_strict_total : IsStrictTotalOrder E prec
  /-- Figure `FL` item 1b: every event has finitely many predecessors under `prec` (order type
  `≤ ω`). -/
  prec_pred_finite : ∀ x : E, (Relation.predecessors prec x).Finite
  /-- Figure `FL` item 2: every `remove` event `R` is immediately preceded among homeowner events
  by a positive `check` event `C`. -/
  remove_preceded_by_pos_check : ∀ R : E, kind R = .remove →
    ∃ C : E, kind C = .check ∧ checkVal C = true ∧ prec C R ∧
      ∀ X : E, (kind X).isHomeowner → ¬ (prec C X ∧ prec X R)
  /-- Figure `FL` item 3: a `check` event returns `true` iff strictly more `deliver` events than
  `remove` events precede it under `prec`. -/
  check_val_iff : ∀ C : E, kind C = .check →
    (checkVal C = true ↔ remNum prec kind C < delNum prec kind C)

/-- Full linear mailbox specification (Figure `FL`, items 1–4, including FIFO letter matching).
Both `delivLetter` and `remLetter` return `Option Letter` (`some ℓ` on `deliver`/`remove` events,
`none` on non-applicable operations or empty-queue errors). -/
structure SatisfiesLinearMailbox {E Letter : Type*} (kind : E → OpKind) (checkVal : E → Bool)
    (delivLetter : E → Option Letter) (remLetter : E → Option Letter)
    (prec : E → E → Prop) : Prop
    extends SatisfiesCoreLinearMailbox kind checkVal prec where
  /-- Figure `FL` item 4: the `i`-th `remove` event in `prec` order removes the letter delivered
  by the `i`-th `deliver` event in `prec` order. -/
  remove_letter_matches_deliver : ∀ R : E, kind R = .remove →
    ∃ D : E, kind D = .deliver ∧
      delivOrderIdx prec kind D = remOrderIdx prec kind R ∧
      ∃ ℓ : Letter, delivLetter D = some ℓ ∧ remLetter R = some ℓ

/-- In any strict total order with finite predecessor sets, `delivOrderIdx` is injective on
`deliver` events. -/
theorem delivOrderIdx_injective {E : Type*} {prec : E → E → Prop} {kind : E → OpKind}
    (hsto : IsStrictTotalOrder E prec) (hfin : ∀ x : E, (Relation.predecessors prec x).Finite)
    {D₁ D₂ : E} (hD₁ : kind D₁ = .deliver) (hD₂ : kind D₂ = .deliver)
    (heq : delivOrderIdx prec kind D₁ = delivOrderIdx prec kind D₂) : D₁ = D₂ := by
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  have hlt_mono : ∀ a b, kind a = .deliver → kind b = .deliver → prec a b →
      delivOrderIdx prec kind a < delivOrderIdx prec kind b := by
    intro a b ha hb hab
    unfold delivOrderIdx
    have hfinb : {D' : E | kind D' = .deliver ∧ (prec D' b ∨ D' = b)}.Finite := by
      refine ((hfin b).union (Set.finite_singleton b)).subset ?_
      rintro z ⟨_, hz | rfl⟩
      · exact Or.inl hz
      · exact Or.inr rfl
    apply Set.ncard_lt_ncard _ hfinb
    refine ⟨?_, ?_⟩
    · rintro z ⟨hz, hza | rfl⟩
      · exact ⟨hz, Or.inl (htr z a b hza hab)⟩
      · exact ⟨hz, Or.inl hab⟩
    · intro hsub
      rcases (hsub ⟨hb, Or.inr rfl⟩).2 with hba | hEq
      · exact hirr a (htr a b a hab hba)
      · exact hirr b (hEq ▸ hab)
  rcases strictTotal_trichotomy hsto D₁ D₂ with hlt | hEq | hgt
  · exact (lt_irrefl _ (heq ▸ hlt_mono D₁ D₂ hD₁ hD₂ hlt)).elim
  · exact hEq
  · exact (lt_irrefl _ (heq.symm ▸ hlt_mono D₂ D₁ hD₂ hD₁ hgt)).elim

/-- Under `SatisfiesLinearMailbox`, for any `deliver` `D` and `remove` `R` having the same 1-based
enumeration index under `prec`, the letter removed by `R` equals the letter delivered by `D`. -/
theorem SatisfiesLinearMailbox.remove_letter_eq_of_idx_eq {E Letter : Type*}
    {kind : E → OpKind} {checkVal : E → Bool}
    {delivLetter : E → Option Letter} {remLetter : E → Option Letter} {prec : E → E → Prop}
    (hspec : SatisfiesLinearMailbox kind checkVal delivLetter remLetter prec)
    {D R : E} (hD : kind D = .deliver) (hR : kind R = .remove)
    (hidx : delivOrderIdx prec kind D = remOrderIdx prec kind R) :
    ∃ ℓ : Letter, delivLetter D = some ℓ ∧ remLetter R = some ℓ := by
  obtain ⟨D', hD', hidx', hlet'⟩ := hspec.remove_letter_matches_deliver R hR
  have hDD' : D = D' := delivOrderIdx_injective hspec.prec_strict_total hspec.prec_pred_finite
    hD hD' (hidx.trans hidx'.symm)
  simpa [hDD'] using hlet'

/-! ### Abstract Tarskian System Execution (`PL` axioms 1–9, Section 4) -/

/-- Abstract Tarskian system execution satisfying axioms `PL` 1–9 of Section 4
(`main.tex:1296–1356`). Events are partitioned into `deliver`, `check`, and `remove` via `kind`.
Axiom `PL` 6 is stated in the slightly more general form supporting both finite and infinite runs:
every `remove` is immediately preceded by a positive `check`, and any `check` after a positive
`check` has an intervening `remove`. -/
@[ext]
structure TarskianExecution (E : Type*) where
  /-- Precedence relation `<` on operation executions. -/
  lt : E → E → Prop
  /-- Partition of events into `deliver`, `check`, and `remove`. -/
  kind : E → OpKind
  /-- Boolean return value of `check` operations (`true` = positive, `false` = negative). -/
  checkVal : E → Bool
  /-- Delivery number `dn` enumerating `deliver` operations starting at `1`. -/
  dn : E → ℕ
  /-- Removal number `rn` counting `remove` operations `≤ x` for homeowner events `x`. -/
  rn : E → ℕ
  /-- Witness function `ρ` mapping each positive `check` to an justifying `deliver`. -/
  rho : E → E
  /-- `PL` 1a: `<` is an interval order (strict order satisfying Russell–Wiener). -/
  lt_interval_order : Relation.IsIntervalOrder lt
  /-- `PL` 1b: for every event `A`, only finitely many events `Y` fail `A < Y`. -/
  not_lt_finite : ∀ A : E, {Y : E | ¬ lt A Y}.Finite
  /-- `PL` 3a: `deliver` events are linearly ordered by `<`. -/
  deliver_total : ∀ d₁ d₂ : E, kind d₁ = .deliver → kind d₂ = .deliver →
    d₁ ≠ d₂ → lt d₁ d₂ ∨ lt d₂ d₁
  /-- `PL` 3b: every `deliver` event has positive delivery number (`dn d ≥ 1`). -/
  dn_pos : ∀ d : E, kind d = .deliver → 0 < dn d
  /-- `PL` 3c: `dn` strictly reflects and preserves `<` on `deliver` events. -/
  dn_lt_iff : ∀ d₁ d₂ : E, kind d₁ = .deliver → kind d₂ = .deliver →
    (dn d₁ < dn d₂ ↔ lt d₁ d₂)
  /-- `PL` 3d: `dn` values of `deliver` events form a downward-closed initial segment of `ℕ+`. -/
  dn_downward_closed : ∀ d : E, kind d = .deliver → ∀ j : ℕ, 1 ≤ j → j < dn d →
    ∃ d' : E, kind d' = .deliver ∧ dn d' = j
  /-- `PL` 4a: homeowner (`check` and `remove`) events are linearly ordered by `<`. -/
  homeowner_total : ∀ x y : E, (kind x).isHomeowner → (kind y).isHomeowner →
    x ≠ y → lt x y ∨ lt y x
  /-- `PL` 4b: for every homeowner event `x`, `rn x` is the number of `remove` events `≤ x`. -/
  rn_eq_card : ∀ x : E, (kind x).isHomeowner →
    rn x = {r : E | kind r = .remove ∧ (lt r x ∨ r = x)}.ncard
  /-- `PL` 6a (generalized for finite and infinite runs): between a positive `check` `C'` and any
  later `check` `C`, there is a `remove` operation `R`. -/
  pos_check_next_remove : ∀ C' C : E, kind C' = .check → checkVal C' = true →
    kind C = .check → lt C' C → ∃ R : E, kind R = .remove ∧ lt C' R ∧ lt R C
  /-- `PL` 6b: every `remove` event `R` has an immediately preceding positive `check` `C` among
  homeowner events. -/
  remove_prev_pos_check : ∀ R : E, kind R = .remove →
    ∃ C : E, kind C = .check ∧ checkVal C = true ∧ lt C R ∧
      ∀ X : E, (kind X).isHomeowner → ¬ (lt C X ∧ lt X R)
  /-- `PL` 7 (Proposition `P11`): for a positive `check` `C`, `ρ(C)` is a `deliver` with
  `rn(C) < dn(ρ(C))`. -/
  rho_spec : ∀ C : E, kind C = .check → checkVal C = true →
    kind (rho C) = .deliver ∧ rn C < dn (rho C)
  /-- `PL` 8 (Proposition `P3`): if `D < C` and `rn(C) < dn(D)`, then `C` is positive. -/
  check_pos_of_deliver_lt : ∀ D C : E, kind D = .deliver → kind C = .check →
    lt D C → rn C < dn D → checkVal C = true
  /-- `PL` 9 (Proposition `NP`): if `C` is a positive `check` and `C < D`, then `ρ(C) < D`. -/
  rho_lt_of_lt_deliver : ∀ C D : E, kind C = .check → checkVal C = true →
    kind D = .deliver → lt C D → lt (rho C) D

namespace TarskianExecution

variable {E : Type*} (M : TarskianExecution E)

/-- `<` is irreflexive on `M`. -/
theorem lt_irrefl (x : E) : ¬ M.lt x x :=
  M.lt_interval_order.1.toIrrefl.irrefl x

/-- `<` is transitive on `M`. -/
theorem lt_trans {x y z : E} (hxy : M.lt x y) (hyz : M.lt y z) : M.lt x z :=
  M.lt_interval_order.1.toIsTrans.trans x y z hxy hyz

/-- `<` is asymmetric on `M`. -/
theorem lt_asymm {x y : E} (hxy : M.lt x y) : ¬ M.lt y x :=
  fun hyx ↦ M.lt_irrefl x (M.lt_trans hxy hyx)

/-- Interval-order disjunction: if `a₁ < b₁` and `a₂ < b₂`, then `a₁ < b₂ ∨ a₂ < b₁`. -/
theorem lt_interval {a₁ b₁ a₂ b₂ : E} (h₁ : M.lt a₁ b₁) (h₂ : M.lt a₂ b₂) :
    M.lt a₁ b₂ ∨ M.lt a₂ b₁ :=
  M.lt_interval_order.2 a₁ b₁ a₂ b₂ ⟨h₁, h₂⟩

/-- Every event `x` has finitely many `<`-predecessors. -/
theorem pred_finite (x : E) : (Relation.predecessors M.lt x).Finite := by
  refine (M.not_lt_finite x).subset ?_
  intro y hyx
  exact M.lt_asymm hyx

/-- `dn` is injective on `deliver` events. -/
theorem dn_injective {d₁ d₂ : E} (hd₁ : M.kind d₁ = .deliver) (hd₂ : M.kind d₂ = .deliver)
    (heq : M.dn d₁ = M.dn d₂) : d₁ = d₂ := by
  by_contra hne
  rcases M.deliver_total d₁ d₂ hd₁ hd₂ hne with hlt | hgt
  · have := (M.dn_lt_iff d₁ d₂ hd₁ hd₂).2 hlt; omega
  · have := (M.dn_lt_iff d₂ d₁ hd₂ hd₁).2 hgt; omega

/-- For any `check` event `C`, `rn C` equals the number of `remove` events `R < C`. -/
theorem rn_check_eq_card {C : E} (hC : M.kind C = .check) :
    M.rn C = {R : E | M.kind R = .remove ∧ M.lt R C}.ncard := by
  rw [M.rn_eq_card C (by simp [hC])]
  congr 1
  ext R
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hR
  constructor
  · rintro (h | rfl)
    · exact h
    · exact absurd (hR.symm.trans hC) (by decide)
  · exact Or.inl

/-- For any `deliver` event `d`, `dn d` equals the number of `deliver` events `d' ≤ d`. -/
theorem dn_eq_card {d : E} (hd : M.kind d = .deliver) :
    M.dn d = {d' : E | M.kind d' = .deliver ∧ (M.lt d' d ∨ d' = d)}.ncard := by
  classical
  let S : Set E := {d' : E | M.kind d' = .deliver ∧ (M.lt d' d ∨ d' = d)}
  have hSfin : S.Finite := by
    refine ((M.pred_finite d).union (Set.finite_singleton d)).subset ?_
    rintro z ⟨_, hz | rfl⟩
    · exact Or.inl hz
    · exact Or.inr rfl
  have himg : hSfin.toFinset.image M.dn = Finset.Icc 1 (M.dn d) := by
    ext j
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨d', ⟨hd', hlt | hd'eq⟩, rfl⟩
      · exact ⟨M.dn_pos d' hd', le_of_lt ((M.dn_lt_iff d' d hd' hd).2 hlt)⟩
      · exact ⟨M.dn_pos d' hd', by rw [hd'eq]⟩
    · rintro ⟨h1, hle⟩
      by_cases hEq : j = M.dn d
      · exact ⟨d, ⟨hd, Or.inr rfl⟩, hEq.symm⟩
      · obtain ⟨d', hd', hdn'⟩ := M.dn_downward_closed d hd j h1 (by omega)
        refine ⟨d', ⟨hd', Or.inl ((M.dn_lt_iff d' d hd' hd).1 (by omega))⟩, hdn'⟩
  have hinj : Set.InjOn M.dn (hSfin.toFinset : Set E) := by
    intro a ha b hb hab
    have ha' : a ∈ S := by simpa using ha
    have hb' : b ∈ S := by simpa using hb
    exact M.dn_injective ha'.1 hb'.1 hab
  have hcard : (hSfin.toFinset.image M.dn).card = hSfin.toFinset.card :=
    Finset.card_image_of_injOn hinj
  rw [himg, Nat.card_Icc] at hcard
  have hSncard : S.ncard = hSfin.toFinset.card := (Set.ncard_eq_toFinset_card S hSfin)
  have hpos := M.dn_pos d hd
  change M.dn d = S.ncard
  omega

/-- Strict monotonicity of `rn` on homeowner events when an intervening `remove` exists. -/
theorem rn_lt_of_remove_between {C' R C : E} (hC' : M.kind C' = .check)
    (hR : M.kind R = .remove) (hC : M.kind C = .check)
    (h1 : M.lt C' R) (h2 : M.lt R C) : M.rn C' < M.rn C := by
  rw [M.rn_check_eq_card hC', M.rn_check_eq_card hC]
  have hfinC : {r : E | M.kind r = .remove ∧ M.lt r C}.Finite :=
    (M.pred_finite C).subset (fun _ hr ↦ hr.2)
  apply Set.ncard_lt_ncard _ hfinC
  refine ⟨?_, ?_⟩
  · rintro r ⟨hr, hrC'⟩
    exact ⟨hr, M.lt_trans hrC' (M.lt_trans h1 h2)⟩
  · intro hsub
    have hRC' : M.lt R C' := (hsub ⟨hR, h2⟩).2
    exact M.lt_asymm h1 hRC'

end TarskianExecution

/-! ### Converse remark of Section 4 (`main.tex:1368–1371`): necessity of `ρ` -/

/-- Section 4 remark (`main.tex:1368–1371`): if a concurrent execution `(lt, kind, checkVal)` whose
`deliver` and `homeowner` events are linearly ordered admits a linearization `prec` extending `lt`
that satisfies Figure `FL` items 1–3 (`SatisfiesCoreLinearMailbox`), then there exists a function
`ρ : E → E` satisfying `PL` items 7 and 9 (as well as `PL` item 8). -/
theorem exists_rho_of_linearization {E : Type*} [Nonempty E]
    (lt : E → E → Prop) (kind : E → OpKind) (checkVal : E → Bool) (prec : E → E → Prop)
    (hdel_tot : ∀ d₁ d₂ : E, kind d₁ = .deliver → kind d₂ = .deliver →
      d₁ ≠ d₂ → lt d₁ d₂ ∨ lt d₂ d₁)
    (hho_tot : ∀ x y : E, (kind x).isHomeowner → (kind y).isHomeowner →
      x ≠ y → lt x y ∨ lt y x)
    (hext : ∀ x y : E, lt x y → prec x y)
    (hspec : SatisfiesCoreLinearMailbox kind checkVal prec) :
    ∃ rho : E → E,
      (∀ C : E, kind C = .check → checkVal C = true →
        kind (rho C) = .deliver ∧
        {R : E | kind R = .remove ∧ lt R C}.ncard <
          {D' : E | kind D' = .deliver ∧ (lt D' (rho C) ∨ D' = rho C)}.ncard) ∧
      (∀ C D : E, kind C = .check → checkVal C = true →
        kind D = .deliver → lt C D → lt (rho C) D) := by
  classical
  have hsto := hspec.prec_strict_total
  have hfin := hspec.prec_pred_finite
  have hirr : ∀ a, ¬ prec a a := hsto.toIsStrictOrder.toIrrefl.irrefl
  have htr : ∀ a b c, prec a b → prec b c → prec a c := hsto.toIsStrictOrder.toIsTrans.trans
  -- On homeowner events, `lt` agrees with `prec`.
  have hho_iff : ∀ x y : E, (kind x).isHomeowner → (kind y).isHomeowner →
      (lt x y ↔ prec x y) := by
    intro x y hx hy
    refine ⟨hext x y, fun hxy ↦ ?_⟩
    have hne : x ≠ y := fun h ↦ hirr x (h ▸ hxy)
    rcases hho_tot x y hx hy hne with hlt | hgt
    · exact hlt
    · exact (hirr x (htr x y x hxy (hext y x hgt))).elim
  -- On `deliver` events, `lt` agrees with `prec`.
  have hdel_iff : ∀ d₁ d₂ : E, kind d₁ = .deliver → kind d₂ = .deliver →
      (lt d₁ d₂ ↔ prec d₁ d₂) := by
    intro d₁ d₂ hd₁ hd₂
    refine ⟨hext d₁ d₂, fun h₁₂ ↦ ?_⟩
    have hne : d₁ ≠ d₂ := fun h ↦ hirr d₁ (h ▸ h₁₂)
    rcases hdel_tot d₁ d₂ hd₁ hd₂ hne with hlt | hgt
    · exact hlt
    · exact (hirr d₁ (htr d₁ d₂ d₁ h₁₂ (hext d₂ d₁ hgt))).elim
  -- For every positive `check` `C`, pick the `prec`-maximal `deliver` `D ≺ C`.
  have hexD : ∀ C : E, kind C = .check → checkVal C = true →
      ∃ D : E, kind D = .deliver ∧ prec D C ∧
        {R : E | kind R = .remove ∧ lt R C}.ncard <
          {D' : E | kind D' = .deliver ∧ (lt D' D ∨ D' = D)}.ncard := by
    intro C hC hpos
    have hlt_num : remNum prec kind C < delNum prec kind C := (hspec.check_val_iff C hC).1 hpos
    have hSfin : {D : E | kind D = .deliver ∧ prec D C}.Finite :=
      (hfin C).subset (fun _ h ↦ h.2)
    have hSne : {D : E | kind D = .deliver ∧ prec D C}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have : delNum prec kind C = 0 := by unfold delNum; rw [hemp, Set.ncard_empty]
      omega
    let S : Finset E := hSfin.toFinset
    have hSfin_ne : S.Nonempty := by
      rcases hSne with ⟨d, hd⟩
      exact ⟨d, hSfin.mem_toFinset.2 hd⟩
    obtain ⟨D, hDS, hDmax⟩ := exists_maximal_in_finset hsto S hSfin_ne
    obtain ⟨hDkind, hDC⟩ := hSfin.mem_toFinset.1 hDS
    refine ⟨D, hDkind, hDC, ?_⟩
    have hrem_eq : {R : E | kind R = .remove ∧ lt R C} =
        {R : E | kind R = .remove ∧ prec R C} := by
      ext R
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hR
      exact hho_iff R C (by simp [hR]) (by simp [hC])
    have hdel_eq : {D' : E | kind D' = .deliver ∧ (lt D' D ∨ D' = D)} =
        {D' : E | kind D' = .deliver ∧ prec D' C} := by
      ext D'
      simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hD'
      constructor
      · rintro (hlt' | rfl)
        · exact htr D' D C (hext D' D hlt') hDC
        · exact hDC
      · intro hD'C
        rcases strictTotal_trichotomy hsto D' D with hlt' | rfl | hgt'
        · exact Or.inl ((hdel_iff D' D hD' hDkind).2 hlt')
        · exact Or.inr rfl
        · exact (hDmax D' (hSfin.mem_toFinset.2 ⟨hD', hD'C⟩) hgt').elim
    rw [hrem_eq, hdel_eq]
    exact hlt_num
  let defaultE : E := Classical.arbitrary E
  let rho : E → E := fun C ↦
    if h : kind C = .check ∧ checkVal C = true then
      (hexD C h.1 h.2).choose
    else defaultE
  refine ⟨rho, ?_, ?_⟩
  · intro C hC hpos
    have hspecD := (hexD C hC hpos).choose_spec
    have hrho : rho C = (hexD C hC hpos).choose := by
      dsimp only [rho]
      exact dite_eq_left ⟨hC, hpos⟩
    rw [hrho]
    exact ⟨hspecD.1, hspecD.2.2⟩
  · intro C D hC hpos hD hCD
    have hspecD := (hexD C hC hpos).choose_spec
    have hrho : rho C = (hexD C hC hpos).choose := by
      dsimp only [rho]
      exact dite_eq_left ⟨hC, hpos⟩
    rw [hrho]
    have hprec : prec (hexD C hC hpos).choose D := htr _ C D hspecD.2.1 (hext C D hCD)
    exact (hdel_iff _ D hspecD.1 hD).2 hprec

end Papers.arxiv_1307_5619
