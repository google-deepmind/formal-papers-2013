module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Tracing Finite Wire Bijections and Pure Cycle Counting

This module provides the finite wire-tracing primitive underlying the composition, feedback trace,
and context-plugging operations on Chemical Concrete Machine port graphs (`arXiv:1309.6914v1`),
verified under standard Lean axioms. Given a bijection `w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)` between
source and target ports with `k` feedback wires:

1. **Bounded wire evaluation (`traceIter`, `TracePath`, `traceEquiv`)**:
   Chasing `w` from any external source `s : S` terminates within `k + 1` steps at a unique target
   `t : T`, yielding a computable bijection `traceEquiv w : S ≃ T` characterized relationally by
   `TracePath`.
2. **Pure internal cycle counting (`inPureCycle`, `pureNext`, `cycleMin`, `traceLoops`)**:
   Feedback indices `l : Fin k` whose forward orbits never exit to `T` partition into periodic
   disjoint cycles; `traceLoops w` counts the exact number of closed `0`-node loops by selecting the
   minimum index along each cycle.
3. **Relabeling invariance (`traceEquiv_congr`, `traceLoops_congr`)**:
   Conjugation invariance of both `traceEquiv` and `traceLoops` under port equivalences.

## Main declarations

- `Papers.«arxiv-1309.6914».traceIter`, `Papers.«arxiv-1309.6914».TracePath`,
  `Papers.«arxiv-1309.6914».traceEquiv`, `Papers.«arxiv-1309.6914».traceEquiv_apply_eq_iff`:
  computable traced bijection and its inductive path characterization.
- `Papers.«arxiv-1309.6914».inPureCycle`, `Papers.«arxiv-1309.6914».pureNext`,
  `Papers.«arxiv-1309.6914».cycleMin`, `Papers.«arxiv-1309.6914».traceLoops`:
  computable count of closed internal wire cycles.
- `Papers.«arxiv-1309.6914».traceEquiv_congr`, `Papers.«arxiv-1309.6914».traceLoops_congr`:
  conjugation invariance of wire tracing and pure cycle counting.

## Source correspondence

- `concrete_machine.tex` (Definition 2.1, Definition 2.2):
  wire splicing and pure closed loop formation when composing or rewriting molecules along a
  submolecule boundary (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

section WireTracing

/-- Runs up to `n` steps of wire chasing along a map `w : S ⊕ L → T ⊕ L`, returning `some t` as
soon as an external target `t : T` is reached and `none` if all `n` steps remain inside `L`. -/
@[expose] def traceIter {S T L : Type*} (w : S ⊕ L → T ⊕ L) : ℕ → S ⊕ L → Option T
  | 0, _ => none
  | n + 1, x =>
    match w x with
    | .inl t => some t
    | .inr l => traceIter w n (.inr l)

/-- Zero-step unfolding of `traceIter`. -/
@[simp]
lemma traceIter_zero {S T L : Type*} (w : S ⊕ L → T ⊕ L) (x : S ⊕ L) :
    traceIter w 0 x = none := rfl

/-- Successor-step unfolding of `traceIter`. -/
@[simp]
lemma traceIter_succ {S T L : Type*} (w : S ⊕ L → T ⊕ L) (n : ℕ) (x : S ⊕ L) :
    traceIter w (n + 1) x =
      match w x with
      | .inl t => some t
      | .inr l => traceIter w n (.inr l) := rfl

/-- Inductive directed path relation from `x : S ⊕ L` to an external target `t : T` along
`w : S ⊕ L → T ⊕ L`. -/
inductive TracePath {S T L : Type*} (w : S ⊕ L → T ⊕ L) : S ⊕ L → T → Prop
  /-- Direct hit `w x = .inl t`. -/
  | base {x : S ⊕ L} {t : T} (h : w x = .inl t) : TracePath w x t
  /-- Internal feedback step `w x = .inr l` followed by a path from `.inr l` to `t`. -/
  | step {x : S ⊕ L} {l : L} {t : T} (h : w x = .inr l) (hp : TracePath w (.inr l) t) :
      TracePath w x t

/-- Determinism of `TracePath`. -/
theorem TracePath.det {S T L : Type*} {w : S ⊕ L → T ⊕ L} {x : S ⊕ L} {t₁ t₂ : T}
    (h₁ : TracePath w x t₁) (h₂ : TracePath w x t₂) : t₁ = t₂ := by
  induction h₁ with
  | base hw =>
    cases h₂ with
    | base hw₂ => exact Sum.inl.inj (hw.symm.trans hw₂)
    | step hw₂ _ => cases hw.symm.trans hw₂
  | step hw _ ih =>
    cases h₂ with
    | base hw₂ => cases hw.symm.trans hw₂
    | step hw₂ hp₂ =>
      obtain rfl := Sum.inr.inj (hw.symm.trans hw₂)
      exact ih hp₂

/-- Bounded-fuel evaluation `traceIter w n x = some t` implies `TracePath w x t`. -/
theorem tracePath_of_traceIter {S T L : Type*} (w : S ⊕ L → T ⊕ L) :
    ∀ {n : ℕ} {x : S ⊕ L} {t : T}, traceIter w n x = some t → TracePath w x t
  | 0, _, _, h => by simp at h
  | n + 1, x, t, h => by
    simp only [traceIter_succ] at h
    cases hx : w x with
    | inl t' =>
      rw [hx] at h
      cases h
      exact TracePath.base hx
    | inr l =>
      rw [hx] at h
      exact TracePath.step hx (tracePath_of_traceIter w h)

/-- Existence of a `TracePath w x t` implies `traceIter w n x = some t` for some `n`. -/
theorem exists_traceIter_of_tracePath {S T L : Type*} {w : S ⊕ L → T ⊕ L} {x : S ⊕ L} {t : T}
    (hp : TracePath w x t) : ∃ n : ℕ, traceIter w n x = some t := by
  induction hp with
  | base hw => exact ⟨1, by simp [hw]⟩
  | step hw _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, by simp [hw, hn]⟩

private lemma traceIter_none_orbit {S T L : Type*} (w : (S ⊕ L) ≃ (T ⊕ L)) :
    ∀ (n : ℕ) (x : S ⊕ L), traceIter w n x = none →
      ∃ seq : ℕ → S ⊕ L,
        seq 0 = x ∧
        ∀ i < n, ∃ l : L, w (seq i) = .inr l ∧ seq (i + 1) = .inr l
  | 0, x, _ => ⟨fun _ ↦ x, rfl, fun _ hi ↦ by omega⟩
  | n + 1, x, h => by
    simp only [traceIter_succ] at h
    cases hx : w x with
    | inl t => simp [hx] at h
    | inr l =>
      rw [hx] at h
      rcases traceIter_none_orbit w n (.inr l) h with ⟨seq', h0', hstep'⟩
      refine ⟨fun i ↦ match i with | 0 => x | k + 1 => seq' k, rfl, ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨l, hx, h0'⟩
      | succ k => exact hstep' k (Nat.succ_lt_succ_iff.mp hi)

private lemma orbit_step_back {S T L : Type*} (w : (S ⊕ L) ≃ (T ⊕ L))
    (seq : ℕ → S ⊕ L) (n : ℕ)
    (hstep : ∀ i < n, ∃ l : L, w (seq i) = .inr l ∧ seq (i + 1) = .inr l) :
    ∀ {i j : ℕ}, i < j → j ≤ n → seq i = seq j → seq 0 = seq (j - i)
  | 0, _, _, _, heq => by simpa using heq
  | i + 1, j, hij, hj, heq => by
    have hj0 : j ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hij)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    rcases hstep i (by omega) with ⟨li, hwi, hni⟩
    rcases hstep j' (by omega) with ⟨lj, hwj, hnj⟩
    have hli : li = lj := Sum.inr.inj (hni.symm.trans (heq.trans hnj))
    have hweq : w (seq i) = w (seq j') := by rw [hwi, hwj, hli]
    have hprev := w.injective hweq
    have hsub : j' + 1 - (i + 1) = j' - i := by omega
    rw [hsub]
    exact orbit_step_back w seq n hstep (by omega) (by omega) hprev

/-- Every external source `s : S` terminates along `w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)` in at most
`k + 1` steps. -/
theorem traceIter_inl_isSome {S T : Type*} {k : ℕ} (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (s : S) :
    (traceIter w (k + 1) (.inl s)).isSome = true := by
  cases hn : traceIter w (k + 1) (.inl s) with
  | some _ => rfl
  | none =>
    exfalso
    rcases traceIter_none_orbit w (k + 1) (.inl s) hn with ⟨seq, h0, hstep⟩
    let idx : Fin (k + 1) → Fin k := fun i ↦ (hstep i.1 i.2).choose
    have hidx : ∀ i : Fin (k + 1), seq (i.1 + 1) = .inr (idx i) :=
      fun i ↦ (hstep i.1 i.2).choose_spec.2
    have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt idx hcard with ⟨i, j, hijne, hijeq⟩
    have horb : ∀ a b : Fin (k + 1), a.1 < b.1 → idx a = idx b → False := by
      intro a b hab heq_ab
      have heq : seq (a.1 + 1) = seq (b.1 + 1) := by rw [hidx a, hidx b, heq_ab]
      have hback := orbit_step_back w seq (k + 1) hstep (by omega) (by omega) heq
      have hdiff : b.1 + 1 - (a.1 + 1) ≠ 0 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdiff
      rcases hstep d (by omega) with ⟨ld, _, hnd⟩
      rw [h0, hd, hnd] at hback
      cases hback
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · exact horb i j hij hijeq
    · exact hijne (Fin.ext hij)
    · exact horb j i hij hijeq.symm

private lemma tracePath_symm_aux {S T L : Type*} (w : (S ⊕ L) ≃ (T ⊕ L)) {s : S}
    {x : S ⊕ L} {t : T} (hp : TracePath w x t)
    (hback : ∀ l : L, x = .inr l → TracePath w.symm (.inr l) s)
    (hbase : ∀ s' : S, x = .inl s' → s' = s) :
    TracePath w.symm (.inl t) s := by
  induction hp with
  | @base x t hw =>
    cases x with
    | inl s' =>
      obtain rfl := hbase s' rfl
      exact TracePath.base (w.symm_apply_eq.mpr hw.symm)
    | inr l =>
      exact TracePath.step (w.symm_apply_eq.mpr hw.symm) (hback l rfl)
  | @step x l t hw _ ih =>
    refine ih (fun l' hl' ↦ ?_) (fun _ h ↦ by cases h)
    cases hl'
    cases x with
    | inl s' =>
      obtain rfl := hbase s' rfl
      exact TracePath.base (w.symm_apply_eq.mpr hw.symm)
    | inr l0 =>
      exact TracePath.step (w.symm_apply_eq.mpr hw.symm) (hback l0 rfl)

/-- Reversal of `TracePath` from `w` to `w.symm` on external endpoints. -/
theorem tracePath_symm_iff {S T L : Type*} (w : (S ⊕ L) ≃ (T ⊕ L)) {s : S} {t : T} :
    TracePath w (.inl s) t ↔ TracePath w.symm (.inl t) s :=
  ⟨fun hp ↦ tracePath_symm_aux w hp (fun _ h ↦ by cases h) (fun _ h ↦ (Sum.inl.inj h).symm),
   fun hp ↦ tracePath_symm_aux w.symm hp (fun _ h ↦ by cases h) (fun _ h ↦ (Sum.inl.inj h).symm)⟩

/-- Computable traced function `S → T` extracted from `w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)`. -/
@[expose] def traceFun {S T : Type*} {k : ℕ} (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (s : S) : T :=
  (traceIter w (k + 1) (.inl s)).get (traceIter_inl_isSome w s)

/-- Path characterization of `traceFun`. -/
theorem tracePath_traceFun {S T : Type*} {k : ℕ} (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (s : S) :
    TracePath w (.inl s) (traceFun w s) :=
  tracePath_of_traceIter w (Option.some_get (traceIter_inl_isSome w s)).symm

/-- Computable traced bijection `S ≃ T` extracted from `w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)`. -/
@[expose] def traceEquiv {S T : Type*} {k : ℕ} (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) : S ≃ T where
  toFun := traceFun w
  invFun := traceFun w.symm
  left_inv s := by
    have h1 : TracePath w (.inl s) (traceFun w s) := tracePath_traceFun w s
    have h2 : TracePath w.symm (.inl (traceFun w s)) s := (tracePath_symm_iff w).mp h1
    exact (tracePath_traceFun w.symm (traceFun w s)).det h2
  right_inv t := by
    have h1 : TracePath w.symm (.inl t) (traceFun w.symm t) := tracePath_traceFun w.symm t
    have h2 : TracePath w (.inl (traceFun w.symm t)) t := (tracePath_symm_iff w).mpr h1
    exact (tracePath_traceFun w (traceFun w.symm t)).det h2

/-- Characterization of `traceEquiv w s = t` via `TracePath`. -/
@[simp]
theorem traceEquiv_apply_eq_iff {S T : Type*} {k : ℕ} (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k))
    (s : S) (t : T) : traceEquiv w s = t ↔ TracePath w (.inl s) t :=
  ⟨fun h ↦ h ▸ tracePath_traceFun w s, fun hp ↦ (tracePath_traceFun w s).det hp⟩

/-- Symmetry of `traceEquiv` swaps `w` and `w.symm`. -/
@[simp]
theorem traceEquiv_symm_eq (S T : Type*) {k : ℕ} (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) :
    (traceEquiv w).symm = traceEquiv w.symm := rfl

/-- Relabeling invariance of `TracePath` under any equivalences `eS`, `eT`, `eL`. -/
theorem tracePath_congr {S₁ S₂ T₁ T₂ L₁ L₂ : Type*}
    (eS : S₁ ≃ S₂) (eT : T₁ ≃ T₂) (eL : L₁ ≃ L₂)
    (w₁ : S₁ ⊕ L₁ → T₁ ⊕ L₁) (w₂ : S₂ ⊕ L₂ → T₂ ⊕ L₂)
    (hcomm : ∀ x, eT.sumCongr eL (w₁ x) = w₂ (eS.sumCongr eL x)) :
    ∀ {x : S₁ ⊕ L₁} {t : T₁}, TracePath w₁ x t ↔ TracePath w₂ (eS.sumCongr eL x) (eT t) := by
  have hforw : ∀ {x : S₁ ⊕ L₁} {t : T₁}, TracePath w₁ x t →
      TracePath w₂ (eS.sumCongr eL x) (eT t) := by
    intro x t hp
    induction hp with
    | @base x t hw =>
      have hw2 : w₂ (eS.sumCongr eL x) = .inl (eT t) := by simpa [hw] using (hcomm x).symm
      exact TracePath.base hw2
    | @step x l t hw _ ih =>
      have hw2 : w₂ (eS.sumCongr eL x) = .inr (eL l) := by simpa [hw] using (hcomm x).symm
      exact TracePath.step hw2 (by simpa using ih)
  have hrev : ∀ {y : S₂ ⊕ L₂} {u : T₂}, TracePath w₂ y u →
      TracePath w₁ ((eS.sumCongr eL).symm y) (eT.symm u) := by
    intro y u hp
    induction hp with
    | @base y u hw =>
      have hcomm' := hcomm ((eS.sumCongr eL).symm y)
      rw [Equiv.apply_symm_apply, hw] at hcomm'
      have hw1 : w₁ ((eS.sumCongr eL).symm y) = .inl (eT.symm u) := by
        simpa using congrArg (eT.sumCongr eL).symm hcomm'
      exact TracePath.base hw1
    | @step y l u hw _ ih =>
      have hcomm' := hcomm ((eS.sumCongr eL).symm y)
      rw [Equiv.apply_symm_apply, hw] at hcomm'
      have hw1 : w₁ ((eS.sumCongr eL).symm y) = .inr (eL.symm l) := by
        simpa using congrArg (eT.sumCongr eL).symm hcomm'
      exact TracePath.step hw1 (by simpa using ih)
  intro x t
  exact ⟨hforw, fun h2 ↦ by simpa using hrev h2⟩

/-- Relabeling invariance of `traceEquiv` under `eS`, `eT`, `eL`. -/
theorem traceEquiv_congr {S₁ S₂ T₁ T₂ : Type*} {k₁ k₂ : ℕ}
    (eS : S₁ ≃ S₂) (eT : T₁ ≃ T₂) (eL : Fin k₁ ≃ Fin k₂)
    (w₁ : (S₁ ⊕ Fin k₁) ≃ (T₁ ⊕ Fin k₁))
    (w₂ : (S₂ ⊕ Fin k₂) ≃ (T₂ ⊕ Fin k₂))
    (hcomm : ∀ x, eT.sumCongr eL (w₁ x) = w₂ (eS.sumCongr eL x)) (s : S₁) :
    eT (traceEquiv w₁ s) = traceEquiv w₂ (eS s) := by
  have hp1 : TracePath w₁ (.inl s) (traceEquiv w₁ s) := tracePath_traceFun w₁ s
  have hp2 : TracePath w₂ (.inl (eS s)) (eT (traceEquiv w₁ s)) := by
    simpa using (tracePath_congr eS eT eL w₁ w₂ hcomm).mp hp1
  exact ((traceEquiv_apply_eq_iff w₂ (eS s) (eT (traceEquiv w₁ s))).mpr hp2).symm

end WireTracing

section PureCycles

/-- Returns `true` iff chasing `w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)` from internal wire `.inr l` for
`k + 1` steps remains strictly inside `Fin k` (never exiting to `T`). -/
@[expose] def inPureCycle {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (l : Fin k) : Bool :=
  (traceIter w (k + 1) (.inr l)).isNone

/-- Single forward internal step along `w` on `Fin k` (defaulting to `l` if `w (.inr l)` exits). -/
@[expose] def pureNext {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (l : Fin k) : Fin k :=
  match w (.inr l) with
  | .inl _ => l
  | .inr l' => l'

/-- Minimum `Fin k` index visited along the first `k` forward steps from `l` under `pureNext w`. -/
@[expose] def cycleMin {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (l : Fin k) : Fin k :=
  (List.range k).foldl (fun acc r ↦ min acc ((pureNext w)^[r] l)) l

/-- Exact count of closed pure internal `0`-node loops formed by `w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)`. -/
@[expose] def traceLoops {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) : ℕ :=
  (Finset.univ.filter fun l : Fin k ↦ inPureCycle w l && (l == cycleMin w l)).card

/-- Definitional expansion of `traceLoops`. -/
lemma traceLoops_def {S T : Type*} {k : ℕ} (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) :
    traceLoops w =
      (Finset.univ.filter fun l : Fin k ↦ inPureCycle w l && (l == cycleMin w l)).card := rfl

private lemma traceIter_none_pure_period {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l : Fin k}
    (hl : inPureCycle w l = true) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧
      (∀ r ≤ d, ∃ l' : Fin k, w (.inr ((pureNext w)^[r] l)) = .inr l' ∧
        (pureNext w)^[r + 1] l = l') ∧
      (pureNext w)^[d] l = l := by
  have hn : traceIter w (k + 1) (.inr l) = none := by
    simp only [inPureCycle, Option.isNone_iff_eq_none] at hl
    exact hl
  rcases traceIter_none_orbit w (k + 1) (.inr l) hn with ⟨seq, h0, hstep⟩
  have hseq_pure : ∀ r ≤ k + 1, ∃ lr : Fin k, seq r = .inr lr ∧ lr = (pureNext w)^[r] l := by
    intro r hr
    induction r with
    | zero => exact ⟨l, h0, rfl⟩
    | succ r' ih =>
      rcases ih (by omega) with ⟨lr', hsr', hlr'⟩
      rcases hstep r' (by omega) with ⟨l'', hw'', hs''⟩
      rw [hsr'] at hw''
      have hnext : pureNext w lr' = l'' := by simp [pureNext, hw'']
      refine ⟨l'', hs'', ?_⟩
      rw [Function.iterate_succ_apply', ← hlr', hnext]
  let idx : Fin (k + 1) → Fin k := fun i ↦ (hseq_pure i.1 (Nat.le_of_lt i.2)).choose
  have hidx : ∀ i : Fin (k + 1), seq i.1 = .inr (idx i) :=
    fun i ↦ (hseq_pure i.1 (Nat.le_of_lt i.2)).choose_spec.1
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt idx hcard with ⟨i, j, hijne, hijeq⟩
  have horb : ∀ a b : Fin (k + 1), a.1 < b.1 → idx a = idx b →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧
        (∀ r ≤ d, ∃ l' : Fin k, w (.inr ((pureNext w)^[r] l)) = .inr l' ∧
          (pureNext w)^[r + 1] l = l') ∧
        (pureNext w)^[d] l = l := by
    intro a b hab heq_ab
    have heq : seq a.1 = seq b.1 := by rw [hidx a, hidx b, heq_ab]
    have hback := orbit_step_back w seq (k + 1) hstep hab (Nat.le_of_lt b.2) heq
    refine ⟨b.1 - a.1, by omega, by omega, ?_, ?_⟩
    · intro r hr
      rcases hseq_pure r (by omega) with ⟨lr, hsr, hlr⟩
      rcases hstep r (by omega) with ⟨l', hw', _⟩
      rw [hsr] at hw'
      have hpn : pureNext w lr = l' := by simp [pureNext, hw']
      refine ⟨l', by simpa [← hlr] using hw', ?_⟩
      rw [Function.iterate_succ_apply', ← hlr, hpn]
    · rcases hseq_pure (b.1 - a.1) (by omega) with ⟨ld, hsd, hld⟩
      rw [h0, hsd] at hback
      exact ((Sum.inr.inj hback).trans hld).symm
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · exact horb i j hij hijeq
  · exact absurd (Fin.ext hij) hijne
  · exact horb j i hij hijeq.symm

private lemma not_tracePath_of_inPureCycle {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l : Fin k} (hl : inPureCycle w l = true) (t : T) :
    ¬ TracePath w (.inr l) t := by
  intro hp
  rcases traceIter_none_pure_period w hl with ⟨d, hd1, _, hstep, hper⟩
  have hin : ∀ r : ℕ, ∃ l' : Fin k, w (.inr ((pureNext w)^[r] l)) = .inr l' ∧
      (pureNext w)^[r + 1] l = l' := by
    intro r
    have hdiv : (pureNext w)^[r] l = (pureNext w)^[r % d] l := by
      have hmod : ∀ q : ℕ, (pureNext w)^[d * q + r % d] l = (pureNext w)^[r % d] l := by
        intro q
        induction q with
        | zero => simp
        | succ q' ih =>
          rw [Nat.mul_succ, Nat.add_right_comm, Function.iterate_add_apply,
            Function.iterate_add_apply, hper, ← Function.iterate_add_apply, ih]
      conv_lhs => rw [← Nat.div_add_mod r d]
      exact hmod (r / d)
    have hmodlt : r % d ≤ d := Nat.le_of_lt (Nat.mod_lt r hd1)
    rcases hstep (r % d) hmodlt with ⟨l', hw', hsucc'⟩
    refine ⟨l', ?_, ?_⟩
    · simpa [hdiv] using hw'
    · rw [Function.iterate_succ_apply', hdiv, ← Function.iterate_succ_apply' (pureNext w)]
      exact hsucc'
  have hno : ∀ {x : S ⊕ Fin k} {t₀ : T}, TracePath w x t₀ →
      ∀ r : ℕ, x ≠ .inr ((pureNext w)^[r] l) := by
    intro x t₀ hpx
    induction hpx with
    | @base x₀ _ hw =>
      intro r hxr
      rcases hin r with ⟨l', hwr, _⟩
      rw [hxr] at hw
      rw [hw] at hwr
      cases hwr
    | @step x₀ lx _ hw _ ih =>
      intro r hxr
      rcases hin r with ⟨l', hwr, hsucc⟩
      rw [hxr] at hw
      rw [hw] at hwr
      obtain rfl := Sum.inr.inj hwr
      exact ih (r + 1) (by rw [hsucc])
  exact hno hp 0 rfl

/-- Characterization of `inPureCycle w l = true` as having no exit path to any external target. -/
theorem inPureCycle_iff_not_tracePath {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (l : Fin k) :
    inPureCycle w l = true ↔ ∀ t : T, ¬ TracePath w (.inr l) t := by
  constructor
  · exact not_tracePath_of_inPureCycle w
  · intro hno
    simp only [inPureCycle, Option.isNone_iff_eq_none]
    cases h : traceIter w (k + 1) (.inr l) with
    | none => rfl
    | some t => exact absurd (tracePath_of_traceIter w h) (hno t)

/-- Stepping forward along `pureNext` preserves `inPureCycle` and matches `w (.inr l)`. -/
theorem inPureCycle_step {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l : Fin k} (hl : inPureCycle w l = true) :
    w (.inr l) = .inr (pureNext w l) ∧ inPureCycle w (pureNext w l) = true := by
  rcases traceIter_none_pure_period w hl with ⟨d, hd1, _, hstep, _⟩
  rcases hstep 0 (by omega) with ⟨l', hw', hsucc⟩
  simp only [Function.iterate_zero_apply] at hw' hsucc
  have hsucc' : pureNext w l = l' := by simpa using hsucc
  refine ⟨hw'.trans (congrArg Sum.inr hsucc'.symm), ?_⟩
  rw [inPureCycle_iff_not_tracePath] at hl ⊢
  intro t hp
  exact hl t (TracePath.step (hw'.trans (congrArg Sum.inr hsucc'.symm)) hp)

/-- Iterating `pureNext w` from an index in a pure cycle remains in a pure cycle. -/
theorem inPureCycle_iterate {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l : Fin k} (hl : inPureCycle w l = true) (r : ℕ) :
    inPureCycle w ((pureNext w)^[r] l) = true := by
  induction r with
  | zero => simpa using hl
  | succ r' ih =>
    rw [Function.iterate_succ_apply']
    exact (inPureCycle_step w ih).2

private lemma foldl_min_le_mem {α : Type*} [LinearOrder α] (f : ℕ → α) :
    ∀ (xs : List ℕ) (acc : α),
      (xs.foldl (fun a r ↦ min a (f r)) acc ≤ acc) ∧
      ∀ r ∈ xs, xs.foldl (fun a r ↦ min a (f r)) acc ≤ f r
  | [], acc => ⟨le_rfl, fun _ h ↦ by cases h⟩
  | x :: xs, acc => by
    rcases foldl_min_le_mem f xs (min acc (f x)) with ⟨hacc, hmem⟩
    simp only [List.foldl_cons]
    refine ⟨hacc.trans (min_le_left _ _), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hrx
    · exact hacc.trans (min_le_right _ _)
    · exact hmem r hrx

private lemma exists_eq_foldl_min {α : Type*} [LinearOrder α] (f : ℕ → α) :
    ∀ (xs : List ℕ) (acc : α),
      xs.foldl (fun a r ↦ min a (f r)) acc = acc ∨
      ∃ r ∈ xs, xs.foldl (fun a r ↦ min a (f r)) acc = f r
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    rcases exists_eq_foldl_min f xs (min acc (f x)) with h | ⟨r, hr, heq⟩
    · rw [h]
      rcases min_cases acc (f x) with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact Or.inl hm
      · exact Or.inr ⟨x, List.mem_cons_self, hm⟩
    · exact Or.inr ⟨r, List.mem_cons_of_mem x hr, heq⟩

private lemma cycleMin_le_iterate_lt {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (l : Fin k) {r : ℕ} (hr : r < k) :
    cycleMin w l ≤ (pureNext w)^[r] l :=
  (foldl_min_le_mem (fun r ↦ (pureNext w)^[r] l) (List.range k) l).2 r (List.mem_range.mpr hr)

/-- Along any pure cycle, `cycleMin w l` bounds every forward iterate `(pureNext w)^[r] l`. -/
theorem cycleMin_le_iterate {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l : Fin k} (hl : inPureCycle w l = true) (r : ℕ) :
    cycleMin w l ≤ (pureNext w)^[r] l := by
  rcases traceIter_none_pure_period w hl with ⟨d, hd1, hdk, _, hper⟩
  have hmod : (pureNext w)^[r] l = (pureNext w)^[r % d] l := by
    have hq : ∀ q : ℕ, (pureNext w)^[d * q + r % d] l = (pureNext w)^[r % d] l := by
      intro q
      induction q with
      | zero => simp
      | succ q' ih =>
        rw [Nat.mul_succ, Nat.add_right_comm, Function.iterate_add_apply,
          Function.iterate_add_apply, hper, ← Function.iterate_add_apply, ih]
    conv_lhs => rw [← Nat.div_add_mod r d]
    exact hq (r / d)
  rw [hmod]
  exact cycleMin_le_iterate_lt w l ((Nat.mod_lt r hd1).trans_le hdk)

/-- Every index `l : Fin k` reaches `cycleMin w l` in `< k` (or `0`) steps of `pureNext w`. -/
theorem exists_iterate_eq_cycleMin {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) (l : Fin k) :
    ∃ r : ℕ, (r < k ∨ r = 0) ∧ (pureNext w)^[r] l = cycleMin w l := by
  rcases exists_eq_foldl_min (fun r ↦ (pureNext w)^[r] l) (List.range k) l with h | ⟨r, hr, heq⟩
  · exact ⟨0, Or.inr rfl, h.symm⟩
  · exact ⟨r, Or.inl (List.mem_range.mp hr), heq.symm⟩

private lemma exists_back_iterate {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l : Fin k} (hl : inPureCycle w l = true) (m : ℕ) :
    ∃ n : ℕ, (pureNext w)^[n] ((pureNext w)^[m] l) = l := by
  rcases traceIter_none_pure_period w hl with ⟨d, hd1, _, _, hper⟩
  refine ⟨(m + 1) * d - m, ?_⟩
  have hsum : (m + 1) * d - m + m = (m + 1) * d := by
    have : m ≤ (m + 1) * d := Nat.le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right _ hd1)
    omega
  rw [← Function.iterate_add_apply, hsum]
  clear hsum
  induction (m + 1) with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]

private lemma exists_pos_iterate_cycleMin {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l₁ l₂ : Fin k}
    (hl₁ : inPureCycle w l₁ = true) (hreach : ∃ m : ℕ, (pureNext w)^[m] l₁ = l₂) :
    cycleMin w l₁ = cycleMin w l₂ := by
  rcases hreach with ⟨m, rfl⟩
  have hl₂ := inPureCycle_iterate w hl₁ m
  rcases exists_iterate_eq_cycleMin w ((pureNext w)^[m] l₁) with ⟨r₂, _, hr₂⟩
  rcases exists_iterate_eq_cycleMin w l₁ with ⟨r₁, _, hr₁⟩
  apply le_antisymm
  · rw [← hr₂, ← Function.iterate_add_apply]
    exact cycleMin_le_iterate w hl₁ (r₂ + m)
  · rcases exists_back_iterate w hl₁ m with ⟨n, hn⟩
    have htot : (pureNext w)^[r₁ + n] ((pureNext w)^[m] l₁) = cycleMin w l₁ := by
      rw [Function.iterate_add_apply, hn, hr₁]
    rw [← htot]
    exact cycleMin_le_iterate w hl₂ (r₁ + n)

/-- Two feedback indices in pure cycles have the same `cycleMin` iff one reaches the other. -/
theorem cycleMin_eq_iff_reach {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l₁ l₂ : Fin k}
    (hl₁ : inPureCycle w l₁ = true) (hl₂ : inPureCycle w l₂ = true) :
    cycleMin w l₁ = cycleMin w l₂ ↔ ∃ m : ℕ, (pureNext w)^[m] l₁ = l₂ := by
  constructor
  · intro heq
    rcases exists_iterate_eq_cycleMin w l₁ with ⟨r₁, _, hr₁⟩
    rcases exists_iterate_eq_cycleMin w l₂ with ⟨r₂, _, hr₂⟩
    rcases exists_back_iterate w hl₂ r₂ with ⟨n, hn⟩
    refine ⟨n + r₁, ?_⟩
    rw [Function.iterate_add_apply, hr₁, heq, ← hr₂, hn]
  · exact exists_pos_iterate_cycleMin w hl₁

/-- Idempotence and pure-cycle membership of `cycleMin w l`. -/
theorem cycleMin_idem {S T : Type*} {k : ℕ}
    (w : (S ⊕ Fin k) ≃ (T ⊕ Fin k)) {l : Fin k} (hl : inPureCycle w l = true) :
    inPureCycle w (cycleMin w l) = true ∧ cycleMin w l = cycleMin w (cycleMin w l) := by
  rcases exists_iterate_eq_cycleMin w l with ⟨r, _, hr⟩
  have hl' := inPureCycle_iterate w hl r
  rw [hr] at hl'
  exact ⟨hl', exists_pos_iterate_cycleMin w hl ⟨r, hr⟩⟩

/-- Relabeling invariance of `traceLoops` under `eS`, `eT`, `eL`. -/
theorem traceLoops_congr {S₁ S₂ T₁ T₂ : Type*} {k₁ k₂ : ℕ}
    (eS : S₁ ≃ S₂) (eT : T₁ ≃ T₂) (eL : Fin k₁ ≃ Fin k₂)
    (w₁ : (S₁ ⊕ Fin k₁) ≃ (T₁ ⊕ Fin k₁))
    (w₂ : (S₂ ⊕ Fin k₂) ≃ (T₂ ⊕ Fin k₂))
    (hcomm : ∀ x, eT.sumCongr eL (w₁ x) = w₂ (eS.sumCongr eL x)) :
    traceLoops w₁ = traceLoops w₂ := by
  have hpure : ∀ l₁ : Fin k₁, inPureCycle w₁ l₁ = inPureCycle w₂ (eL l₁) := by
    intro l₁
    rw [Bool.eq_iff_iff, inPureCycle_iff_not_tracePath, inPureCycle_iff_not_tracePath]
    constructor
    · intro h t₂ hp2
      have h1 := (tracePath_congr eS eT eL w₁ w₂ hcomm (x := .inr l₁) (t := eT.symm t₂)).mpr
      exact h (eT.symm t₂) (h1 (by simpa using hp2))
    · intro h t₁ hp1
      have h2 := (tracePath_congr eS eT eL w₁ w₂ hcomm (x := .inr l₁) (t := t₁)).mp hp1
      exact h (eT t₁) (by simpa using h2)
  have hnext : ∀ l₁ : Fin k₁, inPureCycle w₁ l₁ = true →
      eL (pureNext w₁ l₁) = pureNext w₂ (eL l₁) := by
    intro l₁ hl₁
    have h1 := (inPureCycle_step w₁ hl₁).1
    have hc := hcomm (.inr l₁)
    rw [h1] at hc
    have hl₂ : inPureCycle w₂ (eL l₁) = true := (hpure l₁).symm.trans hl₁
    have h2 := (inPureCycle_step w₂ hl₂).1
    have hres : Sum.inr (eL (pureNext w₁ l₁)) = (Sum.inr (pureNext w₂ (eL l₁)) : T₂ ⊕ Fin k₂) :=
      by simpa using hc.trans h2
    exact Sum.inr.inj hres
  have hiter : ∀ (l₁ : Fin k₁) (hl₁ : inPureCycle w₁ l₁ = true) (m : ℕ),
      eL ((pureNext w₁)^[m] l₁) = (pureNext w₂)^[m] (eL l₁) := by
    intro l₁ hl₁ m
    induction m with
    | zero => rfl
    | succ m' ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
        hnext _ (inPureCycle_iterate w₁ hl₁ m')]
  simp only [traceLoops]
  refine Finset.card_bij (fun l₁ _ ↦ cycleMin w₂ (eL l₁)) ?_ ?_ ?_
  · intro l₁ hl₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      at hl₁ ⊢
    exact cycleMin_idem w₂ ((hpure l₁).symm.trans hl₁.1)
  · intro a₁ ha₁ b₁ hb₁ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      at ha₁ hb₁
    have ha₂ : inPureCycle w₂ (eL a₁) = true := (hpure a₁).symm.trans ha₁.1
    have hb₂ : inPureCycle w₂ (eL b₁) = true := (hpure b₁).symm.trans hb₁.1
    rcases (cycleMin_eq_iff_reach w₂ ha₂ hb₂).mp hab with ⟨m, hm⟩
    rw [← hiter a₁ ha₁.1 m] at hm
    have heqm : (pureNext w₁)^[m] a₁ = b₁ := eL.injective hm
    have hcm := (cycleMin_eq_iff_reach w₁ ha₁.1 hb₁.1).mpr ⟨m, heqm⟩
    rw [← ha₁.2, ← hb₁.2] at hcm
    exact hcm
  · intro l₂ hl₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq] at hl₂
    have hl₁ : inPureCycle w₁ (eL.symm l₂) = true := by
      have hp := hpure (eL.symm l₂)
      simpa [hl₂.1] using hp
    refine ⟨cycleMin w₁ (eL.symm l₂), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      exact cycleMin_idem w₁ hl₁
    · rcases exists_iterate_eq_cycleMin w₁ (eL.symm l₂) with ⟨r', _, hr'⟩
      rcases exists_back_iterate w₁ hl₁ r' with ⟨n, hn⟩
      have hreach : ∃ m : ℕ, (pureNext w₂)^[m] (eL (cycleMin w₁ (eL.symm l₂))) = l₂ := by
        refine ⟨n, ?_⟩
        rw [← hiter _ (cycleMin_idem w₁ hl₁).1 n, ← hr', hn, Equiv.apply_symm_apply]
      have hl1' : inPureCycle w₂ (eL (cycleMin w₁ (eL.symm l₂))) = true :=
        (hpure _).symm.trans (cycleMin_idem w₁ hl₁).1
      rw [(cycleMin_eq_iff_reach w₂ hl1' hl₂.1).mpr hreach, ← hl₂.2]

end PureCycles

end

end Papers.arxiv_1309_6914
