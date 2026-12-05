module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Wan, "Simultaneous approximation for
   scheduling problems", arXiv:1304.4073, https://arxiv.org/abs/1304.4073. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1304_4073.Defs
public import Papers.arxiv_1304_4073.IdenticalNPBasic

import Papers.arxiv_1304_4073.IdenticalNPPairs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identical Machines: LPT Upper Bound `WAR(Pm(NP)) ≤ 3 / 2` and Main Section 2 Theorem

Formalizes the LPT analysis and Section 2 non-preemptive upper-bound theorem from Long Wan,
*"Simultaneous approximation for scheduling problems"* (`arXiv:1304.4073`, `main.tex:292-439`):

* `lptAssign`: recursive LPT schedule with `(load, count)` tie-breaking.
* `warPmNP_le_three_halves`: `WAR(Pm(NP)) ≤ 3 / 2` for every `m ≥ 1` (in particular `m ≥ 4`).
* `theorem_identical_np_upper_bound`: combined statement (`main.tex:292-295`) that
  `WAR(Pm(NP)) ≤ 3 / 2` for `m ≥ 4` and `WAR(P3(NP)) ≤ √5 - 1`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### LPT algorithm and `WAR(Pm(NP)) ≤ 3 / 2` (`main.tex:292-439`) -/

/-- Recursive LPT assignment for `n` jobs on `m > 0` identical machines, breaking ties among
minimum-load machines by minimum job count (so the first `min n m` jobs always go to distinct
machines). -/
noncomputable def lptAssign (m : ℕ) (hm : 0 < m) : ∀ {n : ℕ}, (Fin n → ℝ) → Fin n → Fin m
  | 0, _ => Fin.elim0
  | n + 1, p =>
      let prev := lptAssign m hm (Fin.init p)
      let prevLoad : Fin m → ℝ := fun i ↦
        ∑ j : Fin n with prev j = i, p j.castSucc
      let prevCard : Fin m → ℕ := fun i ↦
        (univ.filter fun j : Fin n ↦ prev j = i).card
      let key : Fin m → ℝ ×ₗ ℕ := fun i ↦ toLex (prevLoad i, prevCard i)
      let iStar : Fin m :=
        (exists_min_image univ key ⟨⟨0, hm⟩, mem_univ _⟩).choose
      Fin.snoc prev iStar

private theorem lptAssign_castSucc {m n : ℕ} (hm : 0 < m) (p : Fin (n + 1) → ℝ) (j : Fin n) :
    lptAssign m hm p j.castSucc = lptAssign m hm (Fin.init p) j := by
  simp [lptAssign]

private theorem lptAssign_prefix {m n : ℕ} (hm : 0 < m) (p : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ n) (j : Fin k) :
    lptAssign m hm p (Fin.castLE hk j) =
      lptAssign m hm (fun r : Fin k ↦ p (Fin.castLE hk r)) j := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact Fin.elim0 j
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hcast : Fin.castLE hk j = (Fin.castLE hkn j).castSucc := rfl
      rw [hcast, lptAssign_castSucc]
      exact ih (Fin.init p) hkn

/-- Load on machine `i` right before job `j` is assigned. -/
private def loadBefore {m n : ℕ} (p : Fin n → ℝ) (assign : Fin n → Fin m)
    (j : Fin n) (i : Fin m) : ℝ :=
  ∑ j' : Fin n with j'.val < j.val ∧ assign j' = i, p j'

/-- Number of jobs on machine `i` right before job `j` is assigned. -/
private def cardBefore {m n : ℕ} (assign : Fin n → Fin m) (j : Fin n) (i : Fin m) : ℕ :=
  (univ.filter fun j' : Fin n ↦ j'.val < j.val ∧ assign j' = i).card

private theorem lptAssign_greedy {m n : ℕ} (hm : 0 < m) (p : Fin n → ℝ)
    (j : Fin n) (i : Fin m) :
    toLex (loadBefore p (lptAssign m hm p) j (lptAssign m hm p j),
        cardBefore (lptAssign m hm p) j (lptAssign m hm p j)) ≤
      toLex (loadBefore p (lptAssign m hm p) j i, cardBefore (lptAssign m hm p) j i) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · have hload : ∀ x : Fin m,
          loadBefore p (lptAssign m hm p) (Fin.last n) x =
            ∑ r : Fin n with lptAssign m hm (Fin.init p) r = x, p r.castSucc := by
        intro x
        simp only [loadBefore]
        symm
        refine sum_nbij Fin.castSucc
          (fun r hr ↦ by
            simp only [mem_filter, mem_univ, true_and] at hr ⊢
            exact ⟨r.isLt, by rwa [lptAssign_castSucc]⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
          (fun j' hj' ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj'
            refine ⟨⟨j'.val, hj'.1⟩, ?_, Fin.ext rfl⟩
            simp only [mem_coe, mem_filter, mem_univ, true_and]
            have h1 := hj'.2
            rwa [show j' = (⟨j'.val, hj'.1⟩ : Fin n).castSucc from Fin.ext rfl,
              lptAssign_castSucc] at h1)
          (fun _ _ ↦ rfl)
      have hcard : ∀ x : Fin m,
          cardBefore (lptAssign m hm p) (Fin.last n) x =
            (univ.filter fun r : Fin n ↦ lptAssign m hm (Fin.init p) r = x).card := by
        intro x
        simp only [cardBefore]
        symm
        refine card_nbij Fin.castSucc
          (fun r hr ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hr ⊢
            exact ⟨r.isLt, by rwa [lptAssign_castSucc]⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
          (fun j' hj' ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj'
            refine ⟨⟨j'.val, hj'.1⟩, ?_, Fin.ext rfl⟩
            simp only [mem_coe, mem_filter, mem_univ, true_and]
            have h1 := hj'.2
            rwa [show j' = (⟨j'.val, hj'.1⟩ : Fin n).castSucc from Fin.ext rfl,
              lptAssign_castSucc] at h1)
      have hspec := (exists_min_image univ
        (fun x : Fin m ↦ toLex (∑ r : Fin n with lptAssign m hm (Fin.init p) r = x, p r.castSucc,
          (univ.filter fun r : Fin n ↦ lptAssign m hm (Fin.init p) r = x).card))
        ⟨⟨0, hm⟩, mem_univ _⟩).choose_spec.2 i (mem_univ i)
      have hlast : lptAssign m hm p (Fin.last n) =
          (exists_min_image univ
            (fun x : Fin m ↦ toLex
              (∑ r : Fin n with lptAssign m hm (Fin.init p) r = x, p r.castSucc,
              (univ.filter fun r : Fin n ↦ lptAssign m hm (Fin.init p) r = x).card))
            ⟨⟨0, hm⟩, mem_univ _⟩).choose := by
        simp [lptAssign]
      rw [hload, hload, hcard, hcard, hlast]
      exact hspec
    · have hload : ∀ x : Fin m,
          loadBefore p (lptAssign m hm p) r.castSucc x =
            loadBefore (Fin.init p) (lptAssign m hm (Fin.init p)) r x := by
        intro x
        simp only [loadBefore]
        symm
        refine sum_nbij Fin.castSucc
          (fun r' hr' ↦ by
            simp only [mem_filter, mem_univ, true_and] at hr' ⊢
            exact ⟨hr'.1, by rw [lptAssign_castSucc]; exact hr'.2⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
          (fun j' hj' ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj'
            have hlt : j'.val < n := lt_trans hj'.1 r.isLt
            refine ⟨⟨j'.val, hlt⟩, ?_, Fin.ext rfl⟩
            simp only [mem_coe, mem_filter, mem_univ, true_and]
            have h1 := hj'.2
            rw [show j' = (⟨j'.val, hlt⟩ : Fin n).castSucc from Fin.ext rfl,
              lptAssign_castSucc] at h1
            exact ⟨hj'.1, h1⟩)
          (fun _ _ ↦ rfl)
      have hcard : ∀ x : Fin m,
          cardBefore (lptAssign m hm p) r.castSucc x =
            cardBefore (lptAssign m hm (Fin.init p)) r x := by
        intro x
        simp only [cardBefore]
        symm
        refine card_nbij Fin.castSucc
          (fun r' hr' ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hr' ⊢
            exact ⟨hr'.1, by rw [lptAssign_castSucc]; exact hr'.2⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)
          (fun j' hj' ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj'
            have hlt : j'.val < n := lt_trans hj'.1 r.isLt
            refine ⟨⟨j'.val, hlt⟩, ?_, Fin.ext rfl⟩
            simp only [mem_coe, mem_filter, mem_univ, true_and]
            have h1 := hj'.2
            rw [show j' = (⟨j'.val, hlt⟩ : Fin n).castSucc from Fin.ext rfl,
              lptAssign_castSucc] at h1
            exact ⟨hj'.1, h1⟩)
      rw [hload, hload, hcard, hcard, lptAssign_castSucc]
      exact ih (Fin.init p) r

private theorem lptAssign_loadBefore_le {m n : ℕ} (hm : 0 < m) (p : Fin n → ℝ)
    (j : Fin n) (i : Fin m) :
    loadBefore p (lptAssign m hm p) j (lptAssign m hm p j) ≤
      loadBefore p (lptAssign m hm p) j i := by
  have h := lptAssign_greedy hm p j i
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

private theorem lptAssign_first_m_injective {m n : ℕ} (hm : 0 < m) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {j₁ j₂ : Fin n} (h1 : j₁.val < m) (h2 : j₂.val < m)
    (heq : lptAssign m hm p j₁ = lptAssign m hm p j₂) : j₁ = j₂ := by
  classical
  by_contra hne
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · exact this h2 h1 heq.symm (Ne.symm hne) (by omega)
  let used := (univ.filter fun r : Fin n ↦ r.val < j₂.val).image (lptAssign m hm p)
  have hused_card : used.card < m := by
    calc used.card ≤ (univ.filter fun r : Fin n ↦ r.val < j₂.val).card := card_image_le
      _ = j₂.val := by
          have hEq : (univ.filter fun r : Fin n ↦ r.val < j₂.val) =
              (Finset.range j₂.val).attach.image
                (fun y ↦ ⟨y.1, lt_trans (Finset.mem_range.mp y.2) j₂.isLt⟩) := by
            ext r
            simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
            constructor
            · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr hr⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
          rw [hEq, card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      _ < m := h2
  have hne_comp : (univ \ used).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_fin]
    omega
  rcases hne_comp with ⟨i₀, hi₀⟩
  simp only [mem_sdiff, mem_univ, true_and, used, mem_image, mem_filter, not_exists,
    not_and] at hi₀
  have hload0 : loadBefore p (lptAssign m hm p) j₂ i₀ = 0 := by
    refine sum_eq_zero fun r hr ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hr
    exact absurd hr.2 (hi₀ r hr.1)
  have hcard0 : cardBefore (lptAssign m hm p) j₂ i₀ = 0 := by
    rw [cardBefore, card_eq_zero, eq_empty_iff_forall_notMem]
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    exact absurd hr.2 (hi₀ r hr.1)
  have hload_ge : 0 ≤ loadBefore p (lptAssign m hm p) j₂ (lptAssign m hm p j₂) :=
    sum_nonneg fun r _ ↦ hp r
  have hcard_pos : 0 < cardBefore (lptAssign m hm p) j₂ (lptAssign m hm p j₂) := by
    rw [cardBefore, card_pos]
    exact ⟨j₁, mem_filter.mpr ⟨mem_univ j₁, hlt, heq⟩⟩
  have hgreedy := lptAssign_greedy hm p j₂ i₀
  rw [hload0, hcard0] at hgreedy
  simp only [Prod.Lex.toLex_le_toLex] at hgreedy
  rcases hgreedy with hlt' | ⟨_, hle'⟩
  · linarith
  · omega

/-- Multiset characterization of LPT on `m + r` jobs (`r ≤ m`) when no machine has `≥ 3` jobs:
the `m - r` one-job machines hold `p 0, ..., p (m - r - 1)` and the `r` two-job machines hold
`p (m - r) + p (m + r - 1), ..., p (m - 1) + p m`. -/
private theorem lpt_two_job_multiset {m : ℕ} (hm : 0 < m) :
    ∀ (r : ℕ) (hr : r ≤ m) (p : Fin (m + r) → ℝ) (_hp_anti : Antitone p)
      (_hp_nonneg : ∀ j, 0 ≤ p j),
      (∀ i : Fin m, (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm p j = i).card ≤ 2) →
      let T : NonPreemptiveSchedule m (m + r) := ⟨lptAssign m hm p⟩
      let S1 := univ.filter (fun i : Fin m ↦
        (univ.filter fun j : Fin (m + r) ↦ T.assign j = i).card = 1)
      let S2 := univ.filter (fun i : Fin m ↦
        (univ.filter fun j : Fin (m + r) ↦ T.assign j = i).card = 2)
      S1.val.map (T.load (fun _ j ↦ p j)) =
        (univ.filter fun i : Fin m ↦ i.val < m - r).val.map (fun i ↦ p ⟨i.val, by omega⟩) ∧
      S2.val.map (T.load (fun _ j ↦ p j)) =
        (univ.filter fun i : Fin m ↦ m - r ≤ i.val).val.map
          (fun i ↦ p ⟨i.val, by omega⟩ +
            if h : 2 * m - 1 - i.val < m + r then p ⟨2 * m - 1 - i.val, h⟩ else 0) ∧
      (∀ i : Fin m, 1 ≤ (univ.filter fun j : Fin (m + r) ↦ T.assign j = i).card) := by
  classical
  intro r
  induction r with
  | zero =>
    intro _ p _ hp_nonneg _
    let T : NonPreemptiveSchedule m (m + 0) := ⟨lptAssign m hm p⟩
    have hinj : Function.Injective T.assign := fun a b hab ↦
      lptAssign_first_m_injective hm hp_nonneg a.isLt b.isLt hab
    let e : Fin (m + 0) ≃ Fin m :=
      Equiv.ofBijective T.assign ((Fintype.bijective_iff_injective_and_card T.assign).mpr
        ⟨hinj, by simp⟩)
    have hcard1 : ∀ i : Fin m, (univ.filter fun j : Fin (m + 0) ↦ T.assign j = i).card = 1 := by
      intro i
      have hEq : (univ.filter fun j : Fin (m + 0) ↦ T.assign j = i) = {e.symm i} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h ↦ e.injective (h.trans (e.apply_symm_apply i).symm),
          fun h ↦ h ▸ e.apply_symm_apply i⟩
      rw [hEq, card_singleton]
    have hS1 : (univ.filter fun i : Fin m ↦
        (univ.filter fun j : Fin (m + 0) ↦ T.assign j = i).card = 1) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact hcard1 i
    have hS2 : (univ.filter fun i : Fin m ↦
        (univ.filter fun j : Fin (m + 0) ↦ T.assign j = i).card = 2) = ∅ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rw [hcard1 i]; omega
    have hload : ∀ i : Fin m, T.load (fun _ j ↦ p j) i = p (e.symm i) := by
      intro i
      rw [NonPreemptiveSchedule.load_eq_sum]
      have hEq : (univ.filter fun j : Fin (m + 0) ↦ T.assign j = i) = {e.symm i} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h ↦ e.injective (h.trans (e.apply_symm_apply i).symm),
          fun h ↦ h ▸ e.apply_symm_apply i⟩
      rw [hEq, sum_singleton]
    refine ⟨?_, ?_, fun i ↦ by rw [hcard1 i]⟩
    · rw [hS1]
      have hfull : (univ.filter fun i : Fin m ↦ i.val < m - 0) = univ := by
        ext i; simp
      rw [hfull]
      have h1 : univ.val.map (T.load (fun _ j ↦ p j)) =
          univ.val.map (fun i : Fin m ↦ p (e.symm i)) :=
        Multiset.map_congr rfl fun i _ ↦ hload i
      rw [h1]
      have hbij : (univ : Finset (Fin m)).val.map
          (fun i : Fin m ↦ (⟨(e.symm i).val, by omega⟩ : Fin m)) =
          (univ : Finset (Fin m)).val := by
        have hinj' : Function.Injective (fun i : Fin m ↦ (⟨(e.symm i).val, by omega⟩ : Fin m)) :=
          fun a b h ↦ e.symm.injective (Fin.ext (congrArg Fin.val h))
        let τ : Equiv.Perm (Fin m) :=
          Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj', rfl⟩)
        have h := congrArg Finset.val (Finset.map_univ_equiv τ)
        rw [Finset.map_val] at h
        exact h
      conv_rhs => rw [← hbij]
      rw [Multiset.map_map]
      rfl
    · rw [hS2]
      have hempty : (univ.filter fun i : Fin m ↦ m - 0 ≤ i.val) = ∅ := by
        ext i; simp
      rw [hempty]
      rfl
  | succ r ih =>
    intro hr p hp_anti hp_nonneg hcard2
    let pPrev : Fin (m + r) → ℝ := Fin.init p
    have hpPrev_anti : Antitone pPrev := fun _ _ hab ↦
      hp_anti (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hpPrev_nonneg : ∀ j, 0 ≤ pPrev j := fun j ↦ hp_nonneg j.castSucc
    let T : NonPreemptiveSchedule m (m + (r + 1)) := ⟨lptAssign m hm p⟩
    let Tprev : NonPreemptiveSchedule m (m + r) := ⟨lptAssign m hm pPrev⟩
    let lastJob : Fin (m + (r + 1)) := Fin.last (m + r)
    let iStar : Fin m := T.assign lastJob
    have hcard_rel : ∀ i : Fin m,
        (univ.filter fun j : Fin (m + (r + 1)) ↦ T.assign j = i).card =
        (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = i).card +
          if i = iStar then 1 else 0 := by
      intro i
      have hcast : ∀ j : Fin (m + r), T.assign j.castSucc = Tprev.assign j :=
        fun j ↦ lptAssign_castSucc hm p j
      let img := (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = i).image Fin.castSucc
      have hnotlast : lastJob ∉ img := by
        simp only [img, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro j _ hEq
        have := congrArg Fin.val hEq
        simp [lastJob] at this; omega
      by_cases hi : i = iStar
      · subst hi
        have hEq : (univ.filter fun j : Fin (m + (r + 1)) ↦ T.assign j = iStar) =
            insert lastJob img := by
          ext j
          refine Fin.lastCases ?_ (fun q ↦ ?_) j
          · simp [lastJob, iStar]
          · simp only [mem_filter, mem_univ, true_and, mem_insert, img, mem_image]
            constructor
            · intro hq; right; exact ⟨q, by rwa [← hcast q], rfl⟩
            · rintro (hEq | ⟨q', hq', hEq⟩)
              · exfalso; have := congrArg Fin.val hEq; simp [lastJob] at this; omega
              · have := Fin.castSucc_injective _ hEq; subst this; rwa [hcast]
        rw [hEq, card_insert_of_notMem hnotlast,
          card_image_of_injective _ (Fin.castSucc_injective _)]
        simp only [↓reduceIte]
      · have hEq : (univ.filter fun j : Fin (m + (r + 1)) ↦ T.assign j = i) = img := by
          ext j
          refine Fin.lastCases ?_ (fun q ↦ ?_) j
          · simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h ↦ absurd h.symm hi, fun h ↦ absurd h hnotlast⟩
          · simp only [mem_filter, mem_univ, true_and, img, mem_image]
            constructor
            · intro hq; exact ⟨q, by rwa [← hcast q], rfl⟩
            · rintro ⟨q', hq', hEq⟩
              have := Fin.castSucc_injective _ hEq; subst this; rwa [hcast]
        rw [hEq, card_image_of_injective _ (Fin.castSucc_injective _)]
        simp only [hi, ↓reduceIte, add_zero]
    have hload_rel : ∀ i : Fin m,
        T.load (fun _ j ↦ p j) i =
        Tprev.load (fun _ j ↦ pPrev j) i + if i = iStar then p lastJob else 0 := by
      intro i
      rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum]
      have hcast : ∀ j : Fin (m + r), T.assign j.castSucc = Tprev.assign j :=
        fun j ↦ lptAssign_castSucc hm p j
      let img := (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = i).image Fin.castSucc
      have hnotlast : lastJob ∉ img := by
        simp only [img, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro j _ hEq; have := congrArg Fin.val hEq; simp [lastJob] at this; omega
      by_cases hi : i = iStar
      · subst hi
        have hEq : (univ.filter fun j : Fin (m + (r + 1)) ↦ T.assign j = iStar) =
            insert lastJob img := by
          ext j
          refine Fin.lastCases ?_ (fun q ↦ ?_) j
          · simp [lastJob, iStar]
          · simp only [mem_filter, mem_univ, true_and, mem_insert, img, mem_image]
            constructor
            · intro hq; right; exact ⟨q, by rwa [← hcast q], rfl⟩
            · rintro (hEq | ⟨q', hq', hEq⟩)
              · exfalso; have := congrArg Fin.val hEq; simp [lastJob] at this; omega
              · have := Fin.castSucc_injective _ hEq; subst this; rwa [hcast]
        have himg_sum : ∑ x ∈ img, p x =
            ∑ j : Fin (m + r) with Tprev.assign j = iStar, pPrev j := by
          dsimp only [img]
          exact sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        rw [hEq, sum_insert hnotlast]
        exact (congrArg (p lastJob + ·) himg_sum).trans (by simp [add_comm])
      · have hEq : (univ.filter fun j : Fin (m + (r + 1)) ↦ T.assign j = i) = img := by
          ext j
          refine Fin.lastCases ?_ (fun q ↦ ?_) j
          · simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h ↦ absurd h.symm hi, fun h ↦ absurd h hnotlast⟩
          · simp only [mem_filter, mem_univ, true_and, img, mem_image]
            constructor
            · intro hq; exact ⟨q, by rwa [← hcast q], rfl⟩
            · rintro ⟨q', hq', hEq⟩
              have := Fin.castSucc_injective _ hEq; subst this; rwa [hcast]
        have himg_sum : ∑ x ∈ img, p x =
            ∑ j : Fin (m + r) with Tprev.assign j = i, pPrev j := by
          dsimp only [img]
          exact sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
        rw [hEq]
        exact himg_sum.trans (by simp [hi])
    have hcardPrev2 : ∀ i : Fin m,
        (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = i).card ≤ 2 := fun i ↦ by
      have h1 := hcard2 i
      rw [hcard_rel i] at h1
      omega
    rcases ih (by omega) pPrev hpPrev_anti hpPrev_nonneg hcardPrev2 with
      ⟨ihS1, ihS2, ihGe1⟩
    let S1prev := univ.filter fun i : Fin m ↦
      (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = i).card = 1
    let S2prev := univ.filter fun i : Fin m ↦
      (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = i).card = 2
    have hiStar_S1 : iStar ∈ S1prev := by
      simp only [S1prev, mem_filter, mem_univ, true_and]
      have h1 := hcard2 iStar
      rw [hcard_rel iStar] at h1
      simp only [↓reduceIte] at h1
      have h2 : 1 ≤ (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = iStar).card := ihGe1 iStar
      omega
    let targetIdx : Fin m := ⟨m - (r + 1), by omega⟩
    have hiStar_load_eq : Tprev.load (fun _ j ↦ pPrev j) iStar = p ⟨m - (r + 1), by omega⟩ := by
      have hmem1 : Tprev.load (fun _ j ↦ pPrev j) iStar ∈
          (univ.filter fun i : Fin m ↦ i.val < m - r).val.map
            (fun i ↦ pPrev ⟨i.val, by omega⟩) := by
        rw [← ihS1]
        exact Multiset.mem_map_of_mem _ hiStar_S1
      rcases Multiset.mem_map.mp hmem1 with ⟨i1, hi1, hi1_eq⟩
      have hi1_lt : i1.val < m - r := (mem_filter.mp (Finset.mem_val.mp hi1)).2
      have hge : p ⟨m - (r + 1), by omega⟩ ≤ Tprev.load (fun _ j ↦ pPrev j) iStar := by
        rw [← hi1_eq]
        exact hp_anti (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
      have hmem2 : p ⟨m - (r + 1), by omega⟩ ∈ S1prev.val.map (Tprev.load (fun _ j ↦ pPrev j)) := by
        rw [ihS1]
        refine Multiset.mem_map.mpr ⟨targetIdx, ?_, rfl⟩
        simp [targetIdx]; omega
      rcases Multiset.mem_map.mp hmem2 with ⟨i2, _, hi2_eq⟩
      have hgreedy := lptAssign_loadBefore_le hm p lastJob i2
      have hlb_eq : ∀ x : Fin m, loadBefore p (lptAssign m hm p) lastJob x =
          Tprev.load (fun _ j ↦ pPrev j) x := by
        intro x
        rw [NonPreemptiveSchedule.load_eq_sum]
        simp only [loadBefore]
        symm
        refine sum_nbij Fin.castSucc
          (fun j hj ↦ by
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact ⟨j.isLt, by rwa [lptAssign_castSucc]⟩)
          (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
          (fun j' hj' ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and, lastJob] at hj'
            refine ⟨⟨j'.val, hj'.1⟩, ?_, Fin.ext rfl⟩
            simp only [mem_coe, mem_filter, mem_univ, true_and]
            have h1 := hj'.2
            rwa [show j' = (⟨j'.val, hj'.1⟩ : Fin (m + r)).castSucc from Fin.ext rfl,
              lptAssign_castSucc] at h1)
          (fun _ _ ↦ rfl)
      rw [hlb_eq iStar, hlb_eq i2, hi2_eq] at hgreedy
      exact le_antisymm hgreedy hge
    let S1 := univ.filter fun i : Fin m ↦
      (univ.filter fun j : Fin (m + (r + 1)) ↦ T.assign j = i).card = 1
    let S2 := univ.filter fun i : Fin m ↦
      (univ.filter fun j : Fin (m + (r + 1)) ↦ T.assign j = i).card = 2
    have hS1_eq : S1 = S1prev.erase iStar := by
      ext i
      simp only [S1, S1prev, mem_filter, mem_univ, true_and, mem_erase, hcard_rel i]
      split_ifs with hi
      · subst hi
        have h1 : (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = iStar).card = 1 :=
          (mem_filter.mp hiStar_S1).2
        constructor <;> intro h <;> omega
      · exact ⟨fun h ↦ ⟨hi, by omega⟩, fun h ↦ by omega⟩
    have hS2_eq : S2 = insert iStar S2prev := by
      ext i
      simp only [S2, S2prev, mem_filter, mem_univ, true_and, mem_insert, hcard_rel i]
      split_ifs with hi
      · subst hi
        have h1 : (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = iStar).card = 1 :=
          (mem_filter.mp hiStar_S1).2
        simp [h1]
      · refine ⟨fun h ↦ Or.inr (by omega), fun h ↦ ?_⟩
        rcases h with rfl | h
        · exact absurd rfl hi
        · omega
    have hiStar_not_S2 : iStar ∉ S2prev := by
      intro hmem
      have h1 := (mem_filter.mp hiStar_S1).2
      have h2 := (mem_filter.mp hmem).2
      omega
    have hT_on_prev : ∀ i : Fin m, i ≠ iStar →
        T.load (fun _ j ↦ p j) i = Tprev.load (fun _ j ↦ pPrev j) i := fun i hi ↦ by
      rw [hload_rel i]
      simp only [hi, ↓reduceIte, add_zero]
    refine ⟨?_, ?_, fun i ↦ by
      rw [hcard_rel i]
      have h : 1 ≤ (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = i).card := ihGe1 i
      omega⟩
    · have h1 : S1.val.map (T.load (fun _ j ↦ p j)) =
          (S1prev.erase iStar).val.map (Tprev.load (fun _ j ↦ pPrev j)) := by
        rw [hS1_eq]
        exact Multiset.map_congr rfl fun i hi ↦
          hT_on_prev i (mem_erase.mp (Finset.mem_val.mp hi)).1
      rw [h1]
      have hcons1 : Tprev.load (fun _ j ↦ pPrev j) iStar ::ₘ
          (S1prev.erase iStar).val.map (Tprev.load (fun _ j ↦ pPrev j)) =
          S1prev.val.map (Tprev.load (fun _ j ↦ pPrev j)) := by
        rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase hiStar_S1]
      have hcons2 : (univ.filter fun i : Fin m ↦ i.val < m - r) =
          insert targetIdx (univ.filter fun i : Fin m ↦ i.val < m - (r + 1)) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, targetIdx]; omega
      have hnotmem_t : targetIdx ∉ univ.filter (fun i : Fin m ↦ i.val < m - (r + 1)) := by
        simp [targetIdx]
      have hcons3 : p ⟨m - (r + 1), by omega⟩ ::ₘ
          (univ.filter fun i : Fin m ↦ i.val < m - (r + 1)).val.map
            (fun i ↦ p ⟨i.val, by omega⟩) =
          (univ.filter fun i : Fin m ↦ i.val < m - r).val.map
            (fun i ↦ pPrev ⟨i.val, by omega⟩) := by
        rw [hcons2, Finset.insert_val_of_notMem hnotmem_t, Multiset.map_cons]
        rfl
      have heq_cons : p ⟨m - (r + 1), by omega⟩ ::ₘ
          (S1prev.erase iStar).val.map (Tprev.load (fun _ j ↦ pPrev j)) =
          p ⟨m - (r + 1), by omega⟩ ::ₘ
          (univ.filter fun i : Fin m ↦ i.val < m - (r + 1)).val.map
            (fun i ↦ p ⟨i.val, by omega⟩) := by
        rw [← hiStar_load_eq, hcons1, ihS1, ← hcons3, hiStar_load_eq]
      exact Multiset.cons_inj_right _ |>.mp heq_cons
    · change S2.val.map (T.load (fun _ j ↦ p j)) = _
      rw [hS2_eq, Finset.insert_val_of_notMem hiStar_not_S2, Multiset.map_cons]
      have h1 : S2prev.val.map (T.load (fun _ j ↦ p j)) =
          S2prev.val.map (Tprev.load (fun _ j ↦ pPrev j)) :=
        Multiset.map_congr rfl fun i hi ↦
          hT_on_prev i (fun h ↦ hiStar_not_S2 (h ▸ hi))
      rw [h1, ihS2, hload_rel iStar, hiStar_load_eq]
      simp only [↓reduceIte]
      have hcons : (univ.filter fun i : Fin m ↦ m - (r + 1) ≤ i.val) =
          insert targetIdx (univ.filter fun i : Fin m ↦ m - r ≤ i.val) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, targetIdx]; omega
      have hnotmem_t : targetIdx ∉ univ.filter (fun i : Fin m ↦ m - r ≤ i.val) := by
        simp [targetIdx]; omega
      rw [hcons, Finset.insert_val_of_notMem hnotmem_t, Multiset.map_cons]
      congr 1
      · have ht_lt : 2 * m - 1 - targetIdx.val < m + (r + 1) := by dsimp only [targetIdx]; omega
        simp only [ht_lt, ↓reduceDIte]
        congr 1
        congr 1; ext; simp [lastJob, targetIdx]; omega
      · refine Multiset.map_congr rfl fun i hi ↦ ?_
        have hige : m - r ≤ i.val := (mem_filter.mp (Finset.mem_val.mp hi)).2
        have h1 : 2 * m - 1 - i.val < m + r := by omega
        have h2 : 2 * m - 1 - i.val < m + (r + 1) := by omega
        simp only [h1, h2, ↓reduceDIte]
        rfl

/-- Key claim (`main.tex:322-401`): for LPT on `k` jobs (`k ≤ 2m`) where no machine has `≥ 3` jobs
and (when `k > m`) `p (2m - k) < 2 * p (k - 1)`, the LPT schedule `T` satisfies `L(T) ⪯_s L(R)`
for every non-preemptive schedule `R`. -/
private theorem lpt_prefix_optimal {m k : ℕ} (hm : 0 < m) {p : Fin k → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ j, 0 ≤ p j)
    (hcard2 : ∀ i : Fin m, (univ.filter fun j : Fin k ↦ lptAssign m hm p j = i).card ≤ 2)
    (hgap : (hmk : m < k) → (hk2m : k ≤ 2 * m) →
      p ⟨2 * m - k, by omega⟩ < 2 * p ⟨k - 1, by omega⟩)
    (R : NonPreemptiveSchedule m k) :
    prefixSumLe ((NonPreemptiveSchedule.mk (lptAssign m hm p)).load (fun _ j ↦ p j))
      (R.load (fun _ j ↦ p j)) := by
  classical
  let T : NonPreemptiveSchedule m k := ⟨lptAssign m hm p⟩
  by_cases hkm : k ≤ m
  · refine prefixSumLe_of_distinct_machines hp_nonneg fun a b hab ↦
      lptAssign_first_m_injective hm hp_nonneg (lt_of_lt_of_le a.isLt hkm)
        (lt_of_lt_of_le b.isLt hkm) hab
  · have hmk : m < k := by omega
    have hk2m : k ≤ 2 * m := by
      have hsum : ∑ i : Fin m, (univ.filter fun j : Fin k ↦ T.assign j = i).card = k := by
        simpa using Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
          (t := (univ : Finset (Fin m))) (f := T.assign) (fun _ _ ↦ mem_univ _) |>.symm
      have hle : ∑ i : Fin m, (univ.filter fun j : Fin k ↦ T.assign j = i).card ≤ 2 * m := by
        calc ∑ i : Fin m, (univ.filter fun j : Fin k ↦ T.assign j = i).card
            ≤ ∑ _i : Fin m, 2 := sum_le_sum fun i _ ↦ hcard2 i
          _ = 2 * m := by rw [sum_const, card_fin, smul_eq_mul, mul_comm]
      omega
    rcases exists_card_le_two_prefixSumLe hp_anti hp_nonneg hmk hk2m (hgap hmk hk2m) R with
      ⟨R₁, hR1_card, hR1_le⟩
    rcases exists_separated_prefixSumLe hp_anti hp_nonneg hmk R₁ hR1_card with
      ⟨R₂, hR2_card, hR2_sep, hR2_le⟩
    have hpair_le : prefixSumLe (lptPairVec m k p hmk hk2m) (R₂.load (fun _ j ↦ p j)) :=
      lptPairVec_prefixSumLe_of_separated hp_anti hp_nonneg hmk hk2m R₂ hR2_card hR2_sep
    let r := k - m
    have hkr : m + r = k := by omega
    let eK : Fin (m + r) ≃ Fin k := Fin.castOrderIso hkr |>.toEquiv
    let p' : Fin (m + r) → ℝ := p ∘ eK
    have hp'_anti : Antitone p' := fun a b hab ↦
      hp_anti (Fin.castOrderIso hkr |>.monotone hab)
    have hp'_nonneg : ∀ j, 0 ≤ p' j := fun j ↦ hp_nonneg (eK j)
    have hassign_cast : ∀ j : Fin (m + r), lptAssign m hm p' j = lptAssign m hm p (eK j) := by
      intro j
      have h1 := lptAssign_prefix hm p (le_of_eq hkr) j
      have hp'_eq : (fun x : Fin (m + r) ↦ p (Fin.castLE (le_of_eq hkr) x)) = p' := by
        ext x; rfl
      rw [hp'_eq] at h1
      exact h1.symm
    have hcard2' : ∀ i : Fin m,
        (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm p' j = i).card ≤ 2 := by
      intro i
      have heq : (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm p' j = i).card =
          (univ.filter fun j : Fin k ↦ lptAssign m hm p j = i).card :=
        card_nbij eK
          (fun j hj ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
            rwa [← hassign_cast])
          (fun _ _ _ _ h ↦ eK.injective h)
          (fun j hj ↦ ⟨eK.symm j, by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
            rw [hassign_cast, eK.apply_symm_apply]; exact hj, by simp⟩)
      rw [heq]; exact hcard2 i
    rcases lpt_two_job_multiset hm r (by omega) p' hp'_anti hp'_nonneg hcard2' with
      ⟨hS1, hS2, hGe1⟩
    have hTload_eq : (NonPreemptiveSchedule.mk (lptAssign m hm p')).load (fun _ j ↦ p' j) =
        T.load (fun _ j ↦ p j) := by
      ext i
      rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum]
      refine sum_nbij eK
        (fun j hj ↦ by
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          dsimp only [T]
          rwa [← hassign_cast])
        (fun _ _ _ _ h ↦ eK.injective h)
        (fun j hj ↦ ⟨eK.symm j, by
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
          rw [hassign_cast, eK.apply_symm_apply]; exact hj, by simp⟩)
        (fun _ _ ↦ rfl)
    have hmap_eq : univ.val.map (T.load (fun _ j ↦ p j)) =
        univ.val.map (lptPairVec m k p hmk hk2m) := by
      let S1 := univ.filter fun i : Fin m ↦
        (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm p' j = i).card = 1
      let S2 := univ.filter fun i : Fin m ↦
        (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm p' j = i).card = 2
      have hdisj : Disjoint S1 S2 := by
        rw [disjoint_left]; intro i h1 h2; simp [S1, S2] at h1 h2; omega
      have hunion : S1 ∪ S2 = univ := by
        ext i
        simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
        have h1 : 1 ≤ (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm p' j = i).card := hGe1 i
        have h2 := hcard2' i; omega
      have hdisj_i : Disjoint (univ.filter fun i : Fin m ↦ i.val < m - r)
          (univ.filter fun i : Fin m ↦ m - r ≤ i.val) := by
        rw [disjoint_left]; intro i h1 h2; simp at h1 h2; omega
      have hunion_i : (univ.filter fun i : Fin m ↦ i.val < m - r) ∪
          (univ.filter fun i : Fin m ↦ m - r ≤ i.val) = univ := by
        ext i; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      have hunion_val : (univ : Finset (Fin m)).val = S1.val + S2.val :=
        (congrArg Finset.val hunion).symm.trans (by
          rw [← Finset.disjUnion_eq_union S1 S2 hdisj, Finset.disjUnion_val])
      have hunion_i_val : (univ : Finset (Fin m)).val =
          (univ.filter fun i : Fin m ↦ i.val < m - r).val +
          (univ.filter fun i : Fin m ↦ m - r ≤ i.val).val :=
        (congrArg Finset.val hunion_i).symm.trans (by
          rw [← Finset.disjUnion_eq_union _ _ hdisj_i, Finset.disjUnion_val])
      conv_lhs => rw [← hTload_eq, hunion_val, Multiset.map_add, hS1, hS2]
      conv_rhs => rw [hunion_i_val, Multiset.map_add]
      congr 1
      · refine Multiset.map_congr rfl fun i hi ↦ ?_
        have hilt : i.val < m - r := (mem_filter.mp (Finset.mem_val.mp hi)).2
        have hnot : ¬ 2 * m - k ≤ i.val := by omega
        rw [lptPairVec_apply]
        simp only [p', Function.comp_apply, eK, hnot, ↓reduceDIte, add_zero]
        rfl
      · refine Multiset.map_congr rfl fun i hi ↦ ?_
        have hige : m - r ≤ i.val := (mem_filter.mp (Finset.mem_val.mp hi)).2
        have hlt : 2 * m - 1 - i.val < m + r := by omega
        have hle : 2 * m - k ≤ i.val := by omega
        rw [lptPairVec_apply]
        simp only [p', Function.comp_apply, eK, hlt, hle, ↓reduceDIte]
        rfl
    have hT_eq_pair : prefixSumLe (T.load (fun _ j ↦ p j)) (lptPairVec m k p hmk hk2m) := by
      intro q
      rw [sortDescVec_eq_of_map_eq hmap_eq]
    exact prefixSumLe_trans hT_eq_pair
      (prefixSumLe_trans hpair_le (prefixSumLe_trans hR2_le hR1_le))

/-- **Theorem (Part 1)** (`main.tex:292-439`): For every `m ≥ 1` (in particular `m ≥ 4`),
`WAR(Pm(NP)) ≤ 3 / 2`. -/
theorem warPmNP_le_three_halves {m : ℕ} (hm : 0 < m) :
    warPmNP m ≤ ENNReal.ofReal ((3 : ℝ) / 2) := by
  classical
  rw [warPmNP_eq_iSup]
  refine iSup_le fun I ↦ ?_
  let σJ := Tuple.sortDesc I.p
  let p' : Fin I.n → ℝ := sortDescVec I.p
  have hp'_anti : Antitone p' := antitone_sortDescVec I.p
  have hp'_nonneg : ∀ j, 0 ≤ p' j := sortDescVec_nonneg I.p_nonneg
  let Sraw : NonPreemptiveSchedule m I.n := ⟨lptAssign m hm p'⟩
  let σM := Tuple.sortDesc (Sraw.load (fun _ j ↦ p' j))
  let assignSorted : Fin I.n → Fin m := fun j ↦ σM.symm (Sraw.assign j)
  let Ssorted : NonPreemptiveSchedule m I.n := ⟨assignSorted⟩
  have hSsorted_load :
      Ssorted.load (fun _ j ↦ p' j) = sortDescVec (Sraw.load (fun _ j ↦ p' j)) := by
    ext i
    rw [NonPreemptiveSchedule.load_eq_sum, sortDescVec_apply, NonPreemptiveSchedule.load_eq_sum]
    refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext j; simp [Ssorted, assignSorted, σM, Equiv.symm_apply_eq]
  have hSsorted_anti : Antitone (Ssorted.load (fun _ j ↦ p' j)) :=
    hSsorted_load ▸ antitone_sortDescVec _
  let Sorig : NonPreemptiveSchedule m I.n := ⟨fun j ↦ assignSorted (σJ.symm j)⟩
  have hSorig_load : Sorig.load I.toUnrelated.p = Ssorted.load (fun _ j ↦ p' j) := by
    ext i
    change Sorig.load (fun _ j ↦ I.p j) i = Ssorted.load (fun _ j ↦ p' j) i
    rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum]
    simp only [Sorig, Ssorted]
    symm
    refine sum_nbij σJ
      (fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        simpa using hj)
      (fun _ _ _ _ h ↦ σJ.injective h)
      (fun j hj ↦ ⟨σJ.symm j, by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
        exact hj, by simp⟩)
      (fun j _ ↦ sortDescVec_apply I.p j)
  refine (bestPrefixRatio_le_of_mem (mem_loadSetNP_iff.mpr ⟨Sorig, rfl⟩)).trans ?_
  refine prefixRatio_le_ofReal (by norm_num) fun Y hY ↦ ?_
  rcases mem_loadSetNP_iff.mp hY with ⟨Rorig, rfl⟩
  let Rorig' : NonPreemptiveSchedule m I.n := Rorig
  let Rbar : NonPreemptiveSchedule m I.n := ⟨fun j ↦ Rorig'.assign (σJ j)⟩
  have hRbar_load : Rbar.load (fun _ j ↦ p' j) = Rorig.load I.toUnrelated.p := by
    ext i
    change Rbar.load (fun _ j ↦ p' j) i = Rorig'.load (fun _ j ↦ I.p j) i
    rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum]
    simp only [Rbar]
    refine sum_nbij σJ
      (fun j hj ↦ by
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact hj)
      (fun _ _ _ _ h ↦ σJ.injective h)
      (fun j hj ↦ ⟨σJ.symm j, by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
        simpa using hj, by simp⟩)
      (fun j _ ↦ sortDescVec_apply I.p j)
  rw [hSorig_load, ← hRbar_load, prefixSumLe_smul_right_iff (by norm_num)]
  let BadMachine : Fin m → Prop := fun i ↦
    3 ≤ (univ.filter fun j : Fin I.n ↦ assignSorted j = i).card ∨
      ((univ.filter fun j : Fin I.n ↦ assignSorted j = i).card = 2 ∧
        ∃ j₁ j₂ : Fin I.n, j₁.val < j₂.val ∧ assignSorted j₁ = i ∧ assignSorted j₂ = i ∧
          2 * p' j₂ ≤ p' j₁)
  let badSet : Finset (Fin m) := univ.filter BadMachine
  let i₀ : ℕ := if hne : badSet.Nonempty then (badSet.min' hne).val else m
  have hi₀_le : i₀ ≤ m := by
    dsimp only [i₀]; split_ifs with hne
    · exact le_of_lt (badSet.min' hne).isLt
    · exact le_rfl
  have hgood : ∀ i : Fin m, i.val < i₀ → ¬ BadMachine i := by
    intro i hi hbad
    have hmem : i ∈ badSet := mem_filter.mpr ⟨mem_univ i, hbad⟩
    have hne : badSet.Nonempty := ⟨i, hmem⟩
    dsimp only [i₀] at hi
    simp only [hne, ↓reduceDIte] at hi
    have hle := Fin.le_def.mp (min'_le badSet i hmem)
    omega
  -- Step A: For all `q ≤ i₀`, `prefixSum q Ssorted.load ≤ prefixSum q (sortDescVec Rbar.load)`
  have hprefix_le_i0 : ∀ q : ℕ, q ≤ i₀ →
      TauCeti.prefixSum q (Ssorted.load (fun _ j ↦ p' j)) ≤
        TauCeti.prefixSum q (sortDescVec (Rbar.load (fun _ j ↦ p' j))) := by
    intro q hq
    let topJobs : Finset (Fin I.n) := univ.filter (fun j : Fin I.n ↦ (assignSorted j).val < i₀)
    by_cases htop : topJobs.Nonempty
    · let jLast : Fin I.n := topJobs.max' htop
      let k : ℕ := jLast.val + 1
      have hkn : k ≤ I.n := jLast.isLt
      let pK : Fin k → ℝ := fun j ↦ p' (Fin.castLE hkn j)
      have hpK_anti : Antitone pK := fun a b hab ↦
        hp'_anti (Fin.le_def.mpr (Fin.le_def.mp hab))
      have hpK_nonneg : ∀ j, 0 ≤ pK j := fun j ↦ hp'_nonneg _
      let T : NonPreemptiveSchedule m k := ⟨lptAssign m hm pK⟩
      let Tbar : NonPreemptiveSchedule m k := ⟨fun j ↦ Rbar.assign (Fin.castLE hkn j)⟩
      have hT_eq_S : ∀ i : Fin m, i.val < i₀ →
          Ssorted.load (fun _ j ↦ p' j) i = T.load (fun _ j ↦ pK j) (σM i) := by
        intro i hi
        rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum]
        simp only [Ssorted, T, pK]
        symm
        refine sum_nbij (Fin.castLE hkn)
          (fun j hj ↦ by
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            have h1 := lptAssign_prefix hm p' hkn j
            have h2 : Sraw.assign (Fin.castLE hkn j) = σM i := h1.trans hj
            simp only [assignSorted, h2, Equiv.symm_apply_apply])
          (fun _ _ _ _ h ↦ Fin.castLE_injective hkn h)
          (fun j hj ↦ by
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
            have hj_top : j ∈ topJobs := mem_filter.mpr ⟨mem_univ j, hj ▸ hi⟩
            have hj_lt : j.val < k := Nat.lt_succ_of_le (Fin.le_def.mp (le_max' _ j hj_top))
            refine ⟨⟨j.val, hj_lt⟩, ?_, Fin.ext rfl⟩
            simp only [mem_coe, mem_filter, mem_univ, true_and]
            have h1 := lptAssign_prefix hm p' hkn ⟨j.val, hj_lt⟩
            rw [← h1]
            have h2 : Sraw.assign j = σM i := by
              have := congrArg σM hj; simpa [assignSorted] using this
            exact h2)
          (fun _ _ ↦ rfl)
      have hjLast_good : ¬ BadMachine (assignSorted jLast) :=
        hgood _ (mem_filter.mp (max'_mem topJobs htop)).2
      have hT_card2 : ∀ i : Fin m, (univ.filter fun j : Fin k ↦ T.assign j = i).card ≤ 2 := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨iBad, hiBad3⟩
        have hjLast_ne_bad : Sraw.assign jLast ≠ iBad := by
          intro heq
          apply hjLast_good
          left
          have hsub : (univ.filter fun j : Fin k ↦ T.assign j = iBad).image (Fin.castLE hkn) ⊆
              univ.filter (fun j : Fin I.n ↦ assignSorted j = assignSorted jLast) := by
            intro j hj
            rcases mem_image.mp hj with ⟨j', hj', rfl⟩
            simp only [mem_filter, mem_univ, true_and] at hj' ⊢
            have h1 : Sraw.assign (Fin.castLE hkn j') = iBad :=
              (lptAssign_prefix hm p' hkn j').trans hj'
            simp [assignSorted, h1, heq]
          have := card_le_card hsub
          rw [card_image_of_injective _ (Fin.castLE_injective hkn)] at this
          omega
        let badJobs := univ.filter (fun j : Fin k ↦ T.assign j = iBad)
        have hbad_ne : badJobs.Nonempty := by rw [← card_pos]; dsimp only [badJobs]; omega
        let hr : Fin k := badJobs.max' hbad_ne
        have hhr_assign : T.assign hr = iBad := (mem_filter.mp (max'_mem badJobs hbad_ne)).2
        have hhr_lt : hr.val < jLast.val := by
          have hle : hr.val ≤ jLast.val := by have := hr.isLt; omega
          rcases eq_or_lt_of_le hle with heq | hlt
          · exfalso
            have h1 : Sraw.assign jLast = iBad := by
              have hcast : Fin.castLE hkn hr = jLast := Fin.ext heq
              dsimp only [Sraw]
              rw [← hcast, lptAssign_prefix hm p' hkn hr]
              exact hhr_assign
            exact hjLast_ne_bad h1
          · exact hlt
        have hlb_bad : 2 * p' jLast ≤ loadBefore pK T.assign hr iBad := by
          have hsub : badJobs.erase hr ⊆
              univ.filter (fun j : Fin k ↦ j.val < hr.val ∧ T.assign j = iBad) := by
            intro j hj
            rcases mem_erase.mp hj with ⟨hne, hmem⟩
            have hle := Fin.le_def.mp (le_max' badJobs j hmem)
            have hne_val : j.val ≠ hr.val := fun h ↦ hne (Fin.ext h)
            exact mem_filter.mpr ⟨mem_univ j, by omega, (mem_filter.mp hmem).2⟩
          have hcard_er : 2 ≤ (badJobs.erase hr).card := by
            rw [card_erase_of_mem (max'_mem badJobs hbad_ne)]; dsimp only [badJobs]; omega
          calc 2 * p' jLast
              ≤ ((badJobs.erase hr).card : ℝ) * p' jLast :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_er) (hp'_nonneg _)
            _ = ∑ _j ∈ badJobs.erase hr, p' jLast := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ badJobs.erase hr, pK j := sum_le_sum fun j _ ↦
                hp'_anti (Fin.le_def.mpr (by
                  have hj := j.isLt; dsimp only [k] at hj; dsimp only [Fin.val_castLE]; omega))
            _ ≤ loadBefore pK T.assign hr iBad :=
                sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hpK_nonneg j
        let lastM := Sraw.assign jLast
        have hlastM_card : (univ.filter fun j : Fin I.n ↦ Sraw.assign j = lastM).card ≤ 2 := by
          have hEq : (univ.filter fun j : Fin I.n ↦ Sraw.assign j = lastM) =
              univ.filter (fun j : Fin I.n ↦ assignSorted j = assignSorted jLast) := by
            ext j; simp [assignSorted, lastM]
          rw [hEq]
          by_contra h3
          exact hjLast_good (Or.inl (by omega))
        have hbefore_sub : (univ.filter fun j : Fin k ↦ j.val < hr.val ∧ T.assign j = lastM).image
            (Fin.castLE hkn) ⊆
            (univ.filter fun j : Fin I.n ↦ Sraw.assign j = lastM).erase jLast := by
          intro j hj
          rcases mem_image.mp hj with ⟨j', hj', rfl⟩
          simp only [mem_filter, mem_univ, true_and] at hj'
          refine mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
          simp only [mem_filter, mem_univ, true_and]
          exact (lptAssign_prefix hm p' hkn j').trans hj'.2
        have hbefore_card :
            (univ.filter fun j : Fin k ↦ j.val < hr.val ∧ T.assign j = lastM).card ≤ 1 := by
          have h1 := card_le_card hbefore_sub
          rw [card_image_of_injective _ (Fin.castLE_injective hkn),
            card_erase_of_mem (by simp [lastM])] at h1
          omega
        have hgreedy : loadBefore pK T.assign hr iBad ≤ loadBefore pK T.assign hr lastM := by
          rw [← hhr_assign]; exact lptAssign_loadBefore_le hm pK hr lastM
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbefore_card with h0 | h1
        · have hempty := card_eq_zero.mp h0
          have hlb0 : loadBefore pK T.assign hr lastM = 0 := by
            simp only [loadBefore, hempty, sum_empty]
          have hpj0 : p' jLast = 0 := le_antisymm (by linarith) (hp'_nonneg _)
          have hm_le : m ≤ jLast.val := by
            by_contra hlt
            push Not at hlt
            have h1' : badJobs.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
              exact lptAssign_first_m_injective hm hpK_nonneg (by have := a.isLt; omega)
                (by have := b.isLt; omega) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
            dsimp only [badJobs] at h1'
            omega
          have hex_first : ∃ jFirst : Fin I.n, jFirst.val < m ∧ Sraw.assign jFirst = lastM := by
            let firstM := (univ.filter fun j : Fin I.n ↦ j.val < m).image Sraw.assign
            have hcard_f : firstM.card = m := by
              have hinj : Set.InjOn Sraw.assign (univ.filter fun j : Fin I.n ↦ j.val < m) :=
                fun a ha b hb h ↦ lptAssign_first_m_injective hm hp'_nonneg
                  (mem_filter.mp ha).2 (mem_filter.mp hb).2 h
              rw [card_image_of_injOn hinj]
              have hEq : (univ.filter fun j : Fin I.n ↦ j.val < m) =
                  (Finset.range m).attach.image
                    (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) (by omega)⟩) := by
                ext j
                simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
                constructor
                · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
                · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
              rw [hEq, card_image_of_injective]
              · simp
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            have hfull : firstM = univ := eq_univ_of_card firstM (by simp [hcard_f])
            have hmem : lastM ∈ firstM := hfull ▸ mem_univ lastM
            rcases mem_image.mp hmem with ⟨jFirst, hjF, hEq⟩
            exact ⟨jFirst, (mem_filter.mp hjF).2, hEq⟩
          rcases hex_first with ⟨jFirst, hjF_lt, hjF_assign⟩
          have hjF_ne : jFirst ≠ jLast := Fin.ne_of_val_ne (by omega)
          have hcard_eq2 :
              (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card = 2 := by
            have hsub : ({jFirst, jLast} : Finset (Fin I.n)) ⊆
                univ.filter (fun j : Fin I.n ↦ assignSorted j = assignSorted jLast) := by
              intro j hj
              simp only [mem_insert, mem_singleton] at hj
              simp only [mem_filter, mem_univ, true_and]
              rcases hj with rfl | rfl
              · simp [assignSorted, hjF_assign, lastM]
              · rfl
            have hge2 :
                2 ≤ (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card := by
              have := card_le_card hsub; rwa [card_pair hjF_ne] at this
            have hle2 :
                (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card ≤ 2 := by
              by_contra h3; exact hjLast_good (Or.inl (by omega))
            omega
          exact hjLast_good (Or.inr ⟨hcard_eq2, jFirst, jLast, by omega,
            by simp [assignSorted, hjF_assign, lastM], rfl, by linarith [hp'_nonneg jFirst]⟩)
        · rcases card_eq_one.mp h1 with ⟨j1, hj1_eq⟩
          have hj1_mem : j1.val < hr.val ∧ T.assign j1 = lastM := by
            have : j1 ∈ univ.filter (fun j : Fin k ↦ j.val < hr.val ∧ T.assign j = lastM) := by
              rw [hj1_eq]; simp
            exact (mem_filter.mp this).2
          have hlb1 : loadBefore pK T.assign hr lastM = p' (Fin.castLE hkn j1) := by
            simp only [loadBefore, hj1_eq, sum_singleton, pK]
          have hj1_assign : assignSorted (Fin.castLE hkn j1) = assignSorted jLast := by
            have h1' : Sraw.assign (Fin.castLE hkn j1) = lastM :=
              (lptAssign_prefix hm p' hkn j1).trans hj1_mem.2
            simp [assignSorted, h1', lastM]
          have hj1_lt : (Fin.castLE hkn j1).val < jLast.val := by dsimp; omega
          have hcard_eq2 :
              (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card = 2 := by
            have hsub : ({Fin.castLE hkn j1, jLast} : Finset (Fin I.n)) ⊆
                univ.filter (fun j : Fin I.n ↦ assignSorted j = assignSorted jLast) := by
              intro j hj
              simp only [mem_insert, mem_singleton] at hj
              simp only [mem_filter, mem_univ, true_and]
              rcases hj with rfl | rfl
              · exact hj1_assign
              · rfl
            have hge2 :
                2 ≤ (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card := by
              have := card_le_card hsub; rwa [card_pair (Fin.ne_of_val_ne (by omega))] at this
            have hle2 :
                (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card ≤ 2 := by
              by_contra h3; exact hjLast_good (Or.inl (by omega))
            omega
          exact hjLast_good (Or.inr ⟨hcard_eq2, Fin.castLE hkn j1, jLast, hj1_lt, hj1_assign, rfl,
            by linarith⟩)
      have hgap : (hmk : m < k) → (hk2m : k ≤ 2 * m) →
          pK ⟨2 * m - k, by omega⟩ < 2 * pK ⟨k - 1, by omega⟩ := by
        intro hmk hk2m
        let r := k - m - 1
        have hkr : m + (r + 1) = k := by omega
        let eK : Fin (m + (r + 1)) ≃ Fin k := Fin.castOrderIso hkr |>.toEquiv
        let pK' : Fin (m + (r + 1)) → ℝ := pK ∘ eK
        have hpK'_anti : Antitone pK' := fun a b hab ↦
          hpK_anti (Fin.castOrderIso hkr |>.monotone hab)
        have hpK'_nonneg : ∀ j, 0 ≤ pK' j := fun j ↦ hpK_nonneg (eK j)
        have hassign_cast : ∀ j : Fin (m + (r + 1)), lptAssign m hm pK' j = T.assign (eK j) := by
          intro j
          have h1 := lptAssign_prefix hm pK (le_of_eq hkr) j
          have hp_eq : (fun x : Fin (m + (r + 1)) ↦ pK (Fin.castLE (le_of_eq hkr) x)) = pK' := by
            ext x; rfl
          rw [hp_eq] at h1
          exact h1.symm
        let lastM := Sraw.assign jLast
        have hlastM_T : T.assign ⟨k - 1, by omega⟩ = lastM := by
          have h1 := lptAssign_prefix hm p' hkn ⟨k - 1, by omega⟩
          have hcast : Fin.castLE hkn ⟨k - 1, by omega⟩ = jLast := Fin.ext (by simp [k])
          rw [hcast] at h1
          exact h1.symm
        have hex_first : ∃ jFirst : Fin k, jFirst.val < m ∧ T.assign jFirst = lastM := by
          let firstM := (univ.filter fun j : Fin k ↦ j.val < m).image T.assign
          have hcard_f : firstM.card = m := by
            have hinj : Set.InjOn T.assign (univ.filter fun j : Fin k ↦ j.val < m) :=
              fun a ha b hb h ↦ lptAssign_first_m_injective hm hpK_nonneg
                (mem_filter.mp ha).2 (mem_filter.mp hb).2 h
            rw [card_image_of_injOn hinj]
            have hEq : (univ.filter fun j : Fin k ↦ j.val < m) =
                (Finset.range m).attach.image
                  (fun y ↦ ⟨y.1, lt_trans (Finset.mem_range.mp y.2) hmk⟩) := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
              constructor
              · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
              · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
            rw [hEq, card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          have hfull : firstM = univ := eq_univ_of_card firstM (by simp [hcard_f])
          rcases mem_image.mp (hfull ▸ mem_univ lastM) with ⟨jFirst, hjF, hEq⟩
          exact ⟨jFirst, (mem_filter.mp hjF).2, hEq⟩
        rcases hex_first with ⟨jFirst, hjF_lt, hjF_assign⟩
        let pPrev : Fin (m + r) → ℝ := Fin.init pK'
        have hpPrev_anti : Antitone pPrev := fun a b hab ↦
          hpK'_anti (Fin.castSucc_le_castSucc_iff.mpr hab)
        have hpPrev_nonneg : ∀ j, 0 ≤ pPrev j := fun j ↦ hpK'_nonneg j.castSucc
        have hcardPrev2 : ∀ i : Fin m,
            (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm pPrev j = i).card ≤ 2 := by
          intro i
          have hsub : (univ.filter fun j : Fin (m + r) ↦ lptAssign m hm pPrev j = i).image
              (fun j ↦ eK j.castSucc) ⊆ univ.filter (fun j : Fin k ↦ T.assign j = i) := by
            intro j hj
            rcases mem_image.mp hj with ⟨j', hj', rfl⟩
            simp only [mem_filter, mem_univ, true_and] at hj' ⊢
            rw [← hassign_cast j'.castSucc, lptAssign_castSucc]
            exact hj'
          have hinj_eK : Function.Injective (fun j : Fin (m + r) ↦ eK j.castSucc) :=
            fun _ _ h ↦ Fin.castSucc_injective _ (eK.injective h)
          have := (card_le_card hsub).trans (hT_card2 i)
          rwa [card_image_of_injective _ hinj_eK] at this
        rcases lpt_two_job_multiset hm r (by omega) pPrev hpPrev_anti hpPrev_nonneg hcardPrev2 with
          ⟨hS1, _, hGe1⟩
        let Tprev : NonPreemptiveSchedule m (m + r) := ⟨lptAssign m hm pPrev⟩
        have hTprev_lastM :
            (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = lastM).card = 1 := by
          have hge1 : 1 ≤ (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = lastM).card :=
            hGe1 lastM
          have hsub : insert (⟨k - 1, by omega⟩ : Fin k)
              ((univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = lastM).image
                (fun j ↦ eK j.castSucc)) ⊆
              univ.filter (fun j : Fin k ↦ T.assign j = lastM) := by
            intro j hj
            simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and] at hj ⊢
            rcases hj with rfl | ⟨j', hj', rfl⟩
            · exact hlastM_T
            · rw [← hassign_cast j'.castSucc, lptAssign_castSucc]; exact hj'
          have hnotmem : (⟨k - 1, by omega⟩ : Fin k) ∉
              (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = lastM).image
                (fun j ↦ eK j.castSucc) := by
            simp only [mem_image, not_exists, not_and]
            intro j' _ hEq
            have := congrArg Fin.val hEq
            simp [eK] at this; omega
          have hinj_eK : Function.Injective (fun j : Fin (m + r) ↦ eK j.castSucc) :=
            fun _ _ h ↦ Fin.castSucc_injective _ (eK.injective h)
          have hle2 := (card_le_card hsub).trans (hT_card2 lastM)
          rw [card_insert_of_notMem hnotmem, card_image_of_injective _ hinj_eK] at hle2
          omega
        have hTprev_load_lastM : Tprev.load (fun _ j ↦ pPrev j) lastM = pK jFirst := by
          let jF' : Fin (m + r) := ⟨jFirst.val, by omega⟩
          have hjF'_assign : Tprev.assign jF' = lastM := by
            have h1 := hassign_cast jF'.castSucc
            rw [lptAssign_castSucc] at h1
            have hek : eK jF'.castSucc = jFirst := Fin.ext rfl
            rwa [hek, hjF_assign] at h1
          have hEq : (univ.filter fun j : Fin (m + r) ↦ Tprev.assign j = lastM) = {jF'} :=
            (Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hjF'_assign], fun j hj ↦ by
              by_contra hne
              have hsub : ({j, jF'} : Finset (Fin (m + r))) ⊆
                  univ.filter (fun j : Fin (m + r) ↦ Tprev.assign j = lastM) := by
                intro z hz; simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hj
                · exact mem_filter.mpr ⟨mem_univ _, hjF'_assign⟩
              have := card_le_card hsub; rw [card_pair hne] at this; omega⟩)
          rw [NonPreemptiveSchedule.load_eq_sum, hEq, sum_singleton]
          rfl
        have hpjF_ge : pK ⟨2 * m - k, by omega⟩ ≤ pK jFirst := by
          have hmem : Tprev.load (fun _ j ↦ pPrev j) lastM ∈
              (univ.filter fun i : Fin m ↦ i.val < m - r).val.map
                (fun i ↦ pPrev ⟨i.val, by omega⟩) := by
            rw [← hS1]
            exact Multiset.mem_map_of_mem _
              (Finset.mem_val.mpr (mem_filter.mpr ⟨mem_univ lastM, hTprev_lastM⟩))
          rcases Multiset.mem_map.mp hmem with ⟨i1, hi1, hi1_eq⟩
          have hi1_lt : i1.val < m - r := (mem_filter.mp (Finset.mem_val.mp hi1)).2
          rw [hTprev_load_lastM] at hi1_eq
          rw [← hi1_eq]
          have hval : (eK (⟨i1.val, by omega⟩ : Fin (m + r)).castSucc).val = i1.val := rfl
          refine hpK_anti (Fin.le_def.mpr ?_)
          change (eK (⟨i1.val, by omega⟩ : Fin (m + r)).castSucc).val ≤ 2 * m - k
          rw [hval]
          dsimp only [r] at hi1_lt
          omega
        have hlt_jF : pK jFirst < 2 * pK ⟨k - 1, by omega⟩ := by
          by_contra hge
          push Not at hge
          apply hjLast_good
          right
          have hjF_S : assignSorted (Fin.castLE hkn jFirst) = assignSorted jLast := by
            have h1 : Sraw.assign (Fin.castLE hkn jFirst) = lastM :=
              (lptAssign_prefix hm p' hkn jFirst).trans hjF_assign
            simp [assignSorted, h1, lastM]
          have hne_jl : Fin.castLE hkn jFirst ≠ jLast :=
            Fin.ne_of_val_ne (by dsimp [k]; omega)
          have hcard_eq2 :
              (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card = 2 := by
            have hsub : ({Fin.castLE hkn jFirst, jLast} : Finset (Fin I.n)) ⊆
                univ.filter (fun j : Fin I.n ↦ assignSorted j = assignSorted jLast) := by
              intro j hj
              simp only [mem_insert, mem_singleton] at hj
              simp only [mem_filter, mem_univ, true_and]
              rcases hj with rfl | rfl
              · exact hjF_S
              · rfl
            have hge2 :
                2 ≤ (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card := by
              have := card_le_card hsub; rwa [card_pair hne_jl] at this
            have hle2 :
                (univ.filter fun j : Fin I.n ↦ assignSorted j = assignSorted jLast).card ≤ 2 := by
              by_contra h3; exact hjLast_good (Or.inl (by omega))
            omega
          refine ⟨hcard_eq2, Fin.castLE hkn jFirst, jLast, by dsimp [k]; omega, hjF_S, rfl, ?_⟩
          have hcast_last : pK ⟨k - 1, by omega⟩ = p' jLast := rfl
          linarith
        linarith
      have hT_le_Tbar : prefixSumLe (T.load (fun _ j ↦ pK j)) (Tbar.load (fun _ j ↦ pK j)) :=
        lpt_prefix_optimal hm hpK_anti hpK_nonneg hT_card2 hgap Tbar
      have hTbar_le_Rbar :
          ∀ i : Fin m, Tbar.load (fun _ j ↦ pK j) i ≤ Rbar.load (fun _ j ↦ p' j) i := by
        intro i
        rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum]
        simp only [Tbar, pK]
        have hsub : (univ.filter fun j : Fin k ↦ Rbar.assign (Fin.castLE hkn j) = i).image
            (Fin.castLE hkn) ⊆ univ.filter (fun j : Fin I.n ↦ Rbar.assign j = i) := by
          intro j hj
          rcases mem_image.mp hj with ⟨j', hj', rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj').2⟩
        calc ∑ j : Fin k with Rbar.assign (Fin.castLE hkn j) = i, p' (Fin.castLE hkn j)
            = ∑ j ∈ (univ.filter fun j : Fin k ↦ Rbar.assign (Fin.castLE hkn j) = i).image
                (Fin.castLE hkn), p' j :=
              (sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hkn h)).symm
          _ ≤ ∑ j : Fin I.n with Rbar.assign j = i, p' j :=
              sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hp'_nonneg j
      have hT_le_Rbar : prefixSumLe (T.load (fun _ j ↦ pK j)) (Rbar.load (fun _ j ↦ p' j)) :=
        prefixSumLe_trans hT_le_Tbar (prefixSumLe_of_le hTbar_le_Rbar)
      let sQ : Finset (Fin m) := (univ.filter fun i : Fin m ↦ i.val < q).image σM
      have hsQ_card : sQ.card = q := by
        rw [card_image_of_injective _ σM.injective]
        have hEq : (univ.filter fun i : Fin m ↦ i.val < q) =
            (Finset.range q).attach.image
              (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) (hq.trans hi₀_le)⟩) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
        rw [hEq, card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hS_eq_sQ : TauCeti.prefixSum q (Ssorted.load (fun _ j ↦ p' j)) =
          ∑ i ∈ sQ, T.load (fun _ j ↦ pK j) i := by
        rw [TauCeti.prefixSum_def, sum_image (fun a _ b _ h ↦ σM.injective h)]
        exact sum_congr rfl fun i hi ↦ hT_eq_S i (lt_of_lt_of_le (mem_filter.mp hi).2 hq)
      rw [hS_eq_sQ]
      exact (sum_finset_le_prefixSum_sortDescVec (T.load (fun _ j ↦ pK j)) hsQ_card).trans
        (hT_le_Rbar q)
    · rw [not_nonempty_iff_eq_empty] at htop
      have hzero : TauCeti.prefixSum q (Ssorted.load (fun _ j ↦ p' j)) = 0 := by
        rw [TauCeti.prefixSum_def]
        refine sum_eq_zero fun i hi ↦ ?_
        rw [NonPreemptiveSchedule.load_eq_sum]
        simp only [Ssorted]
        refine sum_eq_zero fun j hj ↦ ?_
        have hmem : j ∈ topJobs :=
          mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2 ▸ lt_of_lt_of_le (mem_filter.mp hi).2 hq⟩
        rw [htop] at hmem
        exact absurd hmem (notMem_empty j)
      rw [hzero, TauCeti.prefixSum_def]
      exact sum_nonneg fun i _ ↦ sortDescVec_nonneg (Rbar.load_nonneg fun _ j ↦ hp'_nonneg j) i
  -- Step B: Prove `prefixSum q (sortDescVec Ssorted.load) ≤ (3/2) * prefixSum q ...`
  intro q
  rw [sortDescVec_eq_self_of_antitone hSsorted_anti,
    ← TauCeti.prefixSum_min q (Ssorted.load (fun _ j ↦ p' j)),
    ← TauCeti.prefixSum_min q (sortDescVec (Rbar.load (fun _ j ↦ p' j)))]
  set q' := min q m
  have hq'm : q' ≤ m := min_le_right q m
  by_cases hqi0 : q' ≤ i₀
  · have hle := hprefix_le_i0 q' hqi0
    have hnonneg : 0 ≤ TauCeti.prefixSum q' (sortDescVec (Rbar.load (fun _ j ↦ p' j))) := by
      rw [TauCeti.prefixSum_def]
      exact sum_nonneg fun i _ ↦ sortDescVec_nonneg (Rbar.load_nonneg fun _ j ↦ hp'_nonneg j) i
    linarith
  · have hi0_lt : i₀ < m := by omega
    have hbad_ne : badSet.Nonempty := by
      by_contra hne
      dsimp only [i₀] at hi0_lt
      simp only [hne, ↓reduceDIte] at hi0_lt
      omega
    let m0 : Fin m := ⟨i₀, hi0_lt⟩
    have hm0_eq : m0 = badSet.min' hbad_ne := by
      ext; simp [m0, i₀, hbad_ne]
    have hm0_bad : BadMachine m0 := hm0_eq ▸ (mem_filter.mp (min'_mem badSet hbad_ne)).2
    let jobs0 := univ.filter (fun j : Fin I.n ↦ assignSorted j = m0)
    have hjobs0_ne : jobs0.Nonempty := by
      rw [← card_pos]
      dsimp only [jobs0]
      rcases hm0_bad with h3 | ⟨h2, _⟩ <;> omega
    let jd : Fin I.n := jobs0.max' hjobs0_ne
    have hjd_assign : assignSorted jd = m0 := (mem_filter.mp (max'_mem jobs0 hjobs0_ne)).2
    have h2pd : 2 * p' jd ≤ Ssorted.load (fun _ j ↦ p' j) m0 - p' jd := by
      have hsplit : Ssorted.load (fun _ j ↦ p' j) m0 - p' jd = ∑ j ∈ jobs0.erase jd, p' j := by
        rw [NonPreemptiveSchedule.load_eq_sum]
        simp only [Ssorted]
        have := add_sum_erase jobs0 p' (max'_mem jobs0 hjobs0_ne)
        linarith
      rw [hsplit]
      rcases hm0_bad with h3 | ⟨h2, j₁, j₂, h12, ha1, ha2, h2p⟩
      · have hcard2 : 2 ≤ (jobs0.erase jd).card := by
          rw [card_erase_of_mem (max'_mem jobs0 hjobs0_ne)]; dsimp only [jobs0]; omega
        calc 2 * p' jd ≤ ((jobs0.erase jd).card : ℝ) * p' jd :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (hp'_nonneg _)
          _ = ∑ _j ∈ jobs0.erase jd, p' jd := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ jobs0.erase jd, p' j := sum_le_sum fun j hj ↦
              hp'_anti (le_max' jobs0 j (mem_erase.mp hj).2)
      · have hjobs0_pair : jobs0 = {j₁, j₂} := by
          have hsub : ({j₁, j₂} : Finset (Fin I.n)) ⊆ jobs0 := by
            intro j hj; simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          exact (eq_of_subset_of_card_le hsub
            (by rw [card_pair (Fin.ne_of_val_ne (by omega))]; dsimp only [jobs0]; omega)).symm
        have hjd_eq : jd = j₂ := by
          have hmem : jd ∈ ({j₁, j₂} : Finset (Fin I.n)) := hjobs0_pair ▸ max'_mem jobs0 hjobs0_ne
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h1 | h2'
          · exfalso
            have hle := Fin.le_def.mp (le_max' jobs0 j₂ (by rw [hjobs0_pair]; simp))
            change j₂.val ≤ jd.val at hle
            rw [h1] at hle; omega
          · exact h2'
        have her : jobs0.erase jd = {j₁} := by
          rw [hjobs0_pair, hjd_eq]
          ext j; simp only [mem_erase, mem_insert, mem_singleton]
          exact ⟨fun h ↦ h.2.resolve_right h.1, fun h ↦ ⟨h ▸ Fin.ne_of_val_ne (by omega), Or.inl h⟩⟩
        rw [her, sum_singleton, hjd_eq]
        exact h2p
    have hlb_le_all : ∀ j : Fin m,
        Ssorted.load (fun _ l ↦ p' l) m0 - p' jd ≤ Ssorted.load (fun _ l ↦ p' l) j := by
      intro j
      have hlb_m0 : loadBefore p' Sraw.assign jd (σM m0) =
          Ssorted.load (fun _ l ↦ p' l) m0 - p' jd := by
        have hEq : (univ.filter fun l : Fin I.n ↦ l.val < jd.val ∧ Sraw.assign l = σM m0) =
            jobs0.erase jd := by
          ext l
          simp only [jobs0, mem_filter, mem_univ, true_and, mem_erase, assignSorted]
          constructor
          · rintro ⟨hlt, ha⟩
            exact ⟨Fin.ne_of_val_ne (by omega), by rw [ha, Equiv.symm_apply_apply]⟩
          · rintro ⟨hne, ha⟩
            have hle := Fin.le_def.mp (le_max' jobs0 l (mem_filter.mpr ⟨mem_univ _, ha⟩))
            have hne_v : l.val ≠ jd.val := fun h ↦ hne (Fin.ext h)
            exact ⟨by omega, by have := congrArg σM ha; simpa using this⟩
        rw [NonPreemptiveSchedule.load_eq_sum]
        simp only [loadBefore, hEq, Ssorted]
        have := add_sum_erase jobs0 p' (max'_mem jobs0 hjobs0_ne)
        linarith
      have hgreedy :
          loadBefore p' Sraw.assign jd (σM m0) ≤ loadBefore p' Sraw.assign jd (σM j) := by
        have hassign_jd : Sraw.assign jd = σM m0 := by
          have := congrArg σM hjd_assign; simpa [assignSorted] using this
        rw [← hassign_jd]
        exact lptAssign_loadBefore_le hm p' jd (σM j)
      have hlb_j : loadBefore p' Sraw.assign jd (σM j) ≤ Ssorted.load (fun _ l ↦ p' l) j := by
        rw [NonPreemptiveSchedule.load_eq_sum]
        simp only [loadBefore, Ssorted]
        refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ hp'_nonneg l
        simp only [mem_filter, mem_univ, true_and, assignSorted] at hl ⊢
        rw [hl.2, Equiv.symm_apply_apply]
      linarith
    let P := ∑ l : Fin I.n, p' l
    let Q := TauCeti.prefixSum i₀ (Ssorted.load (fun _ l ↦ p' l))
    let Qbar := TauCeti.prefixSum i₀ (sortDescVec (Rbar.load (fun _ l ↦ p' l)))
    have hQ_le_Qbar : Q ≤ Qbar := hprefix_le_i0 i₀ le_rfl
    have hQ_def : Q = ∑ x : Fin m with x.val < i₀, Ssorted.load (fun _ l ↦ p' l) x :=
      TauCeti.prefixSum_def i₀ (Ssorted.load (fun _ l ↦ p' l))
    have hQ_nonneg : 0 ≤ Q := by
      rw [hQ_def]
      exact sum_nonneg fun i _ ↦ Ssorted.load_nonneg (fun _ l ↦ hp'_nonneg l) i
    have hS_sum : ∑ j : Fin m, Ssorted.load (fun _ l ↦ p' l) j = P :=
      Ssorted.sum_load_identical p'
    have hR_sum : ∑ j : Fin m, sortDescVec (Rbar.load (fun _ l ↦ p' l)) j = P := by
      rw [sum_sortDescVec, Rbar.sum_load_identical p']
    have htail_S : ∑ j : Fin m with i₀ ≤ j.val, Ssorted.load (fun _ l ↦ p' l) j = P - Q := by
      have hdisj : Disjoint (univ.filter fun j : Fin m ↦ j.val < i₀)
          (univ.filter fun j : Fin m ↦ i₀ ≤ j.val) := by
        rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      have hunion : (univ.filter fun j : Fin m ↦ j.val < i₀) ∪
          (univ.filter fun j : Fin m ↦ i₀ ≤ j.val) = univ := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      have h1 := sum_union hdisj (f := Ssorted.load (fun _ l ↦ p' l))
      rw [hunion, hS_sum, ← hQ_def] at h1
      linarith
    have hcard_tail : (univ.filter fun j : Fin m ↦ i₀ ≤ j.val).card = m - i₀ := by
      have hEq : (univ.filter fun j : Fin m ↦ i₀ ≤ j.val) =
          (Finset.Ico i₀ m).attach.image (fun y ↦ ⟨y.1, (Finset.mem_Ico.mp y.2).2⟩) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro hj; exact ⟨⟨j.val, Finset.mem_Ico.mpr ⟨hj, j.isLt⟩⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact (Finset.mem_Ico.mp hv).1
      rw [hEq, card_image_of_injective]
      · simp [Nat.card_Ico]
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hcard_seg : (univ.filter fun j : Fin m ↦ i₀ ≤ j.val ∧ j.val < q').card = q' - i₀ := by
      have hEq : (univ.filter fun j : Fin m ↦ i₀ ≤ j.val ∧ j.val < q') =
          (Finset.Ico i₀ q').attach.image
            (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_Ico.mp y.2).2 hq'm⟩) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro hj; exact ⟨⟨j.val, Finset.mem_Ico.mpr hj⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_Ico.mp hv
      rw [hEq, card_image_of_injective]
      · simp [Nat.card_Ico]
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hLm0_bound : ((m - i₀ : ℕ) : ℝ) * Ssorted.load (fun _ l ↦ p' l) m0 ≤
        ((3 : ℝ) / 2) * (P - Q) := by
      have h1 : Ssorted.load (fun _ l ↦ p' l) m0 ≤
          ((3 : ℝ) / 2) * (Ssorted.load (fun _ l ↦ p' l) m0 - p' jd) := by linarith
      have h2 : ((m - i₀ : ℕ) : ℝ) * (Ssorted.load (fun _ l ↦ p' l) m0 - p' jd) ≤ P - Q := by
        rw [← htail_S]
        calc ((m - i₀ : ℕ) : ℝ) * (Ssorted.load (fun _ l ↦ p' l) m0 - p' jd)
            = ∑ j : Fin m with i₀ ≤ j.val, (Ssorted.load (fun _ l ↦ p' l) m0 - p' jd) := by
              rw [sum_const, hcard_tail, nsmul_eq_mul]
          _ ≤ ∑ j : Fin m with i₀ ≤ j.val, Ssorted.load (fun _ l ↦ p' l) j :=
              sum_le_sum fun j _ ↦ hlb_le_all j
      have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m - i₀))
      linarith
    have hS_q'_le : TauCeti.prefixSum q' (Ssorted.load (fun _ l ↦ p' l)) ≤
        Q + ((q' - i₀ : ℕ) : ℝ) * Ssorted.load (fun _ l ↦ p' l) m0 := by
      rw [TauCeti.prefixSum_def]
      have hdisj : Disjoint (univ.filter fun j : Fin m ↦ j.val < i₀)
          (univ.filter fun j : Fin m ↦ i₀ ≤ j.val ∧ j.val < q') := by
        rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      have hunion : (univ.filter fun j : Fin m ↦ j.val < i₀) ∪
          (univ.filter fun j : Fin m ↦ i₀ ≤ j.val ∧ j.val < q') =
          univ.filter (fun j : Fin m ↦ j.val < q') := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
      rw [← hunion, sum_union hdisj, ← hQ_def]
      have hseg : ∑ j : Fin m with i₀ ≤ j.val ∧ j.val < q', Ssorted.load (fun _ l ↦ p' l) j ≤
          ((q' - i₀ : ℕ) : ℝ) * Ssorted.load (fun _ l ↦ p' l) m0 := by
        calc ∑ j : Fin m with i₀ ≤ j.val ∧ j.val < q', Ssorted.load (fun _ l ↦ p' l) j
            ≤ ∑ j : Fin m with i₀ ≤ j.val ∧ j.val < q', Ssorted.load (fun _ l ↦ p' l) m0 :=
              sum_le_sum fun j hj ↦ hSsorted_anti (Fin.le_def.mpr (mem_filter.mp hj).2.1)
          _ = ((q' - i₀ : ℕ) : ℝ) * Ssorted.load (fun _ l ↦ p' l) m0 := by
              rw [sum_const, hcard_seg, nsmul_eq_mul]
      linarith
    have hR_avg := antitone_tail_avg_le (antitone_sortDescVec (Rbar.load (fun _ l ↦ p' l)))
      (by omega : i₀ ≤ q') hq'm
    rw [hR_sum] at hR_avg
    have hmi_pos : (0 : ℝ) < ((m - i₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqi_le_mi : ((q' - i₀ : ℕ) : ℝ) ≤ ((m - i₀ : ℕ) : ℝ) := by
      exact_mod_cast (show q' - i₀ ≤ m - i₀ by omega)
    suffices hmul : ((m - i₀ : ℕ) : ℝ) * TauCeti.prefixSum q' (Ssorted.load (fun _ l ↦ p' l)) ≤
        ((m - i₀ : ℕ) : ℝ) *
          (((3 : ℝ) / 2) * TauCeti.prefixSum q' (sortDescVec (Rbar.load (fun _ l ↦ p' l)))) by
      exact le_of_mul_le_mul_left hmul hmi_pos
    have h1 : ((m - i₀ : ℕ) : ℝ) * TauCeti.prefixSum q' (Ssorted.load (fun _ l ↦ p' l)) ≤
        ((m - i₀ : ℕ) : ℝ) * Q + ((q' - i₀ : ℕ) : ℝ) * (((3 : ℝ) / 2) * (P - Q)) := by
      have ha := mul_le_mul_of_nonneg_left hS_q'_le (le_of_lt hmi_pos)
      have hb := mul_le_mul_of_nonneg_left hLm0_bound (Nat.cast_nonneg (q' - i₀))
      linarith
    have h2 : ((m - i₀ : ℕ) : ℝ) * Q + ((q' - i₀ : ℕ) : ℝ) * (P - Q) ≤
        ((m - i₀ : ℕ) : ℝ) * Qbar + ((q' - i₀ : ℕ) : ℝ) * (P - Qbar) := by
      have : (((m - i₀ : ℕ) : ℝ) - ((q' - i₀ : ℕ) : ℝ)) * Q ≤
          (((m - i₀ : ℕ) : ℝ) - ((q' - i₀ : ℕ) : ℝ)) * Qbar :=
        mul_le_mul_of_nonneg_left hQ_le_Qbar (by linarith)
      linarith
    have h3 : ((m - i₀ : ℕ) : ℝ) * Qbar + ((q' - i₀ : ℕ) : ℝ) * (P - Qbar) ≤
        ((m - i₀ : ℕ) : ℝ) * TauCeti.prefixSum q' (sortDescVec (Rbar.load (fun _ l ↦ p' l))) := by
      dsimp only [Qbar] at hR_avg ⊢
      linarith
    have h4 : ((m - i₀ : ℕ) : ℝ) * Q + ((q' - i₀ : ℕ) : ℝ) * (((3 : ℝ) / 2) * (P - Q)) ≤
        ((3 : ℝ) / 2) * (((m - i₀ : ℕ) : ℝ) * Q + ((q' - i₀ : ℕ) : ℝ) * (P - Q)) := by
      nlinarith
    linarith

/-- **Theorem** (`main.tex:292-295`): `WAR(Pm(NP)) ≤ 3 / 2` for `m ≥ 4` and
`WAR(P3(NP)) ≤ √5 - 1`. -/
theorem theorem_identical_np_upper_bound :
    (∀ m : ℕ, 4 ≤ m → warPmNP m ≤ ENNReal.ofReal ((3 : ℝ) / 2)) ∧
      warPmNP 3 ≤ ENNReal.ofReal (Real.sqrt 5 - 1) :=
  ⟨fun _ hm ↦ warPmNP_le_three_halves (by omega), warPmNP_three_le_sqrt_five_sub_one⟩

end Papers.arxiv_1304_4073

end
