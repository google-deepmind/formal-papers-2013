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

public import Papers.arxiv_1304_4073.Defs

import Papers.arxiv_1304_4073.Schedules
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identical Machines: Preemptive (`Pm(PP)`) and Fractional (`Pm(FP)`) Scheduling

Formalizes Section 2 preemptive and fractional results from Long Wan, *"Simultaneous approximation
for scheduling problems"* (`arXiv:1304.4073`, `main.tex:465-535`):

* Lemma 4 (`le:4`, `main.tex:483-487`): `lemma_4_preemptive_prefix_sum_le` — for sorted jobs
  `p_1 ≥ ⋯ ≥ p_n` and a preemptive schedule `S` with `L_1^S ≥ ⋯ ≥ L_m^S`,
  `∑_{i=1}^k p_i ≤ ∑_{i=1}^k L_i^S` for all `k ≤ m`.
* Algorithm `MCR` (`mcrSchedule`) using explicit interval-based McNaughton wrapping.
* Theorem (`main.tex:499-501`): `theorem_warPmPP_eq_one` — `WAR(Pm(PP)) = 1` for `m ≥ 1`.
* Theorem (`main.tex:532-534`): `theorem_warPmFP_eq_one` — `WAR(Pm(FP)) = 1` for `m ≥ 1`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### Lemma 4 (`le:4`, `main.tex:483-487`) -/

private theorem weighted_diff_chain {r : ℕ} (t : Fin (r + 1) → ℝ) (ht0 : t 0 = 0) :
    ∑ q : Fin r, ((r - q.val : ℕ) : ℝ) * (t q.succ - t q.castSucc) = ∑ q : Fin r, t q.succ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ∀ q : Fin (r + 1), ((r + 1 - q.val : ℕ) : ℝ) * (t q.succ - t q.castSucc) =
        (t q.succ - t q.castSucc) + ((r - q.val : ℕ) : ℝ) * (t q.succ - t q.castSucc) := by
      intro q
      have hcast : ((r + 1 - q.val : ℕ) : ℝ) = 1 + ((r - q.val : ℕ) : ℝ) := by
        have hnat : r + 1 - q.val = 1 + (r - q.val) := by omega
        exact_mod_cast hnat
      rw [hcast]; ring
    simp_rw [h1, sum_add_distrib]
    have htele : ∑ q : Fin (r + 1), (t q.succ - t q.castSucc) =
        t ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := by
      have hsub : ∀ s : ℕ, ∀ f : Fin (s + 1) → ℝ,
          ∑ q : Fin s, (f q.succ - f q.castSucc) = f ⟨s, Nat.lt_succ_self s⟩ - f 0 := by
        intro s f
        induction s with
        | zero => simp
        | succ s ihs =>
          rw [Fin.sum_univ_castSucc]
          have ihs' := ihs (fun i : Fin (s + 1) ↦ f i.castSucc)
          have hsum_eq :
              ∑ i : Fin s, (f i.castSucc.succ - f i.castSucc.castSucc) =
                ∑ i : Fin s, (f i.succ.castSucc - f i.castSucc.castSucc) :=
            sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
          have h0eq : (0 : Fin (s + 1)).castSucc = (0 : Fin (s + 2)) := rfl
          have hreq : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)).castSucc =
              (⟨s, by omega⟩ : Fin (s + 2)) := rfl
          have hlast1 : (Fin.last s).castSucc = (⟨s, by omega⟩ : Fin (s + 2)) := rfl
          have hlast2 : (Fin.last s).succ = (⟨s + 1, Nat.lt_succ_self (s + 1)⟩ : Fin (s + 2)) := rfl
          rw [h0eq, hreq] at ihs'
          rw [hsum_eq, ihs', hlast1, hlast2]
          ring
      rw [hsub (r + 1) t, ht0, sub_zero]
    rw [htele, Fin.sum_univ_castSucc (n := r) (f := fun q : Fin (r + 1) ↦
      ((r - q.val : ℕ) : ℝ) * (t q.succ - t q.castSucc))]
    have hlast_zero : ((r - (Fin.last r).val : ℕ) : ℝ) *
        (t (Fin.last r).succ - t (Fin.last r).castSucc) = 0 := by
      simp
    rw [hlast_zero, add_zero]
    have ih' := ih (fun i : Fin (r + 1) ↦ t i.castSucc) ht0
    have hsum_cast : ∑ q : Fin r, ((r - q.castSucc.val : ℕ) : ℝ) *
        (t q.castSucc.succ - t q.castSucc.castSucc) = ∑ q : Fin r, t q.succ.castSucc := by
      have hcongr : ∑ q : Fin r, ((r - q.castSucc.val : ℕ) : ℝ) *
          (t q.castSucc.succ - t q.castSucc.castSucc) =
          ∑ q : Fin r, ((r - q.val : ℕ) : ℝ) *
            (t q.succ.castSucc - t q.castSucc.castSucc) :=
        sum_congr rfl fun q _ ↦ by rw [Fin.val_castSucc, Fin.succ_castSucc]
      rw [hcongr]
      exact ih'
    rw [hsum_cast, Fin.sum_univ_castSucc (n := r) (f := fun q : Fin (r + 1) ↦ t q.succ)]
    have hlast_eq : t (Fin.last r).succ = t ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := rfl
    have hsum_succ : ∑ q : Fin r, t q.castSucc.succ = ∑ q : Fin r, t q.succ.castSucc :=
      sum_congr rfl fun q _ ↦ by rw [Fin.succ_castSucc]
    rw [hlast_eq, hsum_succ, add_comm]

/-- **Lemma 4** (`le:4`, `main.tex:483-487`): If `S` is a preemptive schedule for jobs `p` on `m`
identical machines with `L_1^S ≥ L_2^S ≥ ⋯ ≥ L_m^S`, then for every `k ≤ m`,
`∑_{i < k} p_i ≤ ∑_{i < k} L_i^S`. (The proof requires only `Antitone S.load` and `k ≤ m`,
not `Antitone p`.) -/
theorem lemma_4_preemptive_prefix_sum_le {m n : ℕ} {p : Fin n → ℝ}
    (S : PreemptiveSchedule (fun (_ : Fin m) j ↦ p j)) (hL_anti : Antitone S.load)
    {k : ℕ} (hk : k ≤ m) :
    TauCeti.prefixSum k p ≤ TauCeti.prefixSum k S.load := by
  let r := min k n
  have hrk : r ≤ k := min_le_left k n
  have hrn : r ≤ n := min_le_right k n
  have hrm : r ≤ m := hrk.trans hk
  rw [← TauCeti.prefixSum_min k p]
  change TauCeti.prefixSum r p ≤ TauCeti.prefixSum k S.load
  suffices hr_le : TauCeti.prefixSum r p ≤ TauCeti.prefixSum r S.load by
    exact hr_le.trans (TauCeti.monotone_prefixSum S.load_nonneg hrk)
  by_cases hr0 : r = 0
  · rw [hr0]; simp [TauCeti.prefixSum_zero]
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  have hm_pos : 0 < m := lt_of_lt_of_le hr_pos hrm
  let s : Finset (Fin S.pieces.length) := univ.filter (fun idx ↦ (S.pieces[idx]).job.val < r)
  have hsum_pieces : TauCeti.prefixSum r p =
      ∑ idx ∈ s, ((S.pieces[idx]).stop - (S.pieces[idx]).start) := by
    rw [TauCeti.prefixSum_def]
    have hjob : ∀ j : Fin n, p j =
        ∑ idx : Fin S.pieces.length,
          if (S.pieces[idx]).job = j then (S.pieces[idx]).stop - (S.pieces[idx]).start else 0 := by
      intro j
      calc p j = (∑ i : Fin m, S.frac i j) * p j := by rw [S.frac_sum j, one_mul]
        _ = ∑ i : Fin m, S.frac i j * p j := sum_mul ..
        _ = ∑ i : Fin m, ∑ idx : Fin S.pieces.length with
              (S.pieces[idx]).machine = i ∧ (S.pieces[idx]).job = j,
              ((S.pieces[idx]).stop - (S.pieces[idx]).start) :=
            sum_congr rfl fun i _ ↦ (S.duration_eq i j).symm
        _ = ∑ i : Fin m, ∑ idx : Fin S.pieces.length,
              if (S.pieces[idx]).machine = i ∧ (S.pieces[idx]).job = j then
                (S.pieces[idx]).stop - (S.pieces[idx]).start else 0 :=
            sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
        _ = ∑ idx : Fin S.pieces.length, ∑ i : Fin m,
              if (S.pieces[idx]).machine = i ∧ (S.pieces[idx]).job = j then
                (S.pieces[idx]).stop - (S.pieces[idx]).start else 0 := sum_comm
        _ = ∑ idx : Fin S.pieces.length,
              if (S.pieces[idx]).job = j then
                (S.pieces[idx]).stop - (S.pieces[idx]).start else 0 :=
            sum_congr rfl fun idx _ ↦ by
              rw [sum_eq_single (S.pieces[idx]).machine
                (fun i _ hi ↦ by
                  split_ifs with h
                  · exact absurd h.1.symm hi
                  · rfl) (fun h ↦ absurd (mem_univ _) h)]
              simp
    dsimp only [s]
    rw [Finset.sum_filter, Finset.sum_filter]
    calc ∑ j : Fin n, (if j.val < r then p j else 0)
        = ∑ j : Fin n, (if j.val < r then ∑ idx : Fin S.pieces.length,
            (if (S.pieces[idx]).job = j then (S.pieces[idx]).stop - (S.pieces[idx]).start else 0)
            else 0) :=
          sum_congr rfl fun j _ ↦ by split_ifs <;> simp [hjob j]
      _ = ∑ j : Fin n, ∑ idx : Fin S.pieces.length,
            if j.val < r ∧ (S.pieces[idx]).job = j then
              (S.pieces[idx]).stop - (S.pieces[idx]).start else 0 := by
          refine sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.val < r
          · simp only [hj, true_and, ↓reduceIte]
          · simp only [hj, false_and, ↓reduceIte, sum_const_zero]
      _ = ∑ idx : Fin S.pieces.length, ∑ j : Fin n,
            if j.val < r ∧ (S.pieces[idx]).job = j then
              (S.pieces[idx]).stop - (S.pieces[idx]).start else 0 := sum_comm
      _ = ∑ idx : Fin S.pieces.length,
            if (S.pieces[idx]).job.val < r then
              (S.pieces[idx]).stop - (S.pieces[idx]).start else 0 :=
          sum_congr rfl fun idx _ ↦ by
            rw [sum_eq_single (S.pieces[idx]).job
              (fun j _ hj ↦ by
                split_ifs with h
                · exact absurd h.2.symm hj
                · rfl) (fun h ↦ absurd (mem_univ _) h)]
            simp
  let t : Fin (r + 1) → ℝ := fun q ↦
    if hq : q.val = 0 then 0 else S.load ⟨r - q.val, by omega⟩
  have ht0 : t 0 = 0 := by simp [t]
  have ht_mono : Monotone t := by
    intro a b hab
    simp only [t]
    split_ifs with ha hb
    · exact le_rfl
    · exact S.load_nonneg _
    · exfalso
      have : a.val ≤ b.val := Fin.le_def.mp hab
      omega
    · refine hL_anti ?_
      exact Fin.le_def.mpr (Nat.sub_le_sub_left (Fin.le_def.mp hab) r)
  have htr : t ⟨r, Nat.lt_succ_self r⟩ = S.load ⟨0, hm_pos⟩ := by
    simp [t, hr0]
  have hpiece_eq : ∀ idx ∈ s, (S.pieces[idx]).stop - (S.pieces[idx]).start =
      interLen (S.pieces[idx]).start (S.pieces[idx]).stop (t 0) (t ⟨r, Nat.lt_succ_self r⟩) := by
    intro idx _
    have h0 : 0 ≤ (S.pieces[idx]).start := (S.pieces[idx]).start_nonneg
    have hstop : (S.pieces[idx]).stop ≤ S.load ⟨0, hm_pos⟩ :=
      (S.stop_le_load idx rfl).trans (hL_anti (Fin.le_def.mpr (Nat.zero_le _)))
    have hlt : (S.pieces[idx]).start < (S.pieces[idx]).stop := (S.pieces[idx]).start_lt_stop
    rw [ht0, htr]
    simp only [interLen_eq, min_eq_left hstop, max_eq_left h0]
    exact (max_eq_right (sub_nonneg.mpr (le_of_lt hlt))).symm
  classical
  have hstep : ∀ q : Fin r,
      ∑ idx ∈ s, interLen (S.pieces[idx]).start (S.pieces[idx]).stop
        (t q.castSucc) (t q.succ) ≤
        ((r - q.val : ℕ) : ℝ) * (t q.succ - t q.castSucc) := by
    intro q
    refine sum_interLen_le_of_card_active_le s
      (fun idx ↦ (S.pieces[idx]).start) (fun idx ↦ (S.pieces[idx]).stop)
      (ht_mono (Fin.le_of_lt q.castSucc_lt_succ)) fun x hxq _ ↦ ?_
    let A := s.filter (fun idx ↦ (S.pieces[idx]).start ≤ x ∧ x < (S.pieces[idx]).stop)
    by_cases hq0 : q.val = 0
    · rw [hq0, Nat.sub_zero]
      have hinj : Set.InjOn (fun idx : Fin S.pieces.length ↦ (S.pieces[idx]).job) A := by
        intro a ha b hb hab
        by_contra hne
        simp only [A, mem_coe, mem_filter] at ha hb
        exact Set.disjoint_left.mp (S.job_disjoint a b hne hab) ha.2 hb.2
      have hmaps : Set.MapsTo (fun idx : Fin S.pieces.length ↦ (S.pieces[idx]).job)
          A (univ.filter fun j : Fin n ↦ j.val < r) := by
        intro idx hidx
        have hs_mem : idx ∈ s := (mem_filter.mp (mem_coe.mp hidx)).1
        simpa [s] using hs_mem
      have hcard_le : A.card ≤ (univ.filter (fun j : Fin n ↦ j.val < r)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
      have hcard_eq : (univ.filter (fun j : Fin n ↦ j.val < r)).card = r := by
        have hEq : (univ.filter fun j : Fin n ↦ j.val < r) =
            (Finset.range r).attach.image
              (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) hrn⟩) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
        rw [hEq, card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      exact hcard_le.trans_eq hcard_eq
    · have htq : t q.castSucc = S.load ⟨r - q.val, by omega⟩ := by
        simp only [t, Fin.val_castSucc, hq0, ↓reduceDIte]
      have hinj : Set.InjOn (fun idx : Fin S.pieces.length ↦ (S.pieces[idx]).machine) A := by
        intro a ha b hb hab
        by_contra hne
        simp only [A, mem_coe, mem_filter] at ha hb
        exact Set.disjoint_left.mp (S.machine_disjoint a b hne hab) ha.2 hb.2
      have hmaps : Set.MapsTo (fun idx : Fin S.pieces.length ↦ (S.pieces[idx]).machine)
          A (univ.filter fun i : Fin m ↦ i.val < r - q.val) := by
        intro idx hidx
        simp only [A, mem_coe, mem_filter] at hidx
        simp only [mem_coe, mem_filter, mem_univ, true_and]
        by_contra hge
        push Not at hge
        have hle1 : S.load (S.pieces[idx]).machine ≤ S.load ⟨r - q.val, by omega⟩ :=
          hL_anti (Fin.le_def.mpr hge)
        have hle2 : (S.pieces[idx]).stop ≤ S.load (S.pieces[idx]).machine :=
          S.stop_le_load idx rfl
        linarith [hidx.2.2]
      have hcard_le : A.card ≤ (univ.filter (fun i : Fin m ↦ i.val < r - q.val)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
      have hcard_eq : (univ.filter (fun i : Fin m ↦ i.val < r - q.val)).card = r - q.val := by
        have hEq : (univ.filter fun i : Fin m ↦ i.val < r - q.val) =
            (Finset.range (r - q.val)).attach.image
              (fun y ↦ ⟨y.1, by have := Finset.mem_range.mp y.2; omega⟩) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
        rw [hEq, card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      exact hcard_le.trans_eq hcard_eq
  have hsum_t : ∑ q : Fin r, t q.succ = TauCeti.prefixSum r S.load := by
    rw [TauCeti.prefixSum_eq_sum_castLE hrm]
    have hreidx : ∀ q : Fin r, t q.succ = S.load (Fin.castLE hrm q.rev) := by
      intro q
      simp only [t, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Fin.castLE, Fin.rev]
    simp_rw [hreidx]
    exact Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_bijective)
      (fun j : Fin r ↦ S.load (Fin.castLE hrm j))
  calc TauCeti.prefixSum r p
      = ∑ idx ∈ s, ((S.pieces[idx]).stop - (S.pieces[idx]).start) := hsum_pieces
    _ = ∑ idx ∈ s, interLen (S.pieces[idx]).start (S.pieces[idx]).stop
          (t 0) (t ⟨r, Nat.lt_succ_self r⟩) := sum_congr rfl hpiece_eq
    _ = ∑ idx ∈ s, ∑ q : Fin r, interLen (S.pieces[idx]).start (S.pieces[idx]).stop
          (t q.castSucc) (t q.succ) :=
        sum_congr rfl fun idx _ ↦ interLen_sum_chain t ht_mono _ _
    _ = ∑ q : Fin r, ∑ idx ∈ s, interLen (S.pieces[idx]).start (S.pieces[idx]).stop
          (t q.castSucc) (t q.succ) := sum_comm
    _ ≤ ∑ q : Fin r, ((r - q.val : ℕ) : ℝ) * (t q.succ - t q.castSucc) :=
        sum_le_sum fun q _ ↦ hstep q
    _ = ∑ q : Fin r, t q.succ := weighted_diff_chain t ht0
    _ = TauCeti.prefixSum r S.load := hsum_t

/-! ### Algorithm `MCR` and McNaughton wrap construction -/

/-- Existence of the `MCR` cutoff `i₀` for sorted jobs `p_0 ≥ ⋯ ≥ p_{n-1} ≥ 0` on `m ≥ 1`
identical machines. -/
private theorem exists_mcr_cutoff {m n : ℕ} (hm : 0 < m) {p : Fin n → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ j, 0 ≤ p j) :
    ∃ i₀ : ℕ, i₀ ≤ n ∧ i₀ < m ∧
      (∀ j : Fin n, i₀ ≤ j.val →
        p j ≤ (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ)) ∧
      (∀ j : Fin n, j.val < i₀ →
        (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ) ≤ p j) := by
  classical
  -- Induction on the first index `i` where `i = n` or `p i ≤ tailSum i / (m - i)`.
  let P : ℕ → Prop := fun i ↦
    i ≤ n ∧ i < m ∧
      (∀ j : Fin n, j.val < i →
        (∑ l : Fin n with j.val ≤ l.val, p l) / ((m - j.val : ℕ) : ℝ) < p j)
  have hP0 : P 0 := ⟨Nat.zero_le n, hm, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  let S : Finset ℕ := (Finset.range m).filter P
  have hS_ne : S.Nonempty := ⟨0, mem_filter.mpr ⟨Finset.mem_range.mpr hm, hP0⟩⟩
  let i₀ := S.max' hS_ne
  have hi₀_P : P i₀ := (mem_filter.mp (max'_mem S hS_ne)).2
  rcases hi₀_P with ⟨hi₀_n, hi₀_m, hi₀_lt⟩
  have htail_bound : ∀ j : Fin n, i₀ ≤ j.val →
      p j ≤ (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ) := by
    intro j hj
    have hmain : p ⟨i₀, by omega⟩ ≤
        (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hi₀1_m : i₀ + 1 < m := by
        by_contra hge
        have heq : m - i₀ = 1 := by omega
        rw [heq, Nat.cast_one, div_one] at hgt
        have hmem : (⟨i₀, by omega⟩ : Fin n) ∈ univ.filter (fun l : Fin n ↦ i₀ ≤ l.val) := by
          simp
        have hle := single_le_sum (fun l _ ↦ hp_nonneg l) hmem
        linarith
      have hi₀_lt_n : i₀ < n := lt_of_le_of_lt hj j.isLt
      have hP_succ : P (i₀ + 1) := by
        refine ⟨by omega, hi₀1_m, fun j' hj' ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
        · exact hi₀_lt j' hlt
        · have hj'eq : j' = ⟨i₀, hi₀_lt_n⟩ := Fin.ext heq
          rw [hj'eq]
          exact hgt
      have hmem_succ : i₀ + 1 ∈ S := mem_filter.mpr ⟨Finset.mem_range.mpr hi₀1_m, hP_succ⟩
      have hle_max := le_max' S (i₀ + 1) hmem_succ
      omega
    exact (hp_anti (Fin.le_def.mpr hj)).trans hmain
  have hhead_bound : ∀ j : Fin n, j.val < i₀ →
      (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ) ≤ p j := by
    intro j hj
    have hi₀_pos : 0 < i₀ := Nat.pos_of_ne_zero (by omega)
    let prev : Fin n := ⟨i₀ - 1, by omega⟩
    have hprev_lt : prev.val < i₀ := by dsimp [prev]; omega
    have hstrict := hi₀_lt prev hprev_lt
    have hsplit : ∑ l : Fin n with prev.val ≤ l.val, p l =
        p prev + ∑ l : Fin n with i₀ ≤ l.val, p l := by
      have hEq : (univ.filter fun l : Fin n ↦ prev.val ≤ l.val) =
          insert prev (univ.filter fun l : Fin n ↦ i₀ ≤ l.val) := by
        ext l
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, prev]
        omega
      rw [hEq, sum_insert (by simp [prev]; omega)]
    rw [hsplit] at hstrict
    have hpos1 : (0 : ℝ) < ((m - prev.val : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - prev.val by dsimp [prev]; omega)
    have hpos2 : (0 : ℝ) < ((m - i₀ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - i₀ by omega)
    have hmul := (div_lt_iff₀ hpos1).mp hstrict
    have hcast : ((m - prev.val : ℕ) : ℝ) = ((m - i₀ : ℕ) : ℝ) + 1 := by
      have : m - prev.val = (m - i₀) + 1 := by dsimp [prev]; omega
      exact_mod_cast this
    rw [hcast] at hmul
    have hdiv : (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ) ≤ p prev := by
      rw [div_le_iff₀ hpos2]
      linarith
    exact hdiv.trans (hp_anti (Fin.le_def.mpr (by dsimp [prev]; omega)))
  exact ⟨i₀, hi₀_n, hi₀_m, htail_bound, hhead_bound⟩

/-- Cumulative tail offset `∑_{i₀ ≤ l < k} p l` for McNaughton wrapping. -/
private noncomputable def mcrT {n : ℕ} (p : Fin n → ℝ) (i₀ k : ℕ) : ℝ :=
  ∑ l : Fin n with i₀ ≤ l.val ∧ l.val < k, p l

private noncomputable def mcrSlotStart {m n : ℕ} (p : Fin n → ℝ) (i₀ : ℕ) (D : ℝ)
    (i : Fin m) (j : Fin n) : ℝ :=
  if i.val < i₀ then 0
  else max (mcrT p i₀ j.val) (((i.val - i₀ : ℕ) : ℝ) * D) - ((i.val - i₀ : ℕ) : ℝ) * D

private noncomputable def mcrSlotStop {m n : ℕ} (p : Fin n → ℝ) (i₀ : ℕ) (D : ℝ)
    (i : Fin m) (j : Fin n) : ℝ :=
  if i.val < i₀ then (if i.val = j.val then p j else 0)
  else min (mcrT p i₀ (j.val + 1)) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) -
    ((i.val - i₀ : ℕ) : ℝ) * D

private def mcrSlotActive {m n : ℕ} (p : Fin n → ℝ) (i₀ : ℕ) (D : ℝ)
    (i : Fin m) (j : Fin n) : Prop :=
  if i.val < i₀ then i.val = j.val ∧ 0 < p j
  else i₀ ≤ j.val ∧ mcrSlotStart p i₀ D i j < mcrSlotStop p i₀ D i j

private theorem mcrSlot_dur_pos {m n : ℕ} {p : Fin n → ℝ} {i₀ : ℕ} {D : ℝ}
    (i : Fin m) (j : Fin n) (hact : mcrSlotActive p i₀ D i j) :
    0 < mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j := by
  simp only [mcrSlotActive] at hact
  split_ifs at hact with hi
  · simp only [mcrSlotStart, mcrSlotStop, hi, ↓reduceIte]
    simp only [hact.1, ↓reduceIte]
    linarith [hact.2]
  · linarith [hact.2]

private theorem exists_mcr_pieces {m n : ℕ} (p : Fin n → ℝ) (i₀ : ℕ) (D : ℝ) :
    ∃ pcs : List (ExecPiece m n),
      (∀ a b : Fin pcs.length,
        (pcs[a]).machine = (pcs[b]).machine → (pcs[a]).job = (pcs[b]).job → a = b) ∧
      (∀ e : ExecPiece m n, e ∈ pcs ↔
        ∃ (i : Fin m) (j : Fin n) (_ : mcrSlotActive p i₀ D i j),
          e.machine = i ∧ e.job = j ∧
          e.start = mcrSlotStart p i₀ D i j ∧ e.stop = mcrSlotStop p i₀ D i j) := by
  classical
  let pairs : List (Fin m × Fin n) := (List.finRange m).flatMap fun i ↦
    (List.finRange n).map fun j ↦ (i, j)
  have hpairs_nodup : pairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ ↦ (List.nodup_finRange n).map
      (fun a b h ↦ by simpa using h), ?_⟩
    exact (List.nodup_finRange m).imp_of_mem fun {a} _ {b} _ hab x hxa hxb ↦ by
      rcases List.mem_map.mp hxa with ⟨ja, _, rfl⟩
      rcases List.mem_map.mp hxb with ⟨jb, _, hEq⟩
      exact hab (Prod.mk.inj hEq).1.symm
  have hpairs_mem : ∀ x : Fin m × Fin n, x ∈ pairs := fun ⟨i, j⟩ ↦
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  let mkPiece : Fin m × Fin n → Option (ExecPiece m n) := fun ⟨i, j⟩ ↦
    if hact : mcrSlotActive p i₀ D i j then
      some ⟨i, j, mcrSlotStart p i₀ D i j, mcrSlotStop p i₀ D i j, by
        simp only [mcrSlotStart]
        split_ifs
        · exact le_rfl
        · linarith [le_max_right (mcrT p i₀ j.val) (((i.val - i₀ : ℕ) : ℝ) * D)], by
        have := mcrSlot_dur_pos i j hact; linarith⟩
    else none
  let pcs : List (ExecPiece m n) := pairs.filterMap mkPiece
  refine ⟨pcs, ?_, ?_⟩
  · have hnodup : (pcs.map fun e ↦ (e.machine, e.job)).Nodup := by
      have hsub : List.Sublist (pcs.map fun e ↦ (e.machine, e.job)) pairs := by
        dsimp only [pcs]
        induction pairs with
        | nil => simp
        | cons hd tl ih =>
          rw [List.filterMap_cons]
          dsimp only [mkPiece]
          by_cases hact : mcrSlotActive p i₀ D hd.1 hd.2
          · simp only [hact, ↓reduceDIte, List.map_cons]
            exact List.Sublist.cons_cons hd ih
          · simp only [hact, ↓reduceDIte]
            exact List.Sublist.cons hd ih
      exact hpairs_nodup.sublist hsub
    intro a b hm' hj'
    have h1 := List.nodup_iff_injective_getElem.mp hnodup
    have ha : a.val < (pcs.map fun e ↦ (e.machine, e.job)).length := by simp
    have hb : b.val < (pcs.map fun e ↦ (e.machine, e.job)).length := by simp
    have heq : (pcs.map fun e ↦ (e.machine, e.job))[a.val]'ha =
        (pcs.map fun e ↦ (e.machine, e.job))[b.val]'hb := by
      simp only [List.getElem_map]
      exact Prod.ext hm' hj'
    have hfin : (⟨a.val, ha⟩ : Fin (pcs.map fun e ↦ (e.machine, e.job)).length) = ⟨b.val, hb⟩ :=
      @h1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ heq
    have hval : a.val = b.val :=
      congrArg (fun x : Fin (pcs.map fun e ↦ (e.machine, e.job)).length ↦ x.val) hfin
    exact Fin.ext hval
  · intro e
    simp only [pcs, List.mem_filterMap]
    constructor
    · rintro ⟨⟨i, j⟩, _, hmk⟩
      dsimp only [mkPiece] at hmk
      by_cases hact : mcrSlotActive p i₀ D i j
      · simp only [hact, ↓reduceDIte] at hmk
        have hEq := Option.some.inj hmk
        exact ⟨i, j, hact, by rw [← hEq], by rw [← hEq], by rw [← hEq], by rw [← hEq]⟩
      · simp only [hact, ↓reduceDIte] at hmk
        exact absurd hmk (by simp)
    · rintro ⟨i, j, hact, hm', hj', hs', he'⟩
      refine ⟨(i, j), hpairs_mem (i, j), ?_⟩
      dsimp only [mkPiece]
      simp only [hact, ↓reduceDIte]
      congr 1
      ext <;> simp [hm', hj', hs', he']

private theorem mcr_tail_sum_dur {m n : ℕ} {p : Fin n → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j)
    {i₀ : ℕ} (hi₀_m : i₀ < m)
    [∀ i : Fin m, ∀ j : Fin n, Decidable (mcrSlotActive p i₀
      ((∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ)) i j)] :
    let D := (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ)
    ∀ j : Fin n, i₀ ≤ j.val →
      ∑ i : Fin m, (if mcrSlotActive p i₀ D i j then
        mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j else 0) = p j := by
  intro D j hj
  have hm_sub_pos : 0 < m - i₀ := by omega
  have hm_sub_posR : (0 : ℝ) < ((m - i₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hm_sub_pos
  have hD_nonneg : 0 ≤ D :=
    div_nonneg (sum_nonneg fun l _ ↦ hp_nonneg l) (le_of_lt hm_sub_posR)
  have hT_nonneg : ∀ k, 0 ≤ mcrT p i₀ k := fun k ↦ sum_nonneg fun l _ ↦ hp_nonneg l
  have hT_step : mcrT p i₀ (j.val + 1) = mcrT p i₀ j.val + p j := by
    simp only [mcrT]
    have hEq : (univ.filter fun l : Fin n ↦ i₀ ≤ l.val ∧ l.val < j.val + 1) =
        insert j (univ.filter fun l : Fin n ↦ i₀ ≤ l.val ∧ l.val < j.val) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hEq, sum_insert (by simp), add_comm]
  have hT_le_total : mcrT p i₀ (j.val + 1) ≤ ((m - i₀ : ℕ) : ℝ) * D := by
    have hmul : ((m - i₀ : ℕ) : ℝ) * D = ∑ l : Fin n with i₀ ≤ l.val, p l :=
      mul_div_cancel₀ _ (ne_of_gt hm_sub_posR)
    rw [hmul]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun l _ _ ↦ hp_nonneg l)
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact hl.1
  have hslot_eq_interLen : ∀ (i : Fin m), i₀ ≤ i.val →
      (if mcrSlotActive p i₀ D i j then
        mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j else 0) =
        interLen (mcrT p i₀ j.val) (mcrT p i₀ (j.val + 1))
          (((i.val - i₀ : ℕ) : ℝ) * D) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) := by
    intro i hi
    have hnot : ¬ i.val < i₀ := by omega
    simp only [mcrSlotActive, mcrSlotStart, mcrSlotStop, hnot, ↓reduceIte, interLen_eq]
    split_ifs with hact
    · have hdiff : min (mcrT p i₀ (j.val + 1)) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) -
          max (mcrT p i₀ j.val) (((i.val - i₀ : ℕ) : ℝ) * D) =
          (min (mcrT p i₀ (j.val + 1)) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) -
            ((i.val - i₀ : ℕ) : ℝ) * D) -
          (max (mcrT p i₀ j.val) (((i.val - i₀ : ℕ) : ℝ) * D) - ((i.val - i₀ : ℕ) : ℝ) * D) := by
        ring
      rw [← hdiff]
      exact (max_eq_right (by linarith [hact.2])).symm
    · have hle : min (mcrT p i₀ (j.val + 1)) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) -
          max (mcrT p i₀ j.val) (((i.val - i₀ : ℕ) : ℝ) * D) ≤ 0 := by
        have h2 : ¬ (max (mcrT p i₀ j.val) (((i.val - i₀ : ℕ) : ℝ) * D) -
              ((i.val - i₀ : ℕ) : ℝ) * D <
            min (mcrT p i₀ (j.val + 1)) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) -
              ((i.val - i₀ : ℕ) : ℝ) * D) := fun hlt ↦ hact ⟨hj, hlt⟩
        linarith
      exact (max_eq_left hle).symm
  have hhead0 : ∀ i : Fin m, i.val < i₀ → ¬ mcrSlotActive p i₀ D i j := by
    intro i hi hact
    simp only [mcrSlotActive, hi, ↓reduceIte] at hact
    omega
  have hsplit : ∑ i : Fin m, (if mcrSlotActive p i₀ D i j then
        mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j else 0) =
      ∑ i : Fin m with i₀ ≤ i.val,
        interLen (mcrT p i₀ j.val) (mcrT p i₀ (j.val + 1))
          (((i.val - i₀ : ℕ) : ℝ) * D) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m ↦ i₀ ≤ i.val)]
    have hzero : ∑ i ∈ univ.filter (fun i : Fin m ↦ ¬ i₀ ≤ i.val),
        (if mcrSlotActive p i₀ D i j then
          mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j else 0) = 0 :=
      sum_eq_zero fun i hi ↦ by
        have hlt : i.val < i₀ := by
          simp only [mem_filter, mem_univ, true_and] at hi; omega
        simp [hhead0 i hlt]
    rw [hzero, add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    exact hslot_eq_interLen i (mem_filter.mp hi).2
  rw [hsplit]
  let e : Fin (m - i₀) → Fin m := fun r ↦ ⟨i₀ + r.val, by omega⟩
  have hbij : ∑ i : Fin m with i₀ ≤ i.val,
      interLen (mcrT p i₀ j.val) (mcrT p i₀ (j.val + 1))
        (((i.val - i₀ : ℕ) : ℝ) * D) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) =
      ∑ r : Fin (m - i₀),
        interLen (mcrT p i₀ j.val) (mcrT p i₀ (j.val + 1))
          ((r.val : ℝ) * D) (((r.val + 1 : ℕ) : ℝ) * D) := by
    symm
    refine sum_nbij e (fun r _ ↦ by simp [e])
      (fun a _ b _ hab ↦ Fin.ext (by
        have := congrArg Fin.val hab; dsimp [e] at this; omega))
      (fun i hi ↦ ?_) (fun r _ ↦ by
        have hsub : (e r).val - i₀ = r.val := by dsimp [e]; omega
        simp [hsub])
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hi
    exact ⟨⟨i.val - i₀, by omega⟩, mem_coe.mpr (mem_univ _), Fin.ext (by dsimp [e]; omega)⟩
  rw [hbij]
  let grid : Fin (m - i₀ + 1) → ℝ := fun r ↦ (r.val : ℝ) * D
  have hgrid_mono : Monotone grid := fun a b hab ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp hab)) hD_nonneg
  have hchain := (interLen_sum_chain grid hgrid_mono (mcrT p i₀ j.val) (mcrT p i₀ (j.val + 1))).symm
  have hchain' : ∑ r : Fin (m - i₀),
      interLen (mcrT p i₀ j.val) (mcrT p i₀ (j.val + 1))
        ((r.val : ℝ) * D) (((r.val + 1 : ℕ) : ℝ) * D) =
      interLen (mcrT p i₀ j.val) (mcrT p i₀ (j.val + 1)) 0 (((m - i₀ : ℕ) : ℝ) * D) := by
    simpa [grid] using hchain
  rw [hchain', interLen_eq, min_eq_left hT_le_total, max_eq_left (hT_nonneg j.val),
    hT_step, add_sub_cancel_left, max_eq_right (hp_nonneg j)]

private theorem mcr_machine_disjoint {m n : ℕ} {p : Fin n → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j)
    {i₀ : ℕ} {D : ℝ} {pcs : List (ExecPiece m n)}
    (hpcs_pair_inj : ∀ a b : Fin pcs.length,
      (pcs[a]).machine = (pcs[b]).machine → (pcs[a]).job = (pcs[b]).job → a = b)
    (hpcs_mem : ∀ e : ExecPiece m n, e ∈ pcs ↔
      ∃ (i : Fin m) (j : Fin n) (_ : mcrSlotActive p i₀ D i j),
        e.machine = i ∧ e.job = j ∧
        e.start = mcrSlotStart p i₀ D i j ∧ e.stop = mcrSlotStop p i₀ D i j) :
    ∀ a b : Fin pcs.length, a ≠ b → (pcs[a]).machine = (pcs[b]).machine →
      Disjoint (Set.Ico (pcs[a]).start (pcs[a]).stop)
        (Set.Ico (pcs[b]).start (pcs[b]).stop) := by
  have hT_mono : Monotone (mcrT p i₀) := fun x y hxy ↦
    sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
      simp only [mem_filter, mem_univ, true_and] at hl ⊢; omega) (fun l _ _ ↦ hp_nonneg l)
  intro a b hab hm_eq
  rcases (hpcs_mem (pcs[a])).mp (List.getElem_mem a.isLt) with
    ⟨ia, ja, hact_a, hma, hja, hsa, hea⟩
  rcases (hpcs_mem (pcs[b])).mp (List.getElem_mem b.isLt) with
    ⟨ib, jb, hact_b, hmb, hjb, hsb, heb⟩
  have hib : ia = ib := hma.symm.trans (hm_eq.trans hmb)
  subst hib
  have hjne : ja ≠ jb := fun heq ↦ hab (hpcs_pair_inj a b hm_eq (hja.trans (heq.trans hjb.symm)))
  rw [hsa, hea, hsb, heb]
  by_cases hia : ia.val < i₀
  · simp only [mcrSlotActive, hia, ↓reduceIte] at hact_a hact_b
    exact absurd (Fin.ext (hact_a.1.symm.trans hact_b.1)) hjne
  · simp only [mcrSlotActive, hia, ↓reduceIte] at hact_a hact_b
    simp only [mcrSlotStart, mcrSlotStop, hia, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · have hle : mcrT p i₀ (ja.val + 1) ≤ mcrT p i₀ jb.val := hT_mono (Nat.succ_le_of_lt hlt)
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have h1 : x < mcrT p i₀ (ja.val + 1) - ((ia.val - i₀ : ℕ) : ℝ) * D :=
          lt_of_lt_of_le hx1.2 (sub_le_sub_right (min_le_left _ _) _)
        have h2 : mcrT p i₀ jb.val - ((ia.val - i₀ : ℕ) : ℝ) * D ≤ x :=
          le_trans (sub_le_sub_right (le_max_left _ _) _) hx2.1
        linarith
    · have hle : mcrT p i₀ (jb.val + 1) ≤ mcrT p i₀ ja.val := hT_mono (Nat.succ_le_of_lt hgt)
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have h1 : x < mcrT p i₀ (jb.val + 1) - ((ia.val - i₀ : ℕ) : ℝ) * D :=
          lt_of_lt_of_le hx2.2 (sub_le_sub_right (min_le_left _ _) _)
        have h2 : mcrT p i₀ ja.val - ((ia.val - i₀ : ℕ) : ℝ) * D ≤ x :=
          le_trans (sub_le_sub_right (le_max_left _ _) _) hx1.1
        linarith

private theorem mcr_job_disjoint {m n : ℕ} {p : Fin n → ℝ}
    {i₀ : ℕ} {D : ℝ} (hD_nonneg : 0 ≤ D)
    (htail : ∀ j : Fin n, i₀ ≤ j.val → p j ≤ D)
    {pcs : List (ExecPiece m n)}
    (hpcs_pair_inj : ∀ a b : Fin pcs.length,
      (pcs[a]).machine = (pcs[b]).machine → (pcs[a]).job = (pcs[b]).job → a = b)
    (hpcs_mem : ∀ e : ExecPiece m n, e ∈ pcs ↔
      ∃ (i : Fin m) (j : Fin n) (_ : mcrSlotActive p i₀ D i j),
        e.machine = i ∧ e.job = j ∧
        e.start = mcrSlotStart p i₀ D i j ∧ e.stop = mcrSlotStop p i₀ D i j) :
    ∀ a b : Fin pcs.length, a ≠ b → (pcs[a]).job = (pcs[b]).job →
      Disjoint (Set.Ico (pcs[a]).start (pcs[a]).stop)
        (Set.Ico (pcs[b]).start (pcs[b]).stop) := by
  have hT_step : ∀ j : Fin n, i₀ ≤ j.val → mcrT p i₀ (j.val + 1) = mcrT p i₀ j.val + p j := by
    intro j hj
    simp only [mcrT]
    have hEq : (univ.filter fun l : Fin n ↦ i₀ ≤ l.val ∧ l.val < j.val + 1) =
        insert j (univ.filter fun l : Fin n ↦ i₀ ≤ l.val ∧ l.val < j.val) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hEq, sum_insert (by simp), add_comm]
  intro a b hab hj_eq
  rcases (hpcs_mem (pcs[a])).mp (List.getElem_mem a.isLt) with
    ⟨ia, ja, hact_a, hma, hja, hsa, hea⟩
  rcases (hpcs_mem (pcs[b])).mp (List.getElem_mem b.isLt) with
    ⟨ib, jb, hact_b, hmb, hjb, hsb, heb⟩
  have hjb_eq : ja = jb := hja.symm.trans (hj_eq.trans hjb)
  subst hjb_eq
  have hine : ia ≠ ib := fun heq ↦ hab (hpcs_pair_inj a b (hma.trans (heq.trans hmb.symm)) hj_eq)
  rw [hsa, hea, hsb, heb]
  by_cases hjlt : ja.val < i₀
  · have h1 : ia.val < i₀ := by
      by_contra hge
      simp only [mcrSlotActive, hge, ↓reduceIte] at hact_a
      omega
    have h2 : ib.val < i₀ := by
      by_contra hge
      simp only [mcrSlotActive, hge, ↓reduceIte] at hact_b
      omega
    simp only [mcrSlotActive, h1, ↓reduceIte] at hact_a
    simp only [mcrSlotActive, h2, ↓reduceIte] at hact_b
    exact absurd (Fin.ext (hact_a.1.trans hact_b.1.symm)) hine
  · have hjge : i₀ ≤ ja.val := by omega
    have h1 : ¬ ia.val < i₀ := by
      intro hlt; simp only [mcrSlotActive, hlt, ↓reduceIte] at hact_a; omega
    have h2 : ¬ ib.val < i₀ := by
      intro hlt; simp only [mcrSlotActive, hlt, ↓reduceIte] at hact_b; omega
    simp only [mcrSlotActive, h1, ↓reduceIte] at hact_a
    simp only [mcrSlotActive, h2, ↓reduceIte] at hact_b
    simp only [mcrSlotStart, mcrSlotStop, h1, h2, ↓reduceIte] at hact_a hact_b ⊢
    have hp_le_D : mcrT p i₀ (ja.val + 1) - mcrT p i₀ ja.val ≤ D := by
      rw [hT_step ja hjge, add_sub_cancel_left]
      exact htail ja hjge
    have hsep : ∀ (u v : Fin m), ¬ u.val < i₀ → ¬ v.val < i₀ → u.val < v.val →
        (max (mcrT p i₀ ja.val) (((u.val - i₀ : ℕ) : ℝ) * D) - ((u.val - i₀ : ℕ) : ℝ) * D <
          min (mcrT p i₀ (ja.val + 1)) ((((u.val - i₀) + 1 : ℕ) : ℝ) * D) -
            ((u.val - i₀ : ℕ) : ℝ) * D) →
        (max (mcrT p i₀ ja.val) (((v.val - i₀ : ℕ) : ℝ) * D) - ((v.val - i₀ : ℕ) : ℝ) * D <
          min (mcrT p i₀ (ja.val + 1)) ((((v.val - i₀) + 1 : ℕ) : ℝ) * D) -
            ((v.val - i₀ : ℕ) : ℝ) * D) →
        min (mcrT p i₀ (ja.val + 1)) ((((v.val - i₀) + 1 : ℕ) : ℝ) * D) -
            ((v.val - i₀ : ℕ) : ℝ) * D ≤
          max (mcrT p i₀ ja.val) (((u.val - i₀ : ℕ) : ℝ) * D) -
            ((u.val - i₀ : ℕ) : ℝ) * D := by
      intro u v hu hv huv hact_u hact_v
      have h1 : mcrT p i₀ ja.val < (((u.val - i₀) + 1 : ℕ) : ℝ) * D := by
        have := lt_of_le_of_lt (sub_le_sub_right (le_max_left _ _) _) hact_u
        have := lt_of_lt_of_le this (sub_le_sub_right (min_le_right _ _) _)
        linarith
      have h2 : ((v.val - i₀ : ℕ) : ℝ) * D < mcrT p i₀ (ja.val + 1) := by
        have := lt_of_le_of_lt (sub_le_sub_right (le_max_right _ _) _) hact_v
        have := lt_of_lt_of_le this (sub_le_sub_right (min_le_left _ _) _)
        linarith
      have hvu : ((u.val - i₀ : ℕ) : ℝ) + 1 ≤ ((v.val - i₀ : ℕ) : ℝ) := by
        have : (u.val - i₀) + 1 ≤ v.val - i₀ := by omega
        exact_mod_cast this
      have hD_mul : (((u.val - i₀ : ℕ) : ℝ) + 1) * D ≤ ((v.val - i₀ : ℕ) : ℝ) * D :=
        mul_le_mul_of_nonneg_right hvu hD_nonneg
      have hmin_le : min (mcrT p i₀ (ja.val + 1)) ((((v.val - i₀) + 1 : ℕ) : ℝ) * D) ≤
          mcrT p i₀ (ja.val + 1) := min_le_left _ _
      have hmax_ge : mcrT p i₀ ja.val ≤ max (mcrT p i₀ ja.val) (((u.val - i₀ : ℕ) : ℝ) * D) :=
        le_max_left _ _
      linarith
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hine) with hlt | hgt
    · have hle := hsep ia ib h1 h2 hlt hact_a.2 hact_b.2
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]
    · have hle := hsep ib ia h2 h1 hgt hact_b.2 hact_a.2
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

/-- Explicit McNaughton wrap construction of a preemptive schedule on `m` identical machines
achieving `S.load i ≤ p i` for `i < i₀` and `S.load i ≤ D` for `i ≥ i₀`. -/
private theorem exists_mcr_schedule {m n : ℕ} (hm : 0 < m) {p : Fin n → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) {i₀ : ℕ} (hi₀_n : i₀ ≤ n) (hi₀_m : i₀ < m)
    (htail : ∀ j : Fin n, i₀ ≤ j.val →
      p j ≤ (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ)) :
    let D := (∑ l : Fin n with i₀ ≤ l.val, p l) / ((m - i₀ : ℕ) : ℝ)
    ∃ S : PreemptiveSchedule (fun (_ : Fin m) j ↦ p j),
      (∀ i : Fin m, (hi : i.val < i₀) → S.load i ≤ p ⟨i.val, lt_of_lt_of_le hi hi₀_n⟩) ∧
      (∀ i : Fin m, i₀ ≤ i.val → S.load i ≤ D) := by
  classical
  intro D
  have hm_sub_pos : 0 < m - i₀ := by omega
  have hm_sub_posR : (0 : ℝ) < ((m - i₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hm_sub_pos
  have hD_nonneg : 0 ≤ D :=
    div_nonneg (sum_nonneg fun l _ ↦ hp_nonneg l) (le_of_lt hm_sub_posR)
  rcases exists_mcr_pieces (m := m) p i₀ D with ⟨pcs, hpcs_pair_inj, hpcs_mem⟩
  have htail_sum_dur := mcr_tail_sum_dur (m := m) hp_nonneg hi₀_m
  let frac : Fin m → Fin n → ℝ := fun i j ↦
    if hpos : 0 < p j then
      (if mcrSlotActive p i₀ D i j then
        (mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j) / p j else 0)
    else
      if i = ⟨0, hm⟩ then 1 else 0
  refine ⟨{
    pieces := pcs
    frac := frac
    frac_nonneg := fun i j ↦ by
      dsimp only [frac]
      split_ifs with hpos hact
      · exact div_nonneg (le_of_lt (mcrSlot_dur_pos i j hact)) (le_of_lt hpos)
      · exact le_rfl
      · exact zero_le_one
      · exact le_rfl
    frac_sum := fun j ↦ by
      dsimp only [frac]
      split_ifs with hpos
      · by_cases hj : j.val < i₀
        · let i_j : Fin m := ⟨j.val, lt_trans hj hi₀_m⟩
          rw [sum_eq_single i_j]
          · have hact : mcrSlotActive p i₀ D i_j j := by
              simp [mcrSlotActive, i_j, hj, hpos]
            simp only [hact, ↓reduceIte, mcrSlotStart, mcrSlotStop, i_j, hj, sub_zero]
            exact div_self (ne_of_gt hpos)
          · intro i _ hne
            have hnot : ¬ mcrSlotActive p i₀ D i j := by
              simp only [mcrSlotActive]
              split_ifs with hi
              · rintro ⟨heq, _⟩
                exact hne (Fin.ext heq)
              · rintro ⟨hge, _⟩
                omega
            simp only [hnot, ↓reduceIte]
          · intro h; exact absurd (mem_univ _) h
        · have hjge : i₀ ≤ j.val := by omega
          have hterm : ∀ i : Fin m,
              (if mcrSlotActive p i₀ D i j then
                (mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j) / p j else 0) =
                (if mcrSlotActive p i₀ D i j then
                  mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j else 0) / p j := fun i ↦ by
            split_ifs <;> simp
          simp_rw [hterm, ← Finset.sum_div]
          have hsum_j : ∑ i : Fin m, (if mcrSlotActive p i₀ D i j then
              mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j else 0) = p j :=
            htail_sum_dur j hjge
          rw [hsum_j, div_self (ne_of_gt hpos)]
      · simp
    machine_disjoint := mcr_machine_disjoint hp_nonneg hpcs_pair_inj hpcs_mem
    job_disjoint := mcr_job_disjoint hD_nonneg htail hpcs_pair_inj hpcs_mem
    duration_eq := ?_ }, ?_, ?_⟩
  · -- duration_eq
    intro i j
    by_cases hact : mcrSlotActive p i₀ D i j
    · let e : ExecPiece m n := ⟨i, j, mcrSlotStart p i₀ D i j, mcrSlotStop p i₀ D i j, by
          simp only [mcrSlotStart]
          split_ifs
          · exact le_rfl
          · linarith [le_max_right (mcrT p i₀ j.val) (((i.val - i₀ : ℕ) : ℝ) * D)], by
          have := mcrSlot_dur_pos i j hact; linarith⟩
      have he_mem : e ∈ pcs := (hpcs_mem e).mpr ⟨i, j, hact, rfl, rfl, rfl, rfl⟩
      rcases List.getElem_of_mem he_mem with ⟨idx, hidx, hval⟩
      let k₀ : Fin pcs.length := ⟨idx, hidx⟩
      have hfilt : (univ.filter fun k : Fin pcs.length ↦
          (pcs[k]).machine = i ∧ (pcs[k]).job = j) = {k₀} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hkm, hkj⟩
          exact hpcs_pair_inj k k₀ (by rw [hkm]; dsimp [k₀]; rw [hval])
            (by rw [hkj]; dsimp [k₀]; rw [hval])
        · rintro rfl
          dsimp [k₀]
          rw [hval]
          exact ⟨rfl, rfl⟩
      rw [hfilt, sum_singleton]
      change (pcs[idx]'hidx).stop - (pcs[idx]'hidx).start = frac i j * p j
      rw [hval]
      dsimp only [e, frac]
      have hp_pos : 0 < p j := by
        by_contra hle
        have hp0 : p j = 0 := le_antisymm (not_lt.mp hle) (hp_nonneg j)
        have hact0 := hact
        simp only [mcrSlotActive] at hact0
        split_ifs at hact0 with hi
        · linarith [hact0.2]
        · have hdur : 0 < mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j := by linarith [hact0.2]
          have hle_p : mcrSlotStop p i₀ D i j - mcrSlotStart p i₀ D i j ≤ p j := by
            rw [← htail_sum_dur j hact0.1]
            have h1 := single_le_sum (f := fun i' : Fin m ↦
                if mcrSlotActive p i₀ D i' j then
                  mcrSlotStop p i₀ D i' j - mcrSlotStart p i₀ D i' j else 0)
              (fun i' _ ↦ by
                split_ifs with ha'
                · exact le_of_lt (mcrSlot_dur_pos i' j ha')
                · exact le_rfl) (mem_univ i)
            simpa [hact] using h1
          linarith
      simp only [hp_pos, ↓reduceDIte, hact, ↓reduceIte]
      exact (div_mul_cancel₀ _ (ne_of_gt hp_pos)).symm
    · have hfilt : (univ.filter fun k : Fin pcs.length ↦
          (pcs[k]).machine = i ∧ (pcs[k]).job = j) = ∅ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨hkm, hkj⟩
        rcases (hpcs_mem (pcs[k])).mp (List.getElem_mem k.isLt) with
          ⟨i', j', hact', hm_pc, hj_pc, _, _⟩
        have hi' : i' = i := hm_pc.symm.trans hkm
        have hj' : j' = j := hj_pc.symm.trans hkj
        subst hi'; subst hj'
        exact hact hact'
      rw [hfilt, sum_empty]
      dsimp only [frac]
      by_cases hpos : 0 < p j
      · simp [hpos, hact]
      · have hp0 : p j = 0 := le_antisymm (not_lt.mp hpos) (hp_nonneg j)
        simp [hp0]
  · -- Load bound for `i < i₀`
    intro i hi
    refine PreemptiveSchedule.load_le _ i (hp_nonneg _) fun k hkm ↦ ?_
    rcases (hpcs_mem (pcs[k])).mp (List.getElem_mem k.isLt) with
      ⟨i', j', hact', hm', _, _, he'⟩
    have hi' : i' = i := hm'.symm.trans hkm
    rw [he', hi']
    rw [hi'] at hact'
    simp only [mcrSlotActive, hi, ↓reduceIte] at hact'
    simp only [mcrSlotStop, hi, ↓reduceIte]
    simp only [hact'.1, ↓reduceIte]
    exact le_rfl
  · -- Load bound for `i ≥ i₀`
    intro i hi
    refine PreemptiveSchedule.load_le _ i hD_nonneg fun k hkm ↦ ?_
    rcases (hpcs_mem (pcs[k])).mp (List.getElem_mem k.isLt) with
      ⟨i', j', _, hm', _, _, he'⟩
    have hi' : i' = i := hm'.symm.trans hkm
    rw [he', hi']
    have hnot : ¬ i.val < i₀ := by omega
    simp only [mcrSlotStop, hnot, ↓reduceIte]
    have h1 : min (mcrT p i₀ (j'.val + 1)) ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) ≤
        ((((i.val - i₀) + 1 : ℕ) : ℝ) * D) := min_le_right _ _
    have hcast : (((i.val - i₀) + 1 : ℕ) : ℝ) * D - ((i.val - i₀ : ℕ) : ℝ) * D = D := by
      push_cast; ring
    linarith

/-! ### Theorem (`main.tex:499-501`): `WAR(Pm(PP)) = 1` -/

/-- **Theorem** (`main.tex:499-501`): For `m ≥ 1` identical machines under preemptive processing,
`WAR(Pm(PP)) = 1`. -/
theorem theorem_warPmPP_eq_one {m : ℕ} (hm : 0 < m) : warPmPP m = 1 := by
  rw [warPmPP_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun I ↦ ?_
    -- Sort the job sizes in non-increasing order
    let σ := Tuple.sortDesc I.p
    let p' : Fin I.n → ℝ := sortDescVec I.p
    have hp'_anti : Antitone p' := antitone_sortDescVec I.p
    have hp'_nonneg : ∀ j, 0 ≤ p' j := sortDescVec_nonneg I.p_nonneg
    rcases exists_mcr_cutoff hm hp'_anti hp'_nonneg with ⟨i₀, hi₀_n, hi₀_m, htail, hhead⟩
    rcases exists_mcr_schedule hm hp'_nonneg hi₀_n hi₀_m htail with ⟨S', hS'_head, hS'_tail⟩
    -- Re-index jobs in `S'` back from `p' = I.p ∘ σ` to `I.p` via `σ`
    let S : PreemptiveSchedule (fun (_ : Fin m) j ↦ I.p j) :=
      { pieces := S'.pieces.map fun e ↦
          ⟨e.machine, σ e.job, e.start, e.stop, e.start_nonneg, e.start_lt_stop⟩
        frac := fun i j ↦ S'.frac i (σ.symm j)
        frac_nonneg := fun i j ↦ S'.frac_nonneg i (σ.symm j)
        frac_sum := fun j ↦ S'.frac_sum (σ.symm j)
        machine_disjoint := fun a b hab hm_eq ↦ by
          have ha' : a.val < S'.pieces.length := by simpa using a.isLt
          have hb' : b.val < S'.pieces.length := by simpa using b.isLt
          have hne' : (⟨a.val, ha'⟩ : Fin S'.pieces.length) ≠ ⟨b.val, hb'⟩ :=
            fun h ↦ hab (Fin.ext (congrArg (fun x : Fin S'.pieces.length ↦ x.val) h))
          have hm' : (S'.pieces[a.val]'ha').machine = (S'.pieces[b.val]'hb').machine := by
            simpa using hm_eq
          simpa using S'.machine_disjoint ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ hne' hm'
        job_disjoint := fun a b hab hj_eq ↦ by
          have ha' : a.val < S'.pieces.length := by simpa using a.isLt
          have hb' : b.val < S'.pieces.length := by simpa using b.isLt
          have hne' : (⟨a.val, ha'⟩ : Fin S'.pieces.length) ≠ ⟨b.val, hb'⟩ :=
            fun h ↦ hab (Fin.ext (congrArg (fun x : Fin S'.pieces.length ↦ x.val) h))
          have hj' : (S'.pieces[a.val]'ha').job = (S'.pieces[b.val]'hb').job :=
            σ.injective (by simpa using hj_eq)
          simpa using S'.job_disjoint ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ hne' hj'
        duration_eq := fun i j ↦ by
          have hd := S'.duration_eq i (σ.symm j)
          have hp_eq : p' (σ.symm j) = I.p j := by
            dsimp only [p', σ]
            rw [sortDescVec_apply, Equiv.apply_symm_apply]
          rw [hp_eq] at hd
          rw [← hd]
          refine sum_nbij (fun k : Fin (S'.pieces.map _).length ↦
              ⟨k.val, by simpa using k.isLt⟩)
            (fun k hk ↦ by
              simp only [mem_filter, mem_univ, true_and] at hk ⊢
              exact ⟨by simpa using hk.1, by
                have : σ (S'.pieces[k.val]'(by simpa using k.isLt)).job = j := by simpa using hk.2
                exact (Equiv.eq_symm_apply σ).mpr this⟩)
            (fun a _ b _ hab ↦ Fin.ext (congrArg (fun x : Fin S'.pieces.length ↦ x.val) hab))
            (fun k hk ↦ by
              simp only [mem_coe, mem_filter, mem_univ, true_and] at hk
              refine ⟨⟨k.val, by simp⟩, ?_, rfl⟩
              simp only [mem_coe, mem_filter, mem_univ, true_and]
              exact ⟨by simpa using hk.1, by
                have : (S'.pieces[k.val]).job = σ.symm j := hk.2
                simpa using congrArg σ this⟩)
            (fun k _ ↦ by simp) }
    have hload_eq : S.load = S'.load := by
      ext i
      rw [PreemptiveSchedule.load_eq_foldr, PreemptiveSchedule.load_eq_foldr]
      dsimp only [S]
      induction S'.pieces with
      | nil => rfl
      | cons e tl ih => simp [List.map_cons, ih]
    let D := (∑ l : Fin I.n with i₀ ≤ l.val, p' l) / ((m - i₀ : ℕ) : ℝ)
    let Lstar : Fin m → ℝ := fun i ↦
      if hi : i.val < i₀ then p' ⟨i.val, lt_of_lt_of_le hi hi₀_n⟩ else D
    have hLstar_anti : Antitone Lstar := by
      intro a b hab
      simp only [Lstar]
      have hab' : a.val ≤ b.val := Fin.le_def.mp hab
      by_cases hb : b.val < i₀
      · have ha : a.val < i₀ := lt_of_le_of_lt hab' hb
        simp only [hb, ha, ↓reduceDIte]
        exact hp'_anti (Fin.le_def.mpr hab')
      · simp only [hb, ↓reduceDIte]
        by_cases ha : a.val < i₀
        · simp only [ha, ↓reduceDIte]
          exact hhead ⟨a.val, lt_of_lt_of_le ha hi₀_n⟩ ha
        · simp only [ha, ↓reduceDIte]
          exact le_rfl
    have hS_le_Lstar : ∀ i : Fin m, S.load i ≤ Lstar i := by
      intro i
      rw [hload_eq]
      simp only [Lstar]
      split_ifs with hi
      · exact hS'_head i hi
      · exact hS'_tail i (by omega)
    refine (bestPrefixRatio_le_of_mem (mem_loadSetPP_iff.mpr ⟨S, rfl⟩)).trans ?_
    rw [← ENNReal.ofReal_one]
    refine prefixRatio_le_ofReal zero_le_one fun Y hY ↦ ?_
    rw [one_smul]
    rcases mem_loadSetPP_iff.mp hY with ⟨T_raw, rfl⟩
    let T : PreemptiveSchedule (fun (_ : Fin m) j ↦ I.p j) := T_raw
    change prefixSumLe S.load T.load
    refine prefixSumLe_trans (prefixSumLe_of_le hS_le_Lstar) ?_
    -- Re-index `T` by machine permutation `τ = Tuple.sortDesc T.load` and job permutation `σ`
    let τ := Tuple.sortDesc T.load
    let T' : PreemptiveSchedule (fun (_ : Fin m) j ↦ p' j) :=
      { pieces := T.pieces.map fun e ↦
          ⟨τ.symm e.machine, σ.symm e.job, e.start, e.stop, e.start_nonneg, e.start_lt_stop⟩
        frac := fun i j ↦ T.frac (τ i) (σ j)
        frac_nonneg := fun i j ↦ T.frac_nonneg (τ i) (σ j)
        frac_sum := fun j ↦ by
          simpa using (Equiv.sum_comp τ (fun i ↦ T.frac i (σ j))).trans (T.frac_sum (σ j))
        machine_disjoint := fun a b hab hm_eq ↦ by
          have ha' : a.val < T.pieces.length := by simpa using a.isLt
          have hb' : b.val < T.pieces.length := by simpa using b.isLt
          have hne' : (⟨a.val, ha'⟩ : Fin T.pieces.length) ≠ ⟨b.val, hb'⟩ :=
            fun h ↦ hab (Fin.ext (congrArg (fun x : Fin T.pieces.length ↦ x.val) h))
          have hm' : (T.pieces[a.val]'ha').machine = (T.pieces[b.val]'hb').machine := by
            apply τ.symm.injective
            simpa using hm_eq
          simpa using T.machine_disjoint ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ hne' hm'
        job_disjoint := fun a b hab hj_eq ↦ by
          have ha' : a.val < T.pieces.length := by simpa using a.isLt
          have hb' : b.val < T.pieces.length := by simpa using b.isLt
          have hne' : (⟨a.val, ha'⟩ : Fin T.pieces.length) ≠ ⟨b.val, hb'⟩ :=
            fun h ↦ hab (Fin.ext (congrArg (fun x : Fin T.pieces.length ↦ x.val) h))
          have hj' : (T.pieces[a.val]'ha').job = (T.pieces[b.val]'hb').job :=
            σ.symm.injective (by simpa using hj_eq)
          simpa using T.job_disjoint ⟨a.val, ha'⟩ ⟨b.val, hb'⟩ hne' hj'
        duration_eq := fun i j ↦ by
          have hd := T.duration_eq (τ i) (σ j)
          rw [← sortDescVec_apply I.p j] at hd
          rw [← hd]
          refine sum_nbij (fun k : Fin (T.pieces.map _).length ↦
              ⟨k.val, by simpa using k.isLt⟩)
            (fun k hk ↦ by
              simp only [mem_filter, mem_univ, true_and] at hk ⊢
              exact ⟨by
                have : τ.symm (T.pieces[k.val]'(by simpa using k.isLt)).machine = i := by
                  simpa using hk.1
                exact (Equiv.symm_apply_eq τ).mp this,
                by
                have : σ.symm (T.pieces[k.val]'(by simpa using k.isLt)).job = j := by
                  simpa using hk.2
                exact (Equiv.symm_apply_eq σ).mp this⟩)
            (fun a _ b _ hab ↦ Fin.ext (congrArg (fun x : Fin T.pieces.length ↦ x.val) hab))
            (fun k hk ↦ by
              simp only [mem_coe, mem_filter, mem_univ, true_and] at hk
              refine ⟨⟨k.val, by simp⟩, ?_, rfl⟩
              simp only [mem_coe, mem_filter, mem_univ, true_and]
              exact ⟨by simpa using congrArg τ.symm hk.1, by simpa using congrArg σ.symm hk.2⟩)
            (fun k _ ↦ by simp) }
    have hT'_load : T'.load = sortDescVec T.load := by
      ext i
      rw [PreemptiveSchedule.load_eq_foldr, sortDescVec_apply, PreemptiveSchedule.load_eq_foldr]
      dsimp only [T', τ]
      induction T.pieces with
      | nil => rfl
      | cons e tl ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hiff : (Tuple.sortDesc T.load).symm e.machine = i ↔
            e.machine = Tuple.sortDesc T.load i := Equiv.symm_apply_eq _
        simp only [hiff, ih]
    have hT'_anti : Antitone T'.load := hT'_load ▸ antitone_sortDescVec T.load
    intro k
    rw [sortDescVec_eq_self_of_antitone hLstar_anti, ← hT'_load]
    rw [← TauCeti.prefixSum_min k Lstar, ← TauCeti.prefixSum_min k T'.load]
    set k' := min k m
    have hk'm : k' ≤ m := min_le_right k m
    have hpref_Lstar : ∀ r ≤ i₀, TauCeti.prefixSum r Lstar = TauCeti.prefixSum r p' := by
      intro r hr
      rw [TauCeti.prefixSum_eq_sum_castLE (hr.trans (le_of_lt hi₀_m)),
        TauCeti.prefixSum_eq_sum_castLE (hr.trans hi₀_n)]
      refine sum_congr rfl fun j _ ↦ ?_
      have hjlt : j.val < i₀ := lt_of_lt_of_le j.isLt hr
      simp only [Lstar, Fin.val_castLE, hjlt, ↓reduceDIte]
      rfl
    by_cases hk'i₀ : k' ≤ i₀
    · rw [hpref_Lstar k' hk'i₀]
      exact lemma_4_preemptive_prefix_sum_le T' hT'_anti hk'm
    · have hi₀_lt_k' : i₀ ≤ k' := by omega
      have hLstar_k' : TauCeti.prefixSum k' Lstar =
          TauCeti.prefixSum i₀ p' + ((k' - i₀ : ℕ) : ℝ) * D := by
        rw [← hpref_Lstar i₀ le_rfl, TauCeti.prefixSum_def, TauCeti.prefixSum_def]
        have hdisj : Disjoint (univ.filter fun i : Fin m ↦ i.val < i₀)
            (univ.filter fun i : Fin m ↦ i₀ ≤ i.val ∧ i.val < k') := by
          rw [disjoint_left]
          intro i h1 h2
          simp only [mem_filter, mem_univ, true_and] at h1 h2
          omega
        have hunion : (univ.filter fun i : Fin m ↦ i.val < i₀) ∪
            (univ.filter fun i : Fin m ↦ i₀ ≤ i.val ∧ i.val < k') =
            univ.filter (fun i : Fin m ↦ i.val < k') := by
          ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; omega
        rw [← hunion, sum_union hdisj]
        congr 1
        have hval : ∀ i ∈ univ.filter (fun i : Fin m ↦ i₀ ≤ i.val ∧ i.val < k'), Lstar i = D := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          simp [Lstar, show ¬ i.val < i₀ by omega]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
        congr 1
        have hEq : (univ.filter fun i : Fin m ↦ i₀ ≤ i.val ∧ i.val < k') =
            (Finset.Ico i₀ k').attach.image
              (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_Ico.mp y.2).2 hk'm⟩) := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hi; exact ⟨⟨i.val, Finset.mem_Ico.mpr hi⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_Ico.mp hv
        rw [hEq, card_image_of_injective]
        · simp [Nat.card_Ico]
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      rw [hLstar_k']
      have hhead_le : TauCeti.prefixSum i₀ p' ≤ TauCeti.prefixSum i₀ T'.load :=
        lemma_4_preemptive_prefix_sum_le T' hT'_anti (le_of_lt hi₀_m)
      have htot_le : ∑ j : Fin I.n, p' j ≤ ∑ i : Fin m, T'.load i :=
        T'.sum_load_ge_identical p'
      have hsplit_p' : ∑ j : Fin I.n, p' j =
          TauCeti.prefixSum i₀ p' + ∑ l : Fin I.n with i₀ ≤ l.val, p' l := by
        rw [TauCeti.prefixSum_def]
        have hdisj : Disjoint (univ.filter fun j : Fin I.n ↦ j.val < i₀)
            (univ.filter fun j : Fin I.n ↦ i₀ ≤ j.val) := by
          rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
        have hunion : (univ.filter fun j : Fin I.n ↦ j.val < i₀) ∪
            (univ.filter fun j : Fin I.n ↦ i₀ ≤ j.val) = univ := by
          ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
        rw [← sum_union hdisj, hunion]
      have havg := antitone_tail_avg_le hT'_anti hi₀_lt_k' hk'm
      have hm_sub_pos : (0 : ℝ) < ((m - i₀ : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m - i₀ by omega)
      have htheta_le : ((k' - i₀ : ℕ) : ℝ) ≤ ((m - i₀ : ℕ) : ℝ) := by
        exact_mod_cast (show k' - i₀ ≤ m - i₀ by omega)
      have hD_eq : ((m - i₀ : ℕ) : ℝ) * D = ∑ l : Fin I.n with i₀ ≤ l.val, p' l :=
        mul_div_cancel₀ _ (ne_of_gt hm_sub_pos)
      -- Multiply the target inequality by `(m - i₀) > 0`
      suffices hmul : ((m - i₀ : ℕ) : ℝ) * (TauCeti.prefixSum i₀ p' + ((k' - i₀ : ℕ) : ℝ) * D) ≤
          ((m - i₀ : ℕ) : ℝ) * TauCeti.prefixSum k' T'.load by
        exact le_of_mul_le_mul_left hmul hm_sub_pos
      have hcalc1 : ((m - i₀ : ℕ) : ℝ) * (TauCeti.prefixSum i₀ p' + ((k' - i₀ : ℕ) : ℝ) * D) =
          (((m - i₀ : ℕ) : ℝ) - ((k' - i₀ : ℕ) : ℝ)) * TauCeti.prefixSum i₀ p' +
            ((k' - i₀ : ℕ) : ℝ) * (∑ j : Fin I.n, p' j) := by
        rw [hsplit_p']
        calc ((m - i₀ : ℕ) : ℝ) * (TauCeti.prefixSum i₀ p' + ((k' - i₀ : ℕ) : ℝ) * D)
            = ((m - i₀ : ℕ) : ℝ) * TauCeti.prefixSum i₀ p' +
                ((k' - i₀ : ℕ) : ℝ) * (((m - i₀ : ℕ) : ℝ) * D) := by ring
          _ = ((m - i₀ : ℕ) : ℝ) * TauCeti.prefixSum i₀ p' +
                ((k' - i₀ : ℕ) : ℝ) * (∑ l : Fin I.n with i₀ ≤ l.val, p' l) := by rw [hD_eq]
          _ = (((m - i₀ : ℕ) : ℝ) - ((k' - i₀ : ℕ) : ℝ)) * TauCeti.prefixSum i₀ p' +
                ((k' - i₀ : ℕ) : ℝ) *
                  (TauCeti.prefixSum i₀ p' + ∑ l : Fin I.n with i₀ ≤ l.val, p' l) := by ring
      rw [hcalc1]
      have hcomb1 : (((m - i₀ : ℕ) : ℝ) - ((k' - i₀ : ℕ) : ℝ)) * TauCeti.prefixSum i₀ p' ≤
          (((m - i₀ : ℕ) : ℝ) - ((k' - i₀ : ℕ) : ℝ)) * TauCeti.prefixSum i₀ T'.load :=
        mul_le_mul_of_nonneg_left hhead_le (by linarith)
      have hcomb2 : ((k' - i₀ : ℕ) : ℝ) * (∑ j : Fin I.n, p' j) ≤
          ((k' - i₀ : ℕ) : ℝ) * (∑ i : Fin m, T'.load i) :=
        mul_le_mul_of_nonneg_left htot_le (Nat.cast_nonneg _)
      linarith
  · -- Lower bound `1 ≤ WAR(Pm(PP))` from a single unit job
    let I1 : IdenticalInstance m := ⟨1, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
    refine le_trans ?_ (le_iSup_of_le I1 le_rfl)
    refine one_le_bestPrefixRatio fun X hX ↦ ?_
    rcases mem_loadSetPP_iff.mp hX with ⟨S, rfl⟩
    have hge := S.sum_load_ge_identical I1.p
    have h1 : (0 : ℝ) < ∑ j : Fin I1.n, I1.p j := by simp [I1]
    exact lt_of_lt_of_le h1 hge

/-! ### Theorem (`main.tex:532-534`): `WAR(Pm(FP)) = 1` -/

/-- **Theorem** (`main.tex:532-534`): For `m ≥ 1` identical machines under fractional processing,
`WAR(Pm(FP)) = 1`. -/
theorem theorem_warPmFP_eq_one {m : ℕ} (hm : 0 < m) : warPmFP m = 1 := by
  rw [warPmFP_eq_iSup]
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  apply le_antisymm
  · refine iSup_le fun I ↦ ?_
    let p_mat : Fin m → Fin I.n → ℝ := fun _ j ↦ I.p j
    let S : FractionalSchedule m I.n :=
      ⟨fun _ _ ↦ (1 : ℝ) / (m : ℝ), fun _ _ ↦ by positivity, fun _ ↦ by
        simp [ne_of_gt hm_posR]⟩
    refine (bestPrefixRatio_le_of_mem (mem_loadSetFP_iff.mpr ⟨S, rfl⟩)).trans ?_
    rw [← ENNReal.ofReal_one]
    refine prefixRatio_le_ofReal zero_le_one fun Y hY ↦ ?_
    rw [one_smul]
    rcases mem_loadSetFP_iff.mp hY with ⟨T_raw, rfl⟩
    let T : FractionalSchedule m I.n := T_raw
    change prefixSumLe (S.load p_mat) (T.load p_mat)
    have hS_load : ∀ i : Fin m, S.load p_mat i = (∑ j : Fin I.n, I.p j) / (m : ℝ) := by
      intro i
      rw [FractionalSchedule.load_eq_sum]
      dsimp only [S, p_mat]
      rw [← mul_sum, one_div_mul_eq_div]
    have hS_anti : Antitone (S.load p_mat) := fun a b _ ↦ by
      rw [hS_load a, hS_load b]
    intro k
    rw [sortDescVec_eq_self_of_antitone hS_anti]
    rw [← TauCeti.prefixSum_min k (S.load p_mat),
      ← TauCeti.prefixSum_min k (sortDescVec (T.load p_mat))]
    set k' := min k m
    have hk'm : k' ≤ m := min_le_right k m
    have havg := antitone_tail_avg_le (antitone_sortDescVec (T.load p_mat))
      (Nat.zero_le k') hk'm
    simp only [Nat.sub_zero, TauCeti.prefixSum_zero, sub_zero, sum_sortDescVec] at havg
    have hTsum : ∑ i : Fin m, T.load p_mat i = ∑ j : Fin I.n, I.p j :=
      T.sum_load_identical I.p
    rw [hTsum] at havg
    have hpref_S : TauCeti.prefixSum k' (S.load p_mat) =
        (k' : ℝ) * ((∑ j : Fin I.n, I.p j) / (m : ℝ)) := by
      rw [TauCeti.prefixSum_def]
      have hval : ∀ i ∈ univ.filter (fun i : Fin m ↦ i.val < k'),
          S.load p_mat i = (∑ j : Fin I.n, I.p j) / (m : ℝ) :=
        fun i _ ↦ hS_load i
      rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
      congr 1
      have hEq : (univ.filter fun i : Fin m ↦ i.val < k') =
          (Finset.range k').attach.image
            (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) hk'm⟩) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hEq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [hpref_S, mul_div_assoc']
    exact (div_le_iff₀ hm_posR).mpr (by linarith)
  · let I1 : IdenticalInstance m := ⟨1, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
    refine le_trans ?_ (le_iSup_of_le I1 le_rfl)
    refine one_le_bestPrefixRatio fun X hX ↦ ?_
    rcases mem_loadSetFP_iff.mp hX with ⟨S, rfl⟩
    have hsum := S.sum_load_identical I1.p
    have h1 : (0 : ℝ) < ∑ j : Fin I1.n, I1.p j := by simp [I1]
    exact lt_of_lt_of_eq h1 hsum.symm

end Papers.arxiv_1304_4073

end
