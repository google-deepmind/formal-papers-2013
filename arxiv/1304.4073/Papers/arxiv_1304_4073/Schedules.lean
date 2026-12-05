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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schedule Embeddings and Elementary Interval-Packing Bounds

Provides the elementary interval double-counting lemma, preemptive machine-load lower bounds,
canonical schedule embeddings (`NP → PP → FP`), and permutation invariance of `WAR(Qm(FP))`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### Elementary interval-packing lemma -/

/-- Length of the intersection of `[a, b)` with `[u, v)`. -/
noncomputable def interLen (a b u v : ℝ) : ℝ :=
  max 0 (min b v - max a u)

/-- Unfolding formula for `interLen`. -/
theorem interLen_eq (a b u v : ℝ) : interLen a b u v = max 0 (min b v - max a u) := by rfl

/-- `interLen` is additive when splitting `[u, v)` at an interior point `w ∈ [u, v]`. -/
theorem interLen_split (a b u w v : ℝ) (huw : u ≤ w) (hwv : w ≤ v) :
    interLen a b u v = interLen a b u w + interLen a b w v := by
  simp only [interLen]
  rcases le_total a b with hab | hba
  · rcases le_total b u with hbu | hub
    · have h1 : min b v ≤ max a u := (min_le_left _ _).trans (hbu.trans (le_max_right _ _))
      have h2 : min b w ≤ max a u := (min_le_left _ _).trans (hbu.trans (le_max_right _ _))
      have h3 : min b v ≤ max a w :=
        (min_le_left _ _).trans ((hbu.trans huw).trans (le_max_right _ _))
      rw [max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2),
        max_eq_left (sub_nonpos.mpr h3), add_zero]
    · rcases le_total v a with hva | hav
      · have h1 : min b v ≤ max a u := (min_le_right _ _).trans (hva.trans (le_max_left _ _))
        have h2 : min b w ≤ max a u :=
          (min_le_right _ _).trans ((hwv.trans hva).trans (le_max_left _ _))
        have h3 : min b v ≤ max a w := (min_le_right _ _).trans (hva.trans (le_max_left _ _))
        rw [max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2),
          max_eq_left (sub_nonpos.mpr h3), add_zero]
      · rcases le_total b w with hbw | hwb
        · have hbv : min b v = b := min_eq_left (hbw.trans hwv)
          have hbw' : min b w = b := min_eq_left hbw
          have h3 : b ≤ max a w := hbw.trans (le_max_right _ _)
          rw [hbv, hbw', max_eq_left (sub_nonpos.mpr h3), add_zero]
        · rcases le_total w a with hwa | haw
          · have hau : max a u = a := max_eq_left (huw.trans hwa)
            have haw' : max a w = a := max_eq_left hwa
            have h2 : min b w ≤ a := (min_le_right _ _).trans hwa
            rw [hau, haw', max_eq_left (sub_nonpos.mpr h2), zero_add]
          · have h1 : max a u ≤ min b v :=
              max_le (le_min hab hav) (le_min hub (huw.trans hwv))
            have h2 : max a u ≤ min b w :=
              max_le (le_min hab haw) (le_min hub huw)
            have h3 : max a w ≤ min b v :=
              max_le (le_min hab hav) (le_min hwb hwv)
            rw [max_eq_right (sub_nonneg.mpr h1), max_eq_right (sub_nonneg.mpr h2),
              max_eq_right (sub_nonneg.mpr h3), min_eq_right hwb, max_eq_right haw]
            ring
  · have h1 : min b v ≤ max a u := (min_le_left _ _).trans (hba.trans (le_max_left _ _))
    have h2 : min b w ≤ max a u := (min_le_left _ _).trans (hba.trans (le_max_left _ _))
    have h3 : min b v ≤ max a w := (min_le_left _ _).trans (hba.trans (le_max_left _ _))
    rw [max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr h2),
      max_eq_left (sub_nonpos.mpr h3), add_zero]

/-- `interLen` decomposes over a monotone chain of partition points. -/
theorem interLen_sum_chain {r : ℕ} (t : Fin (r + 1) → ℝ) (ht : Monotone t)
    (a b : ℝ) :
    interLen a b (t 0) (t ⟨r, Nat.lt_succ_self r⟩) =
      ∑ j : Fin r, interLen a b (t j.castSucc) (t j.succ) := by
  induction r with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty, interLen]
    have : min b (t 0) - max a (t 0) ≤ 0 := by
      have h1 : min b (t 0) ≤ t 0 := min_le_right _ _
      have h2 : t 0 ≤ max a (t 0) := le_max_right _ _
      linarith
    exact max_eq_left this
  | succ r ih =>
    have h0r : t 0 ≤ t ⟨r, by omega⟩ := ht (Fin.zero_le _)
    have hr1 : t ⟨r, by omega⟩ ≤ t ⟨r + 1, by omega⟩ :=
      ht (Fin.le_def.mpr (Nat.le_succ r))
    rw [interLen_split a b (t 0) (t ⟨r, by omega⟩) (t ⟨r + 1, by omega⟩) h0r hr1,
      Fin.sum_univ_castSucc]
    have ih' := ih (fun i : Fin (r + 1) ↦ t i.castSucc)
      (fun _ _ hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij))
    have h0eq : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
    have hreq : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).castSucc = (⟨r, by omega⟩ : Fin (r + 2)) :=
      rfl
    rw [h0eq, hreq] at ih'
    rw [ih']
    rfl

private theorem sum_diff_chain {r : ℕ} (t : Fin (r + 1) → ℝ) :
    ∑ j : Fin r, (t j.succ - t j.castSucc) = t ⟨r, Nat.lt_succ_self r⟩ - t 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i : Fin (r + 1) ↦ t i.castSucc)
    have h0eq : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
    have hreq : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).castSucc = (⟨r, by omega⟩ : Fin (r + 2)) :=
      rfl
    have hlast1 : (Fin.last r).castSucc = (⟨r, by omega⟩ : Fin (r + 2)) := rfl
    have hlast2 : (Fin.last r).succ = (⟨r + 1, Nat.lt_succ_self (r + 1)⟩ : Fin (r + 2)) := rfl
    rw [h0eq, hreq] at ih'
    rw [hlast1, hlast2]
    have hsum_eq :
        ∑ i : Fin r, (t i.castSucc.succ - t i.castSucc.castSucc) =
          ∑ i : Fin r, (t i.succ.castSucc - t i.castSucc.castSucc) :=
      sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hsum_eq, ih']
    ring

/-- Double-counting bound for finite families of half-open intervals `[a k, b k)`:
if at every point `x ∈ [u, v)` at most `C` intervals in `s` contain `x`, then the sum of
intersection lengths `∑ k ∈ s, interLen (a k) (b k) u v` is at most `C * (v - u)`. -/
theorem sum_interLen_le_of_card_active_le {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ) {u v : ℝ} (huv : u ≤ v) {C : ℕ}
    (hcard : ∀ x, u ≤ x → x < v → (s.filter (fun k ↦ a k ≤ x ∧ x < b k)).card ≤ C) :
    ∑ k ∈ s, interLen (a k) (b k) u v ≤ (C : ℝ) * (v - u) := by
  classical
  rcases huv.eq_or_lt with rfl | huv_lt
  · have hzero : ∀ k ∈ s, interLen (a k) (b k) u u = 0 := fun k _ ↦ by
      simp only [interLen]
      exact max_eq_left (by have := min_le_right (b k) u; have := le_max_right (a k) u; linarith)
    rw [sum_eq_zero hzero, sub_self, mul_zero]
  let pts : Finset ℝ :=
    ({u, v} ∪ s.image a ∪ s.image b).filter (fun x ↦ u ≤ x ∧ x ≤ v)
  have hu_mem : u ∈ pts := by simp [pts, huv]
  have hv_mem : v ∈ pts := by simp [pts, huv]
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_le : L.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := pts.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    (hL_le.and hL_nodup).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ pts := fun x ↦ Finset.mem_sort (· ≤ ·)
  have hL_len : 2 ≤ L.length := by
    have h2 : ({u, v} : Finset ℝ).card ≤ pts.card := by
      refine card_le_card fun x hx ↦ ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [card_pair (ne_of_lt huv_lt)] at h2
    simpa [L, Finset.length_sort] using h2
  let r : ℕ := L.length - 1
  let t : Fin (r + 1) → ℝ := fun i ↦ L[i.val]'(by omega)
  have ht_strict : StrictMono t := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hL_sorted i.val j.val (by omega) (by omega) hij
  have ht_mono : Monotone t := ht_strict.monotone
  have ht0 : t 0 = u := by
    have hmem0 : t 0 ∈ pts := (hL_mem _).mp (List.getElem_mem _)
    have hge : u ≤ t 0 := (mem_filter.mp hmem0).2.1
    rcases List.getElem_of_mem ((hL_mem u).mpr hu_mem) with ⟨idx, hidx, hval⟩
    have hle : t 0 ≤ u := by
      have : t 0 ≤ t ⟨idx, by omega⟩ := ht_mono (Fin.zero_le _)
      simpa [t, hval] using this
    exact le_antisymm hle hge
  have htr : t ⟨r, Nat.lt_succ_self r⟩ = v := by
    have hmemr : t ⟨r, Nat.lt_succ_self r⟩ ∈ pts := (hL_mem _).mp (List.getElem_mem _)
    have hle : t ⟨r, Nat.lt_succ_self r⟩ ≤ v := (mem_filter.mp hmemr).2.2
    rcases List.getElem_of_mem ((hL_mem v).mpr hv_mem) with ⟨idx, hidx, hval⟩
    have hge : v ≤ t ⟨r, Nat.lt_succ_self r⟩ := by
      have hidx_le : idx ≤ r := by omega
      have : t ⟨idx, by omega⟩ ≤ t ⟨r, Nat.lt_succ_self r⟩ :=
        ht_mono (Fin.le_def.mpr hidx_le)
      simpa [t, hval] using this
    exact le_antisymm hle hge
  have hstep : ∀ j : Fin r,
      ∑ k ∈ s, interLen (a k) (b k) (t j.castSucc) (t j.succ) ≤
        (C : ℝ) * (t j.succ - t j.castSucc) := by
    intro j
    have htj_lt : t j.castSucc < t j.succ := ht_strict j.castSucc_lt_succ
    have htj_ge_u : u ≤ t j.castSucc := ht0 ▸ ht_mono (Fin.zero_le _)
    have htj_lt_v : t j.castSucc < v := by
      calc t j.castSucc < t j.succ := htj_lt
        _ ≤ t ⟨r, Nat.lt_succ_self r⟩ := ht_mono (Fin.le_last _)
        _ = v := htr
    have hno_pt : ∀ x ∈ pts, ¬ (t j.castSucc < x ∧ x < t j.succ) := by
      intro x hx ⟨h1, h2⟩
      rcases List.getElem_of_mem ((hL_mem x).mpr hx) with ⟨idx, hidx, hval⟩
      let i' : Fin (r + 1) := ⟨idx, by omega⟩
      have h1' : t j.castSucc < t i' := by simpa [t, i', hval] using h1
      have h2' : t i' < t j.succ := by simpa [t, i', hval] using h2
      have hlt1 : j.castSucc < i' := ht_strict.lt_iff_lt.mp h1'
      have hlt2 : i' < j.succ := ht_strict.lt_iff_lt.mp h2'
      rw [Fin.lt_def, Fin.val_castSucc] at hlt1
      rw [Fin.lt_def, Fin.val_succ] at hlt2
      omega
    have hterm : ∀ k ∈ s, interLen (a k) (b k) (t j.castSucc) (t j.succ) =
        if a k ≤ t j.castSucc ∧ t j.castSucc < b k then t j.succ - t j.castSucc else 0 := by
      intro k hk
      split_ifs with hact
      · have hbk_ge : t j.succ ≤ b k := by
          by_contra hlt
          push Not at hlt
          have hbk_mem : b k ∈ pts := by
            simp only [pts, mem_filter, mem_union, mem_image]
            refine ⟨Or.inr ⟨k, hk, rfl⟩, ?_, ?_⟩
            · linarith
            · have : t j.succ ≤ v := htr ▸ ht_mono (Fin.le_last _)
              linarith
          exact hno_pt (b k) hbk_mem ⟨hact.2, hlt⟩
        simp only [interLen, min_eq_right hbk_ge, max_eq_right hact.1]
        exact max_eq_right (sub_nonneg.mpr (le_of_lt htj_lt))
      · simp only [interLen]
        have hnonpos : min (b k) (t j.succ) - max (a k) (t j.castSucc) ≤ 0 := by
          by_cases ha : a k ≤ t j.castSucc
          · have hb : b k ≤ t j.castSucc := by
              by_contra hlt; push Not at hlt; exact hact ⟨ha, hlt⟩
            have h1 : min (b k) (t j.succ) ≤ t j.castSucc := (min_le_left _ _).trans hb
            have h2 : t j.castSucc ≤ max (a k) (t j.castSucc) := le_max_right _ _
            linarith
          · push Not at ha
            have hak_ge : t j.succ ≤ a k := by
              by_contra hlt
              push Not at hlt
              have hak_mem : a k ∈ pts := by
                simp only [pts, mem_filter, mem_union, mem_image]
                refine ⟨Or.inl (Or.inr ⟨k, hk, rfl⟩), ?_, ?_⟩
                · linarith
                · have : t j.succ ≤ v := htr ▸ ht_mono (Fin.le_last _)
                  linarith
              exact hno_pt (a k) hak_mem ⟨ha, hlt⟩
            have h1 : min (b k) (t j.succ) ≤ t j.succ := min_le_right _ _
            have h2 : t j.succ ≤ max (a k) (t j.castSucc) := hak_ge.trans (le_max_left _ _)
            linarith
        exact max_eq_left hnonpos
    rw [sum_congr rfl hterm, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hcard_le : ((s.filter (fun k ↦ a k ≤ t j.castSucc ∧ t j.castSucc < b k)).card : ℝ) ≤
        (C : ℝ) := by
      exact_mod_cast hcard (t j.castSucc) htj_ge_u htj_lt_v
    exact mul_le_mul_of_nonneg_right hcard_le (sub_nonneg.mpr (le_of_lt htj_lt))
  calc ∑ k ∈ s, interLen (a k) (b k) u v
      = ∑ k ∈ s, interLen (a k) (b k) (t 0) (t ⟨r, Nat.lt_succ_self r⟩) := by rw [ht0, htr]
    _ = ∑ k ∈ s, ∑ j : Fin r, interLen (a k) (b k) (t j.castSucc) (t j.succ) :=
        sum_congr rfl fun k _ ↦ interLen_sum_chain t ht_mono (a k) (b k)
    _ = ∑ j : Fin r, ∑ k ∈ s, interLen (a k) (b k) (t j.castSucc) (t j.succ) := sum_comm
    _ ≤ ∑ j : Fin r, (C : ℝ) * (t j.succ - t j.castSucc) := sum_le_sum fun j _ ↦ hstep j
    _ = (C : ℝ) * ∑ j : Fin r, (t j.succ - t j.castSucc) := by rw [mul_sum]
    _ = (C : ℝ) * (v - u) := by rw [sum_diff_chain, ht0, htr]

/-- Total processing time on machine `i` in a preemptive schedule is at most `S.load i`. -/
theorem PreemptiveSchedule.sum_duration_on_machine_le_load {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) (i : Fin m) :
    ∑ j : Fin n, S.frac i j * p i j ≤ S.load i := by
  classical
  let s : Finset (Fin S.pieces.length) := univ.filter (fun k ↦ (S.pieces[k]).machine = i)
  have hsum_eq : ∑ j : Fin n, S.frac i j * p i j =
      ∑ k ∈ s, ((S.pieces[k]).stop - (S.pieces[k]).start) := by
    have h1 : ∀ j : Fin n, S.frac i j * p i j =
        ∑ k ∈ s.filter (fun k ↦ (S.pieces[k]).job = j),
          ((S.pieces[k]).stop - (S.pieces[k]).start) := by
      intro j
      rw [← S.duration_eq i j]
      refine sum_congr ?_ (fun _ _ ↦ rfl)
      ext k
      simp [s]
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (s := s)
      (g := fun k : Fin S.pieces.length ↦ (S.pieces[k]).job)
      (t := univ) (f := fun k : Fin S.pieces.length ↦ (S.pieces[k]).stop - (S.pieces[k]).start)
      (fun _ _ ↦ mem_univ _)
  rw [hsum_eq]
  have hinter : ∀ k ∈ s, (S.pieces[k]).stop - (S.pieces[k]).start =
      interLen (S.pieces[k]).start (S.pieces[k]).stop 0 (S.load i) := by
    intro k hk
    have hm : (S.pieces[k]).machine = i := (mem_filter.mp hk).2
    have h0 : 0 ≤ (S.pieces[k]).start := (S.pieces[k]).start_nonneg
    have hle : (S.pieces[k]).stop ≤ S.load i := S.stop_le_load k hm
    have hlt : (S.pieces[k]).start < (S.pieces[k]).stop := (S.pieces[k]).start_lt_stop
    simp only [interLen, min_eq_left hle, max_eq_left h0]
    exact (max_eq_right (sub_nonneg.mpr (le_of_lt hlt))).symm
  rw [sum_congr rfl hinter]
  have hbound := sum_interLen_le_of_card_active_le s
    (fun k ↦ (S.pieces[k]).start) (fun k ↦ (S.pieces[k]).stop)
    (S.load_nonneg i) (C := 1) (by
      intro x _ _
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hne
      simp only [mem_filter, s, mem_univ, true_and] at ha hb
      have hdisj := S.machine_disjoint a b hne (ha.1.trans hb.1.symm)
      exact Set.disjoint_left.mp hdisj ha.2 hb.2)
  simpa using hbound

/-! ### Canonical schedule embeddings (`NP → PP → FP`) -/

/-- Project a preemptive schedule to its underlying fractional schedule. -/
def PreemptiveSchedule.toFractional {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) : FractionalSchedule m n where
  frac := S.frac
  frac_nonneg := S.frac_nonneg
  frac_sum := S.frac_sum

/-- Fraction projection of `PreemptiveSchedule.toFractional`. -/
@[simp]
theorem PreemptiveSchedule.toFractional_frac {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) (i : Fin m) (j : Fin n) :
    S.toFractional.frac i j = S.frac i j := by rfl

/-- The fractional projection has coordinatewise load at most the preemptive load. -/
theorem PreemptiveSchedule.load_toFractional_le {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) (i : Fin m) :
    S.toFractional.load p i ≤ S.load i := by
  rw [FractionalSchedule.load_eq_sum]
  exact S.sum_duration_on_machine_le_load i

/-- Total load across all machines in a preemptive schedule is at least total job size. -/
theorem PreemptiveSchedule.sum_load_ge_identical {m n : ℕ} (p : Fin n → ℝ)
    (S : PreemptiveSchedule (fun (_ : Fin m) j ↦ p j)) :
    ∑ j : Fin n, p j ≤ ∑ i : Fin m, S.load i := by
  calc ∑ j : Fin n, p j
      = ∑ i : Fin m, S.toFractional.load (fun _ j ↦ p j) i :=
        (S.toFractional.sum_load_identical p).symm
    _ ≤ ∑ i : Fin m, S.load i := sum_le_sum fun i _ ↦ S.load_toFractional_le i

/-- Weighted load `∑_i s_i L_i^S` in a related-machine preemptive schedule is at least `∑_j p_j`. -/
theorem PreemptiveSchedule.sum_speed_mul_load_ge_related {m n : ℕ} (s : RelatedSpeeds m)
    (p : Fin n → ℝ) (S : PreemptiveSchedule (fun i j ↦ p j / s.speed i)) :
    ∑ j : Fin n, p j ≤ ∑ i : Fin m, s.speed i * S.load i := by
  calc ∑ j : Fin n, p j
      = ∑ i : Fin m, s.speed i * S.toFractional.load (fun i j ↦ p j / s.speed i) i :=
        (S.toFractional.sum_speed_mul_load_related s p).symm
    _ ≤ ∑ i : Fin m, s.speed i * S.load i :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (S.load_toFractional_le i)
          (le_of_lt (s.speed_pos i))

private def npStart {m n : ℕ} (p : Fin m → Fin n → ℝ) (S : NonPreemptiveSchedule m n)
    (j : Fin n) : ℝ :=
  ∑ j' : Fin n with S.assign j' = S.assign j ∧ j'.val < j.val, p (S.assign j) j'

private theorem npStart_nonneg {m n : ℕ} {p : Fin m → Fin n → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (S : NonPreemptiveSchedule m n) (j : Fin n) : 0 ≤ npStart p S j :=
  sum_nonneg fun _ _ ↦ hp _ _

private theorem npStart_add_le_npStart {m n : ℕ} {p : Fin m → Fin n → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (S : NonPreemptiveSchedule m n) {j₁ j₂ : Fin n}
    (hm : S.assign j₁ = S.assign j₂) (hlt : j₁.val < j₂.val) :
    npStart p S j₁ + p (S.assign j₁) j₁ ≤ npStart p S j₂ := by
  classical
  simp only [npStart, ← hm]
  let A := univ.filter (fun j' : Fin n ↦ S.assign j' = S.assign j₁ ∧ j'.val < j₁.val)
  let B := univ.filter (fun j' : Fin n ↦ S.assign j' = S.assign j₁ ∧ j'.val < j₂.val)
  have hnotmem : j₁ ∉ A := by simp [A]
  have hsub : insert j₁ A ⊆ B := by
    intro x hx
    simp only [mem_insert, A, B, mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨rfl, hlt⟩
    · exact ⟨h1, h2.trans hlt⟩
  calc ∑ j' ∈ A, p (S.assign j₁) j' + p (S.assign j₁) j₁
      = ∑ j' ∈ insert j₁ A, p (S.assign j₁) j' := by rw [sum_insert hnotmem, add_comm]
    _ ≤ ∑ j' ∈ B, p (S.assign j₁) j' :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hp _ _

private theorem npStart_add_le_load {m n : ℕ} {p : Fin m → Fin n → ℝ} (hp : ∀ i j, 0 ≤ p i j)
    (S : NonPreemptiveSchedule m n) (j : Fin n) :
    npStart p S j + p (S.assign j) j ≤ S.load p (S.assign j) := by
  classical
  rw [NonPreemptiveSchedule.load_eq_sum]
  simp only [npStart]
  let A := univ.filter (fun j' : Fin n ↦ S.assign j' = S.assign j ∧ j'.val < j.val)
  let B := univ.filter (fun j' : Fin n ↦ S.assign j' = S.assign j)
  have hnotmem : j ∉ A := by simp [A]
  have hsub : insert j A ⊆ B := by
    intro x hx
    simp only [mem_insert, A, B, mem_filter, mem_univ, true_and] at hx ⊢
    rcases hx with rfl | ⟨h1, _⟩
    · rfl
    · exact h1
  calc ∑ j' ∈ A, p (S.assign j) j' + p (S.assign j) j
      = ∑ j' ∈ insert j A, p (S.assign j) j' := by rw [sum_insert hnotmem, add_comm]
    _ ≤ ∑ j' ∈ B, p (S.assign j) j' :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hp _ _

/-- Embed a non-preemptive schedule into a genuine preemptive schedule by executing the jobs
assigned to each machine sequentially starting at `0`. -/
noncomputable def NonPreemptiveSchedule.toPreemptive {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (S : NonPreemptiveSchedule m n) : PreemptiveSchedule p := by
  classical
  let raw : List (ExecPiece m n) :=
    (List.finRange n).filterMap fun j ↦
      if hpos : 0 < p (S.assign j) j then
        some ⟨S.assign j, j, npStart p S j, npStart p S j + p (S.assign j) j,
          npStart_nonneg hp S j, by linarith⟩
      else none
  have hjob_inj : ∀ a b : Fin raw.length, (raw[a]).job = (raw[b]).job → a = b := by
    have hnodup : (raw.map ExecPiece.job).Nodup := by
      have hsub : List.Sublist (raw.map ExecPiece.job) (List.finRange n) := by
        dsimp only [raw]
        induction (List.finRange n) with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.filterMap_cons]
          split_ifs
          · simp only [List.map_cons]
            exact List.Sublist.cons_cons hd ih
          · exact List.Sublist.cons hd ih
      exact (List.nodup_finRange n).sublist hsub
    intro a b hab
    have h1 := List.nodup_iff_injective_getElem.mp hnodup
    have ha : a.val < (raw.map ExecPiece.job).length := by simp
    have hb : b.val < (raw.map ExecPiece.job).length := by simp
    have heq : (raw.map ExecPiece.job)[a.val]'ha = (raw.map ExecPiece.job)[b.val]'hb := by
      simpa using hab
    have hfin : (⟨a.val, ha⟩ : Fin (raw.map ExecPiece.job).length) = ⟨b.val, hb⟩ :=
      @h1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ heq
    have hval : a.val = b.val :=
      congrArg (fun x : Fin (raw.map ExecPiece.job).length ↦ x.val) hfin
    exact Fin.ext hval
  have hmem_raw : ∀ e : ExecPiece m n, e ∈ raw ↔
      ∃ (j : Fin n) (hpos : 0 < p (S.assign j) j),
        e = ⟨S.assign j, j, npStart p S j, npStart p S j + p (S.assign j) j,
          npStart_nonneg hp S j, by linarith⟩ := by
    intro e
    simp only [raw, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with hpos
      · exact ⟨j, hpos, (Option.some.inj hj).symm⟩
    · rintro ⟨j, hpos, rfl⟩
      exact ⟨j, by simp only [hpos, ↓reduceDIte]⟩
  refine
    { pieces := raw
      frac := fun i j ↦ if S.assign j = i then 1 else 0
      frac_nonneg := fun i j ↦ by split_ifs <;> norm_num
      frac_sum := fun j ↦ by simp
      machine_disjoint := ?_
      job_disjoint := ?_
      duration_eq := ?_ }
  · intro a b hab hm
    rcases (hmem_raw (raw[a])).mp (List.getElem_mem a.isLt) with ⟨ja, _, hqa⟩
    rcases (hmem_raw (raw[b])).mp (List.getElem_mem b.isLt) with ⟨jb, _, hqb⟩
    have hjne : ja ≠ jb := fun heq ↦ hab (hjob_inj a b (by
      have h1 : (raw[a]).job = ja := congrArg ExecPiece.job hqa
      have h2 : (raw[b]).job = jb := congrArg ExecPiece.job hqb
      exact h1.trans (heq.trans h2.symm)))
    have hmeq : S.assign ja = S.assign jb := by
      have hma : (raw[a]).machine = S.assign ja := by rw [hqa]
      have hmb : (raw[b]).machine = S.assign jb := by rw [hqb]
      exact hma.symm.trans (hm.trans hmb)
    rw [hqa, hqb]
    dsimp only
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
    · have hsep := npStart_add_le_npStart hp S hmeq hlt
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    · have hsep := npStart_add_le_npStart hp S hmeq.symm hgt
      exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]
  · intro a b hab hj
    exact absurd (hjob_inj a b hj) hab
  · intro i j
    split_ifs with hji
    · by_cases hpos : 0 < p (S.assign j) j
      · let e : ExecPiece m n := ⟨S.assign j, j, npStart p S j,
          npStart p S j + p (S.assign j) j, npStart_nonneg hp S j, by linarith⟩
        have he_mem : e ∈ raw := (hmem_raw e).mpr ⟨j, hpos, rfl⟩
        rcases List.getElem_of_mem he_mem with ⟨idx, hidx, hval⟩
        let k₀ : Fin raw.length := ⟨idx, hidx⟩
        have hfilt : (univ.filter fun k : Fin raw.length ↦
            (raw[k]).machine = i ∧ (raw[k]).job = j) = {k₀} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨_, hkj⟩
            exact hjob_inj k k₀ (by rw [hkj]; dsimp [k₀]; rw [hval])
          · rintro rfl
            dsimp [k₀]
            rw [hval]
            exact ⟨hji, rfl⟩
        rw [hfilt, sum_singleton]
        change (raw[idx]'hidx).stop - (raw[idx]'hidx).start = 1 * p i j
        rw [hval]
        dsimp [e]
        rw [hji]; ring
      · have hp0 : p (S.assign j) j = 0 := le_antisymm (not_lt.mp hpos) (hp _ _)
        have hfilt : (univ.filter fun k : Fin raw.length ↦
            (raw[k]).machine = i ∧ (raw[k]).job = j) = ∅ := by
          ext k
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨_, hkj⟩
          rcases (hmem_raw (raw[k])).mp (List.getElem_mem k.isLt) with ⟨jk, hpk, hqk⟩
          have : jk = j := by rw [hqk] at hkj; exact hkj
          subst this
          exact hpos hpk
        rw [hfilt, sum_empty, one_mul, ← hji, hp0]
    · have hfilt : (univ.filter fun k : Fin raw.length ↦
          (raw[k]).machine = i ∧ (raw[k]).job = j) = ∅ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨hkm, hkj⟩
        rcases (hmem_raw (raw[k])).mp (List.getElem_mem k.isLt) with ⟨jk, _, hqk⟩
        have h1 : jk = j := by rw [hqk] at hkj; exact hkj
        have h2 : S.assign jk = i := by rw [hqk] at hkm; exact hkm
        exact hji (h1 ▸ h2)
      rw [hfilt, sum_empty, zero_mul]

/-- The preemptive embedding of a non-preemptive schedule preserves machine loads identically. -/
theorem NonPreemptiveSchedule.load_toPreemptive {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (S : NonPreemptiveSchedule m n) (i : Fin m) :
    (S.toPreemptive hp).load i = S.load p i := by
  classical
  apply le_antisymm
  · refine PreemptiveSchedule.load_le _ i (S.load_nonneg hp i) fun k hm ↦ ?_
    have hmem : (S.toPreemptive hp).pieces[k] ∈ (S.toPreemptive hp).pieces :=
      List.getElem_mem k.isLt
    simp only [NonPreemptiveSchedule.toPreemptive, List.mem_filterMap, List.mem_finRange,
      true_and] at hmem
    rcases hmem with ⟨j, hj⟩
    split_ifs at hj with hpos
    · have heq := Option.some.inj hj
      have hmi : S.assign j = i := by
        have h1 := congrArg ExecPiece.machine heq
        exact h1.trans hm
      have hstop : ((S.toPreemptive hp).pieces[k]).stop = npStart p S j + p (S.assign j) j :=
        (congrArg ExecPiece.stop heq).symm
      rw [hstop, ← hmi]
      exact npStart_add_le_load hp S j
  · have hge := (S.toPreemptive hp).load_toFractional_le i
    have hfrac : (S.toPreemptive hp).toFractional.load p i = S.load p i := by
      rw [FractionalSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum]
      have hval : ∀ j : Fin n, (S.toPreemptive hp).toFractional.frac i j * p i j =
          if S.assign j = i then p i j else 0 := fun j ↦ by
        change (if S.assign j = i then (1 : ℝ) else 0) * p i j = _
        split_ifs <;> simp
      simp_rw [hval, ← sum_filter]
    linarith

/-- Every non-preemptive load vector is a preemptive load vector. -/
theorem loadSetNP_subset_loadSetPP {m : ℕ} (I : UnrelatedInstance m) :
    loadSetNP I ⊆ loadSetPP I := by
  intro L hL
  rcases mem_loadSetNP_iff.mp hL with ⟨S, rfl⟩
  exact mem_loadSetPP_iff.mpr
    ⟨S.toPreemptive I.p_nonneg, funext fun i ↦ (S.load_toPreemptive I.p_nonneg i).symm⟩

/-- Every non-preemptive load vector is a fractional load vector. -/
theorem loadSetNP_subset_loadSetFP {m : ℕ} (I : UnrelatedInstance m) :
    loadSetNP I ⊆ loadSetFP I := by
  classical
  intro L hL
  rcases mem_loadSetNP_iff.mp hL with ⟨S, rfl⟩
  refine mem_loadSetFP_iff.mpr ⟨⟨fun i j ↦ if S.assign j = i then 1 else 0,
    fun i j ↦ by split_ifs <;> norm_num, fun j ↦ by simp⟩, ?_⟩
  ext i
  rw [NonPreemptiveSchedule.load_eq_sum, FractionalSchedule.load_eq_sum]
  have hite : ∀ j : Fin I.n, (if S.assign j = i then (1 : ℝ) else 0) * I.p i j =
      if S.assign j = i then I.p i j else 0 := fun j ↦ by split_ifs <;> simp
  simp_rw [hite, ← sum_filter]

/-- Permuting machine speeds does not change `warQmFPFixed`. -/
theorem warQmFPFixed_permute {m : ℕ} (s : RelatedSpeeds m) (σ : Equiv.Perm (Fin m)) :
    warQmFPFixed (s.permute σ) = warQmFPFixed s := by
  rw [warQmFPFixed_eq_iSup, warQmFPFixed_eq_iSup]
  refine iSup_congr fun I ↦ ?_
  have hset : loadSetFP (RelatedInstance.ofIdentical (s.permute σ) I).toUnrelated =
      (fun Y ↦ Y ∘ σ) '' loadSetFP (RelatedInstance.ofIdentical s I).toUnrelated := by
    ext L
    simp only [mem_loadSetFP_iff, Set.mem_image]
    constructor
    · rintro ⟨S, rfl⟩
      let S' : FractionalSchedule m (RelatedInstance.ofIdentical s I).toUnrelated.n :=
        ⟨fun i j ↦ S.frac (σ.symm i) j, fun i j ↦ S.frac_nonneg _ _, fun j ↦ by
          simpa using (Equiv.sum_comp σ.symm (fun i ↦ S.frac i j)).trans (S.frac_sum j)⟩
      refine ⟨S'.load (RelatedInstance.ofIdentical s I).toUnrelated.p, ⟨S', rfl⟩, ?_⟩
      ext i
      rw [Function.comp_apply, FractionalSchedule.load_eq_sum, FractionalSchedule.load_eq_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      change S.frac (σ.symm (σ i)) j * (I.p j / s.speed (σ i)) =
        S.frac i j * (I.p j / (s.permute σ).speed i)
      rw [Equiv.symm_apply_apply, RelatedSpeeds.permute_speed]
    · rintro ⟨_, ⟨S, rfl⟩, rfl⟩
      let S' : FractionalSchedule m (RelatedInstance.ofIdentical (s.permute σ) I).toUnrelated.n :=
        ⟨fun i j ↦ S.frac (σ i) j, fun i j ↦ S.frac_nonneg _ _, fun j ↦ by
          simpa using (Equiv.sum_comp σ (fun i ↦ S.frac i j)).trans (S.frac_sum j)⟩
      refine ⟨S', ?_⟩
      ext i
      rw [Function.comp_apply, FractionalSchedule.load_eq_sum, FractionalSchedule.load_eq_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      change S.frac (σ i) j * (I.p j / s.speed (σ i)) =
        S.frac (σ i) j * (I.p j / (s.permute σ).speed i)
      rw [RelatedSpeeds.permute_speed]
  rw [hset, bestPrefixRatio_comp_perm_image]

end Papers.arxiv_1304_4073

end
