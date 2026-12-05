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
public import Papers.arxiv_1304_4073.Schedules
public import Papers.arxiv_1304_4073.IdenticalNPBasic
public import Papers.arxiv_1304_4073.IdenticalNP
public import Papers.arxiv_1304_4073.IdenticalPPFP
public import Papers.arxiv_1304_4073.RelatedCore
public import Papers.arxiv_1304_4073.Unrelated

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses for `arXiv:1304.4073`

This module constructs concrete, non-degenerate witnesses on intended-domain instances (`m ≥ 2`,
strictly positive processing times and machine speeds, nontrivial schedules and execution pieces)
showing that all custom structures, predicates, and main theorem hypotheses in
`Papers.arxiv_1304_4073` are jointly satisfiable.
-/

namespace Papers.arxiv_1304_4073

open Finset

public section

/-- Non-degenerate witness for `IdenticalInstance`, `NonPreemptiveSchedule`, `lptAssign`, and
`loadSetNP` on `m = 3` identical machines with `5` strictly positive jobs. -/
theorem witness_identical_np_instance :
    ∃ (I : IdenticalInstance 3) (S : NonPreemptiveSchedule 3 I.n),
      I.n = 5 ∧ (∀ j, 0 < I.p j) ∧ Antitone I.p ∧
      S.load I.toUnrelated.p ∈ loadSetNP I.toUnrelated ∧
      ∑ i : Fin 3, S.load I.toUnrelated.p i = 20 := by
  let p : Fin 5 → ℝ := fun j ↦ 6 - (j.val : ℝ)
  have hp_pos : ∀ j, 0 < p j := fun j ↦ by
    dsimp only [p]
    have : (j.val : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith
  have hp_anti : Antitone p := fun a b hab ↦ by
    dsimp only [p]
    have : (a.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hab
    linarith
  let I : IdenticalInstance 3 := ⟨5, p, fun j ↦ le_of_lt (hp_pos j)⟩
  let S : NonPreemptiveSchedule 3 I.n := ⟨lptAssign 3 (by decide) I.p⟩
  refine ⟨I, S, rfl, hp_pos, hp_anti, mem_loadSetNP_iff.mpr ⟨S, rfl⟩, ?_⟩
  rw [S.sum_load_toUnrelated I]
  simp [I, p, Fin.sum_univ_five]
  norm_num

/-- Non-degenerate witness for `ExecPiece`, `PreemptiveSchedule`, `loadSetPP`, and
`lemma_4_preemptive_prefix_sum_le` on `m = 2` machines and `n = 3` jobs of length `2`, where
job `2` is genuinely split across both machines (`[2, 3)` on machine `0` and `[0, 1)` on
machine `1`) to achieve balanced load `(3, 3)`. -/
theorem witness_preemptive_schedule :
    ∃ (I : IdenticalInstance 2) (S : PreemptiveSchedule I.toUnrelated.p),
      I.n = 3 ∧ (∀ j, I.p j = 2) ∧ S.pieces.length = 4 ∧
      (∀ i : Fin 2, S.load i = 3) ∧
      Antitone S.load ∧
      S.load ∈ loadSetPP I.toUnrelated ∧
      (∀ T : NonPreemptiveSchedule 2 I.n,
        4 ≤ sortDescVec (T.load I.toUnrelated.p) ⟨0, by decide⟩) := by
  let I : IdenticalInstance 2 := ⟨3, fun _ ↦ 2, fun _ ↦ by norm_num⟩
  let e0 : ExecPiece 2 3 := ⟨0, 0, 0, 2, by norm_num, by norm_num⟩
  let e1 : ExecPiece 2 3 := ⟨1, 1, 1, 3, by norm_num, by norm_num⟩
  let e2a : ExecPiece 2 3 := ⟨0, 2, 2, 3, by norm_num, by norm_num⟩
  let e2b : ExecPiece 2 3 := ⟨1, 2, 0, 1, by norm_num, by norm_num⟩
  let pcs : List (ExecPiece 2 3) := [e0, e1, e2a, e2b]
  let frac : Fin 2 → Fin 3 → ℝ := ![![1, 0, 1 / 2], ![0, 1, 1 / 2]]
  have hfrac_nonneg : ∀ i j, 0 ≤ frac i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [frac]
  have hfrac_sum : ∀ j, ∑ i : Fin 2, frac i j = 1 := by
    intro j; fin_cases j <;> norm_num [frac, Fin.sum_univ_two]
  have hmdisj : ∀ a b : Fin pcs.length, a ≠ b →
      (pcs[a]).machine = (pcs[b]).machine →
      Disjoint (Set.Ico (pcs[a]).start (pcs[a]).stop)
        (Set.Ico (pcs[b]).start (pcs[b]).stop) := by
    intro a b hab hmach
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (simp [pcs, e0, e1, e2a, e2b] at hmach; done)
      | (rw [Set.disjoint_left]; intro x hx hy; simp [pcs, e0, e1, e2a, e2b] at hx hy; linarith)
  have hjdisj : ∀ a b : Fin pcs.length, a ≠ b →
      (pcs[a]).job = (pcs[b]).job →
      Disjoint (Set.Ico (pcs[a]).start (pcs[a]).stop)
        (Set.Ico (pcs[b]).start (pcs[b]).stop) := by
    intro a b hab hjob
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (simp [pcs, e0, e1, e2a, e2b] at hjob; done)
      | (rw [Set.disjoint_left]; intro x hx hy; simp [pcs, e0, e1, e2a, e2b] at hx hy; linarith)
  have hdur : ∀ i j,
      (∑ k : Fin pcs.length with (pcs[k]).machine = i ∧ (pcs[k]).job = j,
        ((pcs[k]).stop - (pcs[k]).start)) = frac i j * I.toUnrelated.p i j := by
    intro i j
    change (∑ k : Fin 4 with (pcs[k]).machine = i ∧ (pcs[k]).job = j,
      ((pcs[k]).stop - (pcs[k]).start)) = frac i j * 2
    rw [Finset.sum_filter, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [pcs, e0, e1, e2a, e2b, frac]; norm_num)
  let S : PreemptiveSchedule I.toUnrelated.p :=
    ⟨pcs, frac, hfrac_nonneg, hfrac_sum, hmdisj, hjdisj, hdur⟩
  have hload : ∀ i : Fin 2, S.load i = 3 := by
    intro i
    fin_cases i
    · refine le_antisymm (S.load_le 0 (by norm_num) fun ⟨kv, hkv⟩ hk ↦ ?_) ?_
      · change kv < 4 at hkv
        have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · change (2 : ℝ) ≤ 3; norm_num
        · exact absurd (show (1 : Fin 2) = 0 from hk) (by decide)
        · change (3 : ℝ) ≤ 3; norm_num
        · exact absurd (show (1 : Fin 2) = 0 from hk) (by decide)
      · have h2lt : 2 < S.pieces.length := by change 2 < 4; omega
        let k2 : Fin S.pieces.length := ⟨2, h2lt⟩
        exact (show (S.pieces[k2]).stop = 3 from rfl) ▸
          S.stop_le_load k2 (show (S.pieces[k2]).machine = 0 from rfl)
    · refine le_antisymm (S.load_le 1 (by norm_num) fun ⟨kv, hkv⟩ hk ↦ ?_) ?_
      · change kv < 4 at hkv
        have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact absurd (show (0 : Fin 2) = 1 from hk) (by decide)
        · change (3 : ℝ) ≤ 3; norm_num
        · exact absurd (show (0 : Fin 2) = 1 from hk) (by decide)
        · change (1 : ℝ) ≤ 3; norm_num
      · have h1lt : 1 < S.pieces.length := by change 1 < 4; omega
        let k1 : Fin S.pieces.length := ⟨1, h1lt⟩
        exact (show (S.pieces[k1]).stop = 3 from rfl) ▸
          S.stop_le_load k1 (show (S.pieces[k1]).machine = 1 from rfl)
  have hanti : Antitone S.load := fun a b _ ↦ by rw [hload a, hload b]
  have hnp_ge : ∀ T : NonPreemptiveSchedule 2 I.n,
      4 ≤ sortDescVec (T.load I.toUnrelated.p) ⟨0, by decide⟩ := by
    intro T
    have h2 :
        T.load I.toUnrelated.p 0 =
          2 * ((univ.filter fun j : Fin 3 ↦ T.assign j = 0).card : ℝ) ∧
        T.load I.toUnrelated.p 1 =
          2 * ((univ.filter fun j : Fin 3 ↦ T.assign j = 1).card : ℝ) := by
      constructor <;>
      · change T.load (fun _ j ↦ I.p j) _ = _
        rw [NonPreemptiveSchedule.load_eq_sum]
        simp [I, mul_comm]
    have hcard_sum : (univ.filter fun j : Fin 3 ↦ T.assign j = 0).card +
        (univ.filter fun j : Fin 3 ↦ T.assign j = 1).card = 3 := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 3)))
        (t := (univ : Finset (Fin 2))) (f := T.assign) (fun _ _ ↦ mem_univ _)
      have h' : ∑ i : Fin 2, (univ.filter fun j : Fin 3 ↦ T.assign j = i).card = 3 := by
        simpa using h.symm
      rw [Fin.sum_univ_two] at h'
      exact h'
    have hex : ∃ i : Fin 2, 4 ≤ T.load I.toUnrelated.p i := by
      by_cases h0 : 2 ≤ (univ.filter fun j : Fin 3 ↦ T.assign j = 0).card
      · refine ⟨0, ?_⟩; rw [h2.1]
        have : (2 : ℝ) ≤ ((univ.filter fun j : Fin 3 ↦ T.assign j = 0).card : ℝ) := by
          exact_mod_cast h0
        linarith
      · refine ⟨1, ?_⟩; rw [h2.2]
        have h1 : 2 ≤ (univ.filter fun j : Fin 3 ↦ T.assign j = 1).card := by omega
        have : (2 : ℝ) ≤ ((univ.filter fun j : Fin 3 ↦ T.assign j = 1).card : ℝ) := by
          exact_mod_cast h1
        linarith
    rcases hex with ⟨i, hi⟩
    have htop : T.load I.toUnrelated.p i ≤ sortDescVec (T.load I.toUnrelated.p) ⟨0, by decide⟩ := by
      have h1 := sum_finset_le_prefixSum_sortDescVec (T.load I.toUnrelated.p)
        (s := {i}) (k := 1) (card_singleton i)
      rw [sum_singleton, TauCeti.prefixSum_def] at h1
      have hfilt : (univ.filter fun x : Fin 2 ↦ x.val < 1) = {⟨0, by decide⟩} := by
        ext x; fin_cases x <;> simp
      rw [hfilt, sum_singleton] at h1
      exact h1
    linarith
  exact ⟨I, S, rfl, fun _ ↦ rfl, rfl, hload, hanti, mem_loadSetPP_iff.mpr ⟨S, rfl⟩, hnp_ge⟩

/-- Non-degenerate witness for `RelatedSpeeds`, `RelatedInstance`, `FractionalSchedule`,
`IsRegular`, and `relatedFixedRatio` on `m = 3` machines with strictly decreasing speeds
`(4, 2, 1)` and strictly decreasing regular unit-job loads `(1/6, 1/8, 1/12)`. -/
theorem witness_related_regular_fractional :
    ∃ (s : RelatedSpeeds 3) (S : FractionalSchedule 3 1),
      Antitone s.speed ∧ s.speed 2 < s.speed 1 ∧ s.speed 1 < s.speed 0 ∧
      IsRegular s S ∧
      unitRelatedLoad s S 2 < unitRelatedLoad s S 1 ∧
      unitRelatedLoad s S 1 < unitRelatedLoad s S 0 ∧
      S.load (unitRelated s).toUnrelated.p ∈ loadSetFP (unitRelated s).toUnrelated ∧
      1 < relatedFixedRatio (by decide) s := by
  let sp : Fin 3 → ℝ := ![4, 2, 1]
  have hsp_pos : ∀ i, 0 < sp i := fun i ↦ by fin_cases i <;> norm_num [sp]
  have hsp_anti : Antitone sp := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢ <;>
      first | exact absurd hab (by decide) | norm_num [sp]
  let s : RelatedSpeeds 3 := ⟨sp, hsp_pos⟩
  let frac : Fin 3 → Fin 1 → ℝ := fun i _ ↦ (![2 / 3, 1 / 4, 1 / 12] : Fin 3 → ℝ) i
  have hfrac_nonneg : ∀ i j, 0 ≤ frac i j := fun i j ↦ by
    fin_cases i; all_goals norm_num [frac]
  have hfrac_sum : ∀ j, ∑ i : Fin 3, frac i j = 1 := fun _ ↦ by
    simp [frac, Fin.sum_univ_three]; norm_num
  let S : FractionalSchedule 3 1 := ⟨frac, hfrac_nonneg, hfrac_sum⟩
  have hL0 : unitRelatedLoad s S 0 = 1 / 6 := by
    rw [unitRelatedLoad_apply]; norm_num [s, sp, S, frac]
  have hL1 : unitRelatedLoad s S 1 = 1 / 8 := by
    rw [unitRelatedLoad_apply]; norm_num [s, sp, S, frac]
  have hL2 : unitRelatedLoad s S 2 = 1 / 12 := by
    rw [unitRelatedLoad_apply]; norm_num [s, sp, S, frac]
  have hreg : IsRegular s S := by
    rw [isRegular_iff]
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd hab (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hL0, hL1, hL2]; norm_num)
  have hratio : 1 < relatedFixedRatio (by decide) s := by
    have hval : relatedFixedRatio (by decide) s = 14 / 11 := by
      rw [relatedFixedRatio_eq]
      have hSsum : ∑ i : Fin 3, s.speed i = 7 := by
        simp [s, sp, Fin.sum_univ_three]; norm_num
      have hfilt : (univ.filter fun i : Fin 3 ↦ i.val < 1) = {0} := by
        ext i; fin_cases i <;> simp
      rw [hSsum, show (7 : ℝ) / s.speed ⟨0, by decide⟩ = 7 / 4 from by norm_num [s, sp],
        show Nat.floor ((7 : ℝ) / 4) = 1 from by rw [Nat.floor_eq_iff (by norm_num)]; norm_num,
        hfilt, sum_singleton]
      norm_num [s, sp]
    rw [hval]
    norm_num
  refine ⟨s, S, hsp_anti, by norm_num [s, sp], by norm_num [s, sp], hreg,
    by rw [hL2, hL1]; norm_num, by rw [hL1, hL0]; norm_num,
    mem_loadSetFP_iff.mpr ⟨S, rfl⟩, hratio⟩

/-- Non-degenerate witness for genuinely machine-dependent `UnrelatedInstance 2`, `minJobTime`,
and the inclusion of load sets `loadSetNP ⊆ loadSetPP ⊆ loadSetFP`. -/
theorem witness_unrelated_instance :
    ∃ (I : UnrelatedInstance 2) (S : NonPreemptiveSchedule 2 I.n) (j₀ j₁ : Fin I.n),
      I.n = 3 ∧
      I.p 0 j₀ * I.p 1 j₁ ≠ I.p 0 j₁ * I.p 1 j₀ ∧
      (∀ j, 0 < minJobTime (by decide) I j) ∧
      S.load I.p ∈ loadSetNP I ∧
      S.load I.p ∈ loadSetPP I ∧
      S.load I.p ∈ loadSetFP I := by
  let p : Fin 2 → Fin 3 → ℝ := ![![1, 4, 2], ![3, 1, 5]]
  have hp_pos : ∀ i j, 0 < p i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [p]
  let I : UnrelatedInstance 2 := ⟨3, p, fun i j ↦ le_of_lt (hp_pos i j)⟩
  let S : NonPreemptiveSchedule 2 I.n := ⟨![0, 1, 0]⟩
  have hmin : ∀ j : Fin I.n, 0 < minJobTime (by decide) I j := by
    intro j
    rcases exists_minJobTime_machine (by decide) I j with ⟨i, hi⟩
    rw [← hi]
    exact hp_pos i j
  have hnp : S.load I.p ∈ loadSetNP I := mem_loadSetNP_iff.mpr ⟨S, rfl⟩
  exact ⟨I, S, (0 : Fin 3), (1 : Fin 3), rfl, by norm_num [I, p], hmin, hnp,
    loadSetNP_subset_loadSetPP I hnp, loadSetNP_subset_loadSetFP I hnp⟩

/-- Concrete witness at `m = 3` for the repaired parameter `rmRepaired`, its difference from the
literal formula `rmSource`, and the strict inequality `1 < warPmNP 3`. -/
theorem witness_repaired_rm_three :
    0 < rmRepaired 3 ∧ rmRepaired 3 < 1 ∧ rmRepaired 3 ≠ rmSource 3 ∧ 1 < warPmNP 3 := by
  have h1 : 0 < rmRepaired 3 := by
    rw [rmRepaired_three]
    have hlt : (17 : ℝ) < Real.sqrt 313 := by
      calc (17 : ℝ) = Real.sqrt (17 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 313 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h2 : rmRepaired 3 < 1 := by
    rw [rmRepaired_three]
    have hlt : Real.sqrt 313 < 19 := by
      calc Real.sqrt 313 < Real.sqrt (19 ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 19 := Real.sqrt_sq (by norm_num)
    linarith
  have hne : rmRepaired 3 ≠ rmSource 3 := by
    intro heq
    rw [rmRepaired_three, rmSource_three] at heq
    have hgt1 : (138 : ℝ) / 10 < Real.sqrt 193 := by
      calc (138 : ℝ) / 10 = Real.sqrt (((138 : ℝ) / 10) ^ 2) :=
            (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 193 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt2 : Real.sqrt 313 < (177 : ℝ) / 10 := by
      calc Real.sqrt 313 < Real.sqrt (((177 : ℝ) / 10) ^ 2) :=
            Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = (177 : ℝ) / 10 := Real.sqrt_sq (by norm_num)
    linarith
  exact ⟨h1, h2, hne, one_lt_warPmNP (by decide)⟩

end

end Papers.arxiv_1304_4073
