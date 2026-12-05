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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identical Machines: `P2(NP)`, Lower Bound for `Pm(NP)`, Lemma 2, and `P3(NP)`

Formalizes the foundational Section 2 non-preemptive results from Long Wan, *"Simultaneous
approximation for scheduling problems"* (`arXiv:1304.4073`):

* `warPmNP_two`: `WAR(P2(NP)) = 1` (`main.tex:204-205`).
* `warPmNP_ge_repaired_lower_bound` and `one_lt_warPmNP`: `WAR(Pm(NP)) ≥ 1 + r_m' / (m (m - 1)) > 1`
  for `m ≥ 3` (`main.tex:205-233`), together with `line227_identity_false_with_source_rm`
  documenting the sign discrepancy (`- 2` vs `+ 2`) in the source expression for `r_m`
  (`main.tex:210,227`).
* Lemma 2 (`le:2`, `main.tex:238-242`): `prefixSumLe_append`, `lemma_2_prefixSumLe_append_fin2`,
  and `prefixSumLe_of_two_coord_transfer`.
* `warPmNP_three_le_sqrt_five_sub_one`: `WAR(P3(NP)) ≤ √5 - 1` (`main.tex:292-295,441-463`).
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### `WAR(P2(NP)) = 1` (`main.tex:204-205`) -/

/-- For `P2(NP)`, every makespan-minimizing schedule `S` satisfies `s(S) ≤ 1` (and `= 1` when
total work is positive), hence `WAR(P2(NP)) = 1` (`main.tex:204-205`). -/
theorem warPmNP_two : warPmNP 2 = 1 := by
  classical
  rw [warPmNP_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun I ↦ ?_
    let f : (Fin I.n → Fin 2) → ℝ := fun a ↦
      sortDescVec ((NonPreemptiveSchedule.mk a).load I.toUnrelated.p) 0
    have hne : (univ : Finset (Fin I.n → Fin 2)).Nonempty := ⟨fun _ ↦ 0, mem_univ _⟩
    obtain ⟨a₀, _, ha₀_min⟩ := exists_min_image univ f hne
    let S : NonPreemptiveSchedule 2 I.n := ⟨a₀⟩
    refine (bestPrefixRatio_le_of_mem (mem_loadSetNP_iff.mpr ⟨S, rfl⟩)).trans ?_
    rw [← ENNReal.ofReal_one]
    refine prefixRatio_le_ofReal zero_le_one fun Y hY ↦ ?_
    rw [one_smul]
    rcases mem_loadSetNP_iff.mp hY with ⟨T, rfl⟩
    intro k
    rw [← TauCeti.prefixSum_min k (sortDescVec (S.load I.toUnrelated.p)),
      ← TauCeti.prefixSum_min k (sortDescVec (T.load I.toUnrelated.p))]
    have hmin : min k 2 = 0 ∨ min k 2 = 1 ∨ min k 2 = 2 := by omega
    rcases hmin with h0 | h1 | h2
    · rw [h0, TauCeti.prefixSum_zero, TauCeti.prefixSum_zero]
    · rw [h1, TauCeti.prefixSum_succ (by omega : 0 < 2), TauCeti.prefixSum_succ (by omega : 0 < 2)]
      simp only [TauCeti.prefixSum_zero, zero_add]
      exact ha₀_min T.assign (mem_univ _)
    · rw [h2, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
        sum_sortDescVec, sum_sortDescVec,
        S.sum_load_toUnrelated I, T.sum_load_toUnrelated I]
  · let I1 : IdenticalInstance 2 := ⟨1, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
    refine le_trans ?_ (le_iSup_of_le I1 le_rfl)
    refine one_le_bestPrefixRatio fun X hX ↦ ?_
    rcases mem_loadSetNP_iff.mp hX with ⟨S, rfl⟩
    rw [S.sum_load_toUnrelated I1]
    simp [I1]

/-! ### Lower bound `WAR(Pm(NP)) > 1` for `m ≥ 3` (`main.tex:205-233`) -/

/-- Literal expression for `r_m` written on `main.tex:210` (with `- 2` in `m^3 - m^2 - m - 2`). -/
@[expose]
noncomputable def rmSource (m : ℕ) : ℝ :=
  let B : ℝ := (m : ℝ) ^ 3 - (m : ℝ) ^ 2 - (m : ℝ) - 2
  (Real.sqrt (B ^ 2 + 4 * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) - B) / 2

/-- Repaired value `r_m'` (replacing `- 2` by `+ 2` in `m^3 - m^2 - m + 2`) that satisfies the
balancing identity `m(m-1)^2 / (m(m-1)^2 - (m - 2 - r_m')) = 1 + r_m' / (m(m-1))` of
`main.tex:227`. -/
@[expose]
noncomputable def rmRepaired (m : ℕ) : ℝ :=
  let B : ℝ := (m : ℝ) ^ 3 - (m : ℝ) ^ 2 - (m : ℝ) + 2
  (Real.sqrt (B ^ 2 + 4 * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) - B) / 2

/-- Closed-form radical value of `rmSource 3`. -/
theorem rmSource_three : rmSource 3 = (Real.sqrt 193 - 13) / 2 := by
  unfold rmSource
  norm_num

/-- Closed-form radical value of `rmRepaired 3`. -/
theorem rmRepaired_three : rmRepaired 3 = (Real.sqrt 313 - 17) / 2 := by
  unfold rmRepaired
  norm_num

/-- Counterexample witnessing that the literal sign `- 2` in `r_m` (`main.tex:210`) does not
satisfy the claimed identity `main.tex:227` at `m = 3`. -/
theorem line227_identity_false_with_source_rm :
    ((3 : ℝ) * (3 - 1) ^ 2) / ((3 : ℝ) * (3 - 1) ^ 2 - (3 - 2 - rmSource 3)) ≠
      1 + rmSource 3 / ((3 : ℝ) * (3 - 1)) := by
  intro heq
  have hr_eq : rmSource 3 = (Real.sqrt 193 - 13) / 2 := by
    unfold rmSource
    norm_num
  have hsq : Real.sqrt 193 ^ 2 = 193 := Real.sq_sqrt (by norm_num)
  have hr_quad : rmSource 3 ^ 2 + 13 * rmSource 3 - 6 = 0 := by
    rw [hr_eq]; nlinarith [hsq]
  have hr_pos : 0 < rmSource 3 := by
    rw [hr_eq]
    have h13 : (13 : ℝ) < Real.sqrt 193 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hdenom_pos : 0 < (3 : ℝ) * (3 - 1) ^ 2 - (3 - 2 - rmSource 3) := by linarith
  have hcross : ((3 : ℝ) * (3 - 1) ^ 2) * ((3 : ℝ) * (3 - 1)) =
      (((3 : ℝ) * (3 - 1)) + rmSource 3) *
        ((3 : ℝ) * (3 - 1) ^ 2 - (3 - 2 - rmSource 3)) := by
    have hd1 : (3 : ℝ) * (3 - 1) ^ 2 - (3 - 2 - rmSource 3) ≠ 0 := ne_of_gt hdenom_pos
    have hd2 : (3 : ℝ) * (3 - 1) ≠ 0 := by norm_num
    field_simp at heq
    linarith
  nlinarith

private theorem rmRepaired_quad {m : ℕ} (hm : 3 ≤ m) :
    rmRepaired m ^ 2 + ((m : ℝ) ^ 3 - (m : ℝ) ^ 2 - (m : ℝ) + 2) * rmRepaired m -
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) = 0 := by
  have hmR : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  let B : ℝ := (m : ℝ) ^ 3 - (m : ℝ) ^ 2 - (m : ℝ) + 2
  let C : ℝ := (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    positivity
  have hD_nonneg : 0 ≤ B ^ 2 + 4 * C := by positivity
  have hsq : Real.sqrt (B ^ 2 + 4 * C) ^ 2 = B ^ 2 + 4 * C := Real.sq_sqrt hD_nonneg
  have hr_val : rmRepaired m = (Real.sqrt (B ^ 2 + 4 * C) - B) / 2 := by
    unfold rmRepaired; dsimp only [B, C]; ring_nf
  rw [hr_val]
  dsimp only [B, C] at hsq ⊢
  nlinarith only [hsq]

private theorem rmRepaired_bounds {m : ℕ} (hm : 3 ≤ m) :
    0 < rmRepaired m ∧ rmRepaired m < (m : ℝ) - 2 := by
  have hmR : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  let B : ℝ := (m : ℝ) ^ 3 - (m : ℝ) ^ 2 - (m : ℝ) + 2
  let C : ℝ := (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)
  have hB_pos : 0 < B := by
    have : B = ((m : ℝ) - 2) * ((m : ℝ) ^ 2 + (m : ℝ) + 1) + 4 := by ring
    nlinarith
  have hC_pos : 0 < C := by
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    positivity
  have hpos : 0 < rmRepaired m := by
    have hr_val : rmRepaired m = (Real.sqrt (B ^ 2 + 4 * C) - B) / 2 := by
      unfold rmRepaired; dsimp only [B, C]; ring_nf
    rw [hr_val]
    have hlt : B < Real.sqrt (B ^ 2 + 4 * C) := by
      conv_lhs => rw [← Real.sqrt_sq (le_of_lt hB_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith)
    linarith
  have hlt : rmRepaired m < (m : ℝ) - 2 := by
    have hq := rmRepaired_quad hm
    by_contra hge
    push Not at hge
    have h1 : ((m : ℝ) - 2) ^ 2 + B * ((m : ℝ) - 2) - C ≤
        rmRepaired m ^ 2 + B * rmRepaired m - C := by
      nlinarith
    have h2 : ((m : ℝ) - 2) ^ 2 + B * ((m : ℝ) - 2) - C =
        (m : ℝ) * ((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2) := by
      dsimp only [B, C]; ring
    have h3 : 0 < (m : ℝ) * ((m : ℝ) - 1) ^ 2 * ((m : ℝ) - 2) := by
      have ha : (0 : ℝ) < m := by linarith
      have hb : (0 : ℝ) < ((m : ℝ) - 1) ^ 2 := by nlinarith
      have hc : (0 : ℝ) < (m : ℝ) - 2 := by linarith
      positivity
    linarith
  exact ⟨hpos, hlt⟩

/-- Lower bound for `Pm(NP)` with `m ≥ 3` (`main.tex:205-233`, using the repaired parameter
`rmRepaired m`): `WAR(Pm(NP)) ≥ 1 + rmRepaired m / (m (m - 1))`. -/
theorem warPmNP_ge_repaired_lower_bound {m : ℕ} (hm : 3 ≤ m) :
    ENNReal.ofReal (1 + rmRepaired m / ((m : ℝ) * ((m : ℝ) - 1))) ≤ warPmNP m := by
  classical
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  have hmR : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hrm := rmRepaired_bounds hm
  have hrm_pos : 0 < rmRepaired m := hrm.1
  have hrm_lt : rmRepaired m < (m : ℝ) - 2 := hrm.2
  have hquad := rmRepaired_quad hm
  let nSmall := m
  let nMed := (m - 1) * (m - 2)
  have hnMed_pos : 0 < nMed := Nat.mul_pos (by omega) (by omega)
  let nTot := nSmall + nMed + 1
  let bigIdx : Fin nTot := ⟨nSmall + nMed, by omega⟩
  let p : Fin nTot → ℝ := fun j ↦
    if j.val < nSmall then ((m : ℝ) - 1)
    else if j.val < nSmall + nMed then (m : ℝ)
    else ((m : ℝ) - 1) ^ 2 + rmRepaired m
  have hp_nonneg : ∀ j, 0 ≤ p j := fun j ↦ by
    dsimp only [p]; split_ifs <;> nlinarith
  let I : IdenticalInstance m := ⟨nTot, p, hp_nonneg⟩
  rw [warPmNP_eq_iSup]
  refine le_trans ?_ (le_iSup_of_le I le_rfl)
  rw [le_bestPrefixRatio_iff]
  intro X hX
  rcases mem_loadSetNP_iff.mp hX with ⟨R, rfl⟩
  let p_mat : Fin m → Fin nTot → ℝ := fun _ j ↦ p j
  let R' : NonPreemptiveSchedule m nTot := ⟨R.assign⟩
  change ENNReal.ofReal (1 + rmRepaired m / ((m : ℝ) * ((m : ℝ) - 1))) ≤
    prefixRatio (loadSetNP I.toUnrelated) (R'.load p_mat)
  refine ofReal_le_prefixRatio fun a ha hY ↦ ?_
  -- Construct schedule `S` with makespan `m(m - 1)`
  let assignS : Fin nTot → Fin m := fun j ↦
    if hj0 : j.val < nSmall then ⟨0, hm0⟩
    else if hj : j.val < nSmall + nMed then
      ⟨2 + (j.val - nSmall) / (m - 1), by
        have hlt : (j.val - nSmall) / (m - 1) < m - 2 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have hcomm : nMed = (m - 2) * (m - 1) := Nat.mul_comm (m - 1) (m - 2)
          omega
        omega⟩
    else ⟨1, hm1⟩
  let S : NonPreemptiveSchedule m nTot := ⟨assignS⟩
  have hS_load_le : ∀ i : Fin m, S.load p_mat i ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    intro i
    rw [NonPreemptiveSchedule.load_eq_sum]
    dsimp only [p_mat, S]
    by_cases hi0 : i.val = 0
    · have hfilt : (univ.filter fun j : Fin nTot ↦ assignS j = i) =
          univ.filter (fun j : Fin nTot ↦ j.val < nSmall) := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        by_cases h1 : j.val < nSmall
        · simp [assignS, h1, Fin.ext_iff, hi0]
        · by_cases h2 : j.val < nSmall + nMed
          · simp only [assignS, h1, h2, ↓reduceDIte, Fin.ext_iff, hi0]
            exact iff_of_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2)
              (Nat.le_add_right 2 _))) not_false
          · simp only [assignS, h1, h2, ↓reduceDIte, Fin.ext_iff, hi0]
            exact iff_of_false (by decide) not_false
      rw [hfilt]
      have hval : ∀ j ∈ univ.filter (fun j : Fin nTot ↦ j.val < nSmall), p j = (m : ℝ) - 1 := by
        intro j hj; simp only [mem_filter, mem_univ, true_and] at hj; simp [p, hj]
      rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
      have hcard : (univ.filter fun j : Fin nTot ↦ j.val < nSmall).card = m := by
        have hEq : (univ.filter fun j : Fin nTot ↦ j.val < nSmall) =
            (Finset.range nSmall).attach.image (fun y ↦ ⟨y.1, by
              have := Finset.mem_range.mp y.2; omega⟩) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
        rw [hEq, card_image_of_injective]
        · simp [nSmall]
        · intro x y h; exact Subtype.ext (congrArg Fin.val h)
      rw [hcard]
    · by_cases hi1 : i.val = 1
      · have hfilt : (univ.filter fun j : Fin nTot ↦ assignS j = i) = {bigIdx} := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          by_cases h1 : j.val < nSmall
          · simp only [assignS, h1, ↓reduceDIte, Fin.ext_iff, hi1, bigIdx]
            exact iff_of_false (by omega) (by omega)
          · by_cases h2 : j.val < nSmall + nMed
            · simp only [assignS, h1, h2, ↓reduceDIte, Fin.ext_iff, hi1, bigIdx]
              exact iff_of_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 2)
                (Nat.le_add_right 2 _))) (by omega)
            · simp only [assignS, h1, h2, ↓reduceDIte, Fin.ext_iff, hi1, bigIdx]
              exact iff_of_true trivial (by omega)
        rw [hfilt, sum_singleton]
        have hpbig : p bigIdx = ((m : ℝ) - 1) ^ 2 + rmRepaired m := by
          simp [p, bigIdx]
        rw [hpbig]
        nlinarith
      · have hi2 : 2 ≤ i.val := by omega
        let q := i.val - 2
        have hq_lt : q < m - 2 := by omega
        have hfilt : (univ.filter fun j : Fin nTot ↦ assignS j = i) =
            univ.filter (fun j : Fin nTot ↦
              nSmall + q * (m - 1) ≤ j.val ∧ j.val < nSmall + (q + 1) * (m - 1)) := by
          ext j
          simp only [mem_filter, mem_univ, true_and]
          by_cases h1 : j.val < nSmall
          · simp only [assignS, h1, ↓reduceDIte, Fin.ext_iff]
            exact iff_of_false (by omega) (by omega)
          · by_cases h2 : j.val < nSmall + nMed
            · simp only [assignS, h1, h2, ↓reduceDIte, Fin.ext_iff]
              constructor
              · intro h
                have hdiv : (j.val - nSmall) / (m - 1) = q := by omega
                have hlo := Nat.div_mul_le_self (j.val - nSmall) (m - 1)
                have hhi := Nat.lt_mul_div_succ (j.val - nSmall) (show 0 < m - 1 by omega)
                rw [hdiv] at hlo hhi
                have hcomm : (m - 1) * (q + 1) = (q + 1) * (m - 1) := Nat.mul_comm _ _
                omega
              · intro h
                have hdiv : (j.val - nSmall) / (m - 1) = q := by
                  apply Nat.div_eq_of_lt_le
                  · omega
                  · have : (q + 1) * (m - 1) = q * (m - 1) + (m - 1) := by ring
                    omega
                omega
            · simp only [assignS, h1, h2, ↓reduceDIte, Fin.ext_iff]
              have hle : (q + 1) * (m - 1) ≤ (m - 2) * (m - 1) :=
                Nat.mul_le_mul_right (m - 1) (by omega)
              have hcomm : (m - 2) * (m - 1) = nMed := Nat.mul_comm _ _
              exact iff_of_false (by omega) (by omega)
        rw [hfilt]
        have hval : ∀ j ∈ univ.filter (fun j : Fin nTot ↦
            nSmall + q * (m - 1) ≤ j.val ∧ j.val < nSmall + (q + 1) * (m - 1)), p j = (m : ℝ) := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          have hle : (q + 1) * (m - 1) ≤ nMed :=
            (Nat.mul_le_mul_right (m - 1) (show q + 1 ≤ m - 2 by omega)).trans_eq (Nat.mul_comm _ _)
          simp [p, show ¬ j.val < nSmall by omega, show j.val < nSmall + nMed by omega]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
        have hcard : (univ.filter fun j : Fin nTot ↦
            nSmall + q * (m - 1) ≤ j.val ∧ j.val < nSmall + (q + 1) * (m - 1)).card = m - 1 := by
          have hle : (q + 1) * (m - 1) ≤ nMed :=
            (Nat.mul_le_mul_right (m - 1) (show q + 1 ≤ m - 2 by omega)).trans_eq (Nat.mul_comm _ _)
          have hEq : (univ.filter fun j : Fin nTot ↦
              nSmall + q * (m - 1) ≤ j.val ∧ j.val < nSmall + (q + 1) * (m - 1)) =
              (Finset.Ico (nSmall + q * (m - 1)) (nSmall + (q + 1) * (m - 1))).attach.image
                (fun y ↦ ⟨y.1, by have := (Finset.mem_Ico.mp y.2).2; omega⟩) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
            constructor
            · intro hj; exact ⟨⟨j.val, Finset.mem_Ico.mpr hj⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_Ico.mp hv
          rw [hEq, card_image_of_injective]
          · simp only [card_attach, Nat.card_Ico]
            have : (q + 1) * (m - 1) = q * (m - 1) + (m - 1) := by ring
            omega
          · intro x y h; exact Subtype.ext (congrArg Fin.val h)
        rw [hcard, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, mul_comm]
  -- Construct schedule `T` with `(m - 1)`-th prefix sum `m(m-1)^2 - (m - 2 - rmRepaired m)`
  let assignT : Fin nTot → Fin m := fun j ↦
    if hj : j.val < nSmall then ⟨j.val, hj⟩
    else if hj2 : j.val < nSmall + nMed then
      ⟨1 + (j.val - nSmall) / (m - 2), by
        have hlt : (j.val - nSmall) / (m - 2) < m - 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          omega
        omega⟩
    else ⟨0, hm0⟩
  let T : NonPreemptiveSchedule m nTot := ⟨assignT⟩
  have hT_load : ∀ i : Fin m, T.load p_mat i =
      if i.val = 0 then (m : ℝ) * ((m : ℝ) - 1) + rmRepaired m
      else (m : ℝ) * ((m : ℝ) - 1) - 1 := by
    intro i
    rw [NonPreemptiveSchedule.load_eq_sum]
    dsimp only [p_mat, T]
    split_ifs with hi0
    · have hfilt : (univ.filter fun j : Fin nTot ↦ assignT j = i) = {⟨0, by omega⟩, bigIdx} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases h1 : j.val < nSmall
        · simp only [assignT, h1, ↓reduceDIte, Fin.ext_iff, hi0, bigIdx]
          constructor
          · intro h; left; exact h
          · rintro (h | h)
            · exact h
            · omega
        · by_cases h2 : j.val < nSmall + nMed
          · simp only [assignT, h1, h2, ↓reduceDIte, Fin.ext_iff, hi0, bigIdx]
            exact iff_of_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1)
              (Nat.le_add_right 1 _))) (by rintro (h | h) <;> omega)
          · simp only [assignT, h1, h2, ↓reduceDIte, Fin.ext_iff, hi0, bigIdx]
            exact iff_of_true trivial (Or.inr (by omega))
      rw [hfilt, sum_pair (by simp [Fin.ext_iff, bigIdx]; omega)]
      have hp0 : p ⟨0, by omega⟩ = (m : ℝ) - 1 := by simp [p, nSmall, hm0]
      have hpbig : p bigIdx = ((m : ℝ) - 1) ^ 2 + rmRepaired m := by simp [p, bigIdx]
      rw [hp0, hpbig]; ring
    · let q := i.val - 1
      have hq_lt : q < m - 1 := by omega
      let jSmall : Fin nTot := ⟨i.val, by omega⟩
      let sMed : Finset (Fin nTot) := univ.filter fun j : Fin nTot ↦
        nSmall + q * (m - 2) ≤ j.val ∧ j.val < nSmall + (q + 1) * (m - 2)
      have hfilt : (univ.filter fun j : Fin nTot ↦ assignT j = i) = insert jSmall sMed := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, sMed, jSmall]
        by_cases h1 : j.val < nSmall
        · simp only [assignT, h1, ↓reduceDIte, Fin.ext_iff]
          constructor
          · intro h; left; exact h
          · rintro (h | h)
            · exact h
            · omega
        · by_cases h2 : j.val < nSmall + nMed
          · simp only [assignT, h1, h2, ↓reduceDIte, Fin.ext_iff]
            constructor
            · intro h
              right
              have hdiv : (j.val - nSmall) / (m - 2) = q := by omega
              have hlo := Nat.div_mul_le_self (j.val - nSmall) (m - 2)
              have hhi := Nat.lt_mul_div_succ (j.val - nSmall) (show 0 < m - 2 by omega)
              rw [hdiv] at hlo hhi
              have hcomm : (m - 2) * (q + 1) = (q + 1) * (m - 2) := Nat.mul_comm _ _
              omega
            · rintro (h | h)
              · omega
              · have hdiv : (j.val - nSmall) / (m - 2) = q := by
                  apply Nat.div_eq_of_lt_le
                  · omega
                  · have : (q + 1) * (m - 2) = q * (m - 2) + (m - 2) := by ring
                    omega
                omega
          · simp only [assignT, h1, h2, ↓reduceDIte, Fin.ext_iff]
            have hle : (q + 1) * (m - 2) ≤ nMed :=
              Nat.mul_le_mul_right (m - 2) (by omega)
            exact iff_of_false (by omega) (by rintro (h | h) <;> omega)
      have hnotmem : jSmall ∉ sMed := by simp [sMed, jSmall, nSmall]; omega
      rw [hfilt, sum_insert hnotmem]
      have hpsmall : p jSmall = (m : ℝ) - 1 := by simp [p, jSmall, nSmall]
      have hval : ∀ j ∈ sMed, p j = (m : ℝ) := by
        intro j hj
        simp only [sMed, mem_filter, mem_univ, true_and] at hj
        have hle : (q + 1) * (m - 2) ≤ nMed := Nat.mul_le_mul_right (m - 2) (by omega)
        simp [p, show ¬ j.val < nSmall by omega, show j.val < nSmall + nMed by omega]
      rw [hpsmall, sum_congr rfl hval, sum_const, nsmul_eq_mul]
      have hcard : sMed.card = m - 2 := by
        have hle : (q + 1) * (m - 2) ≤ nMed := Nat.mul_le_mul_right (m - 2) (by omega)
        have hEq : sMed = (Finset.Ico (nSmall + q * (m - 2))
            (nSmall + (q + 1) * (m - 2))).attach.image
              (fun y ↦ ⟨y.1, by have := (Finset.mem_Ico.mp y.2).2; omega⟩) := by
          ext j
          simp only [sMed, mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
          constructor
          · intro hj; exact ⟨⟨j.val, Finset.mem_Ico.mpr hj⟩, rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_Ico.mp hv
        rw [hEq, card_image_of_injective]
        · simp only [card_attach, Nat.card_Ico]
          have : (q + 1) * (m - 2) = q * (m - 2) + (m - 2) := by ring
          omega
        · intro x y h; exact Subtype.ext (congrArg Fin.val h)
      rw [hcard, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]; ring
  have hT_anti : Antitone (T.load p_mat) := by
    intro u v huv
    rw [hT_load u, hT_load v]
    split_ifs with hv hu
    · exact le_rfl
    · exfalso; have := Fin.le_def.mp huv; omega
    · linarith
    · exact le_rfl
  have hT_pref : TauCeti.prefixSum (m - 1) (sortDescVec (T.load p_mat)) =
      (m : ℝ) * ((m : ℝ) - 1) ^ 2 - ((m : ℝ) - 2 - rmRepaired m) := by
    rw [sortDescVec_eq_self_of_antitone hT_anti, TauCeti.prefixSum_def]
    let z : Fin m := ⟨0, hm0⟩
    have hz_mem : z ∈ univ.filter (fun i : Fin m ↦ i.val < m - 1) := by
      simp [z]; omega
    rw [← add_sum_erase _ _ hz_mem, hT_load z]
    simp only [z, ↓reduceIte]
    have hrest : ∀ i ∈ (univ.filter (fun i : Fin m ↦ i.val < m - 1)).erase z,
        T.load p_mat i = (m : ℝ) * ((m : ℝ) - 1) - 1 := by
      intro i hi
      have hne : i.val ≠ 0 := fun h0 ↦ (mem_erase.mp hi).1 (Fin.ext h0)
      rw [hT_load i]
      simp only [hne, ↓reduceIte]
    rw [sum_congr rfl hrest, sum_const, nsmul_eq_mul]
    have hcard_all : (univ.filter (fun i : Fin m ↦ i.val < m - 1)).card = m - 1 := by
      have hEq : (univ.filter fun i : Fin m ↦ i.val < m - 1) =
          (Finset.range (m - 1)).attach.image
            (fun y ↦ ⟨y.1, by have := Finset.mem_range.mp y.2; omega⟩) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hEq, card_image_of_injective]
      · simp
      · intro x y h; exact Subtype.ext (congrArg Fin.val h)
    have hcard_er : ((univ.filter (fun i : Fin m ↦ i.val < m - 1)).erase z).card = m - 2 := by
      rw [card_erase_of_mem hz_mem, hcard_all]; omega
    rw [hcard_er, Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]; ring
  -- Now split on whether `bigIdx` is alone on its machine in `R'`
  by_cases halone : ∀ j : Fin nTot, R'.assign j = R'.assign bigIdx → j = bigIdx
  · -- Big job is scheduled alone: the other `m - 1` machines have total load `m(m - 1)^2`
    let others : Finset (Fin m) := univ.erase (R'.assign bigIdx)
    have hothers_card : others.card = m - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_fin]
    have hR_big : R'.load p_mat (R'.assign bigIdx) =
        ((m : ℝ) - 1) ^ 2 + rmRepaired m := by
      rw [NonPreemptiveSchedule.load_eq_sum]
      have hfilt : (univ.filter fun j : Fin nTot ↦ R'.assign j = R'.assign bigIdx) =
          {bigIdx} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨halone j, fun h ↦ h ▸ rfl⟩
      rw [hfilt, sum_singleton]
      simp [p_mat, p, bigIdx]
    have htotal : ∑ j : Fin nTot, p j =
        (m : ℝ) * ((m : ℝ) - 1) ^ 2 + ((m : ℝ) - 1) ^ 2 + rmRepaired m := by
      have htot_eq : ∑ j : Fin nTot, p j =
          ∑ i : Fin m, T.load p_mat i := (T.sum_load_identical p).symm
      rw [htot_eq]
      let z : Fin m := ⟨0, hm0⟩
      rw [← add_sum_erase _ _ (mem_univ z), hT_load z]
      simp only [z, ↓reduceIte]
      have hrest : ∀ i ∈ univ.erase z, T.load p_mat i = (m : ℝ) * ((m : ℝ) - 1) - 1 := by
        intro i hi
        have hne : i.val ≠ 0 := fun h0 ↦ (mem_erase.mp hi).1 (Fin.ext h0)
        rw [hT_load i]
        simp only [hne, ↓reduceIte]
      rw [sum_congr rfl hrest, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ z), card_fin,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring
    have hothers_sum : ∑ i ∈ others, R'.load p_mat i = (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
      have htot : ∑ i : Fin m, R'.load p_mat i = ∑ j : Fin nTot, p j :=
        R'.sum_load_identical p
      have hsplit := add_sum_erase univ (R'.load p_mat) (mem_univ (R'.assign bigIdx))
      change R'.load p_mat (R'.assign bigIdx) +
        ∑ i ∈ others, R'.load p_mat i = ∑ i : Fin m, R'.load p_mat i at hsplit
      linarith
    have hpref_R : (m : ℝ) * ((m : ℝ) - 1) ^ 2 ≤
        TauCeti.prefixSum (m - 1) (sortDescVec (R'.load p_mat)) :=
      hothers_sum ▸ sum_finset_le_prefixSum_sortDescVec (R'.load p_mat) hothers_card
    have hcmp := (prefixSumLe_smul_right_iff ha).mp
      (hY (T.load p_mat) (mem_loadSetNP_iff.mpr ⟨T, rfl⟩)) (m - 1)
    rw [hT_pref] at hcmp
    have hT_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) ^ 2 - ((m : ℝ) - 2 - rmRepaired m) := by nlinarith
    have hdenom_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    have hbal : (1 + rmRepaired m / ((m : ℝ) * ((m : ℝ) - 1))) *
        ((m : ℝ) * ((m : ℝ) - 1) ^ 2 - ((m : ℝ) - 2 - rmRepaired m)) =
        (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      nlinarith only [hquad]
    nlinarith only [hpref_R, hcmp, hT_pos, hbal]
  · -- Big job shares its machine with at least one other job `j'`
    push Not at halone
    rcases halone with ⟨j', hj'_eq, hj'_ne⟩
    have hpj' : (m : ℝ) - 1 ≤ p j' := by
      dsimp only [p]; split_ifs <;> nlinarith
    have hR_big_ge : (m : ℝ) * ((m : ℝ) - 1) + rmRepaired m ≤
        R'.load p_mat (R'.assign bigIdx) := by
      rw [NonPreemptiveSchedule.load_eq_sum]
      have hsub : ({bigIdx, j'} : Finset (Fin nTot)) ⊆
          univ.filter (fun j : Fin nTot ↦ R'.assign j = R'.assign bigIdx) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        simp only [mem_filter, mem_univ, true_and]
        rcases hx with rfl | rfl
        · rfl
        · exact hj'_eq
      have hsum_le := sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hp_nonneg j
      rw [sum_pair (Ne.symm hj'_ne)] at hsum_le
      have h1 : p_mat (R'.assign bigIdx) bigIdx = ((m : ℝ) - 1) ^ 2 + rmRepaired m := by
        simp [p_mat, p, bigIdx]
      have h2 : p_mat (R'.assign bigIdx) j' = p j' := rfl
      linarith
    have hR0_ge : (m : ℝ) * ((m : ℝ) - 1) + rmRepaired m ≤
        TauCeti.prefixSum 1 (sortDescVec (R'.load p_mat)) := by
      have h1 := sum_finset_le_prefixSum_sortDescVec (R'.load p_mat)
        (s := {R'.assign bigIdx}) (k := 1) (by simp)
      rw [sum_singleton] at h1
      exact hR_big_ge.trans h1
    have hS0_le : TauCeti.prefixSum 1 (sortDescVec (S.load p_mat)) ≤
        (m : ℝ) * ((m : ℝ) - 1) := by
      rw [TauCeti.prefixSum_succ hm0, TauCeti.prefixSum_zero, zero_add, sortDescVec_apply]
      exact hS_load_le (Tuple.sortDesc (S.load p_mat) ⟨0, hm0⟩)
    have hcmp := (prefixSumLe_smul_right_iff ha).mp
      (hY (S.load p_mat) (mem_loadSetNP_iff.mpr ⟨S, rfl⟩)) 1
    have hdenom_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    have h1 : (m : ℝ) * ((m : ℝ) - 1) + rmRepaired m ≤ a * ((m : ℝ) * ((m : ℝ) - 1)) := by
      nlinarith only [hR0_ge, hS0_le, hcmp, ha]
    have h2 : (1 + rmRepaired m / ((m : ℝ) * ((m : ℝ) - 1))) * ((m : ℝ) * ((m : ℝ) - 1)) =
        (m : ℝ) * ((m : ℝ) - 1) + rmRepaired m := by
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    nlinarith only [h1, h2, hdenom_pos]

/-- For `m ≥ 3`, `WAR(Pm(NP)) > 1` (`main.tex:205-233`). -/
theorem one_lt_warPmNP {m : ℕ} (hm : 3 ≤ m) : 1 < warPmNP m := by
  have hmR : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hpos : 0 < rmRepaired m / ((m : ℝ) * ((m : ℝ) - 1)) :=
    div_pos (rmRepaired_bounds hm).1 (by nlinarith)
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + rmRepaired m / ((m : ℝ) * ((m : ℝ) - 1))) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact lt_of_lt_of_le hlt (warPmNP_ge_repaired_lower_bound hm)

/-! ### Lemma 2 (`le:2`, `main.tex:238-242`) and two-coordinate transfer -/

/-- General concatenation monotonicity for `⪯_s`: if `X ⪯_s Y` on `Fin n` and `X' ⪯_s Y'` on
`Fin k`, then `Fin.append X X' ⪯_s Fin.append Y Y'` on `Fin (n + k)`. -/
theorem prefixSumLe_append {n k : ℕ} {X Y : Fin n → ℝ} {X' Y' : Fin k → ℝ}
    (hXY : prefixSumLe X Y) (hX'Y' : prefixSumLe X' Y') :
    prefixSumLe (Fin.append X X') (Fin.append Y Y') := by
  classical
  intro r
  rw [← TauCeti.prefixSum_min r (sortDescVec (Fin.append X X')),
    ← TauCeti.prefixSum_min r (sortDescVec (Fin.append Y Y'))]
  set r' := min r (n + k)
  have hr' : r' ≤ n + k := min_le_right r (n + k)
  rcases exists_finset_card_sum_eq_prefixSum_sortDescVec (Fin.append X X') hr' with
    ⟨s, hs_card, hs_sum⟩
  rw [← hs_sum]
  let s₁ : Finset (Fin n) := univ.filter (fun a : Fin n ↦ Fin.castAdd k a ∈ s)
  let s₂ : Finset (Fin k) := univ.filter (fun b : Fin k ↦ Fin.natAdd n b ∈ s)
  have hdisj_s : Disjoint (s₁.image (Fin.castAdd k)) (s₂.image (Fin.natAdd n)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases mem_image.mp hx2 with ⟨b, _, hEq⟩
    have := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hunion_s : s₁.image (Fin.castAdd k) ∪ s₂.image (Fin.natAdd n) = s := by
    ext x
    simp only [mem_union, mem_image, s₁, s₂, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
    · intro hx
      by_cases hxn : x.val < n
      · left
        refine ⟨⟨x.val, hxn⟩, ?_, Fin.ext rfl⟩
        convert hx using 1
        exact Fin.ext rfl
      · right
        refine ⟨⟨x.val - n, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        convert hx using 1
        ext; simp; omega
  have hcard_split : s₁.card + s₂.card = r' := by
    have := congrArg Finset.card hunion_s
    rw [card_union_of_disjoint hdisj_s,
      card_image_of_injective _ (Fin.castAdd_injective n k),
      card_image_of_injective _ (Fin.natAdd_injective k n), hs_card] at this
    exact this
  have hsum_split : ∑ x ∈ s, Fin.append X X' x = ∑ a ∈ s₁, X a + ∑ b ∈ s₂, X' b := by
    rw [← hunion_s, sum_union hdisj_s,
      sum_image (fun a₁ _ a₂ _ h ↦ Fin.castAdd_injective n k h),
      sum_image (fun b₁ _ b₂ _ h ↦ Fin.natAdd_injective k n h)]
    congr 1
    · exact sum_congr rfl fun a _ ↦ Fin.append_left X X' a
    · exact sum_congr rfl fun b _ ↦ Fin.append_right X X' b
  rw [hsum_split]
  have hs1_le : s₁.card ≤ n := by simpa using card_le_univ s₁
  have hs2_le : s₂.card ≤ k := by simpa using card_le_univ s₂
  rcases exists_finset_card_sum_eq_prefixSum_sortDescVec Y hs1_le with ⟨t₁, ht1_card, ht1_sum⟩
  rcases exists_finset_card_sum_eq_prefixSum_sortDescVec Y' hs2_le with ⟨t₂, ht2_card, ht2_sum⟩
  let t : Finset (Fin (n + k)) := t₁.image (Fin.castAdd k) ∪ t₂.image (Fin.natAdd n)
  have hdisj_t : Disjoint (t₁.image (Fin.castAdd k)) (t₂.image (Fin.natAdd n)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    rcases mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases mem_image.mp hx2 with ⟨b, _, hEq⟩
    have := congrArg Fin.val hEq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have ht_card : t.card = r' := by
    rw [card_union_of_disjoint hdisj_t,
      card_image_of_injective _ (Fin.castAdd_injective n k),
      card_image_of_injective _ (Fin.natAdd_injective k n), ht1_card, ht2_card, hcard_split]
  have ht_sum : ∑ x ∈ t, Fin.append Y Y' x = ∑ a ∈ t₁, Y a + ∑ b ∈ t₂, Y' b := by
    rw [sum_union hdisj_t,
      sum_image (fun a₁ _ a₂ _ h ↦ Fin.castAdd_injective n k h),
      sum_image (fun b₁ _ b₂ _ h ↦ Fin.natAdd_injective k n h)]
    congr 1
    · exact sum_congr rfl fun a _ ↦ Fin.append_left Y Y' a
    · exact sum_congr rfl fun b _ ↦ Fin.append_right Y Y' b
  calc ∑ a ∈ s₁, X a + ∑ b ∈ s₂, X' b
      ≤ TauCeti.prefixSum s₁.card (sortDescVec X) +
          TauCeti.prefixSum s₂.card (sortDescVec X') :=
        add_le_add (sum_finset_le_prefixSum_sortDescVec X rfl)
          (sum_finset_le_prefixSum_sortDescVec X' rfl)
    _ ≤ TauCeti.prefixSum s₁.card (sortDescVec Y) +
          TauCeti.prefixSum s₂.card (sortDescVec Y') :=
        add_le_add (hXY s₁.card) (hX'Y' s₂.card)
    _ = ∑ a ∈ t₁, Y a + ∑ b ∈ t₂, Y' b := by rw [ht1_sum, ht2_sum]
    _ = ∑ x ∈ t, Fin.append Y Y' x := ht_sum.symm
    _ ≤ TauCeti.prefixSum r' (sortDescVec (Fin.append Y Y')) :=
        sum_finset_le_prefixSum_sortDescVec (Fin.append Y Y') ht_card

/-- **Lemma 2** (`le:2`, `main.tex:238-242`): If `X, Y ∈ ℝ^n` and `X', Y' ∈ ℝ^2` satisfy
`X ⪯_s Y` and `X' ⪯_s Y'`, then `(X, X') ⪯_s (Y, Y')`. -/
theorem lemma_2_prefixSumLe_append_fin2 {n : ℕ} {X Y : Fin n → ℝ} {X' Y' : Fin 2 → ℝ}
    (hXY : prefixSumLe X Y) (hX'Y' : prefixSumLe X' Y') :
    prefixSumLe (Fin.append X X') (Fin.append Y Y') :=
  prefixSumLe_append hXY hX'Y'

private theorem prefixSumLe_fin2 {a₁ a₂ b₁ b₂ : ℝ}
    (hmax1 : a₁ ≤ max b₁ b₂) (hmax2 : a₂ ≤ max b₁ b₂) (hsum : a₁ + a₂ ≤ b₁ + b₂) :
    prefixSumLe ![a₁, a₂] ![b₁, b₂] := by
  intro k
  rw [← TauCeti.prefixSum_min k (sortDescVec ![a₁, a₂]),
    ← TauCeti.prefixSum_min k (sortDescVec ![b₁, b₂])]
  have hcase : min k 2 = 0 ∨ min k 2 = 1 ∨ min k 2 = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · rw [h0, TauCeti.prefixSum_zero, TauCeti.prefixSum_zero]
  · rw [h1, TauCeti.prefixSum_succ (by omega : 0 < 2), TauCeti.prefixSum_succ (by omega : 0 < 2)]
    simp only [TauCeti.prefixSum_zero, zero_add]
    have ha_le : sortDescVec ![a₁, a₂] 0 ≤ max b₁ b₂ := by
      rw [sortDescVec_apply]
      generalize Tuple.sortDesc ![a₁, a₂] 0 = idx
      fin_cases idx
      · simpa using hmax1
      · simpa using hmax2
    have hb_ge : max b₁ b₂ ≤ sortDescVec ![b₁, b₂] 0 := by
      refine max_le ?_ ?_
      · have h := sum_finset_le_prefixSum_sortDescVec ![b₁, b₂] (s := {0}) (k := 1) (by simp)
        simpa [TauCeti.prefixSum_succ (by omega : 0 < 2), TauCeti.prefixSum_zero] using h
      · have h := sum_finset_le_prefixSum_sortDescVec ![b₁, b₂] (s := {1}) (k := 1) (by simp)
        simpa [TauCeti.prefixSum_succ (by omega : 0 < 2), TauCeti.prefixSum_zero] using h
    exact ha_le.trans hb_ge
  · rw [h2, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
      sum_sortDescVec, sum_sortDescVec, Fin.sum_univ_two, Fin.sum_univ_two]
    exact hsum

/-- Two-coordinate Robin Hood / swap transfer via Lemma 2: if `L'` agrees with `L` outside
`{x, y}` (`x ≠ y`), has `L' x, L' y ≤ max (L x) (L y)`, and `L' x + L' y ≤ L x + L y`, then
`L' ⪯_s L`. -/
theorem prefixSumLe_of_two_coord_transfer {m : ℕ} {L' L : Fin m → ℝ}
    {x y : Fin m} (hxy : x ≠ y)
    (hother : ∀ z : Fin m, z ≠ x → z ≠ y → L' z = L z)
    (hmax_x : L' x ≤ max (L x) (L y)) (hmax_y : L' y ≤ max (L x) (L y))
    (hsum : L' x + L' y ≤ L x + L y) :
    prefixSumLe L' L := by
  classical
  have hm2 : 2 ≤ m := by
    have hcard : ({x, y} : Finset (Fin m)).card ≤ Fintype.card (Fin m) := card_le_univ _
    rw [card_pair hxy, Fintype.card_fin] at hcard
    exact hcard
  let m' := m - 2
  have hm_eq : m' + 2 = m := by omega
  -- Build a bijection `e : Fin (m' + 2) ≃ Fin m` sending the last two indices to `x` and `y`.
  let rest : Finset (Fin m) := univ \ {x, y}
  have hrest_card : rest.card = m' := by
    rw [card_sdiff_of_subset (subset_univ _), card_fin, card_pair hxy]
  let eRest : Fin m' ≃ {z : Fin m // z ∈ rest} :=
    (Fintype.equivFinOfCardEq (by simp [hrest_card])).symm
  let f : Fin (m' + 2) → Fin m := fun i ↦
    if hi : i.val < m' then (eRest ⟨i.val, hi⟩).1
    else if i.val = m' then x else y
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val < m' <;> by_cases hb : b.val < m'
    · simp only [ha, hb, ↓reduceDIte] at hab
      have heq : (⟨a.val, ha⟩ : Fin m') = ⟨b.val, hb⟩ := eRest.injective (Subtype.ext hab)
      have hval : a.val = b.val := congrArg (fun z : Fin m' ↦ z.val) heq
      exact Fin.ext hval
    · simp only [ha, hb, ↓reduceDIte] at hab
      exfalso
      have hmem := (eRest ⟨a.val, ha⟩).2
      rw [hab] at hmem
      split_ifs at hmem <;> simp [rest] at hmem
    · simp only [ha, hb, ↓reduceDIte] at hab
      exfalso
      have hmem := (eRest ⟨b.val, hb⟩).2
      rw [← hab] at hmem
      split_ifs at hmem <;> simp [rest] at hmem
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha0 : a.val = m' <;> by_cases hb0 : b.val = m'
      · exact Fin.ext (by omega)
      · simp only [ha0, hb0, ↓reduceIte] at hab
        exact absurd hab hxy
      · simp only [ha0, hb0, ↓reduceIte] at hab
        exact absurd hab.symm hxy
      · exact Fin.ext (by omega)
  let e : Fin (m' + 2) ≃ Fin m :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp [hm_eq]⟩)
  let castE : Fin (m' + 2) ≃ Fin m := Fin.castOrderIso hm_eq |>.toEquiv
  let σ : Equiv.Perm (Fin m) := castE.symm.trans e
  have hL'_eq : L' ∘ e = Fin.append (fun i : Fin m' ↦ L' (eRest i).1) ![L' x, L' y] := by
    ext i
    dsimp only [Function.comp_apply, e, Equiv.ofBijective_apply, f]
    by_cases hi : i.val < m'
    · simp only [hi, ↓reduceDIte]
      have hcast : i = Fin.castAdd 2 ⟨i.val, hi⟩ := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.append_left]
    · simp only [hi, ↓reduceDIte]
      by_cases hi0 : i.val = m'
      · simp only [hi0, ↓reduceIte]
        have hnat : i = Fin.natAdd m' 0 := Fin.ext (by simp [hi0])
        conv_rhs => rw [hnat, Fin.append_right]
        rfl
      · simp only [hi0, ↓reduceIte]
        have hnat : i = Fin.natAdd m' 1 := Fin.ext (by simp; omega)
        conv_rhs => rw [hnat, Fin.append_right]
        rfl
  have hL_eq : L ∘ e = Fin.append (fun i : Fin m' ↦ L (eRest i).1) ![L x, L y] := by
    ext i
    dsimp only [Function.comp_apply, e, Equiv.ofBijective_apply, f]
    by_cases hi : i.val < m'
    · simp only [hi, ↓reduceDIte]
      have hcast : i = Fin.castAdd 2 ⟨i.val, hi⟩ := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.append_left]
    · simp only [hi, ↓reduceDIte]
      by_cases hi0 : i.val = m'
      · simp only [hi0, ↓reduceIte]
        have hnat : i = Fin.natAdd m' 0 := Fin.ext (by simp [hi0])
        conv_rhs => rw [hnat, Fin.append_right]
        rfl
      · simp only [hi0, ↓reduceIte]
        have hnat : i = Fin.natAdd m' 1 := Fin.ext (by simp; omega)
        conv_rhs => rw [hnat, Fin.append_right]
        rfl
  have hrest_eq : (fun i : Fin m' ↦ L' (eRest i).1) = (fun i : Fin m' ↦ L (eRest i).1) := by
    ext i
    have hmem := (eRest i).2
    simp only [rest, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hmem
    exact hother _ hmem.1 hmem.2
  have h2 := lemma_2_prefixSumLe_append_fin2
    (X := fun i : Fin m' ↦ L' (eRest i).1) (Y := fun i : Fin m' ↦ L (eRest i).1)
    (X' := ![L' x, L' y]) (Y' := ![L x, L y])
    (hrest_eq ▸ prefixSumLe_refl _) (prefixSumLe_fin2 hmax_x hmax_y hsum)
  rw [← hL'_eq, ← hL_eq] at h2
  -- Transfer back along `castE`
  intro k
  have h1 : prefixSumLe (L' ∘ σ) (L ∘ σ) := by
    intro r
    have hcast_l : sortDescVec (L' ∘ σ) ∘ castE = sortDescVec (L' ∘ e) := by
      have h1' : Antitone (sortDescVec (L' ∘ σ) ∘ castE) := fun a b hab ↦
        antitone_sortDescVec (L' ∘ σ) (Fin.castOrderIso hm_eq |>.monotone hab)
      have h2' : sortDescVec (L' ∘ σ) ∘ castE =
          (L' ∘ e) ∘ (castE.trans ((Tuple.sortDesc (L' ∘ σ)).trans castE.symm)) := by
        ext i
        rw [Function.comp_apply, sortDescVec_apply]
        simp [σ]
      rw [h2'] at h1' ⊢
      have h3 : sortDescVec (L' ∘ e) = (L' ∘ e) ∘ Tuple.sortDesc (L' ∘ e) := by
        ext i; exact sortDescVec_apply _ i
      rw [h3]
      exact Tuple.unique_antitone h1' (Tuple.antitone_sortDesc (L' ∘ e))
    have hcast_r : sortDescVec (L ∘ σ) ∘ castE = sortDescVec (L ∘ e) := by
      have h1' : Antitone (sortDescVec (L ∘ σ) ∘ castE) := fun a b hab ↦
        antitone_sortDescVec (L ∘ σ) (Fin.castOrderIso hm_eq |>.monotone hab)
      have h2' : sortDescVec (L ∘ σ) ∘ castE =
          (L ∘ e) ∘ (castE.trans ((Tuple.sortDesc (L ∘ σ)).trans castE.symm)) := by
        ext i
        rw [Function.comp_apply, sortDescVec_apply]
        simp [σ]
      rw [h2'] at h1' ⊢
      have h3 : sortDescVec (L ∘ e) = (L ∘ e) ∘ Tuple.sortDesc (L ∘ e) := by
        ext i; exact sortDescVec_apply _ i
      rw [h3]
      exact Tuple.unique_antitone h1' (Tuple.antitone_sortDesc (L ∘ e))
    have hpref_eq : ∀ g : Fin m → ℝ,
        TauCeti.prefixSum r g = TauCeti.prefixSum r (g ∘ castE) := by
      intro g
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      symm
      refine sum_nbij castE (fun i hi ↦ by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        simpa [castE] using hi)
        (fun _ _ _ _ h ↦ castE.injective h)
        (fun j hj ↦ by
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
          exact ⟨castE.symm j, by simpa [castE] using hj, by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hpref_eq (sortDescVec (L' ∘ σ)), hpref_eq (sortDescVec (L ∘ σ)), hcast_l, hcast_r]
    exact h2 r
  exact ((prefixSumLe_comp_perm_left σ).mp ((prefixSumLe_comp_perm_right σ).mp h1)) k


/-! ### Upper bound `WAR(P3(NP)) ≤ √5 - 1` (`main.tex:292-295,441-463`) -/

/-- For three identical machines under non-preemptive processing, `WAR(P3(NP)) ≤ √5 - 1`
(`main.tex:293-294,441-463`). -/
theorem warPmNP_three_le_sqrt_five_sub_one :
    warPmNP 3 ≤ ENNReal.ofReal (Real.sqrt 5 - 1) := by
  classical
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hbound_pos : 0 < Real.sqrt 5 - 1 := by linarith
  rw [warPmNP_eq_iSup]
  refine iSup_le fun I ↦ ?_
  let P := ∑ j : Fin I.n, I.p j
  have hP0 : 0 ≤ P := sum_nonneg fun j _ ↦ I.p_nonneg j
  rcases hP0.eq_or_lt with hPz | hPpos
  · let S0 : NonPreemptiveSchedule 3 I.toUnrelated.n := ⟨fun _ ↦ 0⟩
    refine (bestPrefixRatio_le_of_mem (mem_loadSetNP_iff.mpr ⟨S0, rfl⟩)).trans ?_
    refine (prefixRatio_le_ofReal le_rfl fun Y _ ↦ ?_).trans
      (ENNReal.ofReal_le_ofReal (le_of_lt hbound_pos))
    have hS0 : S0.load I.toUnrelated.p = 0 := by
      ext i
      rw [Pi.zero_apply]
      have hle := single_le_sum (fun k _ ↦ S0.load_nonneg I.toUnrelated.p_nonneg k) (mem_univ i)
      have hsum : ∑ k : Fin 3, S0.load I.toUnrelated.p k = P := S0.sum_load_toUnrelated I
      have h0 : 0 ≤ S0.load I.toUnrelated.p i := S0.load_nonneg I.toUnrelated.p_nonneg i
      exact le_antisymm (by linarith) h0
    rw [hS0, zero_smul]
    exact prefixSumLe_refl 0
  · -- Pick makespan-minimizing `S` and machine-cover-maximizing `T`
    have hne : (univ : Finset (Fin I.n → Fin 3)).Nonempty := ⟨fun _ ↦ 0, mem_univ _⟩
    let mkspan : (Fin I.n → Fin 3) → ℝ := fun a ↦
      sortDescVec ((NonPreemptiveSchedule.mk a).load I.toUnrelated.p) 0
    let cover : (Fin I.n → Fin 3) → ℝ := fun a ↦
      sortDescVec ((NonPreemptiveSchedule.mk a).load I.toUnrelated.p) 2
    obtain ⟨aS, _, haS_min⟩ := exists_min_image univ mkspan hne
    obtain ⟨aT, _, haT_max⟩ := exists_max_image univ cover hne
    let S : NonPreemptiveSchedule 3 I.toUnrelated.n := ⟨aS⟩
    let T : NonPreemptiveSchedule 3 I.toUnrelated.n := ⟨aT⟩
    let LS := sortDescVec (S.load I.toUnrelated.p)
    let LT := sortDescVec (T.load I.toUnrelated.p)
    have hLS_sum : LS 0 + LS 1 + LS 2 = P := by
      have h1 := sum_sortDescVec (S.load I.toUnrelated.p)
      rw [S.sum_load_toUnrelated I, Fin.sum_univ_three] at h1
      exact h1
    have hLT_sum : LT 0 + LT 1 + LT 2 = P := by
      have h1 := sum_sortDescVec (T.load I.toUnrelated.p)
      rw [T.sum_load_toUnrelated I, Fin.sum_univ_three] at h1
      exact h1
    have hLS_anti : LS 2 ≤ LS 1 ∧ LS 1 ≤ LS 0 :=
      ⟨antitone_sortDescVec _ (by decide), antitone_sortDescVec _ (by decide)⟩
    have hLT_anti : LT 2 ≤ LT 1 ∧ LT 1 ≤ LT 0 :=
      ⟨antitone_sortDescVec _ (by decide), antitone_sortDescVec _ (by decide)⟩
    have hLS2_nonneg : 0 ≤ LS 2 := sortDescVec_nonneg (S.load_nonneg I.toUnrelated.p_nonneg) 2
    have hLT2_nonneg : 0 ≤ LT 2 := sortDescVec_nonneg (T.load_nonneg I.toUnrelated.p_nonneg) 2
    have hLS2_le_LT2 : LS 2 ≤ LT 2 := haT_max aS (mem_univ _)
    have hLS0_le_LT0 : LS 0 ≤ LT 0 := haS_min aT (mem_univ _)
    have hLS0_pos : 0 < LS 0 := by linarith [hLS_sum, hLS_anti.1, hLS_anti.2]
    have hLT01_pos : 0 < LT 0 + LT 1 := by linarith [hLT_sum, hLT_anti.1, hLT_anti.2]
    -- Bound `s(S) ≤ (LS 0 + LS 1) / (LT 0 + LT 1)` and `s(T) ≤ LT 0 / LS 0`
    have hS_ratio : prefixRatio (loadSetNP I.toUnrelated) (S.load I.toUnrelated.p) ≤
        ENNReal.ofReal ((LS 0 + LS 1) / (LT 0 + LT 1)) := by
      have hratio_ge1 : 1 ≤ (LS 0 + LS 1) / (LT 0 + LT 1) := by
        rw [one_le_div hLT01_pos]; linarith
      refine prefixRatio_le_ofReal (by linarith) fun Y hY ↦ ?_
      rcases mem_loadSetNP_iff.mp hY with ⟨R, rfl⟩
      rw [prefixSumLe_smul_right_iff (by linarith)]
      intro k
      rw [← TauCeti.prefixSum_min k LS,
        ← TauCeti.prefixSum_min k (sortDescVec (R.load I.toUnrelated.p))]
      let LR := sortDescVec (R.load I.toUnrelated.p)
      have hLR_sum : LR 0 + LR 1 + LR 2 = P := by
        have h1 := sum_sortDescVec (R.load I.toUnrelated.p)
        rw [R.sum_load_toUnrelated I, Fin.sum_univ_three] at h1
        exact h1
      have hLR0_ge : LS 0 ≤ LR 0 := haS_min R.assign (mem_univ _)
      have hLR2_le : LR 2 ≤ LT 2 := haT_max R.assign (mem_univ _)
      have hLR01_ge : LT 0 + LT 1 ≤ LR 0 + LR 1 := by linarith
      have hcase : min k 3 = 0 ∨ min k 3 = 1 ∨ min k 3 = 2 ∨ min k 3 = 3 := by omega
      rcases hcase with h0 | h1 | h2 | h3
      · rw [h0, TauCeti.prefixSum_zero, TauCeti.prefixSum_zero, mul_zero]
      · rw [h1, TauCeti.prefixSum_succ (by omega : 0 < 3),
          TauCeti.prefixSum_succ (by omega : 0 < 3)]
        simp only [TauCeti.prefixSum_zero, zero_add]
        change LS 0 ≤ (LS 0 + LS 1) / (LT 0 + LT 1) * LR 0
        nlinarith only [hratio_ge1, hLR0_ge, hLS0_pos]
      · rw [h2, TauCeti.prefixSum_succ (by omega : 1 < 3),
          TauCeti.prefixSum_succ (by omega : 1 < 3),
          TauCeti.prefixSum_succ (by omega : 0 < 3), TauCeti.prefixSum_succ (by omega : 0 < 3)]
        simp only [TauCeti.prefixSum_zero, zero_add]
        change LS 0 + LS 1 ≤ (LS 0 + LS 1) / (LT 0 + LT 1) * (LR 0 + LR 1)
        have hmul : (LS 0 + LS 1) / (LT 0 + LT 1) * (LT 0 + LT 1) = LS 0 + LS 1 :=
          div_mul_cancel₀ _ (ne_of_gt hLT01_pos)
        have hle :=
          mul_le_mul_of_nonneg_left hLR01_ge (by linarith : 0 ≤ (LS 0 + LS 1) / (LT 0 + LT 1))
        linarith
      · rw [h3, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
          Fin.sum_univ_three, Fin.sum_univ_three, hLS_sum, hLR_sum]
        nlinarith only [hratio_ge1, hPpos]
    have hT_ratio : prefixRatio (loadSetNP I.toUnrelated) (T.load I.toUnrelated.p) ≤
        ENNReal.ofReal (LT 0 / LS 0) := by
      have hratio_ge1 : 1 ≤ LT 0 / LS 0 := (one_le_div hLS0_pos).mpr hLS0_le_LT0
      refine prefixRatio_le_ofReal (by linarith) fun Y hY ↦ ?_
      rcases mem_loadSetNP_iff.mp hY with ⟨R, rfl⟩
      rw [prefixSumLe_smul_right_iff (by linarith)]
      intro k
      rw [← TauCeti.prefixSum_min k LT,
        ← TauCeti.prefixSum_min k (sortDescVec (R.load I.toUnrelated.p))]
      let LR := sortDescVec (R.load I.toUnrelated.p)
      have hLR_sum : LR 0 + LR 1 + LR 2 = P := by
        have h1 := sum_sortDescVec (R.load I.toUnrelated.p)
        rw [R.sum_load_toUnrelated I, Fin.sum_univ_three] at h1
        exact h1
      have hLR0_ge : LS 0 ≤ LR 0 := haS_min R.assign (mem_univ _)
      have hLR2_le : LR 2 ≤ LT 2 := haT_max R.assign (mem_univ _)
      have hLR01_ge : LT 0 + LT 1 ≤ LR 0 + LR 1 := by linarith
      have hcase : min k 3 = 0 ∨ min k 3 = 1 ∨ min k 3 = 2 ∨ min k 3 = 3 := by omega
      rcases hcase with h0 | h1 | h2 | h3
      · rw [h0, TauCeti.prefixSum_zero, TauCeti.prefixSum_zero, mul_zero]
      · rw [h1, TauCeti.prefixSum_succ (by omega : 0 < 3),
          TauCeti.prefixSum_succ (by omega : 0 < 3)]
        simp only [TauCeti.prefixSum_zero, zero_add]
        change LT 0 ≤ LT 0 / LS 0 * LR 0
        have hmul : LT 0 / LS 0 * LS 0 = LT 0 := div_mul_cancel₀ _ (ne_of_gt hLS0_pos)
        have hle := mul_le_mul_of_nonneg_left hLR0_ge (by linarith : 0 ≤ LT 0 / LS 0)
        linarith
      · rw [h2, TauCeti.prefixSum_succ (by omega : 1 < 3),
          TauCeti.prefixSum_succ (by omega : 1 < 3),
          TauCeti.prefixSum_succ (by omega : 0 < 3), TauCeti.prefixSum_succ (by omega : 0 < 3)]
        simp only [TauCeti.prefixSum_zero, zero_add]
        change LT 0 + LT 1 ≤ LT 0 / LS 0 * (LR 0 + LR 1)
        nlinarith only [hratio_ge1, hLR01_ge, hLT01_pos]
      · rw [h3, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
          Fin.sum_univ_three, Fin.sum_univ_three, hLT_sum, hLR_sum]
        nlinarith only [hratio_ge1, hPpos]
    -- Normalized parameters `t = 1 - LS 2 / P` and `x = 1 - 2 * LT 2 / P` (`main.tex:453-462`)
    let t := (P - LS 2) / P
    let x := (P - 2 * LT 2) / P
    have ht_le1 : t ≤ 1 := by rw [div_le_one hPpos]; linarith
    have ht_ge : (2 : ℝ) / 3 ≤ t := by
      have h1 : 3 * LS 2 ≤ P := by linarith [hLS_sum, hLS_anti.1, hLS_anti.2]
      rw [div_le_div_iff₀ (by norm_num) hPpos]; linarith
    have ht_pos : 0 < t := by linarith
    have hx_pos : 0 < x := by
      have h1 : 3 * LT 2 ≤ P := by linarith [hLT_sum, hLT_anti.1, hLT_anti.2]
      exact div_pos (by linarith) hPpos
    have h1x_pos : 0 < 1 + x := by linarith
    have hS_bound : (LS 0 + LS 1) / (LT 0 + LT 1) = 2 * t / (1 + x) := by
      have hPne : P ≠ 0 := ne_of_gt hPpos
      have hnum : LS 0 + LS 1 = P - LS 2 := by linarith
      have hden : LT 0 + LT 1 = P - LT 2 := by linarith
      have hden_ne : P - LT 2 ≠ 0 := by linarith
      have h1x_eq : 1 + x = 2 * (P - LT 2) / P := by
        dsimp only [x]; field_simp; ring
      rw [hnum, hden, h1x_eq]
      dsimp only [t]
      field_simp
    have hT_bound : LT 0 / LS 0 ≤ 2 * x / t := by
      have hLT0_le : LT 0 ≤ P - 2 * LT 2 := by linarith [hLT_sum, hLT_anti.1]
      have hLS0_ge : (P - LS 2) / 2 ≤ LS 0 := by linarith [hLS_sum, hLS_anti.2]
      have hPne : P ≠ 0 := ne_of_gt hPpos
      have hPLS_ne : P - LS 2 ≠ 0 := by linarith [hLS_sum, hLS_anti.1, hLS_anti.2]
      have hdiv_eq : 2 * x / t = (P - 2 * LT 2) / ((P - LS 2) / 2) := by
        dsimp only [t, x]; field_simp
      rw [hdiv_eq, div_le_div_iff₀ hLS0_pos (by linarith)]
      have hLT0_nonneg : 0 ≤ LT 0 := by linarith
      have hPLS_pos : 0 < P - LS 2 := by linarith
      nlinarith only [hLT0_le, hLS0_ge, hLS0_pos, hLT0_nonneg, hPLS_pos]
    -- Compare `x` with `x₀ = (√(1 + 4 t^2) - 1) / 2`
    let rad := Real.sqrt (1 + 4 * t ^ 2)
    have hrad_sq : rad ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
    have hrad_gt1 : 1 < rad := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith only [ht_pos])
    have hrad_bound : (rad - 1) / t ≤ Real.sqrt 5 - 1 := by
      rw [div_le_iff₀ ht_pos]
      suffices hsq : rad ^ 2 ≤ (1 + (Real.sqrt 5 - 1) * t) ^ 2 by
        have hnonneg : 0 ≤ 1 + (Real.sqrt 5 - 1) * t := by positivity
        nlinarith only [hsq, hrad_gt1, hnonneg]
      rw [hrad_sq]
      have hdiff : (1 + (Real.sqrt 5 - 1) * t) ^ 2 - (1 + 4 * t ^ 2) =
          (2 * Real.sqrt 5 - 2) * t * (1 - t) := by
        nlinarith only [hsq5]
      have hnonneg : 0 ≤ (2 * Real.sqrt 5 - 2) * t * (1 - t) := by
        have : 0 ≤ 2 * Real.sqrt 5 - 2 := by linarith
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    rcases le_total ((rad - 1) / 2) x with hx_ge | hx_le
    · refine (bestPrefixRatio_le_of_mem (mem_loadSetNP_iff.mpr ⟨S, rfl⟩)).trans
        (hS_ratio.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [hS_bound]
      have h1 : 2 * t / (1 + x) ≤ (rad - 1) / t := by
        rw [div_le_div_iff₀ h1x_pos ht_pos]
        have hprod : (rad - 1) * (1 + (rad - 1) / 2) = 2 * t ^ 2 := by nlinarith only [hrad_sq]
        have hstep : (rad - 1) * (1 + (rad - 1) / 2) ≤ (rad - 1) * (1 + x) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      exact h1.trans hrad_bound
    · refine (bestPrefixRatio_le_of_mem (mem_loadSetNP_iff.mpr ⟨T, rfl⟩)).trans
        (hT_ratio.trans (ENNReal.ofReal_le_ofReal ?_))
      have h1 : 2 * x / t ≤ (rad - 1) / t :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt ht_pos)
      exact hT_bound.trans (h1.trans hrad_bound)

end Papers.arxiv_1304_4073

end
