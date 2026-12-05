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

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Related Machines (`Qm`): Lemmas 11–13 and Fixed-Speed Theorem 14

Formalizes the core fractional related-machine results from Section 3 of Long Wan, *"Simultaneous
approximation for scheduling problems"* (`arXiv:1304.4073`, `main.tex:537-736`):

* Lemma 11 (`le:11`, `main.tex:553-558`): `lemma_11_rearrangement` via Mathlib's
  `Monovary.sum_mul_comp_perm_le_sum_mul`.
* Lemma 12 (`le:12`, `main.tex:562-565`): `lemma_12_exists_regular_schedule`.
* Lemma 13 (`le:13`, `main.tex:600-607`): `lemma_13_minPrefixLoad_eq`.
* Theorem 14, Part 1 (`th:14`, `main.tex:729-733`): `theorem_14_warQmFPFixed_eq`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### Lemma 11 (`le:11`, `main.tex:553-558`): Rearrangement inequality -/

/-- **Lemma 11** (`le:11`, `main.tex:553-558`): If `x_1 ≥ ⋯ ≥ x_n` and `y_1 ≥ ⋯ ≥ y_n`, then
`∑_i x_i y_{π(i)} ≤ ∑_i x_i y_i` for every permutation `π` of `Fin n`. -/
theorem lemma_11_rearrangement {n : ℕ} {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, x i * y (π i) ≤ ∑ i : Fin n, x i * y i :=
  (hx.monovary hy).sum_mul_comp_perm_le_sum_mul

/-! ### Single-job unit instance, regular schedules, and Lemma 12 (`le:12`, `main.tex:562-565`) -/

/-- The single-job unit instance (`p = 1`) for related machines with speed vector `s`. -/
@[expose]
def unitRelated {m : ℕ} (s : RelatedSpeeds m) : RelatedInstance m where
  speeds := s
  n := 1
  p := fun _ ↦ 1
  p_nonneg := fun _ ↦ zero_le_one

/-- Load vector of a fractional schedule `S` on `unitRelated s`. -/
noncomputable def unitRelatedLoad {m : ℕ} (s : RelatedSpeeds m) (S : FractionalSchedule m 1) :
    Fin m → ℝ :=
  S.load (fun i (_ : Fin 1) ↦ 1 / s.speed i)

/-- Load-vector equation for `unitRelatedLoad`. -/
theorem unitRelatedLoad_eq {m : ℕ} (s : RelatedSpeeds m) (S : FractionalSchedule m 1) :
    unitRelatedLoad s S = S.load (unitRelated s).toUnrelated.p := by rfl

/-- A fractional schedule `S` of `unitRelated s` is *regular* if `L_1^S ≥ L_2^S ≥ ⋯ ≥ L_m^S`
(`main.tex:547-549`). -/
def IsRegular {m : ℕ} (s : RelatedSpeeds m) (S : FractionalSchedule m 1) : Prop :=
  Antitone (unitRelatedLoad s S)

/-- Characterization of `IsRegular`. -/
theorem isRegular_iff {m : ℕ} (s : RelatedSpeeds m) (S : FractionalSchedule m 1) :
    IsRegular s S ↔ Antitone (unitRelatedLoad s S) := Iff.rfl

/-- Explicit formula `unitRelatedLoad s S i = S.frac i 0 / s.speed i`. -/
theorem unitRelatedLoad_apply {m : ℕ} (s : RelatedSpeeds m) (S : FractionalSchedule m 1)
    (i : Fin m) : unitRelatedLoad s S i = S.frac i 0 / s.speed i := by
  rw [unitRelatedLoad, FractionalSchedule.load_eq_sum]
  simp [div_eq_mul_inv]

/-- Weighted load identity `∑_i s_i L_i^S = 1` for a unit related-machine fractional schedule. -/
theorem sum_speed_mul_unitRelatedLoad {m : ℕ} (s : RelatedSpeeds m) (S : FractionalSchedule m 1) :
    ∑ i : Fin m, s.speed i * unitRelatedLoad s S i = 1 := by
  simpa [unitRelatedLoad] using S.sum_speed_mul_load_related s (fun _ ↦ 1)

/-- **Lemma 12** (`le:12`, `main.tex:562-565`): For any fractional schedule `T` of the unit
related-machine instance with `s_1 ≥ ⋯ ≥ s_m > 0`, there exists a regular schedule `S` such
that `L(S) ⪯_c \overleftarrow{L(T)}`. -/
theorem lemma_12_exists_regular_schedule {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) (T : FractionalSchedule m 1) :
    ∃ S : FractionalSchedule m 1,
      IsRegular s S ∧ ∀ i : Fin m, unitRelatedLoad s S i ≤ sortDescVec (unitRelatedLoad s T) i := by
  classical
  let π := Tuple.sortDesc (unitRelatedLoad s T)
  let L' : Fin m → ℝ := sortDescVec (unitRelatedLoad s T)
  have hL'_anti : Antitone L' := antitone_sortDescVec _
  have hL'_nonneg : ∀ i, 0 ≤ L' i :=
    sortDescVec_nonneg fun i ↦ T.load_nonneg (unitRelated s).toUnrelated.p_nonneg i
  have hge1 : 1 ≤ ∑ i : Fin m, s.speed i * L' i := by
    have hrearr : ∑ i : Fin m, s.speed (π i) * L' i ≤ ∑ i : Fin m, s.speed i * L' i := by
      have h1 := lemma_11_rearrangement hs hL'_anti π⁻¹
      have h2 : ∑ i : Fin m, s.speed (π i) * L' i = ∑ i : Fin m, s.speed i * L' (π⁻¹ i) := by
        rw [← Equiv.sum_comp π (fun i ↦ s.speed i * L' (π⁻¹ i))]
        refine sum_congr rfl fun i _ ↦ ?_
        simp
      linarith
    have hsumT : ∑ i : Fin m, s.speed (π i) * L' i = 1 := by
      have hcomp := Equiv.sum_comp π (fun i ↦ s.speed i * unitRelatedLoad s T i)
      have hL'_eq : ∀ i, L' i = unitRelatedLoad s T (π i) := fun i ↦ sortDescVec_apply _ i
      simp_rw [hL'_eq]
      exact hcomp.trans (sum_speed_mul_unitRelatedLoad s T)
    linarith
  let partialW : Fin m → ℝ := fun k ↦ ∑ i : Fin m with i.val ≤ k.val, s.speed i * L' i
  have hne : (univ.filter fun k : Fin m ↦ 1 ≤ partialW k).Nonempty := by
    refine ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩, ?_⟩
    simp only [mem_filter, mem_univ, true_and, partialW]
    have hfull : (univ.filter fun i : Fin m ↦ i.val ≤ m - 1) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
    rw [hfull]
    exact hge1
  let i₀ : Fin m := (univ.filter fun k : Fin m ↦ 1 ≤ partialW k).min' hne
  have hi₀_ge : 1 ≤ partialW i₀ := (mem_filter.mp (min'_mem _ hne)).2
  let beforeW : ℝ := ∑ i : Fin m with i.val < i₀.val, s.speed i * L' i
  have hbefore_lt : beforeW < 1 := by
    by_cases hi0 : i₀.val = 0
    · have hempty : (univ.filter fun i : Fin m ↦ i.val < i₀.val) = ∅ := by
        ext i; simp [hi0]
      dsimp only [beforeW]
      rw [hempty, sum_empty]
      exact one_pos
    · let prev : Fin m := ⟨i₀.val - 1, by omega⟩
      have hnot : prev ∉ univ.filter (fun k : Fin m ↦ 1 ≤ partialW k) := by
        intro hmem
        have hle := min'_le _ prev hmem
        have : i₀.val ≤ i₀.val - 1 := Fin.le_def.mp hle
        omega
      simp only [mem_filter, mem_univ, true_and, not_le] at hnot
      have hEq : (univ.filter fun i : Fin m ↦ i.val < i₀.val) =
          univ.filter (fun i : Fin m ↦ i.val ≤ prev.val) := by
        ext i; simp only [mem_filter, mem_univ, true_and, prev]; omega
      dsimp only [partialW] at hnot
      dsimp only [beforeW]
      rw [hEq]
      exact hnot
  have hsplit : partialW i₀ = beforeW + s.speed i₀ * L' i₀ := by
    simp only [partialW, beforeW]
    have hEq : (univ.filter fun i : Fin m ↦ i.val ≤ i₀.val) =
        insert i₀ (univ.filter fun i : Fin m ↦ i.val < i₀.val) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hEq, sum_insert (by simp), add_comm]
  let frac : Fin m → Fin 1 → ℝ := fun i _ ↦
    if i.val < i₀.val then s.speed i * L' i
    else if i = i₀ then 1 - beforeW
    else 0
  have hfrac_nonneg : ∀ i j, 0 ≤ frac i j := fun i _ ↦ by
    dsimp only [frac]
    split_ifs
    · exact mul_nonneg (le_of_lt (s.speed_pos i)) (hL'_nonneg i)
    · linarith
    · exact le_rfl
  have hfrac_sum : ∀ j, ∑ i : Fin m, frac i j = 1 := fun _ ↦ by
    dsimp only [frac]
    have hdisj1 : Disjoint (univ.filter fun i : Fin m ↦ i.val < i₀.val) {i₀} := by
      simp
    have hdisj2 : Disjoint ((univ.filter fun i : Fin m ↦ i.val < i₀.val) ∪ {i₀})
        (univ.filter fun i : Fin m ↦ i₀.val < i.val) := by
      rw [disjoint_left]
      intro i h1 h2
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff] at h1 h2
      omega
    have hunion : ((univ.filter fun i : Fin m ↦ i.val < i₀.val) ∪ {i₀}) ∪
        (univ.filter fun i : Fin m ↦ i₀.val < i.val) = univ := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, iff_true]
      omega
    rw [← hunion, sum_union hdisj2, sum_union hdisj1, sum_singleton]
    have hsum1 : ∑ i ∈ univ.filter (fun i : Fin m ↦ i.val < i₀.val),
        (if i.val < i₀.val then s.speed i * L' i else if i = i₀ then 1 - beforeW else 0) =
        beforeW := by
      refine sum_congr rfl fun i hi ↦ ?_
      simp [(mem_filter.mp hi).2]
    have hsum2 : (if i₀.val < i₀.val then s.speed i₀ * L' i₀ else
        if i₀ = i₀ then 1 - beforeW else 0) = 1 - beforeW := by
      simp
    have hsum3 : ∑ i ∈ univ.filter (fun i : Fin m ↦ i₀.val < i.val),
        (if i.val < i₀.val then s.speed i * L' i else if i = i₀ then 1 - beforeW else 0) = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      have hgt : i₀.val < i.val := (mem_filter.mp hi).2
      have hne : i ≠ i₀ := fun h ↦ by rw [h] at hgt; omega
      simp [show ¬ i.val < i₀.val by omega, hne]
    rw [hsum1, hsum2, hsum3]; ring
  let S : FractionalSchedule m 1 := ⟨frac, hfrac_nonneg, hfrac_sum⟩
  have hS_load : ∀ i : Fin m, unitRelatedLoad s S i =
      if i.val < i₀.val then L' i
      else if i = i₀ then (1 - beforeW) / s.speed i₀
      else 0 := by
    intro i
    rw [unitRelatedLoad_apply]
    dsimp only [S, frac]
    split_ifs with h1 h2
    · exact mul_div_cancel_left₀ _ (ne_of_gt (s.speed_pos i))
    · subst h2; rfl
    · exact zero_div _
  have hmid_le : (1 - beforeW) / s.speed i₀ ≤ L' i₀ := by
    rw [div_le_iff₀ (s.speed_pos i₀)]
    linarith [hsplit, hi₀_ge]
  have hmid_nonneg : 0 ≤ (1 - beforeW) / s.speed i₀ :=
    div_nonneg (by linarith) (le_of_lt (s.speed_pos i₀))
  refine ⟨S, ?_, fun i ↦ ?_⟩
  · intro a b hab
    rw [hS_load a, hS_load b]
    have hab' : a.val ≤ b.val := Fin.le_def.mp hab
    by_cases hb : b.val < i₀.val
    · have ha : a.val < i₀.val := lt_of_le_of_lt hab' hb
      simp only [hb, ha, ↓reduceIte]
      exact hL'_anti hab
    · simp only [hb, ↓reduceIte]
      by_cases hb' : b = i₀
      · subst hb'
        simp only [↓reduceIte]
        by_cases ha : a.val < i₀.val
        · simp only [ha, ↓reduceIte]
          exact hmid_le.trans (hL'_anti hab)
        · have ha' : a = i₀ := Fin.ext (by omega)
          subst ha'
          simp only [ha, ↓reduceIte]
          exact le_rfl
      · simp only [hb', ↓reduceIte]
        by_cases ha : a.val < i₀.val
        · simp only [ha, ↓reduceIte]
          exact hL'_nonneg a
        · simp only [ha, ↓reduceIte]
          by_cases ha' : a = i₀
          · simp only [ha', ↓reduceIte]
            exact hmid_nonneg
          · simp only [ha', ↓reduceIte]
            exact le_rfl
  · rw [hS_load i]
    split_ifs
    · exact le_rfl
    · next h => subst h; exact hmid_le
    · exact hL'_nonneg i

/-! ### Prefix-sum infimum `f(i)` and Lemma 13 (`le:13`, `main.tex:600-648`) -/

/-- The infimum `f(i)` of the `i`-th prefix sum of `\overleftarrow{L(T)}` over all feasible
fractional schedules `T` of the unit related-machine instance (`main.tex:586-590`). -/
noncomputable def minPrefixLoad {m : ℕ} (s : RelatedSpeeds m) (i : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ T : FractionalSchedule m 1,
    v = TauCeti.prefixSum i (sortDescVec (unitRelatedLoad s T))}

/-- Explicit formula for `f(i)` from Lemma 13 (`main.tex:600-607`). -/
noncomputable def minPrefixLoadFormula {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m) (i : ℕ) : ℝ :=
  if (i : ℝ) ≤ (∑ k : Fin m, s.speed k) / s.speed ⟨0, hm⟩ then
    (i : ℝ) / (∑ k : Fin m, s.speed k)
  else
    1 / s.speed ⟨0, hm⟩

/-- Unfolding formula for `minPrefixLoadFormula`. -/
theorem minPrefixLoadFormula_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m) (i : ℕ) :
    minPrefixLoadFormula hm s i =
      if (i : ℝ) ≤ (∑ k : Fin m, s.speed k) / s.speed ⟨0, hm⟩ then
        (i : ℝ) / (∑ k : Fin m, s.speed k)
      else
        1 / s.speed ⟨0, hm⟩ := by rfl

/-- Achieving regular schedule for `minPrefixLoadFormula`: uniform loads `1 / ∑ s_k` when
`i ≤ (∑ s_k) / s_1`, and single-machine load `1 / s_1` on `M_0` otherwise. -/
theorem exists_regular_achieving_formula {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    ∃ S : FractionalSchedule m 1,
      IsRegular s S ∧
      TauCeti.prefixSum i (unitRelatedLoad s S) = minPrefixLoadFormula hm s i := by
  let Ssum := ∑ k : Fin m, s.speed k
  have hSsum_pos : 0 < Ssum := sum_pos (fun k _ ↦ s.speed_pos k) ⟨⟨0, hm⟩, mem_univ _⟩
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  simp only [minPrefixLoadFormula]
  split_ifs with hcase
  · let S : FractionalSchedule m 1 :=
      ⟨fun k _ ↦ s.speed k / Ssum,
       fun k _ ↦ div_nonneg (le_of_lt (s.speed_pos k)) (le_of_lt hSsum_pos),
       fun _ ↦ by rw [← Finset.sum_div, div_self (ne_of_gt hSsum_pos)]⟩
    have hload : ∀ k : Fin m, unitRelatedLoad s S k = 1 / Ssum := fun k ↦ by
      rw [unitRelatedLoad_apply]
      dsimp only [S]
      have hsk : s.speed k ≠ 0 := ne_of_gt (s.speed_pos k)
      have hS0 : Ssum ≠ 0 := ne_of_gt hSsum_pos
      field_simp
    refine ⟨S, fun a b _ ↦ by rw [hload a, hload b], ?_⟩
    rw [TauCeti.prefixSum_def]
    have hval : ∀ k ∈ univ.filter (fun k : Fin m ↦ k.val < i), unitRelatedLoad s S k = 1 / Ssum :=
      fun k _ ↦ hload k
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
    have hcard : (univ.filter fun k : Fin m ↦ k.val < i).card = i := by
      have hEq : (univ.filter fun k : Fin m ↦ k.val < i) =
          (Finset.range i).attach.image
            (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) him⟩) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro hk; exact ⟨⟨k.val, Finset.mem_range.mpr hk⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hEq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [hcard, mul_one_div]
  · let S : FractionalSchedule m 1 :=
      ⟨fun k _ ↦ if k = ⟨0, hm⟩ then 1 else 0,
       fun k _ ↦ by split_ifs <;> norm_num,
       fun _ ↦ by simp⟩
    have hload : ∀ k : Fin m, unitRelatedLoad s S k =
        if k = ⟨0, hm⟩ then 1 / s.speed ⟨0, hm⟩ else 0 := fun k ↦ by
      rw [unitRelatedLoad_apply]; dsimp only [S]
      split_ifs with hk
      · subst hk; simp
      · simp
    refine ⟨S, fun a b hab ↦ ?_, ?_⟩
    · rw [hload a, hload b]
      split_ifs with hb ha
      · exact le_rfl
      · exfalso
        exact ha (le_antisymm (hb ▸ hab) (Fin.le_def.mpr (Nat.zero_le _)))
      · exact div_nonneg zero_le_one (le_of_lt hs0)
      · exact le_rfl
    · rw [TauCeti.prefixSum_def]
      have hmem : (⟨0, hm⟩ : Fin m) ∈ univ.filter (fun k : Fin m ↦ k.val < i) := by
        simp; omega
      rw [sum_eq_single ⟨0, hm⟩ (fun k _ hk ↦ by rw [hload k]; simp only [hk, ↓reduceIte])
        (fun h ↦ absurd hmem h), hload ⟨0, hm⟩]
      simp only [↓reduceIte]

/-- Lower bound `minPrefixLoadFormula hm s i ≤ prefixSum i (sortDescVec (unitRelatedLoad s T))`
for every fractional schedule `T`. -/
theorem minPrefixLoadFormula_le {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) (T : FractionalSchedule m 1) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    minPrefixLoadFormula hm s i ≤ TauCeti.prefixSum i (sortDescVec (unitRelatedLoad s T)) := by
  rcases lemma_12_exists_regular_schedule hm s hs T with ⟨S, hreg, hSle⟩
  suffices hS : minPrefixLoadFormula hm s i ≤ TauCeti.prefixSum i (unitRelatedLoad s S) by
    exact hS.trans (TauCeti.prefixSum_mono i hSle)
  let L := unitRelatedLoad s S
  have hL_nonneg : ∀ k, 0 ≤ L k :=
    fun k ↦ S.load_nonneg (unitRelated s).toUnrelated.p_nonneg k
  have hsum_sL : ∑ k : Fin m, s.speed k * L k = 1 := sum_speed_mul_unitRelatedLoad s S
  let Ssum := ∑ k : Fin m, s.speed k
  have hSsum_pos : 0 < Ssum := sum_pos (fun k _ ↦ s.speed_pos k) ⟨⟨0, hm⟩, mem_univ _⟩
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [minPrefixLoadFormula]
  split_ifs with hcase
  · -- Case 1: `i ≤ Ssum / s_0`
    rw [div_le_iff₀ hSsum_pos]
    suffices h1 : 1 ≤ (Ssum / (i : ℝ)) * TauCeti.prefixSum i L by
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hi_pos)
      have hne : (i : ℝ) ≠ 0 := ne_of_gt hi_pos
      have : (i : ℝ) * (Ssum / (i : ℝ) * TauCeti.prefixSum i L) =
          TauCeti.prefixSum i L * Ssum := by field_simp
      linarith
    have hcoeff_nonneg : ∀ t : Fin m, 0 ≤ Ssum / (i : ℝ) - s.speed t := by
      intro t
      have hst : s.speed t ≤ s.speed ⟨0, hm⟩ := hs (Fin.le_def.mpr (Nat.zero_le _))
      have hdiv : s.speed ⟨0, hm⟩ ≤ Ssum / (i : ℝ) := by
        rw [le_div_iff₀ hi_pos]
        have := (le_div_iff₀ hs0).mp hcase
        linarith
      linarith
    have hcard_i : (univ.filter fun t : Fin m ↦ t.val < i).card = i := by
      have hEq : (univ.filter fun t : Fin m ↦ t.val < i) =
          (Finset.range i).attach.image
            (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) him⟩) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro ht; exact ⟨⟨t.val, Finset.mem_range.mpr ht⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hEq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hsplit_s : Ssum = (∑ t : Fin m with t.val < i, s.speed t) +
        ∑ t : Fin m with i ≤ t.val, s.speed t := by
      have hdisj : Disjoint (univ.filter fun t : Fin m ↦ t.val < i)
          (univ.filter fun t : Fin m ↦ i ≤ t.val) := by
        rw [disjoint_left]; intro t h1 h2; simp at h1 h2; omega
      have hunion : (univ.filter fun t : Fin m ↦ t.val < i) ∪
          (univ.filter fun t : Fin m ↦ i ≤ t.val) = univ := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      rw [← sum_union hdisj, hunion]
    have hsplit_sL : ∑ t : Fin m, s.speed t * L t =
        (∑ t : Fin m with t.val < i, s.speed t * L t) +
        ∑ t : Fin m with i ≤ t.val, s.speed t * L t := by
      have hdisj : Disjoint (univ.filter fun t : Fin m ↦ t.val < i)
          (univ.filter fun t : Fin m ↦ i ≤ t.val) := by
        rw [disjoint_left]; intro t h1 h2; simp at h1 h2; omega
      have hunion : (univ.filter fun t : Fin m ↦ t.val < i) ∪
          (univ.filter fun t : Fin m ↦ i ≤ t.val) = univ := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      rw [← sum_union hdisj, hunion]
    by_cases him_eq : i = m
    · rw [him_eq, TauCeti.prefixSum_of_le le_rfl, mul_sum]
      calc (1 : ℝ) = ∑ t : Fin m, s.speed t * L t := hsum_sL.symm
        _ ≤ ∑ t : Fin m, (Ssum / (m : ℝ)) * L t := sum_le_sum fun t _ ↦ by
            have hct := hcoeff_nonneg t
            rw [him_eq] at hct
            exact mul_le_mul_of_nonneg_right (by linarith) (hL_nonneg t)
    · have hilt : i < m := lt_of_le_of_ne him him_eq
      let piv : Fin m := ⟨i, hilt⟩
      rw [TauCeti.prefixSum_def, mul_sum]
      have hdecomp : ∑ t : Fin m with t.val < i, (Ssum / (i : ℝ)) * L t =
          (∑ t : Fin m with t.val < i, s.speed t * L t) +
          ∑ t : Fin m with t.val < i, (Ssum / (i : ℝ) - s.speed t) * L t := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun t _ ↦ by ring
      have hge_piv : ∑ t : Fin m with t.val < i, (Ssum / (i : ℝ) - s.speed t) * L piv ≤
          ∑ t : Fin m with t.val < i, (Ssum / (i : ℝ) - s.speed t) * L t :=
        sum_le_sum fun t ht ↦ by
          have htlt : t.val < i := (mem_filter.mp ht).2
          exact mul_le_mul_of_nonneg_left
            (hreg (Fin.le_def.mpr (by dsimp [piv]; omega))) (hcoeff_nonneg t)
      have hsum_coeff : ∑ t : Fin m with t.val < i, (Ssum / (i : ℝ) - s.speed t) =
          ∑ t : Fin m with i ≤ t.val, s.speed t := by
        rw [sum_sub_distrib, sum_const, hcard_i, nsmul_eq_mul,
          mul_div_cancel₀ _ (ne_of_gt hi_pos)]
        linarith
      have htail_le : ∑ t : Fin m with i ≤ t.val, s.speed t * L t ≤
          (∑ t : Fin m with i ≤ t.val, s.speed t) * L piv := by
        rw [sum_mul]
        exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
          (hreg (Fin.le_def.mpr (mem_filter.mp ht).2))
          (le_of_lt (s.speed_pos t))
      rw [hdecomp]
      rw [← sum_mul, hsum_coeff] at hge_piv
      linarith
  · -- Case 2: `Ssum / s_0 < i`
    push Not at hcase
    rw [div_le_iff₀ hs0]
    suffices h1 : 1 ≤ s.speed ⟨0, hm⟩ * TauCeti.prefixSum i L by linarith
    let piv : Fin m := ⟨i - 1, by omega⟩
    have hsplit_sL : ∑ t : Fin m, s.speed t * L t =
        (∑ t : Fin m with t.val < i, s.speed t * L t) +
        ∑ t : Fin m with i ≤ t.val, s.speed t * L t := by
      have hdisj : Disjoint (univ.filter fun t : Fin m ↦ t.val < i)
          (univ.filter fun t : Fin m ↦ i ≤ t.val) := by
        rw [disjoint_left]; intro t h1 h2; simp at h1 h2; omega
      have hunion : (univ.filter fun t : Fin m ↦ t.val < i) ∪
          (univ.filter fun t : Fin m ↦ i ≤ t.val) = univ := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      rw [← sum_union hdisj, hunion]
    have hsplit_s : Ssum = (∑ t : Fin m with t.val < i, s.speed t) +
        ∑ t : Fin m with i ≤ t.val, s.speed t := by
      have hdisj : Disjoint (univ.filter fun t : Fin m ↦ t.val < i)
          (univ.filter fun t : Fin m ↦ i ≤ t.val) := by
        rw [disjoint_left]; intro t h1 h2; simp at h1 h2; omega
      have hunion : (univ.filter fun t : Fin m ↦ t.val < i) ∪
          (univ.filter fun t : Fin m ↦ i ≤ t.val) = univ := by
        ext t; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      rw [← sum_union hdisj, hunion]
    have hcard_i : (univ.filter fun t : Fin m ↦ t.val < i).card = i := by
      have hEq : (univ.filter fun t : Fin m ↦ t.val < i) =
          (Finset.range i).attach.image
            (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) him⟩) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro ht; exact ⟨⟨t.val, Finset.mem_range.mpr ht⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hEq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [TauCeti.prefixSum_def, mul_sum]
    have hdecomp : ∑ t : Fin m with t.val < i, s.speed ⟨0, hm⟩ * L t =
        (∑ t : Fin m with t.val < i, s.speed t * L t) +
        ∑ t : Fin m with t.val < i, (s.speed ⟨0, hm⟩ - s.speed t) * L t := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ ↦ by ring
    have hge_piv : ∑ t : Fin m with t.val < i, (s.speed ⟨0, hm⟩ - s.speed t) * L piv ≤
        ∑ t : Fin m with t.val < i, (s.speed ⟨0, hm⟩ - s.speed t) * L t :=
      sum_le_sum fun t ht ↦ by
        have htlt : t.val < i := (mem_filter.mp ht).2
        have hdiff : 0 ≤ s.speed ⟨0, hm⟩ - s.speed t :=
          sub_nonneg.mpr (hs (Fin.le_def.mpr (Nat.zero_le _)))
        exact mul_le_mul_of_nonneg_left
          (hreg (Fin.le_def.mpr (by dsimp [piv]; omega))) hdiff
    have hsum_coeff : ∑ t : Fin m with t.val < i, (s.speed ⟨0, hm⟩ - s.speed t) =
        (i : ℝ) * s.speed ⟨0, hm⟩ - ∑ t : Fin m with t.val < i, s.speed t := by
      rw [sum_sub_distrib, sum_const, hcard_i, nsmul_eq_mul]
    have his1 : Ssum ≤ (i : ℝ) * s.speed ⟨0, hm⟩ := le_of_lt ((div_lt_iff₀ hs0).mp hcase)
    have htail_le : ∑ t : Fin m with i ≤ t.val, s.speed t * L t ≤
        (∑ t : Fin m with i ≤ t.val, s.speed t) * L piv := by
      rw [sum_mul]
      exact sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
        (hreg (Fin.le_def.mpr (by have := (mem_filter.mp ht).2; dsimp [piv]; omega)))
        (le_of_lt (s.speed_pos t))
    have hmid_ge : (∑ t : Fin m with i ≤ t.val, s.speed t) * L piv ≤
        ((i : ℝ) * s.speed ⟨0, hm⟩ - ∑ t : Fin m with t.val < i, s.speed t) * L piv :=
      mul_le_mul_of_nonneg_right (by linarith) (hL_nonneg piv)
    rw [← sum_mul, hsum_coeff] at hge_piv
    rw [hdecomp]
    linarith

/-- **Lemma 13** (`le:13`, `main.tex:600-607`): For `1 ≤ i ≤ m` and `s_1 ≥ ⋯ ≥ s_m > 0`,
`f(i) = i / ∑ s_k` if `i ≤ (∑ s_k) / s_1`, and `f(i) = 1 / s_1` otherwise. -/
theorem lemma_13_minPrefixLoad_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    minPrefixLoad s i = minPrefixLoadFormula hm s i := by
  rcases exists_regular_achieving_formula hm s hi1 him with ⟨S, hreg, hSeq⟩
  have hmem : minPrefixLoadFormula hm s i ∈
      {v : ℝ | ∃ T : FractionalSchedule m 1,
        v = TauCeti.prefixSum i (sortDescVec (unitRelatedLoad s T))} := by
    refine ⟨S, ?_⟩
    rw [sortDescVec_eq_self_of_antitone hreg, hSeq]
  apply le_antisymm
  · exact csInf_le ⟨minPrefixLoadFormula hm s i, fun v hv ↦ by
      rcases hv with ⟨T, rfl⟩
      exact minPrefixLoadFormula_le hm s hs T hi1 him⟩ hmem
  · exact le_csInf ⟨_, hmem⟩ fun v hv ↦ by
      rcases hv with ⟨T, rfl⟩
      exact minPrefixLoadFormula_le hm s hs T hi1 him

/-! ### Theorem 14, Part 1 (`th:14`, `main.tex:729-733`): Fixed-speed `WAR(Qm(FP))` -/

/-- Exact fixed-speed value `∑_{i=1}^m s_i / (∑_{i=1}^t s_i + Δ s_{t+1})` from Theorem 14
(`main.tex:729-736`), where `(∑ s_i) / s_1 = t + Δ` with `t ∈ {1, ..., m}` and `0 ≤ Δ < 1`. -/
noncomputable def relatedFixedRatio {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m) : ℝ :=
  let Ssum := ∑ i : Fin m, s.speed i
  let q := Ssum / s.speed ⟨0, hm⟩
  let t := Nat.floor q
  let Δ := q - (t : ℝ)
  let sNext := if h : t < m then s.speed ⟨t, h⟩ else 0
  Ssum / ((∑ i : Fin m with i.val < t, s.speed i) + Δ * sNext)

/-- Unfolding formula for `relatedFixedRatio`. -/
theorem relatedFixedRatio_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m) :
    let Ssum := ∑ i : Fin m, s.speed i
    let q := Ssum / s.speed ⟨0, hm⟩
    let t := Nat.floor q
    let Δ := q - (t : ℝ)
    let sNext := if h : t < m then s.speed ⟨t, h⟩ else 0
    relatedFixedRatio hm s = Ssum / ((∑ i : Fin m with i.val < t, s.speed i) + Δ * sNext) := by
  rfl

/-- Basic bounds on the floor `t` and fractional part `Δ` of `(∑ s_i) / s_1`. -/
theorem relatedFixed_params {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) :
    let q := (∑ i : Fin m, s.speed i) / s.speed ⟨0, hm⟩
    let t := Nat.floor q
    let Δ := q - (t : ℝ)
    1 ≤ t ∧ t ≤ m ∧ 0 ≤ Δ ∧ Δ < 1 ∧ (t = m → Δ = 0) := by
  intro q t Δ
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  have hq_ge1 : 1 ≤ q := by
    rw [one_le_div hs0]
    exact single_le_sum (fun i _ ↦ le_of_lt (s.speed_pos i)) (mem_univ (⟨0, hm⟩ : Fin m))
  have hq_lem : q ≤ (m : ℝ) := by
    rw [div_le_iff₀ hs0]
    calc ∑ i : Fin m, s.speed i ≤ ∑ _i : Fin m, s.speed ⟨0, hm⟩ :=
          sum_le_sum fun i _ ↦ hs (Fin.le_def.mpr (Nat.zero_le _))
      _ = (m : ℝ) * s.speed ⟨0, hm⟩ := by simp
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : q < 1 := by
      have := Nat.lt_floor_add_one q
      dsimp only [t] at h0
      rw [h0] at this; norm_num at this; exact this
    linarith)
  have htm : t ≤ m := Nat.floor_le_of_le hq_lem
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hΔ1 : Δ < 1 := by linarith [Nat.lt_floor_add_one q]
  have htm0 : t = m → Δ = 0 := fun h ↦ by
    have : (m : ℝ) ≤ q := by rw [← h]; exact Nat.floor_le (by linarith)
    dsimp only [Δ]; rw [h]; linarith
  exact ⟨ht1, htm, hΔ0, hΔ1, htm0⟩

/-- Abel summation identity on `Fin m`:
`∑_{i=0}^{m-1} (s_i - s_{i+1}) * prefixSum (i + 1) L = ∑_{i=0}^{m-1} s_i * L_i`
(with `s_m = 0`). -/
private theorem abel_sum_prefixSum {m : ℕ} (s L : Fin m → ℝ) :
    let sExt : ℕ → ℝ := fun k ↦ if h : k < m then s ⟨k, h⟩ else 0
    ∑ i : Fin m, (s i - sExt (i.val + 1)) * TauCeti.prefixSum (i.val + 1) L =
      ∑ i : Fin m, s i * L i := by
  intro sExt
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : sExt (m + 1) = 0 := by simp [sExt]
    have hlast_term : (s (Fin.last m) - sExt ((Fin.last m).val + 1)) *
        TauCeti.prefixSum ((Fin.last m).val + 1) L =
        s (Fin.last m) * (∑ j : Fin m, L j.castSucc + L (Fin.last m)) := by
      simp only [Fin.val_last, hlast, sub_zero, TauCeti.prefixSum_of_le le_rfl,
        Fin.sum_univ_castSucc]
    rw [hlast_term]
    let s' : Fin m → ℝ := fun i ↦ s i.castSucc - s (Fin.last m)
    let L' : Fin m → ℝ := fun i ↦ L i.castSucc
    have ih' := ih s' L'
    have hcast_eq : ∑ i : Fin m, (s i.castSucc - sExt (i.castSucc.val + 1)) *
        TauCeti.prefixSum (i.castSucc.val + 1) L =
        ∑ i : Fin m, (s' i - (if h : i.val + 1 < m then s' ⟨i.val + 1, h⟩ else 0)) *
          TauCeti.prefixSum (i.val + 1) L' := by
      refine sum_congr rfl fun i _ ↦ ?_
      have hpref : TauCeti.prefixSum (i.val + 1) L = TauCeti.prefixSum (i.val + 1) L' := by
        rw [TauCeti.prefixSum_eq_sum_castLE
              (Nat.succ_le_of_lt (lt_trans i.isLt (Nat.lt_succ_self m))),
            TauCeti.prefixSum_eq_sum_castLE (Nat.succ_le_of_lt i.isLt)]
        rfl
      rw [Fin.val_castSucc, hpref]
      congr 1
      by_cases hlt : i.val + 1 < m
      · have hlt1 : i.val + 1 < m + 1 := by omega
        simp only [sExt, s', hlt1, hlt, ↓reduceDIte]
        have hEq : (⟨i.val + 1, hlt1⟩ : Fin (m + 1)) = (⟨i.val + 1, hlt⟩ : Fin m).castSucc := rfl
        rw [hEq]; ring
      · have heq : i.val + 1 = m := by omega
        have hlt1 : i.val + 1 < m + 1 := by omega
        simp only [sExt, s', hlt1, hlt, ↓reduceDIte, sub_zero]
        have hEq : (⟨i.val + 1, hlt1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heq
        rw [hEq]
    rw [hcast_eq, ih']
    have hsimp : ∑ i : Fin m, s' i * L' i =
        (∑ i : Fin m, s i.castSucc * L i.castSucc) -
        s (Fin.last m) * ∑ i : Fin m, L i.castSucc := by
      simp only [s', L', sub_mul, sum_sub_distrib, mul_sum]
    linarith

/-- Core exact evaluation of `bestPrefixRatio` on the unit related-machine fractional instance. -/
theorem bestPrefixRatio_unitRelated_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) :
    bestPrefixRatio (loadSetFP (unitRelated s).toUnrelated) =
      ENNReal.ofReal (relatedFixedRatio hm s) := by
  let Ssum := ∑ i : Fin m, s.speed i
  have hSsum_pos : 0 < Ssum := sum_pos (fun k _ ↦ s.speed_pos k) ⟨⟨0, hm⟩, mem_univ _⟩
  have hs0 : 0 < s.speed ⟨0, hm⟩ := s.speed_pos ⟨0, hm⟩
  let q := Ssum / s.speed ⟨0, hm⟩
  let t := Nat.floor q
  let Δ := q - (t : ℝ)
  let sExt : ℕ → ℝ := fun k ↦ if h : k < m then s.speed ⟨k, h⟩ else 0
  let sNext := sExt t
  have hpar := relatedFixed_params hm s hs
  have ht1 : 1 ≤ t := hpar.1
  have htm : t ≤ m := hpar.2.1
  have hΔ0 : 0 ≤ Δ := hpar.2.2.1
  have hΔ1 : Δ < 1 := hpar.2.2.2.1
  have htm0 : t = m → Δ = 0 := hpar.2.2.2.2
  let D := (∑ i : Fin m with i.val < t, s.speed i) + Δ * sNext
  have hD_pos : 0 < D := by
    have hsum_pos : 0 < ∑ i : Fin m with i.val < t, s.speed i :=
      sum_pos (fun i _ ↦ s.speed_pos i) ⟨⟨0, hm⟩, by simp; omega⟩
    have hnext_nonneg : 0 ≤ sNext := by
      dsimp only [sNext, sExt]; split_ifs
      · exact le_of_lt (s.speed_pos _)
      · exact le_rfl
    have : 0 ≤ Δ * sNext := mul_nonneg hΔ0 hnext_nonneg
    linarith
  have hratio_eq : relatedFixedRatio hm s = Ssum / D := rfl
  rw [hratio_eq]
  apply le_antisymm
  · -- Upper bound: construct the optimal regular schedule `S*` (`main.tex:674-681`)
    let frac : Fin m → Fin 1 → ℝ := fun i _ ↦
      if i.val < t then s.speed i / D
      else if i.val = t then Δ * s.speed i / D
      else 0
    have hfrac_nonneg : ∀ i j, 0 ≤ frac i j := fun i _ ↦ by
      dsimp only [frac]; split_ifs
      · exact div_nonneg (le_of_lt (s.speed_pos i)) (le_of_lt hD_pos)
      · exact div_nonneg (mul_nonneg hΔ0 (le_of_lt (s.speed_pos i))) (le_of_lt hD_pos)
      · exact le_rfl
    have hfrac_sum : ∀ j, ∑ i : Fin m, frac i j = 1 := fun _ ↦ by
      dsimp only [frac]
      have hterm : ∀ i : Fin m,
          (if i.val < t then s.speed i / D
           else if i.val = t then Δ * s.speed i / D else 0) =
          (if i.val < t then s.speed i
           else if i.val = t then Δ * s.speed i else 0) / D := fun i ↦ by
        split_ifs <;> simp
      simp_rw [hterm, ← Finset.sum_div]
      suffices hnum : ∑ i : Fin m,
          (if i.val < t then s.speed i else if i.val = t then Δ * s.speed i else 0) = D by
        rw [hnum, div_self (ne_of_gt hD_pos)]
      by_cases htm_lt : t < m
      · let it : Fin m := ⟨t, htm_lt⟩
        have hdisj1 : Disjoint (univ.filter fun i : Fin m ↦ i.val < t) {it} := by
          simp [it]
        have hdisj2 : Disjoint ((univ.filter fun i : Fin m ↦ i.val < t) ∪ {it})
            (univ.filter fun i : Fin m ↦ t < i.val) := by
          rw [disjoint_left]; intro i h1 h2
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, it]
            at h1 h2
          omega
        have hunion : ((univ.filter fun i : Fin m ↦ i.val < t) ∪ {it}) ∪
            (univ.filter fun i : Fin m ↦ t < i.val) = univ := by
          ext i
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, it,
            iff_true]
          omega
        rw [← hunion, sum_union hdisj2, sum_union hdisj1, sum_singleton]
        have hs1 : ∑ i ∈ univ.filter (fun i : Fin m ↦ i.val < t),
            (if i.val < t then s.speed i else if i.val = t then Δ * s.speed i else 0) =
            ∑ i : Fin m with i.val < t, s.speed i :=
          sum_congr rfl fun i hi ↦ by simp [(mem_filter.mp hi).2]
        have hs2 : (if it.val < t then s.speed it else if it.val = t then Δ * s.speed it else 0) =
            Δ * sNext := by
          simp [it, sNext, sExt, htm_lt]
        have hs3 : ∑ i ∈ univ.filter (fun i : Fin m ↦ t < i.val),
            (if i.val < t then s.speed i else if i.val = t then Δ * s.speed i else 0) = 0 :=
          sum_eq_zero fun i hi ↦ by
            have hgt : t < i.val := (mem_filter.mp hi).2
            simp [show ¬ i.val < t by omega, show i.val ≠ t by omega]
        rw [hs1, hs2, hs3, add_zero]
      · have hteq : t = m := by omega
        have hΔeq : Δ = 0 := htm0 hteq
        have h1 : ∀ i : Fin m, (if i.val < t then s.speed i
            else if i.val = t then Δ * s.speed i else 0) = s.speed i := fun i ↦ by
          have hlt : i.val < t := by omega
          simp only [hlt, ↓reduceIte]
        rw [sum_congr rfl fun i _ ↦ h1 i]
        have hfull : (univ.filter fun i : Fin m ↦ i.val < t) = univ := by
          ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; omega
        simp [D, hfull, hΔeq]
    let Sstar : FractionalSchedule m 1 := ⟨frac, hfrac_nonneg, hfrac_sum⟩
    have hLstar : ∀ i : Fin m, unitRelatedLoad s Sstar i =
        if i.val < t then 1 / D else if i.val = t then Δ / D else 0 := fun i ↦ by
      rw [unitRelatedLoad_apply]
      dsimp only [Sstar, frac]
      have hsi : s.speed i ≠ 0 := ne_of_gt (s.speed_pos i)
      split_ifs
      · field_simp
      · field_simp
      · simp
    have hreg : IsRegular s Sstar := by
      intro a b hab
      rw [hLstar a, hLstar b]
      have hab' : a.val ≤ b.val := Fin.le_def.mp hab
      by_cases hb : b.val < t
      · have ha : a.val < t := lt_of_le_of_lt hab' hb
        simp only [hb, ha, ↓reduceIte]
        exact le_rfl
      · simp only [hb, ↓reduceIte]
        by_cases hb' : b.val = t
        · simp only [hb', ↓reduceIte]
          by_cases ha : a.val < t
          · simp only [ha, ↓reduceIte]
            exact div_le_div_of_nonneg_right (le_of_lt hΔ1) (le_of_lt hD_pos)
          · have ha' : a.val = t := by omega
            simp only [ha, ↓reduceIte]
            simp only [ha', ↓reduceIte]
            exact le_rfl
        · simp only [hb', ↓reduceIte]
          by_cases ha : a.val < t
          · simp only [ha, ↓reduceIte]
            exact div_nonneg zero_le_one (le_of_lt hD_pos)
          · simp only [ha, ↓reduceIte]
            by_cases ha' : a.val = t
            · simp only [ha', ↓reduceIte]
              exact div_nonneg hΔ0 (le_of_lt hD_pos)
            · simp only [ha', ↓reduceIte]
              exact le_rfl
    refine (bestPrefixRatio_le_of_mem (mem_loadSetFP_iff.mpr ⟨Sstar, rfl⟩)).trans ?_
    refine prefixRatio_le_ofReal (div_nonneg (le_of_lt hSsum_pos) (le_of_lt hD_pos)) fun Y hY ↦ ?_
    rcases mem_loadSetFP_iff.mp hY with ⟨T_raw, rfl⟩
    let T : FractionalSchedule m 1 := T_raw
    change prefixSumLe (unitRelatedLoad s Sstar) ((Ssum / D) • unitRelatedLoad s T)
    rw [prefixSumLe_smul_right_iff (div_nonneg (le_of_lt hSsum_pos) (le_of_lt hD_pos))]
    intro k
    rw [← TauCeti.prefixSum_min k (sortDescVec (unitRelatedLoad s Sstar)),
      ← TauCeti.prefixSum_min k (sortDescVec (unitRelatedLoad s T))]
    set k' := min k m
    have hk'm : k' ≤ m := min_le_right k m
    by_cases hk0 : k' = 0
    · rw [hk0, TauCeti.prefixSum_zero, TauCeti.prefixSum_zero, mul_zero]
    have hk1 : 1 ≤ k' := Nat.one_le_iff_ne_zero.mpr hk0
    have hT_ge := minPrefixLoadFormula_le hm s hs T hk1 hk'm
    rw [sortDescVec_eq_self_of_antitone hreg]
    have hS_le : TauCeti.prefixSum k' (unitRelatedLoad s Sstar) =
        (Ssum / D) * minPrefixLoadFormula hm s k' := by
      simp only [minPrefixLoadFormula]
      by_cases hkt : k' ≤ t
      · have hkq : (k' : ℝ) ≤ q := by
          have : (k' : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hkt
          linarith [Nat.floor_le (show 0 ≤ q by positivity)]
        dsimp only [q, Ssum] at hkq
        simp only [hkq, ↓reduceIte]
        rw [TauCeti.prefixSum_def]
        have hval : ∀ i ∈ univ.filter (fun i : Fin m ↦ i.val < k'),
            unitRelatedLoad s Sstar i = 1 / D := fun i hi ↦ by
          have hilt : i.val < t := lt_of_lt_of_le (mem_filter.mp hi).2 hkt
          rw [hLstar i]
          simp only [hilt, ↓reduceIte]
        rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
        have hcard : (univ.filter fun i : Fin m ↦ i.val < k').card = k' := by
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
        rw [hcard]
        have hS0 : Ssum ≠ 0 := ne_of_gt hSsum_pos
        have hD0 : D ≠ 0 := ne_of_gt hD_pos
        dsimp only [Ssum] at hS0 ⊢
        field_simp
      · have htk : t < k' := by omega
        have htm_lt : t < m := lt_of_lt_of_le htk hk'm
        have hq_lt : ¬ (k' : ℝ) ≤ q := by
          push Not
          have : (t : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast htk
          linarith [Nat.lt_floor_add_one q]
        dsimp only [q, Ssum] at hq_lt
        simp only [hq_lt, ↓reduceIte]
        rw [TauCeti.prefixSum_def]
        let it : Fin m := ⟨t, htm_lt⟩
        have hdisj1 : Disjoint (univ.filter fun i : Fin m ↦ i.val < t) {it} := by simp [it]
        have hdisj2 : Disjoint ((univ.filter fun i : Fin m ↦ i.val < t) ∪ {it})
            (univ.filter fun i : Fin m ↦ t < i.val ∧ i.val < k') := by
          rw [disjoint_left]; intro i h1 h2
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, it]
            at h1 h2
          omega
        have hunion : ((univ.filter fun i : Fin m ↦ i.val < t) ∪ {it}) ∪
            (univ.filter fun i : Fin m ↦ t < i.val ∧ i.val < k') =
            univ.filter (fun i : Fin m ↦ i.val < k') := by
          ext i
          simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, it]
          omega
        rw [← hunion, sum_union hdisj2, sum_union hdisj1, sum_singleton]
        have hs1 : ∑ i ∈ univ.filter (fun i : Fin m ↦ i.val < t), unitRelatedLoad s Sstar i =
            (t : ℝ) * (1 / D) := by
          have hval : ∀ i ∈ univ.filter (fun i : Fin m ↦ i.val < t),
              unitRelatedLoad s Sstar i = 1 / D := fun i hi ↦ by
            have hilt : i.val < t := (mem_filter.mp hi).2
            rw [hLstar i]
            simp only [hilt, ↓reduceIte]
          rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
          congr 1
          have hEq : (univ.filter fun i : Fin m ↦ i.val < t) =
              (Finset.range t).attach.image
                (fun y ↦ ⟨y.1, lt_trans (Finset.mem_range.mp y.2) htm_lt⟩) := by
            ext i
            simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
            constructor
            · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
          rw [hEq, card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hs2 : unitRelatedLoad s Sstar it = Δ / D := by
          rw [hLstar it]; simp [it]
        have hs3 : ∑ i ∈ univ.filter (fun i : Fin m ↦ t < i.val ∧ i.val < k'),
            unitRelatedLoad s Sstar i = 0 :=
          sum_eq_zero fun i hi ↦ by
            have hgt : t < i.val := (mem_filter.mp hi).2.1
            have hn1 : ¬ i.val < t := by omega
            have hn2 : i.val ≠ t := by omega
            rw [hLstar i]
            simp only [hn1, hn2, ↓reduceIte]
        rw [hs1, hs2, hs3, add_zero]
        have hqt : (t : ℝ) + Δ = Ssum / s.speed ⟨0, hm⟩ := by dsimp only [Δ, q]; ring
        have hD0 : D ≠ 0 := ne_of_gt hD_pos
        have hs0' : s.speed ⟨0, hm⟩ ≠ 0 := ne_of_gt hs0
        calc (t : ℝ) * (1 / D) + Δ / D = ((t : ℝ) + Δ) / D := by ring
          _ = (Ssum / s.speed ⟨0, hm⟩) / D := by rw [hqt]
          _ = (Ssum / D) * (1 / s.speed ⟨0, hm⟩) := by field_simp
    rw [hS_le]
    exact mul_le_mul_of_nonneg_left hT_ge (div_nonneg (le_of_lt hSsum_pos) (le_of_lt hD_pos))
  · -- Lower bound via Abel summation (`main.tex:650-673`)
    rw [le_bestPrefixRatio_iff]
    intro X hX
    rcases mem_loadSetFP_iff.mp hX with ⟨T, rfl⟩
    refine ofReal_le_prefixRatio fun a ha hY ↦ ?_
    rcases lemma_12_exists_regular_schedule hm s hs T with ⟨S, hreg, hSle⟩
    have hpref_bound : ∀ i : Fin m,
        TauCeti.prefixSum (i.val + 1) (unitRelatedLoad s S) ≤
          a * minPrefixLoadFormula hm s (i.val + 1) := by
      intro i
      rcases exists_regular_achieving_formula hm s (Nat.succ_pos i.val) i.isLt with
        ⟨U, hUreg, hUeq⟩
      have hcmp := (prefixSumLe_smul_right_iff ha).mp
        (hY (unitRelatedLoad s U) (mem_loadSetFP_iff.mpr ⟨U, rfl⟩)) (i.val + 1)
      rw [sortDescVec_eq_self_of_antitone hUreg, hUeq] at hcmp
      exact (TauCeti.prefixSum_mono (i.val + 1) hSle).trans hcmp
    have hdiff_nonneg : ∀ i : Fin m, 0 ≤ s.speed i - sExt (i.val + 1) := by
      intro i
      dsimp only [sExt]
      split_ifs with hlt
      · exact sub_nonneg.mpr (hs (Fin.le_def.mpr (Nat.le_succ i.val)))
      · simp only [sub_zero]
        exact le_of_lt (s.speed_pos i)
    have habel_le : (1 : ℝ) ≤ a * ∑ i : Fin m,
        (s.speed i - sExt (i.val + 1)) * minPrefixLoadFormula hm s (i.val + 1) := by
      calc (1 : ℝ) = ∑ i : Fin m, s.speed i * unitRelatedLoad s S i :=
            (sum_speed_mul_unitRelatedLoad s S).symm
        _ = ∑ i : Fin m, (s.speed i - sExt (i.val + 1)) *
              TauCeti.prefixSum (i.val + 1) (unitRelatedLoad s S) :=
            (abel_sum_prefixSum s.speed (unitRelatedLoad s S)).symm
        _ ≤ ∑ i : Fin m, (s.speed i - sExt (i.val + 1)) *
              (a * minPrefixLoadFormula hm s (i.val + 1)) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpref_bound i) (hdiff_nonneg i)
        _ = a * ∑ i : Fin m, (s.speed i - sExt (i.val + 1)) *
              minPrefixLoadFormula hm s (i.val + 1) := by
            rw [mul_sum]
            refine sum_congr rfl fun i _ ↦ by ring
    -- Evaluate `∑_i (s_i - s_{i+1}) * f(i + 1) = D / Ssum`
    have htail_tele : ∑ i : Fin m with t ≤ i.val, (s.speed i - sExt (i.val + 1)) = sNext := by
      have hgen : ∀ k ≤ m, ∑ i : Fin m with k ≤ i.val, (s.speed i - sExt (i.val + 1)) =
          sExt k := by
        intro k hk
        suffices hdown : ∀ d : ℕ, d ≤ m →
            ∑ i : Fin m with m - d ≤ i.val, (s.speed i - sExt (i.val + 1)) = sExt (m - d) by
          have h1 := hdown (m - k) (Nat.sub_le m k)
          rwa [Nat.sub_sub_self hk] at h1
        intro d
        induction d with
        | zero =>
          intro _
          have hempty : (univ.filter fun i : Fin m ↦ m - 0 ≤ i.val) = ∅ := by
            ext i; simp
          rw [hempty, sum_empty]; simp [sExt]
        | succ d ihd =>
          intro hd
          let idx : Fin m := ⟨m - (d + 1), by omega⟩
          have hEq : (univ.filter fun i : Fin m ↦ m - (d + 1) ≤ i.val) =
              insert idx (univ.filter fun i : Fin m ↦ m - d ≤ i.val) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx]
            omega
          rw [hEq, sum_insert (by simp [idx]; omega), ihd (by omega)]
          have hnext : idx.val + 1 = m - d := by dsimp [idx]; omega
          rw [hnext]
          have hcur : sExt (m - (d + 1)) = s.speed idx := by
            simp [sExt, idx, show m - (d + 1) < m by omega]
          linarith
      exact hgen t htm
    have hsum_f : ∑ i : Fin m, (s.speed i - sExt (i.val + 1)) *
        minPrefixLoadFormula hm s (i.val + 1) = D / Ssum := by
      have hsplit_sum : ∑ i : Fin m, (s.speed i - sExt (i.val + 1)) *
          minPrefixLoadFormula hm s (i.val + 1) =
          (∑ i : Fin m with i.val < t,
            (s.speed i - sExt (i.val + 1)) * ((i.val + 1 : ℕ) : ℝ) / Ssum) +
          (∑ i : Fin m with t ≤ i.val,
            (s.speed i - sExt (i.val + 1)) * (1 / s.speed ⟨0, hm⟩)) := by
        rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m ↦ i.val < t)]
        congr 1
        · refine sum_congr rfl fun i hi ↦ ?_
          have hilt : i.val < t := (mem_filter.mp hi).2
          have hle_q : ((i.val + 1 : ℕ) : ℝ) ≤ q := by
            have hle_t : ((i.val + 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hilt
            linarith [Nat.floor_le (show 0 ≤ q by positivity)]
          dsimp only [q, Ssum] at hle_q
          simp only [minPrefixLoadFormula, hle_q, ↓reduceIte]
          dsimp only [Ssum]
          ring
        · have hfilt : univ.filter (fun i : Fin m ↦ ¬ i.val < t) =
              univ.filter (fun i : Fin m ↦ t ≤ i.val) := by
            ext i; simp only [mem_filter, mem_univ, true_and, not_lt]
          rw [hfilt]
          refine sum_congr rfl fun i hi ↦ ?_
          have hge : t ≤ i.val := (mem_filter.mp hi).2
          have hnot_q : ¬ ((i.val + 1 : ℕ) : ℝ) ≤ q := by
            push Not
            have h1 : (t : ℝ) + 1 ≤ ((i.val + 1 : ℕ) : ℝ) := by
              have : t + 1 ≤ i.val + 1 := Nat.succ_le_succ hge
              exact_mod_cast this
            linarith [Nat.lt_floor_add_one q]
          dsimp only [q, Ssum] at hnot_q
          simp only [minPrefixLoadFormula, hnot_q, ↓reduceIte]
      have hpart1 : ∑ i : Fin m with i.val < t,
          (s.speed i - sExt (i.val + 1)) * ((i.val + 1 : ℕ) : ℝ) =
          (∑ i : Fin m with i.val < t, s.speed i) - (t : ℝ) * sNext := by
        have habel1 := abel_sum_prefixSum s.speed (fun i : Fin m ↦ if i.val < t then (1 : ℝ) else 0)
        have hpref1 : ∀ i : Fin m,
            TauCeti.prefixSum (i.val + 1) (fun j : Fin m ↦ if j.val < t then (1 : ℝ) else 0) =
              if i.val < t then ((i.val + 1 : ℕ) : ℝ) else (t : ℝ) := by
          intro i
          rw [TauCeti.prefixSum_def]
          split_ifs with hit
          · have hval : ∀ j ∈ univ.filter (fun j : Fin m ↦ j.val < i.val + 1),
                (if j.val < t then (1 : ℝ) else 0) = 1 := fun j hj ↦ by
              have hjlt : j.val < t := lt_of_lt_of_le (mem_filter.mp hj).2 hit
              simp only [hjlt, ↓reduceIte]
            rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, mul_one]
            have hEq : (univ.filter fun j : Fin m ↦ j.val < i.val + 1) =
                (Finset.range (i.val + 1)).attach.image
                  (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) i.isLt⟩) := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
              constructor
              · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
              · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
            rw [hEq, card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          · rw [← sum_filter (p := fun j : Fin m ↦ j.val < t)]
            have hEq : (univ.filter (fun j : Fin m ↦ j.val < i.val + 1)).filter
                (fun j : Fin m ↦ j.val < t) = univ.filter (fun j : Fin m ↦ j.val < t) := by
              ext j; simp only [mem_filter, mem_univ, true_and]; omega
            rw [hEq, sum_const, nsmul_eq_mul, mul_one]
            have hEq2 : (univ.filter fun j : Fin m ↦ j.val < t) =
                (Finset.range t).attach.image
                  (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) htm⟩) := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
              constructor
              · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
              · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
            rw [hEq2, card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hrhs1 : ∑ i : Fin m, s.speed i * (if i.val < t then (1 : ℝ) else 0) =
            ∑ i : Fin m with i.val < t, s.speed i := by
          have hrew : ∀ i : Fin m, s.speed i * (if i.val < t then (1 : ℝ) else 0) =
              if i.val < t then s.speed i else 0 := fun i ↦ by split_ifs <;> simp
          simp_rw [hrew]
          rw [← sum_filter]
        dsimp only at habel1
        rw [hrhs1, ← sum_filter_add_sum_filter_not univ (fun i : Fin m ↦ i.val < t)] at habel1
        have hfilt : univ.filter (fun i : Fin m ↦ ¬ i.val < t) =
            univ.filter (fun i : Fin m ↦ t ≤ i.val) := by
          ext i; simp only [mem_filter, mem_univ, true_and, not_lt]
        rw [hfilt] at habel1
        have ha1 : ∑ i ∈ univ.filter (fun i : Fin m ↦ i.val < t),
            (s.speed i - sExt (i.val + 1)) *
              TauCeti.prefixSum (i.val + 1) (fun j : Fin m ↦ if j.val < t then (1 : ℝ) else 0) =
            ∑ i : Fin m with i.val < t,
              (s.speed i - sExt (i.val + 1)) * ((i.val + 1 : ℕ) : ℝ) :=
          sum_congr rfl fun i hi ↦ by
            have hilt : i.val < t := (mem_filter.mp hi).2
            rw [hpref1 i]
            simp only [hilt, ↓reduceIte]
        have ha2 : ∑ i ∈ univ.filter (fun i : Fin m ↦ t ≤ i.val),
            (s.speed i - sExt (i.val + 1)) *
              TauCeti.prefixSum (i.val + 1) (fun j : Fin m ↦ if j.val < t then (1 : ℝ) else 0) =
            (t : ℝ) * sNext := by
          have hval : ∀ i ∈ univ.filter (fun i : Fin m ↦ t ≤ i.val),
              (s.speed i - sExt (i.val + 1)) *
                TauCeti.prefixSum (i.val + 1) (fun j : Fin m ↦ if j.val < t then (1 : ℝ) else 0) =
              (s.speed i - sExt (i.val + 1)) * (t : ℝ) := fun i hi ↦ by
            have hge : t ≤ i.val := (mem_filter.mp hi).2
            have hn : ¬ i.val < t := by omega
            rw [hpref1 i]
            simp only [hn, ↓reduceIte]
          rw [sum_congr rfl hval, ← sum_mul, htail_tele, mul_comm]
        linarith
      rw [hsplit_sum, ← Finset.sum_div, hpart1, ← sum_mul, htail_tele]
      have hS0 : Ssum ≠ 0 := ne_of_gt hSsum_pos
      have hs0' : s.speed ⟨0, hm⟩ ≠ 0 := ne_of_gt hs0
      dsimp only [D, Δ, q]
      field_simp
      ring
    rw [hsum_f] at habel_le
    rw [div_le_iff₀ hD_pos]
    have hmul := mul_le_mul_of_nonneg_right habel_le (le_of_lt hSsum_pos)
    have hS0 : Ssum ≠ 0 := ne_of_gt hSsum_pos
    have : a * (D / Ssum) * Ssum = a * D := by field_simp
    linarith

/-- **Theorem 14, Part 1** (`th:14`, `main.tex:729-733`): For fixed machine speeds
`s_1 ≥ s_2 ≥ ⋯ ≥ s_m > 0`,
`WAR(Qm(FP)) = (∑_{i=1}^m s_i) / (∑_{i=1}^t s_i + Δ s_{t+1})`. -/
theorem theorem_14_warQmFPFixed_eq {m : ℕ} (hm : 0 < m) (s : RelatedSpeeds m)
    (hs : Antitone s.speed) :
    warQmFPFixed s = ENNReal.ofReal (relatedFixedRatio hm s) := by
  rw [warQmFPFixed_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun I ↦ ?_
    let P := ∑ j : Fin I.n, I.p j
    have hP0 : 0 ≤ P := sum_nonneg fun j _ ↦ I.p_nonneg j
    rcases hP0.eq_or_lt with hPz | hPpos
    · -- Total work is 0: every fractional schedule has load 0, so ratio is 0
      have hp0 : ∀ j : Fin I.n, I.p j = 0 := fun j ↦
        le_antisymm (by
          have h := single_le_sum (fun j' _ ↦ I.p_nonneg j') (mem_univ j)
          linarith) (I.p_nonneg j)
      let S0 : FractionalSchedule m (RelatedInstance.ofIdentical s I).toUnrelated.n :=
        ⟨fun i _ ↦ if i = ⟨0, hm⟩ then 1 else 0, fun i _ ↦ by split_ifs <;> norm_num,
          fun _ ↦ by simp⟩
      refine (bestPrefixRatio_le_of_mem (mem_loadSetFP_iff.mpr ⟨S0, rfl⟩)).trans ?_
      refine (prefixRatio_le_ofReal le_rfl fun Y _ ↦ ?_).trans
        (by rw [ENNReal.ofReal_zero]; exact bot_le)
      have hS0 : S0.load (RelatedInstance.ofIdentical s I).toUnrelated.p = 0 := by
        ext i
        let S0' : FractionalSchedule m I.n := S0
        change S0'.load (fun i j ↦ I.p j / s.speed i) i = 0
        rw [FractionalSchedule.load_eq_sum]
        simp [hp0]
      rw [hS0, zero_smul]
      exact prefixSumLe_refl 0
    · -- `P > 0`: load set equals `P • loadSetFP (unitRelated s).toUnrelated`
      let pI : Fin m → Fin I.n → ℝ := fun i j ↦ I.p j / s.speed i
      let p1 : Fin m → Fin 1 → ℝ := fun i _ ↦ 1 / s.speed i
      have hset : loadSetFP (RelatedInstance.ofIdentical s I).toUnrelated =
          (fun Y ↦ P • Y) '' loadSetFP (unitRelated s).toUnrelated := by
        ext L
        simp only [mem_loadSetFP_iff, Set.mem_image]
        constructor
        · rintro ⟨S_raw, rfl⟩
          let S : FractionalSchedule m I.n := S_raw
          let U : FractionalSchedule m 1 :=
            ⟨fun i _ ↦ (∑ j : Fin I.n, S.frac i j * I.p j) / P,
             fun i _ ↦ div_nonneg (sum_nonneg fun j _ ↦ mul_nonneg (S.frac_nonneg i j)
               (I.p_nonneg j)) (le_of_lt hPpos),
             fun _ ↦ by
               rw [← Finset.sum_div, sum_comm]
               have hsum : ∑ j : Fin I.n, ∑ i : Fin m, S.frac i j * I.p j = P := by
                 refine sum_congr rfl fun j _ ↦ ?_
                 rw [← sum_mul, S.frac_sum j, one_mul]
               rw [hsum, div_self (ne_of_gt hPpos)]⟩
          refine ⟨U.load p1, ⟨U, rfl⟩, ?_⟩
          ext i
          change P * U.load p1 i = S.load pI i
          rw [FractionalSchedule.load_eq_sum, FractionalSchedule.load_eq_sum]
          dsimp only [p1, pI, U]
          rw [Fin.sum_univ_one]
          have hPne : P ≠ 0 := ne_of_gt hPpos
          have hsne : s.speed i ≠ 0 := ne_of_gt (s.speed_pos i)
          have hsum_div : ∑ j : Fin I.n, S.frac i j * (I.p j / s.speed i) =
              (∑ j : Fin I.n, S.frac i j * I.p j) / s.speed i := by
            rw [Finset.sum_div]
            refine sum_congr rfl fun j _ ↦ by ring
          rw [hsum_div]
          field_simp
        · rintro ⟨_, ⟨U_raw, rfl⟩, rfl⟩
          let U : FractionalSchedule m 1 := U_raw
          let S : FractionalSchedule m I.n :=
            ⟨fun i _ ↦ U.frac i 0, fun i _ ↦ U.frac_nonneg i 0, fun _ ↦ U.frac_sum 0⟩
          refine ⟨S, ?_⟩
          ext i
          change P * U.load p1 i = S.load pI i
          rw [FractionalSchedule.load_eq_sum, FractionalSchedule.load_eq_sum]
          dsimp only [p1, pI, S, P]
          rw [Fin.sum_univ_one]
          have hsum_eq : ∑ j : Fin I.n, U.frac i 0 * (I.p j / s.speed i) =
              U.frac i 0 * (∑ j : Fin I.n, I.p j) / s.speed i := by
            rw [← mul_sum, ← Finset.sum_div, mul_div_assoc]
          rw [hsum_eq]; ring
      rw [hset, bestPrefixRatio_smul_image _ hPpos, bestPrefixRatio_unitRelated_eq hm s hs]
  · -- Lower bound: take the unit single-job instance
    let I1 : IdenticalInstance m := ⟨1, fun _ ↦ 1, fun _ ↦ zero_le_one⟩
    have hEq : RelatedInstance.ofIdentical s I1 = unitRelated s := rfl
    calc ENNReal.ofReal (relatedFixedRatio hm s)
        = bestPrefixRatio (loadSetFP (unitRelated s).toUnrelated) :=
          (bestPrefixRatio_unitRelated_eq hm s hs).symm
      _ ≤ ⨆ I : IdenticalInstance m,
            bestPrefixRatio (loadSetFP (RelatedInstance.ofIdentical s I).toUnrelated) :=
          le_iSup_of_le I1 (by rw [hEq])

end Papers.arxiv_1304_4073

end
