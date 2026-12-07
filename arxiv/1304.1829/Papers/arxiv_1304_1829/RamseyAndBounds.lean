module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Brown, Veselin Jungić, Andrew Poelstra,
   "On Double 3-Term Arithmetic Progressions", arXiv:1304.1829 (v3),
   https://arxiv.org/abs/1304.1829v3. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1304_1829.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Ramsey Reductions and Bounds for Double van der Waerden Numbers

This module formalizes Proposition 1, the Section 2 reduction to Brown–Freedman / additive
squares, Theorems 1 and 2 (`w*(2, 3) = 17` and `w*(3, 3) ≥ 414`), and the gap-bounded structural
bridges and exact evaluations (`w*(3, 3) = w*(3, 3; 17)`, `w*(3; 3, 3) = 17`, `w*(3; 2, 2) = 7`)
from Tom Brown, Veselin Jungić, and Andrew Poelstra, *On Double 3-Term Arithmetic Progressions*,
`arXiv:1304.1829v3` (`arXiv:1304.1829`), proved under standard Lean axioms.

## Main declarations

- **Proposition 1 (`BJP_Nov-AVT.tex:118-128`)**: `problemOne_imp_problemTwo`,
  `exists_infinite_colorClass_doubleThreeAP_of_problemOne`.
- **Section 2 reduction (`BJP_Nov-AVT.tex:150-154`)**: `doubleVanDerWaerden_one`,
  `doubleVanDerWaerdenENat_one`, `exists_additiveSquareFree_word_of_step`,
  `not_additiveSquareConjecture_of_exists_not_doubleVanDerWaerdenExists`.
- **Theorem 1 (`BJP_Nov-AVT.tex:158-163`)**: `isDoubleAPRamsey_two_three_17`, `coloring16`,
  `not_hasMonoDoubleArithProg_two_three_16`, `not_isDoubleAPRamsey_two_three_16`,
  `doubleVanDerWaerdenExists_two_three`, `doubleVanDerWaerden_two_three`,
  `doubleVanDerWaerdenENat_two_three`.
- **Theorem 2 (`BJP_Nov-AVT.tex:165-177`)**: `coloring413`,
  `not_hasMonoDoubleArithProg_three_three_413`, `not_isDoubleAPRamsey_three_three_413`,
  `doubleVanDerWaerdenENat_three_three_ge`, `doubleVanDerWaerden_three_three_ge`.
- **Gap-bounded bridges & Table 3 (`BJP_Nov-AVT.tex:210, 303-304`)**:
  `isDoubleAPRamsey_three_three_iff_gap_seventeen`, `doubleVanDerWaerdenExists_three_three_iff`,
  `doubleVanDerWaerdenENat_three_three_eq_uniformGap_seventeen`,
  `gapDoubleVanDerWaerdenENat_mono_gaps`, `gapDoubleVanDerWaerdenENat_le_doubleVanDerWaerdenENat`,
  `gapDoubleVanDerWaerden_two_three_three`, `gapDoubleVanDerWaerden_two_three_two_two`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_1304_1829

open scoped Finset

/-! ### 1. Auxiliary Translation, Sorting, and Palette-Compression Helpers -/

private lemma finset_sort_strict_pairwise (H : Finset ℕ) :
    (H.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.SortedLE.sortedLT_of_nodup (List.sortedLE_iff_pairwise.mpr (H.pairwise_sort (· ≤ ·)))
    (H.sort_nodup (· ≤ ·)) |>.pairwise

private lemma finset_sort_eq_of_strict {H : Finset ℕ} {xs : List ℕ}
    (hstrict : xs.Pairwise (· < ·)) (hmem : ∀ x : ℕ, x ∈ H ↔ x ∈ xs) :
    H.sort (· ≤ ·) = xs :=
  List.Pairwise.eq_of_mem_iff (finset_sort_strict_pairwise H) hstrict fun x ↦ by
    rw [Finset.mem_sort, hmem]

private lemma list_sort_Icc_eq_ofFn (a k : ℕ) :
    (Finset.Icc a (a + k)).sort (· ≤ ·) = List.ofFn fun i : Fin (k + 1) ↦ a + i.1 := by
  refine finset_sort_eq_of_strict (List.pairwise_ofFn.mpr fun i j hij ↦ Nat.add_lt_add_left hij a)
    fun x ↦ ?_
  simp only [Finset.mem_Icc, List.mem_ofFn]
  constructor
  · rintro ⟨hax, hxk⟩
    exact ⟨⟨x - a, by omega⟩, by simp; omega⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨by omega, by omega⟩

private lemma finsetHasDoubleArithProg_Icc_three (a : ℕ) :
    FinsetHasDoubleArithProg 3 (Finset.Icc a (a + 2)) := by
  rw [finsetHasDoubleArithProg_iff_sort, listHasDoubleArithProg_iff]
  have hsort : (Finset.Icc a (a + 2)).sort (· ≤ ·) = [a, a + 1, a + 2] := by
    simpa [List.ofFn_succ, Nat.add_assoc] using list_sort_Icc_eq_ofFn a 2
  rw [hsort]
  refine ⟨0, 1, a, 1, Nat.zero_lt_one, Nat.zero_lt_one, fun u hu ↦ ?_⟩
  rcases u with _ | _ | _ | u
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · omega

private lemma colorClassIcc_translate_eq {r M s : ℕ} {c : ℕ → Fin r} (i : Fin r) :
    ((s + ·) '' (colorClassIcc M (fun t ↦ c (s + t)) i : Set ℕ)) =
      {n : ℕ | 1 ≤ n ∧ c n = i} ∩ Set.Icc (s + 1) (s + M) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_colorClassIcc, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨⟨ht1, htM⟩, hct⟩, rfl⟩
    exact ⟨⟨by omega, hct⟩, by omega, by omega⟩
  · rintro ⟨⟨_, hcx⟩, hs1, hsM⟩
    exact ⟨x - s, ⟨⟨by omega, by omega⟩, by rwa [show s + (x - s) = x by omega]⟩, by omega⟩

private lemma lift_monoDoubleThreeAP_from_translate {r M s : ℕ} {c : ℕ → Fin r}
    (i : Fin r) (hi : FinsetHasDoubleArithProg 3 (colorClassIcc M (fun t ↦ c (s + t)) i)) :
    SetHasDoubleThreeAP {n : ℕ | 1 ≤ n ∧ c n = i} := by
  rw [setHasDoubleThreeAP_iff]
  rw [← setHasDoubleArithProg_coe_finset_iff, ← setHasDoubleArithProg_image_add_left_iff 3 _ s,
    colorClassIcc_translate_eq] at hi
  exact hi.of_isIntervalOf (isIntervalOf_inter_Icc _ (s + 1) (s + M))

private lemma exists_mono_on_avoiding_translate {r M : ℕ} (s : ℕ) (hrpos : 0 < r)
    (hMRam : ∀ c : ℕ → Fin r, HasMonoDoubleArithProg r 3 M c) {c : ℕ → Fin (r + 1)}
    (i₀ : Fin (r + 1)) (havoid : ∀ t : ℕ, 1 ≤ t → t ≤ M → c (s + t) ≠ i₀) :
    ∃ j : Fin (r + 1), j ≠ i₀ ∧
      FinsetHasDoubleArithProg 3 (colorClassIcc M (fun t ↦ c (s + t)) j) := by
  let c' : ℕ → Fin r := fun t ↦
    if hlt : (c (s + t)).1 < i₀.1 then ⟨(c (s + t)).1, by omega⟩
    else ⟨(c (s + t)).1 - 1, by
      have hbd := (c (s + t)).2
      omega⟩
  obtain ⟨v, hv⟩ := hasMonoDoubleArithProg_iff.mp (hMRam c')
  let j : Fin (r + 1) := if v.1 < i₀.1 then ⟨v.1, by omega⟩ else ⟨v.1 + 1, by omega⟩
  have hj_ne : j ≠ i₀ := by
    dsimp only [j]; split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
  have hcls : colorClassIcc M c' v = colorClassIcc M (fun t ↦ c (s + t)) j := by
    ext t
    simp only [mem_colorClassIcc]
    refine and_congr_right fun ht ↦ ?_
    have hne : (c (s + t)).1 ≠ i₀.1 := fun heq ↦ havoid t ht.1 ht.2 (Fin.ext heq)
    dsimp only [c', j]
    split_ifs <;> simp only [Fin.ext_iff] <;> omega
  rw [hcls] at hv
  exact ⟨j, hj_ne, hv⟩

/-! ### 2. Proposition 1 (`BJP_Nov-AVT.tex:118-128`) -/

/-- **Proposition 1** (`BJP_Nov-AVT.tex:118-128`): if every strictly increasing sequence of
positive integers with bounded gaps contains a double `3`-term arithmetic progression
(`ProblemOne`), then every finite coloring of the positive integers has a color class containing a
double `3`-term arithmetic progression (`ProblemTwo`). -/
theorem problemOne_imp_problemTwo (h : ProblemOne) : ProblemTwo := by
  rw [problemTwo_iff]
  intro r hr
  induction r with
  | zero => exact absurd hr (by omega)
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [problemTwoAt_iff]
      intro c
      refine ⟨0, setHasDoubleThreeAP_iff.mpr ?_⟩
      have hsub : (Finset.Icc 1 3 : Set ℕ).IsIntervalOf {n : ℕ | 1 ≤ n ∧ c n = (0 : Fin 1)} := by
        rw [Set.isIntervalOf_iff]
        refine ⟨fun x hx ↦ ⟨(Finset.mem_Icc.mp hx).1, Fin.ext (by omega)⟩,
          fun x hx y hy _ _ _ _ ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy ⊢; exact ⟨by omega, by omega⟩
      exact (setHasDoubleArithProg_coe_finset_iff.mpr
        (finsetHasDoubleArithProg_Icc_three 1)).of_isIntervalOf hsub
    · obtain ⟨M, hMRam⟩ := doubleVanDerWaerdenExists_iff.mp
        (exists_ramsey_threshold_of_problemTwo_at hrpos (ih hrpos))
      obtain ⟨_, hMRam⟩ := isDoubleAPRamsey_iff.mp hMRam
      rw [problemTwoAt_iff]
      intro c
      by_contra hnone
      push Not at hnone
      let C : Set ℕ := {n : ℕ | 1 ≤ n ∧ c n = Fin.last r}
      have hC_inf : C.Infinite := by
        by_contra hfin
        rw [Set.not_infinite] at hfin
        let B : ℕ := hfin.toFinset.sup id
        obtain ⟨j, _, hj⟩ := exists_mono_on_avoiding_translate B hrpos hMRam (Fin.last r)
          fun t ht1 _ hlast ↦ by
            have hle := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨by omega, hlast⟩)
            dsimp only [B, id_eq] at hle; omega
        exact hnone j (lift_monoDoubleThreeAP_from_translate j hj)
      let x : ℕ → ℕ := Nat.nth (· ∈ C)
      have hx_strict : StrictMono x := Nat.nth_strictMono hC_inf
      have hx_pos : ∀ n : ℕ, 1 ≤ x n := fun n ↦ (Nat.nth_mem_of_infinite hC_inf n).1
      have hx_no : ¬ Nat.HasDoubleThreeAP x :=
        mt (setHasDoubleThreeAP_iff_of_infinite hC_inf).mpr (hnone (Fin.last r))
      have hx_unbdd : ∀ K : ℕ, ∃ n : ℕ, K < x (n + 1) - x n := by
        by_contra hbdd; push Not at hbdd
        exact hx_no (problemOne_iff.mp h x hx_strict hx_pos hbdd)
      obtain ⟨p, hp_gap⟩ := hx_unbdd (M + 1)
      have hxp1 : x (p + 1) ≥ x p + M + 2 := by
        have := hx_strict (Nat.lt_succ_self p); omega
      obtain ⟨j, _, hj⟩ := exists_mono_on_avoiding_translate (x p) hrpos hMRam (Fin.last r)
        fun t ht1 htM hlast ↦ by
          obtain ⟨q, _, hq_eq⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ C))
            (x := x p + t) ⟨by omega, hlast⟩
          have hpq : p < q := by
            by_contra hle
            have hqle : x q ≤ x p := hx_strict.monotone (Nat.le_of_not_lt hle)
            dsimp only [x] at *; omega
          have hxq_ge : x (p + 1) ≤ x q := hx_strict.monotone hpq
          dsimp only [x] at *; omega
      exact hnone j (lift_monoDoubleThreeAP_from_translate j hj)

/-- Refinement of Proposition 1 (`BJP_Nov-AVT.tex:120`): under `ProblemOne`, any `Fin r`-coloring
of the positive integers admits an **infinite** color class containing a double `3`-term
arithmetic progression. -/
theorem exists_infinite_colorClass_doubleThreeAP_of_problemOne (h : ProblemOne)
    {r : ℕ} (c : ℕ → Fin r) :
    ∃ i : Fin r, {n : ℕ | 1 ≤ n ∧ c n = i}.Infinite ∧
      SetHasDoubleThreeAP {n : ℕ | 1 ≤ n ∧ c n = i} := by
  classical
  let infColors : Finset (Fin r) :=
    Finset.univ.filter fun i : Fin r ↦ {n : ℕ | 1 ≤ n ∧ c n = i}.Infinite
  have hinf_ne : infColors.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hfin_all : ∀ i : Fin r, {n : ℕ | 1 ≤ n ∧ c n = i}.Finite := fun i ↦ by
      by_contra hinf
      exact Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hinf⟩)
    have hcov : Set.Ici (1 : ℕ) ⊆ ⋃ i : Fin r, {n : ℕ | 1 ≤ n ∧ c n = i} := fun n hn ↦
      Set.mem_iUnion.mpr ⟨c n, hn, rfl⟩
    exact (Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨n + 1, by simp, Nat.lt_succ_self n⟩)
      ((Set.finite_iUnion hfin_all).subset hcov)
  let B : ℕ := Finset.univ.sup fun i : Fin r ↦
    if hf : {n : ℕ | 1 ≤ n ∧ c n = i}.Finite then hf.toFinset.sup id else 0
  have hB_ge : ∀ n : ℕ, B + 1 ≤ n → c n ∈ infColors := by
    intro n hn
    by_contra hnot
    have hfin : {m : ℕ | 1 ≤ m ∧ c m = c n}.Finite := by
      by_contra hinf
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf⟩)
    have hle_sup : n ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨by omega, rfl⟩)
    have hle' := Finset.le_sup (f := fun i : Fin r ↦
      if hf : {m : ℕ | 1 ≤ m ∧ c m = i}.Finite then hf.toFinset.sup id else 0)
      (Finset.mem_univ (c n))
    change (if hf : {m : ℕ | 1 ≤ m ∧ c m = c n}.Finite then hf.toFinset.sup id else 0) ≤ B at hle'
    split_ifs at hle'
    omega
  let k := infColors.card
  let e : Fin k ≃ infColors := infColors.equivFin.symm
  let i₀ : infColors := ⟨hinf_ne.choose, hinf_ne.choose_spec⟩
  let c' : ℕ → Fin k := fun t ↦
    if ht : c (B + t) ∈ infColors then e.symm ⟨c (B + t), ht⟩ else e.symm i₀
  obtain ⟨j, hj⟩ := problemTwoAt_iff.mp
    ((problemTwo_iff.mp (problemOne_imp_problemTwo h)) k (Finset.card_pos.mpr hinf_ne)) c'
  let i : Fin r := (e j).1
  have hcls : ((B + ·) '' {t : ℕ | 1 ≤ t ∧ c' t = j}) =
      {n : ℕ | 1 ≤ n ∧ c n = i} ∩ Set.Ici (B + 1) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici]
    constructor
    · rintro ⟨t, ⟨ht1, hct⟩, rfl⟩
      have hmem : c (B + t) ∈ infColors := hB_ge (B + t) (by omega)
      have hc' : c' t = e.symm ⟨c (B + t), hmem⟩ := by dsimp [c']; split_ifs; rfl
      rw [hc'] at hct
      have hci : c (B + t) = i := congrArg Subtype.val ((Equiv.symm_apply_eq e).mp hct)
      exact ⟨⟨by omega, hci⟩, by omega⟩
    · rintro ⟨⟨_, hcx⟩, hBx⟩
      refine ⟨x - B, ⟨by omega, ?_⟩, by omega⟩
      have hadd : B + (x - B) = x := by omega
      have hmem : c (B + (x - B)) ∈ infColors := hB_ge (B + (x - B)) (by omega)
      have hc' : c' (x - B) = e.symm ⟨c (B + (x - B)), hmem⟩ := by dsimp [c']; split_ifs; rfl
      rw [hc', show (⟨c (B + (x - B)), hmem⟩ : infColors) = e j from
        Subtype.ext (by simp [i, hadd, hcx]), e.symm_apply_apply]
  rw [setHasDoubleThreeAP_iff, ← setHasDoubleArithProg_image_add_left_iff 3 _ B, hcls] at hj
  exact ⟨i, (Finset.mem_filter.mp (e j).2).2, setHasDoubleThreeAP_iff.mpr <|
    hj.of_isIntervalOf <| Set.isIntervalOf_iff.mpr
      ⟨Set.inter_subset_left, fun _ hx _ _ _ hz hxz _ ↦ ⟨hz, le_trans hx.2 hxz.le⟩⟩⟩

/-! ### 3. Section 2 Reduction (`BJP_Nov-AVT.tex:150-154`) -/

/-- For `1` color and any `k ≥ 1`, `w*(1, k)` exists and equals `k`. -/
theorem doubleVanDerWaerden_one {k : ℕ} (hk : 1 ≤ k) :
    DoubleVanDerWaerdenExists 1 k ∧ doubleVanDerWaerden 1 k = k := by
  refine doubleVanDerWaerden_eq_iff ?_ fun M _ hMRam ↦ ?_
  · refine isDoubleAPRamsey_iff.mpr ⟨hk, fun c ↦ hasMonoDoubleArithProg_iff.mpr ⟨0, ?_⟩⟩
    rw [finsetHasDoubleArithProg_iff_sort, listHasDoubleArithProg_iff]
    have hcls : colorClassIcc k c 0 = Finset.Icc 1 k := by
      ext x; simp [mem_colorClassIcc, Subsingleton.elim (c x) 0]
    have hsort : (Finset.Icc 1 k).sort (· ≤ ·) = List.ofFn fun i : Fin k ↦ i.1 + 1 := by
      have h := list_sort_Icc_eq_ofFn 1 (k - 1)
      rw [show 1 + (k - 1) = k by omega] at h
      exact h.trans (List.ext_getElem (by simp; omega) fun idx _ _ ↦ by
        simp only [List.getElem_ofFn]; omega)
    rw [hcls, hsort]
    refine ⟨0, 1, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, fun u hu ↦ ?_⟩
    exact ⟨by simpa using hu, by simp [List.getElem_ofFn]; omega⟩
  · obtain ⟨i, hi⟩ := hasMonoDoubleArithProg_iff.mp ((isDoubleAPRamsey_iff.mp hMRam).2 (fun _ ↦ 0))
    obtain ⟨p₀, d, _, _, hd, _, hap⟩ := finsetHasDoubleArithProg_iff.mp hi
    have hcard : (colorClassIcc M (fun _ ↦ (0 : Fin 1)) i).card ≤ M :=
      le_trans (Finset.card_le_card fun x hx ↦ Finset.mem_Icc.mpr (mem_colorClassIcc.mp hx).1)
        (by simp)
    have hlast := (hap (k - 1) (by omega)).1
    have hmul : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right (k - 1) hd
    omega

/-- In `ℕ∞`, `doubleVanDerWaerdenENat 1 k = k` for every `k ≥ 1`. -/
theorem doubleVanDerWaerdenENat_one {k : ℕ} (hk : 1 ≤ k) :
    doubleVanDerWaerdenENat 1 k = (k : ℕ∞) := by
  have h := doubleVanDerWaerden_one hk
  rw [doubleVanDerWaerdenENat_eq_coe h.1, h.2]

/-- **Section 2 step lemma** (`BJP_Nov-AVT.tex:150-153`): if `r ≥ 2`, `w*(r, 3)` does not exist,
and `w*(r - 1, 3)` exists, then there exists an additive-square-free infinite word over
`{1, ..., w*(r - 1, 3) + 1}`. -/
theorem exists_additiveSquareFree_word_of_step {r : ℕ} (hr : 2 ≤ r)
    (hno : ¬ DoubleVanDerWaerdenExists r 3) (hprev : DoubleVanDerWaerdenExists (r - 1) 3) :
    ∃ w : ℕ → ℕ, (∀ n : ℕ, 1 ≤ w n ∧ w n ≤ doubleVanDerWaerden (r - 1) 3 + 1) ∧
      InfiniteWord.AdditiveSquareFree w := by
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
  have hrpos : 0 < r' := by omega
  have hprev' : DoubleVanDerWaerdenExists r' 3 := by simpa using hprev
  obtain ⟨χ, hχ⟩ := exists_infinite_coloring_avoiding_doubleAP (r := r' + 1) (k := 3)
    (by omega) hno
  let i₀ : Fin (r' + 1) := 0
  let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ χ n = i₀}
  let M : ℕ := doubleVanDerWaerden r' 3
  have hMRam := (isDoubleAPRamsey_iff.mp (isDoubleAPRamsey_doubleVanDerWaerden hprev')).2
  have hno_gap : ∀ B : ℕ, ∃ n ∈ A, B < n ∧ n ≤ B + M := by
    intro B
    by_contra hmiss; push Not at hmiss
    obtain ⟨j, _, hj⟩ := exists_mono_on_avoiding_translate B hrpos hMRam i₀ fun t ht1 htM heq ↦ by
      have := hmiss (B + t) ⟨by omega, heq⟩ (by omega); dsimp only [M] at *; omega
    exact hχ j (setHasDoubleThreeAP_iff.mp (lift_monoDoubleThreeAP_from_translate j hj))
  have hA_inf : A.Infinite := Set.infinite_iff_exists_gt.mpr fun B ↦ by
    obtain ⟨n, hnA, hBn, _⟩ := hno_gap B; exact ⟨n, hnA, hBn⟩
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  have ha_strict : StrictMono a := Nat.nth_strictMono hA_inf
  have ha_no : ¬ Nat.HasDoubleThreeAP a := by
    rw [← setHasDoubleThreeAP_iff_of_infinite hA_inf, setHasDoubleThreeAP_iff]; exact hχ i₀
  refine ⟨fun n ↦ a (n + 1) - a n, fun n ↦ ?_, ?_⟩
  · dsimp only
    have hlt : a n < a (n + 1) := ha_strict (Nat.lt_succ_self n)
    refine ⟨by omega, ?_⟩
    obtain ⟨m, hmA, hlt_m, hm_le⟩ := hno_gap (a n)
    obtain ⟨q, _, hq_eq⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ A)) hmA
    have hnq : n < q := by
      by_contra hle
      have hqle : a q ≤ a n := ha_strict.monotone (Nat.le_of_not_lt hle)
      dsimp only [a] at *; omega
    have hle_next : a (n + 1) ≤ a q := ha_strict.monotone hnq
    dsimp only [a, M] at *; simp only [Nat.add_sub_cancel]; omega
  · rwa [InfiniteWord.additiveSquareFree_iff,
      Nat.hasAdditiveSquare_diff_iff_hasDoubleThreeAP ha_strict]

/-- **Section 2 reduction** (`BJP_Nov-AVT.tex:154`): if `w*(r, 3)` fails to exist for some
`r ≥ 1`, then `Nat.AdditiveSquareConjecture` is false. -/
theorem not_additiveSquareConjecture_of_exists_not_doubleVanDerWaerdenExists
    (h : ∃ r : ℕ, 1 ≤ r ∧ ¬ DoubleVanDerWaerdenExists r 3) :
    ¬ Nat.AdditiveSquareConjecture := by
  classical
  let r₀ := Nat.find h
  have hr₀ : 1 ≤ r₀ ∧ ¬ DoubleVanDerWaerdenExists r₀ 3 := Nat.find_spec h
  have hne1 : r₀ ≠ 1 := fun hr1 ↦ hr₀.2 (hr1 ▸ (doubleVanDerWaerden_one (k := 3) (by omega)).1)
  have hprev : DoubleVanDerWaerdenExists (r₀ - 1) 3 := by
    by_contra hno
    exact Nat.find_min h (m := r₀ - 1) (by omega) ⟨by omega, hno⟩
  obtain ⟨w, hw_bnd, hw_free⟩ := exists_additiveSquareFree_word_of_step (by omega) hr₀.2 hprev
  intro hconj
  exact (InfiniteWord.additiveSquareFree_iff.mp hw_free)
    (Nat.additiveSquareConjecture_iff.mp hconj
      (doubleVanDerWaerden (r₀ - 1) 3 + 1) (by omega) w hw_bnd)

/-! ### 4. Exhaustive List / Coloring Checker Helpers -/

private def pairCheckDoubleThreeAP (x : ℕ) : List ℕ → List ℕ → Bool
  | y :: ys, z :: zs => (x + z == 2 * y) || pairCheckDoubleThreeAP x ys zs.tail
  | _, _ => false

private lemma pairCheckDoubleThreeAP_spec (x : ℕ) :
    ∀ (m : ℕ) (ys zs : List ℕ) (hm1 : m < ys.length) (hm2 : 2 * m < zs.length),
      x + zs[2 * m]'hm2 = 2 * ys[m]'hm1 → pairCheckDoubleThreeAP x ys zs = true
  | 0, _ :: _, _ :: _, _, _, heq => by
    simp only [pairCheckDoubleThreeAP, Bool.or_eq_true, beq_iff_eq]; left; simpa using heq
  | m + 1, _ :: ys', z :: z₁ :: zs'', hm1, hm2, heq => by
    simp only [pairCheckDoubleThreeAP, Bool.or_eq_true, List.tail_cons]
    right
    have hm2' : 2 * m < zs''.length := by simp only [List.length_cons] at hm2; omega
    refine pairCheckDoubleThreeAP_spec x m ys' zs''
      (by simp only [List.length_cons] at hm1; omega) hm2' ?_
    have hget : zs''[2 * m]'hm2' = (z :: z₁ :: zs'')[2 * (m + 1)]'hm2 := by
      have hstep : (z :: z₁ :: zs'')[2 * m + 2]'(by simp only [List.length_cons]; omega) =
          zs''[2 * m]'hm2' := rfl
      rw [← hstep]; congr 1
    rwa [hget]

private def hasDoubleThreeAPFast : List ℕ → Bool
  | [] => false
  | x :: xs => pairCheckDoubleThreeAP x xs xs.tail || hasDoubleThreeAPFast xs

private lemma hasDoubleThreeAPFast_of_midpoint :
    ∀ (xs : List ℕ) (i j r : ℕ) (hi : i < xs.length) (hj : j < xs.length) (hr : r < xs.length),
      i < j → j < r → i + r = 2 * j → xs[i]'hi + xs[r]'hr = 2 * xs[j]'hj →
        hasDoubleThreeAPFast xs = true
  | [], _, _, _, hi, _, _, _, _, _, _ => by simp at hi
  | [_], 0, _, _, _, _, hr, hij, hjr, _, _ => by simp at hr; omega
  | x :: y :: zs, 0, j, r, _, hj, hr, hij, _, hid, had => by
    simp only [hasDoubleThreeAPFast, Bool.or_eq_true, List.tail_cons]; left
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hm1 : m < (y :: zs).length := by simp only [List.length_cons] at hj ⊢; omega
    have hm2 : 2 * m < zs.length := by simp only [List.length_cons] at hr; omega
    refine pairCheckDoubleThreeAP_spec x m (y :: zs) zs hm1 hm2 ?_
    have hr_eq : r = 2 * m + 2 := by omega
    have hget_r : zs[2 * m]'hm2 = (x :: y :: zs)[r]'hr := by
      have hstep : (x :: y :: zs)[2 * m + 2]'(by simp only [List.length_cons]; omega) =
          zs[2 * m]'hm2 := rfl
      rw [← hstep]; congr 1; exact hr_eq.symm
    rwa [hget_r]
  | _ :: tl, i + 1, j, r, hi, hj, hr, hij, hjr, hid, had => by
    simp only [hasDoubleThreeAPFast, Bool.or_eq_true]; right
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact hasDoubleThreeAPFast_of_midpoint tl i j' r'
      (by simp only [List.length_cons] at hi; omega)
      (by simp only [List.length_cons] at hj; omega)
      (by simp only [List.length_cons] at hr; omega) (by omega) (by omega) (by omega) had

private lemma colorClassIcc_sort_eq_of_list {r N : ℕ} {c : ℕ → Fin r} {i : Fin r}
    {xs : List ℕ} (hstrict : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ c x = i)
    (hcov : ∀ x ∈ Finset.Icc 1 N, c x = i → x ∈ xs) :
    (colorClassIcc N c i).sort (· ≤ ·) = xs :=
  finset_sort_eq_of_strict hstrict fun x ↦ by
    simp only [mem_colorClassIcc]
    exact ⟨fun ⟨⟨hx1, hxN⟩, hcx⟩ ↦ hcov x (Finset.mem_Icc.mpr ⟨hx1, hxN⟩) hcx,
      fun hx ↦ ⟨⟨(hmem x hx).1, (hmem x hx).2.1⟩, (hmem x hx).2.2⟩⟩

private lemma not_finsetHasDoubleThreeAP_of_fast {r N : ℕ} {c : ℕ → Fin r} {i : Fin r}
    {xs : List ℕ} (hstrict : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ c x = i)
    (hcov : ∀ x ∈ Finset.Icc 1 N, c x = i → x ∈ xs)
    (hfast : hasDoubleThreeAPFast xs = false) :
    ¬ FinsetHasDoubleArithProg 3 (colorClassIcc N c i) := by
  rw [finsetHasDoubleArithProg_iff_sort, colorClassIcc_sort_eq_of_list hstrict hmem hcov,
    ← listHasDoubleThreeAP_iff, listHasDoubleThreeAP_iff_midpoint hstrict]
  rintro ⟨p, q, s, hp, hq, hs, hpq, hqs, hid, had⟩
  have ht := hasDoubleThreeAPFast_of_midpoint xs p q s hp hq hs hpq hqs hid had
  rw [hfast] at ht; cases ht

/-! ### 5. Theorem 1 (`w*(2, 3) = 17`, `BJP_Nov-AVT.tex:158-163`) -/

private lemma fin_two_eq_of_ne {x i j : Fin 2} (hxi : x ≠ i) (hji : j ≠ i) : x = j := by
  fin_cases i <;> fin_cases x <;> fin_cases j <;> simp_all

private lemma mem_union_colorClassIcc_fin2 {N : ℕ} (c : ℕ → Fin 2) :
    Finset.Icc 1 N ⊆ colorClassIcc N c 0 ∪ colorClassIcc N c 1 := fun x hx ↦ by
  by_cases hcx : c x = 0
  · exact Finset.mem_union_left _ (mem_colorClassIcc.mpr ⟨Finset.mem_Icc.mp hx, hcx⟩)
  · exact Finset.mem_union_right _
      (mem_colorClassIcc.mpr ⟨Finset.mem_Icc.mp hx, fin_two_eq_of_ne hcx (by decide)⟩)

private lemma finset_hasBoundedGaps_three_of_avoid_two {N : ℕ} {c : ℕ → Fin 2}
    (hno : ¬ HasMonoDoubleArithProg 2 3 N c) (i : Fin 2) :
    (colorClassIcc N c i).HasBoundedGaps 3 := by
  rw [Finset.hasBoundedGaps_iff]
  intro x hx y hy _ hcons
  by_contra hgap
  simp only [mem_colorClassIcc] at hx hy
  obtain ⟨j, hji⟩ : ∃ j : Fin 2, j ≠ i := ⟨1 - i, by fin_cases i <;> decide⟩
  have hsub : (Finset.Icc (x + 1) (x + 3) : Set ℕ).IsIntervalOf (colorClassIcc N c j : Set ℕ) := by
    rw [Set.isIntervalOf_iff]
    refine ⟨fun z hz ↦ ?_, fun a ha b hb _ _ _ _ ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hz
      have hz_not : z ∉ colorClassIcc N c i := fun hm ↦ hcons z hm ⟨by omega, by omega⟩
      exact mem_colorClassIcc.mpr ⟨⟨by omega, by omega⟩, fin_two_eq_of_ne
        (fun hci ↦ hz_not (mem_colorClassIcc.mpr ⟨⟨by omega, by omega⟩, hci⟩)) hji⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb ⊢; exact ⟨by omega, by omega⟩
  have hj_prog : FinsetHasDoubleArithProg 3 (colorClassIcc N c j) :=
    setHasDoubleArithProg_coe_finset_iff.mp <|
      (setHasDoubleArithProg_coe_finset_iff.mpr
        (finsetHasDoubleArithProg_Icc_three (x + 1))).of_isIntervalOf hsub
  exact hno (hasMonoDoubleArithProg_iff.mpr ⟨j, hj_prog⟩)

private lemma listDiffs_mem_bound {H : Finset ℕ} {d : ℕ} (hgap : H.HasBoundedGaps d)
    {p : ℕ} (hp : p < (listDiffs (H.sort (· ≤ ·))).length) :
    1 ≤ (listDiffs (H.sort (· ≤ ·)))[p]'hp ∧ (listDiffs (H.sort (· ≤ ·)))[p]'hp ≤ d := by
  have hlen_xs : (H.sort (· ≤ ·)).length = H.card := H.length_sort (· ≤ ·)
  have hp' : p < H.card - 1 := by simpa [length_listDiffs, hlen_xs] using hp
  have hlt : (H.sort (· ≤ ·))[p]'(by omega) < (H.sort (· ≤ ·))[p + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp (finset_sort_strict_pairwise H) p (p + 1)
      (by omega) (by omega) (by omega)
  have hord := (Finset.hasBoundedGaps_iff_orderEmbOfFin H d).mp hgap ⟨p, hp'⟩
  have he1 : H.orderEmbOfFin rfl ⟨p, by omega⟩ = (H.sort (· ≤ ·))[p]'(by omega) := by
    simp [Finset.orderEmbOfFin_apply]
  have he2 : H.orderEmbOfFin rfl ⟨p + 1, by omega⟩ = (H.sort (· ≤ ·))[p + 1]'(by omega) := by
    simp [Finset.orderEmbOfFin_apply]
  rw [he1, he2] at hord
  rw [getElem_listDiffs]
  omega

private lemma card_colorClassIcc_le_eight_of_avoid_two {N : ℕ} {c : ℕ → Fin 2}
    (hno : ¬ HasMonoDoubleArithProg 2 3 N c) (i : Fin 2) :
    (colorClassIcc N c i).card ≤ 8 := by
  set H := colorClassIcc N c i
  by_contra hgt
  have hstrict : (H.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_strict_pairwise H
  have hlen_diffs : 8 ≤ (listDiffs (H.sort (· ≤ ·))).length := by
    rw [length_listDiffs, H.length_sort]; omega
  have hgap : H.HasBoundedGaps 3 := finset_hasBoundedGaps_three_of_avoid_two hno i
  have hdiffs_mem : ∀ d ∈ listDiffs (H.sort (· ≤ ·)), d = 1 ∨ d = 2 ∨ d = 3 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hd
    have hb := listDiffs_mem_bound hgap hp; omega
  have h3ap : ListHasDoubleThreeAP (H.sort (· ≤ ·)) :=
    (hasAdditiveSquareFactor_listDiffs_iff hstrict).mp
      (List.hasAdditiveSquareFactor_of_three 1 2 3 hlen_diffs hdiffs_mem)
  rw [listHasDoubleThreeAP_iff, ← finsetHasDoubleArithProg_iff_sort] at h3ap
  exact hno (hasMonoDoubleArithProg_iff.mpr ⟨i, h3ap⟩)

/-- Upper bound for Theorem 1 (`BJP_Nov-AVT.tex:160-161`): every `2`-coloring of `[1, 17]`
contains a monochromatic double `3`-term arithmetic progression. -/
theorem isDoubleAPRamsey_two_three_17 : IsDoubleAPRamsey 2 3 17 := by
  rw [isDoubleAPRamsey_iff]
  refine ⟨by omega, fun c ↦ ?_⟩
  by_contra hno
  have h0 := card_colorClassIcc_le_eight_of_avoid_two hno 0
  have h1 := card_colorClassIcc_le_eight_of_avoid_two hno 1
  have hcard : (Finset.Icc 1 17).card ≤
      (colorClassIcc 17 c 0).card + (colorClassIcc 17 c 1).card :=
    le_trans (Finset.card_le_card (mem_union_colorClassIcc_fin2 c)) (Finset.card_union_le _ _)
  simp at hcard; omega

/-- The paper's explicit `2`-coloring `0010110100101101` of `[1, 16]` (`BJP_Nov-AVT.tex:161`)
avoiding monochromatic double `3`-term arithmetic progressions. -/
def coloring16 (n : ℕ) : Fin 2 :=
  ([0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1] : List (Fin 2)).getD (n - 1) 0

/-- `coloring16` contains no monochromatic double `3`-term arithmetic progression on `[1, 16]`
(`BJP_Nov-AVT.tex:161`). -/
theorem not_hasMonoDoubleArithProg_two_three_16 :
    ¬ HasMonoDoubleArithProg 2 3 16 coloring16 := by
  rw [hasMonoDoubleArithProg_iff]
  rintro ⟨i, hi⟩
  fin_cases i
  · exact not_finsetHasDoubleThreeAP_of_fast (xs := [1, 2, 4, 7, 9, 10, 12, 15])
      (by decide) (by decide) (by decide) (by decide) hi
  · exact not_finsetHasDoubleThreeAP_of_fast (xs := [3, 5, 6, 8, 11, 13, 14, 16])
      (by decide) (by decide) (by decide) (by decide) hi

/-- `16` is not double-AP Ramsey for `(2, 3)` (`BJP_Nov-AVT.tex:161`). -/
theorem not_isDoubleAPRamsey_two_three_16 : ¬ IsDoubleAPRamsey 2 3 16 := fun h ↦
  not_hasMonoDoubleArithProg_two_three_16 ((isDoubleAPRamsey_iff.mp h).2 coloring16)

/-- Existence of `w*(2, 3)` (`BJP_Nov-AVT.tex:158`). -/
theorem doubleVanDerWaerdenExists_two_three : DoubleVanDerWaerdenExists 2 3 :=
  doubleVanDerWaerdenExists_iff.mpr ⟨17, isDoubleAPRamsey_two_three_17⟩

/-- **Theorem 1** (`BJP_Nov-AVT.tex:158-163`): `w*(2, 3) = 17`. -/
theorem doubleVanDerWaerden_two_three : doubleVanDerWaerden 2 3 = 17 :=
  (doubleVanDerWaerden_eq_iff isDoubleAPRamsey_two_three_17 fun _ _ hMRam ↦
    not_isDoubleAPRamsey_two_three_16 (hMRam.mono (by omega))).2

/-- Extended-natural form of Theorem 1: `w*(2, 3) = 17` in `ℕ∞`. -/
theorem doubleVanDerWaerdenENat_two_three : doubleVanDerWaerdenENat 2 3 = 17 := by
  rw [doubleVanDerWaerdenENat_eq_coe doubleVanDerWaerdenExists_two_three,
    doubleVanDerWaerden_two_three]; rfl

/-! ### 6. Theorem 2 (`w*(3, 3) ≥ 414`, `BJP_Nov-AVT.tex:165-177`) -/

private def chunk413_0 : List (Fin 3) :=
  [0, 1, 0, 1, 1, 0, 2, 2, 1, 0, 1, 0, 0, 2, 0, 1, 2, 0, 0, 1, 0, 0, 2, 2, 1, 2, 2, 1, 0, 1,
   0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 1, 1, 2, 0, 1, 1, 2, 1, 1, 2, 0, 2, 2, 1, 0, 1, 1, 2, 1, 2,
   2, 1, 1, 2, 2, 0, 2, 2, 1, 0, 0, 1, 1, 0, 0, 1, 0, 2, 2, 0, 2, 0, 1, 1, 2, 2, 0, 2, 2, 0,
   0, 2, 2, 0, 2, 0, 0, 1, 0, 1, 2, 2, 1, 2]

private def chunk413_1 : List (Fin 3) :=
  [1, 1, 2, 1, 2, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 1, 2, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 0, 2, 2,
   0, 0, 2, 1, 1, 0, 2, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 2, 0, 2, 1, 0, 0, 2, 0, 0, 1,
   1, 2, 1, 0, 2, 0, 1, 1, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1,
   0, 1, 0, 2, 2, 0, 1, 2, 2, 0, 2, 0, 1, 2]

private def chunk413_2 : List (Fin 3) :=
  [2, 1, 1, 2, 1, 0, 0, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 0, 0, 1, 1, 0, 0, 1, 1,
   2, 1, 2, 2, 0, 0, 2, 0, 2, 2, 0, 2, 0, 0, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 2, 2, 0, 0,
   1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 2, 1, 1, 2, 1, 2, 2, 0, 0, 2, 2, 0, 1, 0, 0, 1, 1,
   2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 2, 0, 0, 1]

private def chunk413_3 : List (Fin 3) :=
  [2, 2, 1, 0, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 0, 0, 2, 1, 0, 1, 2, 2, 0, 0, 2, 2, 0, 0, 1, 0,
   0, 1, 1, 0, 0, 2, 2, 1, 2, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0,
   1, 0, 1, 1, 0, 0, 1, 0, 2, 2, 1, 2, 1, 1, 0, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2, 1, 0,
   0, 1, 1, 2, 2, 0, 1, 1, 2, 1, 1]

/-- Explicit `3`-coloring of `[1, 413]` from `BJP_Nov-AVT.tex:170-175` avoiding monochromatic
double `3`-term arithmetic progressions. -/
def coloring413 (n : ℕ) : Fin 3 :=
  if n = 0 then 0
  else if n ≤ 104 then chunk413_0.getD (n - 1) 0
  else if n ≤ 208 then chunk413_1.getD (n - 105) 0
  else if n ≤ 312 then chunk413_2.getD (n - 209) 0
  else chunk413_3.getD (n - 313) 0

private def colorPositionsChunk (offset : ℕ) (cs : List (Fin 3)) (i : Fin 3) : List ℕ :=
  match cs with
  | [] => []
  | c :: cs' =>
    if c == i then offset :: colorPositionsChunk (offset + 1) cs' i
    else colorPositionsChunk (offset + 1) cs' i

private lemma colorPositionsChunk_spec (cs : List (Fin 3)) (i : Fin 3) :
    ∀ offset : ℕ,
      (colorPositionsChunk offset cs i).Pairwise (· < ·) ∧
        (∀ x ∈ colorPositionsChunk offset cs i, offset ≤ x ∧ x < offset + cs.length) ∧
        ∀ x : ℕ, x ∈ colorPositionsChunk offset cs i ↔
          ∃ (k : ℕ) (hk : k < cs.length), x = offset + k ∧ cs[k]'hk = i := by
  induction cs with
  | nil => intro offset; simp [colorPositionsChunk]
  | cons c cs' ih =>
    intro offset
    obtain ⟨hpw, hbounds, hmem⟩ := ih (offset + 1)
    dsimp only [colorPositionsChunk]
    split_ifs with hci
    · have hci' : c = i := beq_iff_eq.mp hci
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ by have := (hbounds y hy).1; omega, hpw⟩,
        fun y hy ↦ ?_, fun y ↦ ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · have := hbounds y hy; simp; omega
      · simp only [List.mem_cons]
        constructor
        · rintro (rfl | hy)
          · exact ⟨0, by simp, by simp, hci'⟩
          · obtain ⟨k, hk, rfl, hck⟩ := (hmem y).mp hy
            exact ⟨k + 1, by simp; omega, by omega, hck⟩
        · rintro ⟨k, hk, rfl, hck⟩
          rcases k with _ | k
          · left; omega
          · right; exact (hmem (offset + (k + 1))).mpr ⟨k, by simp at hk; omega, by omega, hck⟩
    · have hci' : c ≠ i := fun heq ↦ hci (beq_iff_eq.mpr heq)
      refine ⟨hpw, fun y hy ↦ by have := hbounds y hy; simp; omega, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
      · obtain ⟨k, hk, rfl, hck⟩ := (hmem y).mp hy
        exact ⟨k + 1, by simp; omega, by omega, hck⟩
      · rintro ⟨k, hk, rfl, hck⟩
        rcases k with _ | k
        · exact absurd hck hci'
        · exact (hmem (offset + (k + 1))).mpr ⟨k, by simp at hk; omega, by omega, hck⟩

private def colorPositions413 (i : Fin 3) : List ℕ :=
  colorPositionsChunk 1 chunk413_0 i ++ colorPositionsChunk 105 chunk413_1 i ++
    colorPositionsChunk 209 chunk413_2 i ++ colorPositionsChunk 313 chunk413_3 i

private lemma colorPositions413_pairwise (i : Fin 3) :
    (colorPositions413 i).Pairwise (· < ·) := by
  have len0 : chunk413_0.length = 104 := by decide
  have len1 : chunk413_1.length = 104 := by decide
  have len2 : chunk413_2.length = 104 := by decide
  obtain ⟨p0, b0, _⟩ := colorPositionsChunk_spec chunk413_0 i 1
  obtain ⟨p1, b1, _⟩ := colorPositionsChunk_spec chunk413_1 i 105
  obtain ⟨p2, b2, _⟩ := colorPositionsChunk_spec chunk413_2 i 209
  obtain ⟨p3, b3, _⟩ := colorPositionsChunk_spec chunk413_3 i 313
  rw [len0] at b0; rw [len1] at b1; rw [len2] at b2
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr
    ⟨p0, p1, fun a ha b hb ↦ by have := b0 a ha; have := b1 b hb; omega⟩, p2, ?_⟩, p3, ?_⟩
  · intro a ha b hb; have := b2 b hb
    rcases List.mem_append.mp ha with ha | ha <;> [have := b0 a ha; have := b1 a ha] <;> omega
  · intro a ha b hb; have := b3 b hb
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha <;> [have := b0 a ha; have := b1 a ha] <;> omega
    · have := b2 a ha; omega

private lemma colorPositions413_mem_iff (i : Fin 3) (x : ℕ) :
    x ∈ colorPositions413 i ↔ 1 ≤ x ∧ x ≤ 413 ∧ coloring413 x = i := by
  have len0 : chunk413_0.length = 104 := by decide
  have len1 : chunk413_1.length = 104 := by decide
  have len2 : chunk413_2.length = 104 := by decide
  have len3 : chunk413_3.length = 101 := by decide
  obtain ⟨_, _, m0⟩ := colorPositionsChunk_spec chunk413_0 i 1
  obtain ⟨_, _, m1⟩ := colorPositionsChunk_spec chunk413_1 i 105
  obtain ⟨_, _, m2⟩ := colorPositionsChunk_spec chunk413_2 i 209
  obtain ⟨_, _, m3⟩ := colorPositionsChunk_spec chunk413_3 i 313
  simp only [colorPositions413, List.mem_append]
  constructor
  · rintro (((hx | hx) | hx) | hx)
    · obtain ⟨k, hk, rfl, hck⟩ := (m0 x).mp hx
      refine ⟨by omega, by omega, ?_⟩
      dsimp only [coloring413]; split_ifs <;> try omega
      rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk, hck]
    · obtain ⟨k, hk, rfl, hck⟩ := (m1 x).mp hx
      refine ⟨by omega, by omega, ?_⟩
      dsimp only [coloring413]; split_ifs <;> try omega
      rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk, hck]
    · obtain ⟨k, hk, rfl, hck⟩ := (m2 x).mp hx
      refine ⟨by omega, by omega, ?_⟩
      dsimp only [coloring413]; split_ifs <;> try omega
      rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk, hck]
    · obtain ⟨k, hk, rfl, hck⟩ := (m3 x).mp hx
      refine ⟨by omega, by omega, ?_⟩
      dsimp only [coloring413]; split_ifs <;> try omega
      rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk, hck]
  · rintro ⟨hx1, hx413, hcol⟩
    dsimp only [coloring413] at hcol
    split_ifs at hcol with h0 h1 h2 h3
    · omega
    · left; left; left; refine (m0 x).mpr ⟨x - 1, by omega, by omega, ?_⟩
      rwa [List.getD_eq_getElem _ _ (by omega)] at hcol
    · left; left; right; refine (m1 x).mpr ⟨x - 105, by omega, by omega, ?_⟩
      rwa [List.getD_eq_getElem _ _ (by omega)] at hcol
    · left; right; refine (m2 x).mpr ⟨x - 209, by omega, by omega, ?_⟩
      rwa [List.getD_eq_getElem _ _ (by omega)] at hcol
    · right; refine (m3 x).mpr ⟨x - 313, by omega, by omega, ?_⟩
      rwa [List.getD_eq_getElem _ _ (by omega)] at hcol

private lemma colorPositions413_avoid (i : Fin 3) :
    hasDoubleThreeAPFast (colorPositions413 i) = false := by
  fin_cases i <;> decide

/-- `coloring413` contains no monochromatic double `3`-term arithmetic progression on `[1, 413]`
(`BJP_Nov-AVT.tex:168-176`). -/
theorem not_hasMonoDoubleArithProg_three_three_413 :
    ¬ HasMonoDoubleArithProg 3 3 413 coloring413 := by
  rw [hasMonoDoubleArithProg_iff]
  rintro ⟨i, hi⟩
  exact not_finsetHasDoubleThreeAP_of_fast (colorPositions413_pairwise i)
    (fun x hx ↦ (colorPositions413_mem_iff i x).mp hx)
    (fun x hx hcol ↦ (colorPositions413_mem_iff i x).mpr
      ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2, hcol⟩)
    (colorPositions413_avoid i) hi

/-- `413` is not double-AP Ramsey for `(3, 3)` (`BJP_Nov-AVT.tex:165-177`). -/
theorem not_isDoubleAPRamsey_three_three_413 : ¬ IsDoubleAPRamsey 3 3 413 := fun h ↦
  not_hasMonoDoubleArithProg_three_three_413 ((isDoubleAPRamsey_iff.mp h).2 coloring413)

/-- **Theorem 2 (`ℕ∞` form, `BJP_Nov-AVT.tex:165`)**: `w*(3, 3) ≥ 414`. -/
theorem doubleVanDerWaerdenENat_three_three_ge :
    (414 : ℕ∞) ≤ doubleVanDerWaerdenENat 3 3 :=
  add_one_le_doubleVanDerWaerdenENat_of_not_ramsey not_isDoubleAPRamsey_three_three_413

/-- **Theorem 2 (`ℕ` form, `BJP_Nov-AVT.tex:165`)**: whenever `w*(3, 3)` exists,
`414 ≤ w*(3, 3)`. -/
theorem doubleVanDerWaerden_three_three_ge (hex : DoubleVanDerWaerdenExists 3 3) :
    414 ≤ doubleVanDerWaerden 3 3 := by
  have h := doubleVanDerWaerdenENat_three_three_ge
  rw [doubleVanDerWaerdenENat_eq_coe hex] at h
  exact Nat.cast_le.mp h

/-! ### 7. Gap-Bounded Structural Bridges and Exact Bounds (`BJP_Nov-AVT.tex:210, 303-304`) -/

private lemma hasBoundedGaps_17_of_avoid_three {N : ℕ} {c : ℕ → Fin 3}
    (hno : ¬ HasMonoDoubleArithProg 3 3 N c) (i : Fin 3) :
    (colorClassIcc N c i).HasBoundedGaps 17 := by
  rw [Finset.hasBoundedGaps_iff]
  intro x hx y hy _ hcons
  by_contra hgap
  simp only [mem_colorClassIcc] at hx hy
  have hMRam := (isDoubleAPRamsey_iff.mp isDoubleAPRamsey_two_three_17).2
  obtain ⟨j3, _, hj⟩ := exists_mono_on_avoiding_translate x (by omega) hMRam i
    fun t ht1 ht17 heq ↦
      hcons (x + t) (mem_colorClassIcc.mpr ⟨⟨by omega, by omega⟩, heq⟩) ⟨by omega, by omega⟩
  have himg_eq : (colorClassIcc 17 (fun t ↦ c (x + t)) j3).image (x + ·) =
      (colorClassIcc N c j3).filter (fun z ↦ x + 1 ≤ z ∧ z ≤ x + 17) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, mem_colorClassIcc]
    constructor
    · rintro ⟨t, ⟨⟨ht1, ht17⟩, hct⟩, rfl⟩
      exact ⟨⟨⟨by omega, by omega⟩, hct⟩, by omega, by omega⟩
    · rintro ⟨⟨_, hcz⟩, hx1, hx17⟩
      exact ⟨z - x, ⟨⟨by omega, by omega⟩, by rwa [show x + (z - x) = z by omega]⟩, by omega⟩
  have hsub_int :
      (((colorClassIcc 17 (fun t ↦ c (x + t)) j3).image (x + ·) : Finset ℕ) : Set ℕ).IsIntervalOf
        (colorClassIcc N c j3 : Set ℕ) := by
    rw [himg_eq, Set.isIntervalOf_iff]
    refine ⟨fun z hz ↦ (Finset.mem_filter.mp hz).1, fun a ha b hb z hz _ _ ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb ⊢
    exact ⟨hz, by omega, by omega⟩
  rw [← setHasDoubleArithProg_coe_finset_iff, ← setHasDoubleArithProg_image_add_left_iff 3 _ x,
    show ((x + ·) '' (colorClassIcc 17 (fun t ↦ c (x + t)) j3 : Set ℕ)) =
      (((colorClassIcc 17 (fun t ↦ c (x + t)) j3).image (x + ·) : Finset ℕ) : Set ℕ)
      by ext; simp] at hj
  exact hno (hasMonoDoubleArithProg_iff.mpr
    ⟨j3, setHasDoubleArithProg_coe_finset_iff.mp (hj.of_isIntervalOf hsub_int)⟩)

/-- **Gap-17 equivalence** (`BJP_Nov-AVT.tex:210`): `[1, N]` is `(3, 3)` double-AP Ramsey if and
only if it is gap-17 bounded `(3, 3)` double-AP Ramsey. -/
theorem isDoubleAPRamsey_three_three_iff_gap_seventeen {N : ℕ} :
    IsDoubleAPRamsey 3 3 N ↔ IsGapDoubleAPRamsey 3 3 N (fun _ ↦ 17) := by
  rw [isDoubleAPRamsey_iff, isGapDoubleAPRamsey_iff]
  exact ⟨fun ⟨hN1, hall⟩ ↦ ⟨hN1, fun c _ ↦ hall c⟩, fun ⟨hN1, hgap_all⟩ ↦ ⟨hN1, fun c ↦ by
    by_contra hno
    exact hno (hgap_all c (isGapBoundedColoring_iff.mpr (hasBoundedGaps_17_of_avoid_three hno)))⟩⟩

/-- Existence of `w*(3, 3)` is equivalent to existence of `w*(3, 3; 17)`. -/
theorem doubleVanDerWaerdenExists_three_three_iff :
    DoubleVanDerWaerdenExists 3 3 ↔ GapDoubleVanDerWaerdenExists 3 3 (fun _ ↦ 17) := by
  simp only [doubleVanDerWaerdenExists_iff, gapDoubleVanDerWaerdenExists_iff,
    isDoubleAPRamsey_three_three_iff_gap_seventeen]

/-- In `ℕ∞`, `w*(3, 3) = w*(3, 3; 17)` (`BJP_Nov-AVT.tex:210`). -/
theorem doubleVanDerWaerdenENat_three_three_eq_uniformGap_seventeen :
    doubleVanDerWaerdenENat 3 3 = uniformGapDoubleVanDerWaerdenENat 17 := by
  rw [doubleVanDerWaerdenENat_def, uniformGapDoubleVanDerWaerdenENat_def,
    gapDoubleVanDerWaerdenENat_def]
  congr 1; ext n
  simp only [Set.mem_ofPred_eq, isDoubleAPRamsey_three_three_iff_gap_seventeen]

/-- Monotonicity of `w*(k; a₁, ..., aᵣ)` in the per-color gap bounds `a ≤ b`: relaxing the gap
constraints can only increase or preserve the Ramsey threshold. -/
theorem gapDoubleVanDerWaerdenENat_mono_gaps {r k : ℕ} {a b : Fin r → ℕ}
    (hab : ∀ i : Fin r, a i ≤ b i) :
    gapDoubleVanDerWaerdenENat r k a ≤ gapDoubleVanDerWaerdenENat r k b := by
  rw [gapDoubleVanDerWaerdenENat_def, gapDoubleVanDerWaerdenENat_def]
  refine le_sInf ?_
  rintro _ ⟨N, hNb, rfl⟩
  obtain ⟨hN1, hNb⟩ := isGapDoubleAPRamsey_iff.mp hNb
  exact sInf_le ⟨N, isGapDoubleAPRamsey_iff.mpr ⟨hN1, fun c hc ↦
    hNb c (isGapBoundedColoring_iff.mpr fun i ↦
      (isGapBoundedColoring_iff.mp hc i).mono (hab i))⟩, rfl⟩

/-- Any gap-bounded double van der Waerden number is bounded above by the unconstrained
double van der Waerden number: `w*(k; a₁, ..., aᵣ) ≤ w*(r, k)` in `ℕ∞`. -/
theorem gapDoubleVanDerWaerdenENat_le_doubleVanDerWaerdenENat {r k : ℕ} (a : Fin r → ℕ) :
    gapDoubleVanDerWaerdenENat r k a ≤ doubleVanDerWaerdenENat r k := by
  rw [gapDoubleVanDerWaerdenENat_def, doubleVanDerWaerdenENat_def]
  refine le_sInf ?_
  rintro _ ⟨N, hN, rfl⟩
  obtain ⟨hN1, hN2⟩ := isDoubleAPRamsey_iff.mp hN
  exact sInf_le ⟨N, isGapDoubleAPRamsey_iff.mpr ⟨hN1, fun c _ ↦ hN2 c⟩, rfl⟩

private lemma hasBoundedGaps_of_sort_list {r N d : ℕ} {c : ℕ → Fin r} {i : Fin r}
    {xs : List ℕ} (hstrict : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ c x = i)
    (hcov : ∀ x ∈ Finset.Icc 1 N, c x = i → x ∈ xs)
    (hgap : ∀ p : Fin (xs.length - 1), xs[p.1 + 1]'(by omega) - xs[p.1]'(by omega) ≤ d) :
    (colorClassIcc N c i).HasBoundedGaps d := by
  rw [Finset.hasBoundedGaps_iff_orderEmbOfFin]
  have hsort := colorClassIcc_sort_eq_of_list hstrict hmem hcov
  have hlen : xs.length = (colorClassIcc N c i).card := by rw [← hsort, Finset.length_sort]
  intro p
  have hp : p.1 < xs.length - 1 := by omega
  have he1 : (colorClassIcc N c i).orderEmbOfFin rfl ⟨p.1, by omega⟩ = xs[p.1]'(by omega) := by
    rw [Finset.orderEmbOfFin_apply, Fin.getElem_fin]; congr 1
  have he2 : (colorClassIcc N c i).orderEmbOfFin rfl ⟨p.1 + 1, by omega⟩ =
      xs[p.1 + 1]'(by omega) := by
    rw [Finset.orderEmbOfFin_apply, Fin.getElem_fin]; congr 1
  rw [he1, he2]; exact hgap ⟨p.1, hp⟩

/-- Table 3 (`BJP_Nov-AVT.tex:304`): `w*(3; 3, 3) = 17`. -/
theorem gapDoubleVanDerWaerden_two_three_three :
    gapDoubleVanDerWaerden 2 3 ![3, 3] = 17 := by
  refine (gapDoubleVanDerWaerden_eq_iff ?_ fun M _ hMRam ↦ ?_).2
  · exact isGapDoubleAPRamsey_iff.mpr
      ⟨by omega, fun c _ ↦ (isDoubleAPRamsey_iff.mp isDoubleAPRamsey_two_three_17).2 c⟩
  · obtain ⟨_, hall⟩ := isGapDoubleAPRamsey_iff.mp hMRam
    have hgap16 : IsGapBoundedColoring 2 16 ![3, 3] coloring16 := by
      rw [isGapBoundedColoring_iff]; intro i; fin_cases i
      · exact hasBoundedGaps_of_sort_list (xs := [1, 2, 4, 7, 9, 10, 12, 15])
          (by decide) (by decide) (by decide) (by decide)
      · exact hasBoundedGaps_of_sort_list (xs := [3, 5, 6, 8, 11, 13, 14, 16])
          (by decide) (by decide) (by decide) (by decide)
    exact not_hasMonoDoubleArithProg_two_three_16
      ((hall coloring16 (hgap16.mono_prefix (by omega))).mono_length (by omega))

private lemma take_one_drop_eq :
    ∀ {xs : List ℕ} {k : ℕ} (hk : k < xs.length), (xs.drop k).take 1 = [xs[k]'hk]
  | _ :: _, 0, _ => rfl
  | _ :: tl, _ + 1, hk => take_one_drop_eq (xs := tl) (by simp only [List.length_cons] at hk; omega)

private lemma take_two_drop_eq :
    ∀ {xs : List ℕ} {k : ℕ} (hk : k + 1 < xs.length),
      (xs.drop k).take 2 = [xs[k]'(by omega), xs[k + 1]'hk]
  | _ :: _ :: _, 0, _ => rfl
  | _ :: tl, _ + 1, hk => take_two_drop_eq (xs := tl) (by simp only [List.length_cons] at hk; omega)

private lemma hasAdditiveSquare_adjacent_eq {xs : List ℕ} (k : ℕ)
    (hk : k + 1 < xs.length) (heq : xs[k]'(by omega) = xs[k + 1]'hk) :
    List.HasAdditiveSquareFactor xs := by
  rw [List.hasAdditiveSquareFactor_iff_exists_slice]
  refine ⟨k, 1, by omega, by omega, ?_⟩
  rw [take_one_drop_eq (by omega), take_one_drop_eq hk]; simp [heq]

private lemma hasAdditiveSquare_two_two_eq {xs : List ℕ} (hlen : 4 ≤ xs.length)
    (h0 : xs[0]'(by omega) = xs[2]'(by omega)) (h1 : xs[1]'(by omega) = xs[3]'(by omega)) :
    List.HasAdditiveSquareFactor xs := by
  rw [List.hasAdditiveSquareFactor_iff_exists_slice]
  refine ⟨0, 2, by omega, by omega, ?_⟩
  have ht0 : (xs.drop 0).take 2 = [xs[0]'(by omega), xs[1]'(by omega)] := by
    simpa using take_two_drop_eq (xs := xs) (k := 0) (by omega)
  have ht2 : (xs.drop (0 + 2)).take 2 = [xs[2]'(by omega), xs[3]'(by omega)] := by
    simpa using take_two_drop_eq (xs := xs) (k := 2) (by omega)
  rw [ht0, ht2]; simp [h0, h1]

private lemma not_mem_strict_between {H : Finset ℕ} {q₀ q₁ : ℕ}
    (h0 : q₀ < (H.sort (· ≤ ·)).length) (h1 : q₁ < (H.sort (· ≤ ·)).length)
    (hconsec : q₁ = q₀ + 1) {z : ℕ}
    (hz0 : (H.sort (· ≤ ·))[q₀]'h0 < z) (hz1 : z < (H.sort (· ≤ ·))[q₁]'h1) : z ∉ H := by
  intro hmem
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ((H.mem_sort (· ≤ ·)).mpr hmem)
  have hstrict := finset_sort_strict_pairwise H
  have hq0 : q₀ < q := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
    · omega
    · have := List.pairwise_iff_getElem.mp hstrict q q₀ hq h0 hlt; omega
  have hq1 : q < q₁ := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
    · omega
    · have := List.pairwise_iff_getElem.mp hstrict q₁ q h1 hq hlt; omega
  omega

private lemma card_colorClassIcc_le_three_of_gap_two {c : ℕ → Fin 2}
    (hc : ∀ i : Fin 2, (colorClassIcc 7 c i).HasBoundedGaps 2)
    (hno : ¬ HasMonoDoubleArithProg 2 3 7 c) (i : Fin 2) :
    (colorClassIcc 7 c i).card ≤ 3 := by
  by_contra hgt
  have hstrict : ((colorClassIcc 7 c i).sort (· ≤ ·)).Pairwise (· < ·) :=
    finset_sort_strict_pairwise _
  have hlen_xs : ((colorClassIcc 7 c i).sort (· ≤ ·)).length = (colorClassIcc 7 c i).card :=
    Finset.length_sort _
  have hlen_diffs : 3 ≤ (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·))).length := by
    rw [length_listDiffs, hlen_xs]; omega
  have hdiffs_mem : ∀ p (hp : p < (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·))).length),
      (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[p]'hp = 1 ∨
        (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[p]'hp = 2 :=
    fun p hp ↦ by have hb := listDiffs_mem_bound (hc i) hp; omega
  have hno_sq : ¬ List.HasAdditiveSquareFactor
      (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·))) := fun hsq ↦ by
    rw [hasAdditiveSquareFactor_listDiffs_iff hstrict, listHasDoubleThreeAP_iff,
      ← finsetHasDoubleArithProg_iff_sort] at hsq
    exact hno (hasMonoDoubleArithProg_iff.mpr ⟨i, hsq⟩)
  have h121_or_212 :
      ((listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[0]'(by omega) = 1 ∧
        (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[1]'(by omega) = 2 ∧
        (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[2]'(by omega) = 1) ∨
      ((listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[0]'(by omega) = 2 ∧
        (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[1]'(by omega) = 1 ∧
        (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[2]'(by omega) = 2) := by
    rcases hdiffs_mem 0 (by omega) with h0 | h0 <;>
      rcases hdiffs_mem 1 (by omega) with h1 | h1 <;>
      rcases hdiffs_mem 2 (by omega) with h2 | h2
    · exact absurd (hasAdditiveSquare_adjacent_eq 0 (by omega) (by rw [h0, h1])) hno_sq
    · exact absurd (hasAdditiveSquare_adjacent_eq 0 (by omega) (by rw [h0, h1])) hno_sq
    · exact Or.inl ⟨h0, h1, h2⟩
    · exact absurd (hasAdditiveSquare_adjacent_eq 1 (by omega) (by rw [h1, h2])) hno_sq
    · exact absurd (hasAdditiveSquare_adjacent_eq 1 (by omega) (by rw [h1, h2])) hno_sq
    · exact Or.inr ⟨h0, h1, h2⟩
    · exact absurd (hasAdditiveSquare_adjacent_eq 0 (by omega) (by rw [h0, h1])) hno_sq
    · exact absurd (hasAdditiveSquare_adjacent_eq 0 (by omega) (by rw [h0, h1])) hno_sq
  have hxs_mem : ∀ q (hq : q < ((colorClassIcc 7 c i).sort (· ≤ ·)).length),
      ((colorClassIcc 7 c i).sort (· ≤ ·))[q]'hq ∈ colorClassIcc 7 c i := fun q _ ↦
    ((colorClassIcc 7 c i).mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hxs0_mem := (mem_colorClassIcc.mp (hxs_mem 0 (by omega))).1
  have hxs3_mem := (mem_colorClassIcc.mp (hxs_mem 3 (by omega))).1
  have hstep_diff : ∀ q (hq : q + 1 < ((colorClassIcc 7 c i).sort (· ≤ ·)).length),
      ((colorClassIcc 7 c i).sort (· ≤ ·))[q + 1]'hq =
        ((colorClassIcc 7 c i).sort (· ≤ ·))[q]'(by omega) +
        (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[q]'(by rw [length_listDiffs]; omega) :=
    fun q hq ↦ by
      rw [getElem_listDiffs]
      have := List.pairwise_iff_getElem.mp hstrict q (q + 1) (by omega) hq (by omega); omega
  have he01 : ((colorClassIcc 7 c i).sort (· ≤ ·))[1]'(by omega) =
      ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) +
      (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[0]'(by omega) := by
    simpa using hstep_diff 0 (by omega)
  have he12 : ((colorClassIcc 7 c i).sort (· ≤ ·))[2]'(by omega) =
      ((colorClassIcc 7 c i).sort (· ≤ ·))[1]'(by omega) +
      (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[1]'(by omega) := by
    simpa using hstep_diff 1 (by omega)
  have he23 : ((colorClassIcc 7 c i).sort (· ≤ ·))[3]'(by omega) =
      ((colorClassIcc 7 c i).sort (· ≤ ·))[2]'(by omega) +
      (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·)))[2]'(by omega) := by
    simpa using hstep_diff 2 (by omega)
  obtain ⟨j, hj_ne⟩ : ∃ j : Fin 2, j ≠ i := ⟨1 - i, by fin_cases i <;> decide⟩
  have mem_j_of_not : ∀ z, 1 ≤ z → z ≤ 7 → z ∉ colorClassIcc 7 c i → z ∈ colorClassIcc 7 c j :=
    fun z h1 h7 hn ↦ mem_colorClassIcc.mpr ⟨⟨h1, h7⟩, fin_two_eq_of_ne
      (fun hci ↦ hn (mem_colorClassIcc.mpr ⟨⟨h1, h7⟩, hci⟩)) hj_ne⟩
  rcases h121_or_212 with ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩
  · have hx1 : ((colorClassIcc 7 c i).sort (· ≤ ·))[1]'(by omega) =
        ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 1 := by omega
    have hx2 : ((colorClassIcc 7 c i).sort (· ≤ ·))[2]'(by omega) =
        ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 3 := by omega
    have hx3 : ((colorClassIcc 7 c i).sort (· ≤ ·))[3]'(by omega) =
        ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 4 := by omega
    have ha2_not : ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 2 ∉
        colorClassIcc 7 c i :=
      not_mem_strict_between (H := colorClassIcc 7 c i) (q₀ := 1) (q₁ := 2)
        (by omega) (by omega) rfl (by rw [hx1]; omega) (by rw [hx2]; omega)
    set a := ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega)
    have ha2_j := mem_j_of_not (a + 2) (by omega) (by omega) ha2_not
    have ha3_i : c (a + 3) = i := (mem_colorClassIcc.mp (hx2 ▸ hxs_mem 2 (by omega))).2
    have ha4_i : c (a + 4) = i := (mem_colorClassIcc.mp (hx3 ▸ hxs_mem 3 (by omega))).2
    by_cases ha5_le : a + 5 ≤ 7
    · have ha5_not : a + 5 ∉ colorClassIcc 7 c i := fun hmem ↦ by
        by_cases hcard5 : 5 ≤ (colorClassIcc 7 c i).card
        · have hlen4 : 4 ≤ (listDiffs ((colorClassIcc 7 c i).sort (· ≤ ·))).length := by
            rw [length_listDiffs, hlen_xs]; omega
          rcases hdiffs_mem 3 (by omega) with h3 | h3
          · exact hno_sq (hasAdditiveSquare_adjacent_eq 2 (by omega) (by rw [d2, h3]))
          · exact hno_sq (hasAdditiveSquare_two_two_eq hlen4 (by rw [d0, d2]) (by rw [d1, h3]))
        · obtain ⟨q, hq, hq_eq⟩ :=
            List.mem_iff_getElem.mp (((colorClassIcc 7 c i).mem_sort (· ≤ ·)).mpr hmem)
          rcases eq_or_lt_of_le (show q ≤ 3 by omega) with rfl | hlt3
          · omega
          · have := List.pairwise_iff_getElem.mp hstrict q 3 hq (by omega) hlt3; omega
      have hle2 := Finset.hasBoundedGaps_iff.mp (hc j) (a + 2) ha2_j (a + 5)
        (mem_j_of_not (a + 5) (by omega) ha5_le ha5_not) (by omega)
        fun z hz ⟨_, _⟩ ↦ hj_ne ((mem_colorClassIcc.mp hz).2.symm.trans (by
          rcases show z = a + 3 ∨ z = a + 4 by omega with rfl | rfl <;> assumption))
      omega
    · have ha_eq3 : a = 3 := by omega
      have h2_not : 2 ∉ colorClassIcc 7 c i := fun hmem ↦ by
        obtain ⟨q, hq, hq_eq⟩ :=
          List.mem_iff_getElem.mp (((colorClassIcc 7 c i).mem_sort (· ≤ ·)).mpr hmem)
        rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq0
        · omega
        · have := List.pairwise_iff_getElem.mp hstrict 0 q (by omega) hq hq0; omega
      have ha0_i : c 3 = i := by
        have h0 := hxs_mem 0 (by omega)
        change a ∈ colorClassIcc 7 c i at h0
        rw [ha_eq3] at h0; exact (mem_colorClassIcc.mp h0).2
      have ha1_i : c 4 = i := by
        have h1 := hxs_mem 1 (by omega)
        rw [hx1, ha_eq3] at h1; exact (mem_colorClassIcc.mp h1).2
      have hle2 := Finset.hasBoundedGaps_iff.mp (hc j) 2
        (mem_j_of_not 2 (by omega) (by omega) h2_not) 5 (by simpa [ha_eq3] using ha2_j) (by omega)
        fun z hz ⟨_, _⟩ ↦ hj_ne ((mem_colorClassIcc.mp hz).2.symm.trans (by
          rcases show z = 3 ∨ z = 4 by omega with rfl | rfl <;> assumption))
      omega
  · have hx1 : ((colorClassIcc 7 c i).sort (· ≤ ·))[1]'(by omega) =
        ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 2 := by omega
    have hx2 : ((colorClassIcc 7 c i).sort (· ≤ ·))[2]'(by omega) =
        ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 3 := by omega
    have hx3 : ((colorClassIcc 7 c i).sort (· ≤ ·))[3]'(by omega) =
        ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 5 := by omega
    have ha1_not : ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 1 ∉
        colorClassIcc 7 c i :=
      not_mem_strict_between (H := colorClassIcc 7 c i) (q₀ := 0) (q₁ := 1)
        (by omega) (by omega) rfl (by omega) (by rw [hx1]; omega)
    have ha4_not : ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega) + 4 ∉
        colorClassIcc 7 c i :=
      not_mem_strict_between (H := colorClassIcc 7 c i) (q₀ := 2) (q₁ := 3)
        (by omega) (by omega) rfl (by rw [hx2]; omega) (by rw [hx3]; omega)
    set a := ((colorClassIcc 7 c i).sort (· ≤ ·))[0]'(by omega)
    have ha1_j := mem_j_of_not (a + 1) (by omega) (by omega) ha1_not
    have ha4_j := mem_j_of_not (a + 4) (by omega) (by omega) ha4_not
    have ha2_i : c (a + 2) = i := (mem_colorClassIcc.mp (hx1 ▸ hxs_mem 1 (by omega))).2
    have ha3_i : c (a + 3) = i := (mem_colorClassIcc.mp (hx2 ▸ hxs_mem 2 (by omega))).2
    have hle2 := Finset.hasBoundedGaps_iff.mp (hc j) (a + 1) ha1_j (a + 4) ha4_j (by omega)
      fun z hz ⟨_, _⟩ ↦ hj_ne ((mem_colorClassIcc.mp hz).2.symm.trans (by
        rcases show z = a + 2 ∨ z = a + 3 by omega with rfl | rfl <;> assumption))
    omega

/-- Table 3 (`BJP_Nov-AVT.tex:303`): `w*(3; 2, 2) = 7`. -/
theorem gapDoubleVanDerWaerden_two_three_two_two :
    gapDoubleVanDerWaerden 2 3 ![2, 2] = 7 := by
  refine (gapDoubleVanDerWaerden_eq_iff ?_ fun M _ hMRam ↦ ?_).2
  · refine isGapDoubleAPRamsey_iff.mpr ⟨by omega, fun c hc ↦ ?_⟩
    have hc2 : ∀ i : Fin 2, (colorClassIcc 7 c i).HasBoundedGaps 2 := fun i ↦ by
      have hci := isGapBoundedColoring_iff.mp hc i; fin_cases i <;> exact hci
    by_contra hno
    have h0 := card_colorClassIcc_le_three_of_gap_two hc2 hno 0
    have h1 := card_colorClassIcc_le_three_of_gap_two hc2 hno 1
    have hcard : (Finset.Icc 1 7).card ≤
        (colorClassIcc 7 c 0).card + (colorClassIcc 7 c 1).card :=
      le_trans (Finset.card_le_card (mem_union_colorClassIcc_fin2 c)) (Finset.card_union_le _ _)
    simp at hcard; omega
  · obtain ⟨_, hall⟩ := isGapDoubleAPRamsey_iff.mp hMRam
    let c6 : ℕ → Fin 2 := fun n ↦ ([0, 0, 1, 0, 1, 1] : List (Fin 2)).getD (n - 1) 0
    have hgap6 : IsGapBoundedColoring 2 6 ![2, 2] c6 := by
      rw [isGapBoundedColoring_iff]; intro i; fin_cases i
      · exact hasBoundedGaps_of_sort_list (xs := [1, 2, 4])
          (by decide) (by decide) (by decide) (by decide)
      · exact hasBoundedGaps_of_sort_list (xs := [3, 5, 6])
          (by decide) (by decide) (by decide) (by decide)
    have hno6 : ¬ HasMonoDoubleArithProg 2 3 6 c6 := by
      rw [hasMonoDoubleArithProg_iff]; rintro ⟨i, hi⟩; fin_cases i
      · exact not_finsetHasDoubleThreeAP_of_fast (xs := [1, 2, 4])
          (by decide) (by decide) (by decide) (by decide) hi
      · exact not_finsetHasDoubleThreeAP_of_fast (xs := [3, 5, 6])
          (by decide) (by decide) (by decide) (by decide) hi
    exact hno6 ((hall c6 (hgap6.mono_prefix (by omega))).mono_length (by omega))

end Papers.arxiv_1304_1829
