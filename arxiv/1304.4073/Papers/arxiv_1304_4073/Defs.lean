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

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Approximation for Scheduling Problems: Core Definitions

Core definitions and basic API for Long Wan, *"Simultaneous approximation for scheduling
problems"* (`arXiv:1304.4073`), covering:

* Non-increasing coordinate sorting (`sortDescVec`) and weak prefix-sum majorization
  (`prefixSumLe`, corresponding to `⪯_s` via `TauCeti.prefixSum`).
* Strong and weak simultaneous approximation ratios (`coordRatio`, `prefixRatio`,
  `bestCoordRatio`, `bestPrefixRatio`, `SAR`, `WAR`) in `ℝ≥0∞`.
* Scheduling instances on identical (`Pm`), related (`Qm`), and unrelated (`Rm`) machines.
* Non-preemptive (`NP`), genuine interval-based preemptive (`PP`), and fractional (`FP`)
  schedule types and load-vector sets.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### Non-increasing sorting and prefix-sum dominance (`⪯_s`) -/

/-- The vector `X : Fin m → ℝ` sorted in non-increasing order (`\overleftarrow{X}`). -/
noncomputable def sortDescVec {m : ℕ} (X : Fin m → ℝ) : Fin m → ℝ :=
  X ∘ Tuple.sortDesc X

/-- Entrywise evaluation of `sortDescVec`. -/
theorem sortDescVec_apply {m : ℕ} (X : Fin m → ℝ) (i : Fin m) :
    sortDescVec X i = X (Tuple.sortDesc X i) := by
  rfl

/-- `sortDescVec X` is antitone (non-increasing). -/
theorem antitone_sortDescVec {m : ℕ} (X : Fin m → ℝ) : Antitone (sortDescVec X) :=
  Tuple.antitone_sortDesc X

/-- Sorting an already antitone vector leaves it unchanged. -/
theorem sortDescVec_eq_self_of_antitone {m : ℕ} {X : Fin m → ℝ} (hX : Antitone X) :
    sortDescVec X = X := by
  have h1 : Antitone (X ∘ Tuple.sortDesc X) := Tuple.antitone_sortDesc X
  have h2 : Antitone (X ∘ Equiv.refl (Fin m)) := hX
  exact Tuple.unique_antitone h1 h2

/-- Permuting the coordinates of `X` does not change `sortDescVec X`. -/
theorem sortDescVec_comp_perm {m : ℕ} (X : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    sortDescVec (X ∘ σ) = sortDescVec X :=
  Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

/-- If `X` is coordinatewise nonnegative, so is `sortDescVec X`. -/
theorem sortDescVec_nonneg {m : ℕ} {X : Fin m → ℝ} (hX : ∀ i, 0 ≤ X i) (i : Fin m) :
    0 ≤ sortDescVec X i :=
  hX (Tuple.sortDesc X i)

/-- The zero vector sorts to itself. -/
@[simp]
theorem sortDescVec_zero {m : ℕ} : sortDescVec (0 : Fin m → ℝ) = 0 :=
  sortDescVec_eq_self_of_antitone (fun _ _ _ ↦ le_rfl)

/-- Scaling by a nonnegative scalar commutes with non-increasing sorting. -/
theorem sortDescVec_smul {m : ℕ} {a : ℝ} (ha : 0 ≤ a) (X : Fin m → ℝ) :
    sortDescVec (a • X) = a • sortDescVec X := by
  have h1 : Antitone ((a • X) ∘ Tuple.sortDesc (a • X)) := Tuple.antitone_sortDesc (a • X)
  have h2 : Antitone ((a • X) ∘ Tuple.sortDesc X) := fun _ _ hij ↦
    mul_le_mul_of_nonneg_left (Tuple.antitone_sortDesc X hij) ha
  exact Tuple.unique_antitone h1 h2

/-- Sorting preserves the total sum of coordinates. -/
theorem sum_sortDescVec {m : ℕ} (X : Fin m → ℝ) :
    ∑ i : Fin m, sortDescVec X i = ∑ i : Fin m, X i :=
  Equiv.sum_comp (Tuple.sortDesc X) X

/-- Cardinality of `{i : Fin m | i.val < k}` when `k ≤ m`. -/
theorem card_filter_val_lt {m k : ℕ} (hk : k ≤ m) :
    (univ.filter fun i : Fin m ↦ i.val < k).card = k := by
  have hEq : (univ.filter fun i : Fin m ↦ i.val < k) =
      (Finset.range k).attach.image
        (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
    constructor
    · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
    · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
  rw [hEq, card_image_of_injective]
  · simp
  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)

/-- Cardinality of `{i : Fin m | a ≤ i.val ∧ i.val < b}` when `b ≤ m`. -/
theorem card_filter_val_Ico {m a b : ℕ} (hb : b ≤ m) :
    (univ.filter fun i : Fin m ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  have hEq : (univ.filter fun i : Fin m ↦ a ≤ i.val ∧ i.val < b) =
      (Finset.Ico a b).attach.image
        (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_Ico.mp y.2).2 hb⟩) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
    constructor
    · intro hi; exact ⟨⟨i.val, Finset.mem_Ico.mpr hi⟩, rfl⟩
    · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_Ico.mp hv
  rw [hEq, card_image_of_injective]
  · simp [Nat.card_Ico]
  · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)

/-- Non-increasing sorting is monotone with respect to coordinatewise order. -/
theorem sortDescVec_mono {m : ℕ} {X Y : Fin m → ℝ} (hXY : ∀ i, X i ≤ Y i) :
    ∀ i : Fin m, sortDescVec X i ≤ sortDescVec Y i := by
  intro i
  classical
  by_contra hlt
  push Not at hlt
  let sX : Finset (Fin m) := univ.filter (fun j ↦ sortDescVec X i ≤ X j)
  let sY : Finset (Fin m) := univ.filter (fun j ↦ sortDescVec X i ≤ Y j)
  have hsub : sX ⊆ sY := by
    intro j hj
    simp only [sX, sY, mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.trans (hXY j)
  have hcardX : i.val + 1 ≤ sX.card := by
    let img := (univ.filter (fun r : Fin m ↦ r.val < i.val + 1)).image (Tuple.sortDesc X)
    have himg_sub : img ⊆ sX := by
      intro j hj
      rcases mem_image.mp hj with ⟨r, hr, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hr
      simp only [sX, mem_filter, mem_univ, true_and]
      exact antitone_sortDescVec X (Fin.le_def.mpr (Nat.lt_succ_iff.mp hr))
    have hcard_img : img.card = i.val + 1 := by
      rw [card_image_of_injective _ (Tuple.sortDesc X).injective,
        card_filter_val_lt i.isLt]
    exact hcard_img ▸ card_le_card himg_sub
  have hcardY : sY.card ≤ i.val := by
    have hsubY : sY ⊆ (univ.filter (fun r : Fin m ↦ r.val < i.val)).image (Tuple.sortDesc Y) := by
      intro j hj
      simp only [sY, mem_filter, mem_univ, true_and] at hj
      refine mem_image.mpr ⟨(Tuple.sortDesc Y).symm j, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      by_contra hge
      push Not at hge
      have hle : sortDescVec Y ((Tuple.sortDesc Y).symm j) ≤ sortDescVec Y i :=
        antitone_sortDescVec Y (Fin.le_def.mpr hge)
      have heq : sortDescVec Y ((Tuple.sortDesc Y).symm j) = Y j := by
        simp [sortDescVec]
      linarith
    calc sY.card
        ≤ ((univ.filter (fun r : Fin m ↦ r.val < i.val)).image (Tuple.sortDesc Y)).card :=
          card_le_card hsubY
      _ = (univ.filter (fun r : Fin m ↦ r.val < i.val)).card :=
          card_image_of_injective _ (Tuple.sortDesc Y).injective
      _ = i.val := card_filter_val_lt (le_of_lt i.isLt)
  have hle_card : sX.card ≤ sY.card := card_le_card hsub
  omega

/-- The sum of any `k` coordinates of `X` is at most the `k`-th prefix sum of `sortDescVec X`. -/
theorem sum_finset_le_prefixSum_sortDescVec {m : ℕ} (X : Fin m → ℝ)
    {s : Finset (Fin m)} {k : ℕ} (hs : s.card = k) :
    ∑ j ∈ s, X j ≤ TauCeti.prefixSum k (sortDescVec X) := by
  classical
  let σ := Tuple.sortDesc X
  let t : Finset (Fin m) := s.image σ.symm
  let p : Finset (Fin m) := univ.filter (fun i : Fin m ↦ i.val < k)
  have ht_card : t.card = k := by
    rw [card_image_of_injective _ σ.symm.injective, hs]
  have hkm : k ≤ m := by
    have : s.card ≤ Fintype.card (Fin m) := card_le_univ s
    simpa [hs] using this
  have hp_card : p.card = k := card_filter_val_lt hkm
  have hsum_s : ∑ j ∈ s, X j = ∑ i ∈ t, sortDescVec X i := by
    rw [sum_image (fun a _ b _ hab ↦ σ.symm.injective hab)]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [sortDescVec, σ]
  rw [hsum_s, TauCeti.prefixSum_def]
  change ∑ i ∈ t, sortDescVec X i ≤ ∑ i ∈ p, sortDescVec X i
  have hsplit_t : ∑ i ∈ t, sortDescVec X i =
      ∑ i ∈ t ∩ p, sortDescVec X i + ∑ i ∈ t \ p, sortDescVec X i := by
    rw [← sum_union disjoint_inf_sdiff, union_comm, sdiff_union_inter]
  have hsplit_p : ∑ i ∈ p, sortDescVec X i =
      ∑ i ∈ p ∩ t, sortDescVec X i + ∑ i ∈ p \ t, sortDescVec X i := by
    rw [← sum_union disjoint_inf_sdiff, union_comm, sdiff_union_inter]
  rw [hsplit_t, hsplit_p, inter_comm p t]
  have hdiff_card : (t \ p).card = (p \ t).card := by
    have h1 := card_sdiff_add_card_inter t p
    have h2 := card_sdiff_add_card_inter p t
    rw [inter_comm p t] at h2
    omega
  by_cases hlt : k = 0
  · have ht0 : t = ∅ := card_eq_zero.mp (ht_card.trans hlt)
    have hp0 : p = ∅ := card_eq_zero.mp (hp_card.trans hlt)
    simp [ht0, hp0]
  · let idx : Fin m := ⟨k - 1, by omega⟩
    have hle_left : ∀ i ∈ t \ p, sortDescVec X i ≤ sortDescVec X idx := by
      intro i hi
      have hnotp : ¬ i.val < k := by
        have h2 := (mem_sdiff.mp hi).2
        simpa [p] using h2
      exact antitone_sortDescVec X (Fin.le_def.mpr (by dsimp [idx]; omega))
    have hge_right : ∀ i ∈ p \ t, sortDescVec X idx ≤ sortDescVec X i := by
      intro i hi
      have hp_mem : i.val < k := by
        have h1 := (mem_sdiff.mp hi).1
        simpa [p] using h1
      exact antitone_sortDescVec X (Fin.le_def.mpr (by dsimp [idx]; omega))
    have hbound : ∑ i ∈ t \ p, sortDescVec X i ≤ ∑ i ∈ p \ t, sortDescVec X i := by
      calc ∑ i ∈ t \ p, sortDescVec X i
          ≤ ∑ _i ∈ t \ p, sortDescVec X idx := sum_le_sum hle_left
        _ = ((t \ p).card : ℝ) * sortDescVec X idx := by simp
        _ = ((p \ t).card : ℝ) * sortDescVec X idx := by rw [hdiff_card]
        _ = ∑ _i ∈ p \ t, sortDescVec X idx := by simp
        _ ≤ ∑ i ∈ p \ t, sortDescVec X i := sum_le_sum hge_right
    linarith

/-- For a nonnegative vector `X`, the sum of any `≤ k` coordinates is at most the `k`-th prefix
sum of `sortDescVec X`. -/
theorem sum_finset_le_prefixSum_sortDescVec_of_nonneg {m : ℕ} {X : Fin m → ℝ}
    (hX : ∀ i, 0 ≤ X i) {s : Finset (Fin m)} {k : ℕ} (hs : s.card ≤ k) :
    ∑ j ∈ s, X j ≤ TauCeti.prefixSum k (sortDescVec X) := by
  calc ∑ j ∈ s, X j
      ≤ TauCeti.prefixSum s.card (sortDescVec X) :=
        sum_finset_le_prefixSum_sortDescVec X rfl
    _ ≤ TauCeti.prefixSum k (sortDescVec X) :=
        TauCeti.monotone_prefixSum (sortDescVec_nonneg hX) hs

/-- For `k ≤ m`, there is a `k`-element subset of `Fin m` achieving
`prefixSum k (sortDescVec X)`. -/
theorem exists_finset_card_sum_eq_prefixSum_sortDescVec {m : ℕ} (X : Fin m → ℝ)
    {k : ℕ} (hk : k ≤ m) :
    ∃ s : Finset (Fin m), s.card = k ∧ ∑ j ∈ s, X j = TauCeti.prefixSum k (sortDescVec X) := by
  classical
  let p : Finset (Fin m) := univ.filter (fun i : Fin m ↦ i.val < k)
  refine ⟨p.image (Tuple.sortDesc X), ?_, ?_⟩
  · rw [card_image_of_injective _ (Tuple.sortDesc X).injective, card_filter_val_lt hk]
  · rw [sum_image (fun a _ b _ hab ↦ (Tuple.sortDesc X).injective hab), TauCeti.prefixSum_def]
    rfl

/-- Average monotonicity for tail segments of an antitone vector: for `i₀ ≤ k ≤ m`,
`(k - i₀) * (total - prefix i₀) ≤ (m - i₀) * (prefix k - prefix i₀)`. -/
theorem antitone_tail_avg_le {m : ℕ} {x : Fin m → ℝ} (hx : Antitone x)
    {i₀ k : ℕ} (hik : i₀ ≤ k) (hkm : k ≤ m) :
    ((k - i₀ : ℕ) : ℝ) * (∑ j : Fin m, x j - TauCeti.prefixSum i₀ x) ≤
      ((m - i₀ : ℕ) : ℝ) * (TauCeti.prefixSum k x - TauCeti.prefixSum i₀ x) := by
  have h1 : ∑ j : Fin m, x j - TauCeti.prefixSum i₀ x =
      (TauCeti.prefixSum k x - TauCeti.prefixSum i₀ x) +
      (∑ j : Fin m, x j - TauCeti.prefixSum k x) := by ring
  rw [h1]
  have hsplit : ((m - i₀ : ℕ) : ℝ) = ((k - i₀ : ℕ) : ℝ) + ((m - k : ℕ) : ℝ) := by
    have : m - i₀ = (k - i₀) + (m - k) := by omega
    exact_mod_cast this
  rw [hsplit]
  suffices h : ((k - i₀ : ℕ) : ℝ) * (∑ j : Fin m, x j - TauCeti.prefixSum k x) ≤
      ((m - k : ℕ) : ℝ) * (TauCeti.prefixSum k x - TauCeti.prefixSum i₀ x) by linarith
  by_cases hki : k = i₀
  · subst hki; simp
  by_cases hkm' : k = m
  · subst hkm'
    rw [TauCeti.prefixSum_of_le le_rfl]; simp
  have hltm : k < m := Nat.lt_of_le_of_ne hkm hkm'
  let pivot : Fin m := ⟨k, hltm⟩
  let A : Finset (Fin m) := univ.filter (fun j : Fin m ↦ i₀ ≤ j.val ∧ j.val < k)
  let B : Finset (Fin m) := univ.filter (fun j : Fin m ↦ k ≤ j.val)
  have hA_sum : TauCeti.prefixSum k x - TauCeti.prefixSum i₀ x = ∑ j ∈ A, x j := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    have hdisj : Disjoint (univ.filter (fun j : Fin m ↦ j.val < i₀)) A := by
      rw [disjoint_left]
      intro j hj1 hj2
      simp only [A, mem_filter, mem_univ, true_and] at hj1 hj2
      omega
    have hunion : univ.filter (fun j : Fin m ↦ j.val < i₀) ∪ A =
        univ.filter (fun j : Fin m ↦ j.val < k) := by
      ext j
      simp only [A, mem_union, mem_filter, mem_univ, true_and]
      omega
    rw [← hunion, sum_union hdisj]; ring
  have hB_sum : ∑ j : Fin m, x j - TauCeti.prefixSum k x = ∑ j ∈ B, x j := by
    rw [TauCeti.prefixSum_def]
    have hdisj : Disjoint (univ.filter (fun j : Fin m ↦ j.val < k)) B := by
      rw [disjoint_left]
      intro j hj1 hj2
      simp only [B, mem_filter, mem_univ, true_and] at hj1 hj2
      omega
    have hunion : univ.filter (fun j : Fin m ↦ j.val < k) ∪ B = univ := by
      ext j
      simp only [B, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    have := sum_union hdisj (f := x)
    rw [hunion] at this
    linarith
  have hA_card : A.card = k - i₀ := card_filter_val_Ico hkm
  have hB_card : B.card = m - k := by
    have hEq : B = univ.filter (fun j : Fin m ↦ k ≤ j.val ∧ j.val < m) := by
      ext j; simp only [B, mem_filter, mem_univ, true_and, iff_self_and]; intro _; exact j.isLt
    rw [hEq, card_filter_val_Ico le_rfl]
  have hB_le : ∑ j ∈ B, x j ≤ ((m - k : ℕ) : ℝ) * x pivot := by
    calc ∑ j ∈ B, x j
        ≤ ∑ _j ∈ B, x pivot := sum_le_sum fun j hj ↦ by
          have hj' : k ≤ j.val := (mem_filter.mp hj).2
          exact hx (Fin.le_def.mpr hj')
      _ = (B.card : ℝ) * x pivot := by simp
      _ = ((m - k : ℕ) : ℝ) * x pivot := by rw [hB_card]
  have hA_ge : ((k - i₀ : ℕ) : ℝ) * x pivot ≤ ∑ j ∈ A, x j := by
    calc ((k - i₀ : ℕ) : ℝ) * x pivot
        = (A.card : ℝ) * x pivot := by rw [hA_card]
      _ = ∑ _j ∈ A, x pivot := by simp
      _ ≤ ∑ j ∈ A, x j := sum_le_sum fun j hj ↦ by
          have hj' : j.val < k := (mem_filter.mp hj).2.2
          exact hx (Fin.le_def.mpr (le_of_lt hj'))
  rw [hA_sum, hB_sum]
  calc ((k - i₀ : ℕ) : ℝ) * ∑ j ∈ B, x j
      ≤ ((k - i₀ : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) * x pivot) :=
        mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)
    _ = ((m - k : ℕ) : ℝ) * (((k - i₀ : ℕ) : ℝ) * x pivot) := by ring
    _ ≤ ((m - k : ℕ) : ℝ) * ∑ j ∈ A, x j :=
        mul_le_mul_of_nonneg_left hA_ge (Nat.cast_nonneg _)

/-- Prefix-sum dominance (`X ⪯_s Y`): every prefix sum of `\overleftarrow{X}` is at most the
corresponding prefix sum of `\overleftarrow{Y}`. -/
@[expose]
def prefixSumLe {m : ℕ} (X Y : Fin m → ℝ) : Prop :=
  ∀ k : ℕ, TauCeti.prefixSum k (sortDescVec X) ≤ TauCeti.prefixSum k (sortDescVec Y)

/-- Characterization of `prefixSumLe` in terms of `TauCeti.prefixSum` on sorted vectors. -/
theorem prefixSumLe_iff {m : ℕ} {X Y : Fin m → ℝ} :
    prefixSumLe X Y ↔
      ∀ k : ℕ, TauCeti.prefixSum k (sortDescVec X) ≤ TauCeti.prefixSum k (sortDescVec Y) :=
  Iff.rfl

/-- `prefixSumLe` is reflexive. -/
theorem prefixSumLe_refl {m : ℕ} (X : Fin m → ℝ) : prefixSumLe X X :=
  fun _ ↦ le_rfl

/-- `prefixSumLe` is transitive. -/
theorem prefixSumLe_trans {m : ℕ} {X Y Z : Fin m → ℝ}
    (hXY : prefixSumLe X Y) (hYZ : prefixSumLe Y Z) : prefixSumLe X Z :=
  fun k ↦ (hXY k).trans (hYZ k)

/-- Coordinatewise inequality implies `prefixSumLe`. -/
theorem prefixSumLe_of_le {m : ℕ} {X Y : Fin m → ℝ} (hXY : ∀ i, X i ≤ Y i) :
    prefixSumLe X Y :=
  fun k ↦ TauCeti.prefixSum_mono k (sortDescVec_mono hXY)

/-- Permuting the left vector preserves `prefixSumLe`. -/
theorem prefixSumLe_comp_perm_left {m : ℕ} {X Y : Fin m → ℝ} (σ : Equiv.Perm (Fin m)) :
    prefixSumLe (X ∘ σ) Y ↔ prefixSumLe X Y := by
  simp [prefixSumLe, sortDescVec_comp_perm]

/-- Permuting the right vector preserves `prefixSumLe`. -/
theorem prefixSumLe_comp_perm_right {m : ℕ} {X Y : Fin m → ℝ} (σ : Equiv.Perm (Fin m)) :
    prefixSumLe X (Y ∘ σ) ↔ prefixSumLe X Y := by
  simp [prefixSumLe, sortDescVec_comp_perm]

/-- Characterization of `prefixSumLe X (a • Y)` for `0 ≤ a`. -/
theorem prefixSumLe_smul_right_iff {m : ℕ} {X Y : Fin m → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    prefixSumLe X (a • Y) ↔
      ∀ k : ℕ, TauCeti.prefixSum k (sortDescVec X) ≤ a * TauCeti.prefixSum k (sortDescVec Y) := by
  simp only [prefixSumLe, sortDescVec_smul ha, TauCeti.prefixSum_smul, smul_eq_mul]

/-- Scaling both sides by a nonnegative scalar preserves `prefixSumLe`. -/
theorem prefixSumLe_smul {m : ℕ} {X Y : Fin m → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : prefixSumLe X Y) : prefixSumLe (a • X) (a • Y) := by
  intro k
  rw [sortDescVec_smul ha, sortDescVec_smul ha, TauCeti.prefixSum_smul, TauCeti.prefixSum_smul]
  exact mul_le_mul_of_nonneg_left (h k) ha

/-! ### Simultaneous approximation ratios (`c(X)`, `s(X)`, `c*`, `s*`) -/

/-- Strong (coordinatewise) global approximation ratio `c(X)` of a vector `X` relative to a
feasible vector set `V`, valued in `ℝ≥0∞`. -/
noncomputable def coordRatio {m : ℕ} (V : Set (Fin m → ℝ)) (X : Fin m → ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (_ : 0 ≤ a) (_ : ∀ Y ∈ V, ∀ i : Fin m, sortDescVec X i ≤ a * sortDescVec Y i),
    ENNReal.ofReal a

/-- Weak (prefix-sum) global approximation ratio `s(X)` of a vector `X` relative to a feasible
vector set `V`, valued in `ℝ≥0∞`. -/
noncomputable def prefixRatio {m : ℕ} (V : Set (Fin m → ℝ)) (X : Fin m → ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (_ : 0 ≤ a) (_ : ∀ Y ∈ V, prefixSumLe X (a • Y)), ENNReal.ofReal a

/-- Best strong global approximation ratio `c*(I) = inf_{X ∈ V} c(X)`. -/
noncomputable def bestCoordRatio {m : ℕ} (V : Set (Fin m → ℝ)) : ℝ≥0∞ :=
  ⨅ X ∈ V, coordRatio V X

/-- Best weak global approximation ratio `s*(I) = inf_{X ∈ V} s(X)`. -/
noncomputable def bestPrefixRatio {m : ℕ} (V : Set (Fin m → ℝ)) : ℝ≥0∞ :=
  ⨅ X ∈ V, prefixRatio V X

/-- Upper bound on `coordRatio V X`. -/
theorem coordRatio_le_ofReal {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ Y ∈ V, ∀ i : Fin m, sortDescVec X i ≤ a * sortDescVec Y i) :
    coordRatio V X ≤ ENNReal.ofReal a :=
  iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le h le_rfl))

/-- Lower bound on `coordRatio V X`. -/
theorem ofReal_le_coordRatio {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ} {b : ℝ}
    (h : ∀ a : ℝ, 0 ≤ a → (∀ Y ∈ V, ∀ i : Fin m, sortDescVec X i ≤ a * sortDescVec Y i) →
      b ≤ a) :
    ENNReal.ofReal b ≤ coordRatio V X :=
  le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun hY ↦ ENNReal.ofReal_le_ofReal (h a ha hY)

/-- Upper bound on `prefixRatio V X`. -/
theorem prefixRatio_le_ofReal {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ Y ∈ V, prefixSumLe X (a • Y)) :
    prefixRatio V X ≤ ENNReal.ofReal a :=
  iInf_le_of_le a (iInf_le_of_le ha (iInf_le_of_le h le_rfl))

/-- Lower bound on `prefixRatio V X`. -/
theorem ofReal_le_prefixRatio {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ} {b : ℝ}
    (h : ∀ a : ℝ, 0 ≤ a → (∀ Y ∈ V, prefixSumLe X (a • Y)) → b ≤ a) :
    ENNReal.ofReal b ≤ prefixRatio V X :=
  le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun hY ↦ ENNReal.ofReal_le_ofReal (h a ha hY)

/-- Closedness of `prefixRatio` on nonnegative vectors: if `prefixRatio V X ≤ ENNReal.ofReal a`
(`0 ≤ a`) and `Y ∈ V` is nonnegative, then `prefixSumLe X (a • Y)`. -/
theorem prefixSumLe_of_prefixRatio_le_of_nonneg {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ}
    {a : ℝ} (ha : 0 ≤ a) (hle : prefixRatio V X ≤ ENNReal.ofReal a) {Y : Fin m → ℝ}
    (hY : Y ∈ V) (hY0 : ∀ i, 0 ≤ Y i) :
    prefixSumLe X (a • Y) := by
  rw [prefixSumLe_smul_right_iff ha]
  intro k
  set S := TauCeti.prefixSum k (sortDescVec Y)
  set T := TauCeti.prefixSum k (sortDescVec X)
  by_contra hlt
  push Not at hlt
  have hS0 : 0 ≤ S := by
    dsimp only [S]
    rw [TauCeti.prefixSum_def]
    exact sum_nonneg fun i _ ↦ sortDescVec_nonneg hY0 i
  have hget : ∀ ε > 0, ∃ b : ℝ, 0 ≤ b ∧ b < a + ε ∧ T ≤ b * S := by
    intro ε hε
    have hlt_inf : prefixRatio V X < ENNReal.ofReal (a + ε) :=
      lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    simp only [prefixRatio, iInf_lt_iff] at hlt_inf
    rcases hlt_inf with ⟨b, hb0, hbY, hblt⟩
    have hba : b < a + ε := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hge) hblt
    exact ⟨b, hb0, hba, (prefixSumLe_smul_right_iff hb0).mp (hbY Y hY) k⟩
  rcases hS0.eq_or_lt with hSz | hSpos
  · rcases hget 1 one_pos with ⟨b, _, _, hTb⟩
    rw [← hSz, mul_zero] at hTb hlt
    linarith
  · have hε : 0 < (T - a * S) / S := div_pos (by linarith) hSpos
    rcases hget ((T - a * S) / S) hε with ⟨b, _, hba, hTb⟩
    have hmul : b * S < (a + (T - a * S) / S) * S := mul_lt_mul_of_pos_right hba hSpos
    have hsimp : (a + (T - a * S) / S) * S = T := by field_simp; ring
    linarith

/-- For any vector `X ∈ V` with positive total sum, `1 ≤ prefixRatio V X`. -/
theorem one_le_prefixRatio {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ}
    (hX : X ∈ V) (hsum : 0 < ∑ i : Fin m, X i) :
    1 ≤ prefixRatio V X := by
  rw [← ENNReal.ofReal_one]
  refine ofReal_le_prefixRatio fun a ha hY ↦ ?_
  have hkm := (prefixSumLe_smul_right_iff ha).mp (hY X hX) m
  rw [TauCeti.prefixSum_of_le le_rfl, sum_sortDescVec] at hkm
  nlinarith

/-- If every vector in `V` has positive sum, then `1 ≤ bestPrefixRatio V`. -/
theorem one_le_bestPrefixRatio {m : ℕ} {V : Set (Fin m → ℝ)}
    (hpos : ∀ X ∈ V, 0 < ∑ i : Fin m, X i) :
    1 ≤ bestPrefixRatio V :=
  le_iInf fun X ↦ le_iInf fun hX ↦ one_le_prefixRatio hX (hpos X hX)

/-- Lower bound characterization of `bestPrefixRatio V`. -/
theorem le_bestPrefixRatio_iff {m : ℕ} {V : Set (Fin m → ℝ)} {c : ℝ≥0∞} :
    c ≤ bestPrefixRatio V ↔ ∀ X ∈ V, c ≤ prefixRatio V X := by
  simp only [bestPrefixRatio, le_iInf_iff]

/-- Strict upper bound witness for `bestPrefixRatio V`. -/
theorem exists_lt_of_bestPrefixRatio_lt {m : ℕ} {V : Set (Fin m → ℝ)} {c : ℝ≥0∞}
    (h : bestPrefixRatio V < c) : ∃ X ∈ V, prefixRatio V X < c := by
  simp only [bestPrefixRatio, iInf_lt_iff] at h
  rcases h with ⟨X, hX, hlt⟩
  exact ⟨X, hX, hlt⟩

/-- Lower bound characterization of `bestCoordRatio V`. -/
theorem le_bestCoordRatio_iff {m : ℕ} {V : Set (Fin m → ℝ)} {c : ℝ≥0∞} :
    c ≤ bestCoordRatio V ↔ ∀ X ∈ V, c ≤ coordRatio V X := by
  simp only [bestCoordRatio, le_iInf_iff]

/-- Upper bound on `bestPrefixRatio V` from a single feasible vector `X ∈ V`. -/
theorem bestPrefixRatio_le_of_mem {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ}
    (hX : X ∈ V) : bestPrefixRatio V ≤ prefixRatio V X :=
  iInf_le_of_le X (iInf_le_of_le hX le_rfl)

/-- Upper bound on `bestCoordRatio V` from a single feasible vector `X ∈ V`. -/
theorem bestCoordRatio_le_of_mem {m : ℕ} {V : Set (Fin m → ℝ)} {X : Fin m → ℝ}
    (hX : X ∈ V) : bestCoordRatio V ≤ coordRatio V X :=
  iInf_le_of_le X (iInf_le_of_le hX le_rfl)

/-- Positive scaling of a set of vectors preserves `prefixRatio`. -/
theorem prefixRatio_smul_image {m : ℕ} (V : Set (Fin m → ℝ)) (X : Fin m → ℝ)
    {c : ℝ} (hc : 0 < c) :
    prefixRatio ((fun Y ↦ c • Y) '' V) (c • X) = prefixRatio V X := by
  have hc0 : 0 ≤ c := le_of_lt hc
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0
  refine iInf_congr fun a ↦ iInf_congr fun _ ↦ ?_
  have hiff : (∀ Z ∈ (fun Y ↦ c • Y) '' V, prefixSumLe (c • X) (a • Z)) ↔
      (∀ Y ∈ V, prefixSumLe X (a • Y)) := by
    constructor
    · intro h Y hY
      have h1 := h (c • Y) ⟨Y, hY, rfl⟩
      have h2 := prefixSumLe_smul hci h1
      have hL : c⁻¹ • (c • X) = X := by
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
      have hR : c⁻¹ • (a • (c • Y)) = a • Y := by
        rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ (ne_of_gt hc), one_mul]
      rwa [hL, hR] at h2
    · intro h Z hZ
      rcases hZ with ⟨Y, hY, rfl⟩
      have h1 := prefixSumLe_smul hc0 (h Y hY)
      have hR : c • (a • Y) = a • (c • Y) := by rw [smul_smul, smul_smul, mul_comm]
      rwa [hR] at h1
  exact iInf_congr_Prop hiff fun _ ↦ rfl

/-- Positive scaling of a set of vectors preserves `bestPrefixRatio`. -/
theorem bestPrefixRatio_smul_image {m : ℕ} (V : Set (Fin m → ℝ)) {c : ℝ} (hc : 0 < c) :
    bestPrefixRatio ((fun Y ↦ c • Y) '' V) = bestPrefixRatio V := by
  simp only [bestPrefixRatio, iInf_image, prefixRatio_smul_image V _ hc]

/-- Permuting coordinates of all vectors preserves `prefixRatio`. -/
theorem prefixRatio_comp_perm_image {m : ℕ} (V : Set (Fin m → ℝ)) (X : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) :
    prefixRatio ((fun Y ↦ Y ∘ σ) '' V) (X ∘ σ) = prefixRatio V X := by
  refine iInf_congr fun a ↦ iInf_congr fun _ ↦ ?_
  have hiff : (∀ Z ∈ (fun Y ↦ Y ∘ σ) '' V, prefixSumLe (X ∘ σ) (a • Z)) ↔
      (∀ Y ∈ V, prefixSumLe X (a • Y)) := by
    constructor
    · intro h Y hY
      have h1 := h (Y ∘ σ) ⟨Y, hY, rfl⟩
      change prefixSumLe (X ∘ σ) ((a • Y) ∘ σ) at h1
      rwa [prefixSumLe_comp_perm_left, prefixSumLe_comp_perm_right] at h1
    · intro h Z hZ
      rcases hZ with ⟨Y, hY, rfl⟩
      change prefixSumLe (X ∘ σ) ((a • Y) ∘ σ)
      rw [prefixSumLe_comp_perm_left, prefixSumLe_comp_perm_right]
      exact h Y hY
  exact iInf_congr_Prop hiff fun _ ↦ rfl

/-- Permuting coordinates of all vectors preserves `bestPrefixRatio`. -/
theorem bestPrefixRatio_comp_perm_image {m : ℕ} (V : Set (Fin m → ℝ))
    (σ : Equiv.Perm (Fin m)) :
    bestPrefixRatio ((fun Y ↦ Y ∘ σ) '' V) = bestPrefixRatio V := by
  simp only [bestPrefixRatio, iInf_image, prefixRatio_comp_perm_image]

/-- Coordinatewise `c(X)` bounds prefix-sum `s(X)` from above. -/
theorem prefixRatio_le_coordRatio {m : ℕ} (V : Set (Fin m → ℝ)) (X : Fin m → ℝ) :
    prefixRatio V X ≤ coordRatio V X := by
  refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun hY ↦ ?_
  refine prefixRatio_le_ofReal ha fun Y hYm ↦ ?_
  rw [prefixSumLe_smul_right_iff ha]
  intro k
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, mul_sum]
  exact sum_le_sum fun i _ ↦ hY Y hYm i

/-! ### Scheduling instances: `Pm`, `Qm`, `Rm` -/

/-- An instance of scheduling on `m` identical machines (`Pm`): `n` jobs with nonnegative
processing times `p j`. -/
@[ext]
public structure IdenticalInstance (m : ℕ) where
  /-- Number of jobs. -/
  n : ℕ
  /-- Processing time of each job. -/
  p : Fin n → ℝ
  /-- Every job has nonnegative processing time. -/
  p_nonneg : ∀ j, 0 ≤ p j

/-- Machine speed vector for `m` related machines (`Qm`), with strictly positive speeds. -/
@[ext]
public structure RelatedSpeeds (m : ℕ) where
  /-- Speed `s_i > 0` of machine `i`. -/
  speed : Fin m → ℝ
  /-- Every machine speed is strictly positive. -/
  speed_pos : ∀ i, 0 < speed i

/-- Permute a related-machine speed vector by `σ`. -/
def RelatedSpeeds.permute {m : ℕ} (s : RelatedSpeeds m) (σ : Equiv.Perm (Fin m)) :
    RelatedSpeeds m where
  speed := s.speed ∘ σ
  speed_pos := fun i ↦ s.speed_pos (σ i)

/-- Speed projection of `RelatedSpeeds.permute`. -/
@[simp]
theorem RelatedSpeeds.permute_speed {m : ℕ} (s : RelatedSpeeds m) (σ : Equiv.Perm (Fin m))
    (i : Fin m) : (s.permute σ).speed i = s.speed (σ i) := by
  rfl

/-- Every `RelatedSpeeds m` has a permutation making its speeds antitone. -/
theorem RelatedSpeeds.antitone_permute_sortDesc {m : ℕ} (s : RelatedSpeeds m) :
    Antitone (s.permute (Tuple.sortDesc s.speed)).speed :=
  Tuple.antitone_sortDesc s.speed

/-- An instance of scheduling on `m` related machines (`Qm`). -/
@[ext]
public structure RelatedInstance (m : ℕ) where
  /-- Machine speeds `s_1, ..., s_m > 0`. -/
  speeds : RelatedSpeeds m
  /-- Number of jobs. -/
  n : ℕ
  /-- Standard processing time of each job. -/
  p : Fin n → ℝ
  /-- Every job has nonnegative standard processing time. -/
  p_nonneg : ∀ j, 0 ≤ p j

/-- An instance of scheduling on `m` unrelated machines (`Rm`): processing time `p i j ≥ 0`
for job `j` on machine `i`. -/
@[ext]
public structure UnrelatedInstance (m : ℕ) where
  /-- Number of jobs. -/
  n : ℕ
  /-- Processing time `p_{ij}` of job `j` on machine `i`. -/
  p : Fin m → Fin n → ℝ
  /-- Every processing time is nonnegative. -/
  p_nonneg : ∀ i j, 0 ≤ p i j

/-- Construct a related-machine instance from fixed speeds and job processing times. -/
@[expose]
def RelatedInstance.ofIdentical {m : ℕ} (s : RelatedSpeeds m) (I : IdenticalInstance m) :
    RelatedInstance m where
  speeds := s
  n := I.n
  p := I.p
  p_nonneg := I.p_nonneg

/-- Speeds projection of `RelatedInstance.ofIdentical`. -/
@[simp]
theorem RelatedInstance.ofIdentical_speeds {m : ℕ} (s : RelatedSpeeds m)
    (I : IdenticalInstance m) : (RelatedInstance.ofIdentical s I).speeds = s := by rfl

/-- Job-count projection of `RelatedInstance.ofIdentical`. -/
@[simp]
theorem RelatedInstance.ofIdentical_n {m : ℕ} (s : RelatedSpeeds m)
    (I : IdenticalInstance m) : (RelatedInstance.ofIdentical s I).n = I.n := by rfl

/-- Processing-time projection of `RelatedInstance.ofIdentical`. -/
@[simp]
theorem RelatedInstance.ofIdentical_p {m : ℕ} (s : RelatedSpeeds m)
    (I : IdenticalInstance m) : (RelatedInstance.ofIdentical s I).p = I.p := by rfl

/-- View an identical-machine instance as a related-machine instance with unit speeds. -/
@[expose]
def IdenticalInstance.toRelated {m : ℕ} (I : IdenticalInstance m) : RelatedInstance m where
  speeds := ⟨fun _ ↦ 1, fun _ ↦ one_pos⟩
  n := I.n
  p := I.p
  p_nonneg := I.p_nonneg

/-- View a related-machine instance as an unrelated-machine instance with `p_{ij} = p_j / s_i`. -/
@[expose]
noncomputable def RelatedInstance.toUnrelated {m : ℕ} (I : RelatedInstance m) :
    UnrelatedInstance m where
  n := I.n
  p := fun i j ↦ I.p j / I.speeds.speed i
  p_nonneg := fun i j ↦ div_nonneg (I.p_nonneg j) (le_of_lt (I.speeds.speed_pos i))

/-- Job-count projection of `RelatedInstance.toUnrelated`. -/
@[simp]
theorem RelatedInstance.toUnrelated_n {m : ℕ} (I : RelatedInstance m) :
    I.toUnrelated.n = I.n := by rfl

/-- Processing-time projection of `RelatedInstance.toUnrelated`. -/
@[simp]
theorem RelatedInstance.toUnrelated_p {m : ℕ} (I : RelatedInstance m) (i : Fin m) (j : Fin I.n) :
    I.toUnrelated.p i j = I.p j / I.speeds.speed i := by rfl

/-- View an identical-machine instance as an unrelated-machine instance with `p_{ij} = p_j`. -/
@[expose]
def IdenticalInstance.toUnrelated {m : ℕ} (I : IdenticalInstance m) : UnrelatedInstance m where
  n := I.n
  p := fun _ j ↦ I.p j
  p_nonneg := fun _ j ↦ I.p_nonneg j

/-- Job-count projection of `IdenticalInstance.toUnrelated`. -/
@[simp]
theorem IdenticalInstance.toUnrelated_n {m : ℕ} (I : IdenticalInstance m) :
    I.toUnrelated.n = I.n := by rfl

/-- Processing-time projection of `IdenticalInstance.toUnrelated`. -/
@[simp]
theorem IdenticalInstance.toUnrelated_p {m : ℕ} (I : IdenticalInstance m) (i : Fin m)
    (j : Fin I.n) : I.toUnrelated.p i j = I.p j := by rfl

/-- `I.toRelated.toUnrelated` equals `I.toUnrelated`. -/
theorem IdenticalInstance.toRelated_toUnrelated {m : ℕ} (I : IdenticalInstance m) :
    I.toRelated.toUnrelated = I.toUnrelated := by
  ext
  · rfl
  · simp [IdenticalInstance.toRelated, RelatedInstance.toUnrelated, IdenticalInstance.toUnrelated]

/-! ### Scheduling modes: Non-preemptive (`NP`), Preemptive (`PP`), Fractional (`FP`) -/

/-- A non-preemptive schedule assigns each job `j` to a single machine `assign j`. -/
@[ext]
public structure NonPreemptiveSchedule (m n : ℕ) where
  /-- Machine assigned to each job. -/
  assign : Fin n → Fin m

/-- Load of machine `i` under a non-preemptive schedule for processing-time matrix `p`. -/
def NonPreemptiveSchedule.load {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (S : NonPreemptiveSchedule m n) (i : Fin m) : ℝ :=
  ∑ j : Fin n with S.assign j = i, p i j

/-- Formula for the machine load under a non-preemptive schedule. -/
theorem NonPreemptiveSchedule.load_eq_sum {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (S : NonPreemptiveSchedule m n) (i : Fin m) :
    S.load p i = ∑ j : Fin n with S.assign j = i, p i j := by
  rfl

/-- Non-preemptive machine loads are nonnegative when `0 ≤ p`. -/
theorem NonPreemptiveSchedule.load_nonneg {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (S : NonPreemptiveSchedule m n) (i : Fin m) :
    0 ≤ S.load p i :=
  sum_nonneg fun j _ ↦ hp i j

/-- Total load across all machines under a non-preemptive schedule. -/
theorem NonPreemptiveSchedule.sum_load {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (S : NonPreemptiveSchedule m n) :
    ∑ i : Fin m, S.load p i = ∑ j : Fin n, p (S.assign j) j := by
  classical
  simp only [NonPreemptiveSchedule.load]
  rw [← Finset.sum_fiberwise_of_maps_to (g := S.assign) (t := univ) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hj
  rw [hj]

/-- For identical machines, the sum of non-preemptive loads equals the sum of job sizes. -/
theorem NonPreemptiveSchedule.sum_load_identical {m n : ℕ} (p : Fin n → ℝ)
    (S : NonPreemptiveSchedule m n) :
    ∑ i : Fin m, S.load (fun _ j ↦ p j) i = ∑ j : Fin n, p j := by
  rw [NonPreemptiveSchedule.sum_load]

/-- Sum of non-preemptive loads on `I.toUnrelated` equals `∑ j, I.p j`. -/
theorem NonPreemptiveSchedule.sum_load_toUnrelated {m : ℕ} (I : IdenticalInstance m)
    (S : NonPreemptiveSchedule m I.toUnrelated.n) :
    ∑ i : Fin m, S.load I.toUnrelated.p i = ∑ j : Fin I.n, I.p j :=
  S.sum_load_identical I.p

/-- A single contiguous active execution piece of job `job` on machine `machine` during
`[start, stop)` with `0 ≤ start < stop`. -/
@[ext]
public structure ExecPiece (m n : ℕ) where
  /-- Machine executing the piece. -/
  machine : Fin m
  /-- Job being executed. -/
  job : Fin n
  /-- Start time of the piece. -/
  start : ℝ
  /-- Completion time of the piece. -/
  stop : ℝ
  /-- Start time is nonnegative. -/
  start_nonneg : 0 ≤ start
  /-- Piece has strictly positive duration. -/
  start_lt_stop : start < stop

/-- A genuine interval-based preemptive schedule (`PP`) for processing-time matrix `p`:
a finite list of non-overlapping execution pieces such that each machine processes at most
one job at any time, each job is processed on at most one machine at any time, and each job
is completely processed according to fractions `frac i j` summing to `1`. -/
@[ext]
public structure PreemptiveSchedule {m n : ℕ} (p : Fin m → Fin n → ℝ) where
  /-- List of active execution intervals. -/
  pieces : List (ExecPiece m n)
  /-- Fraction of job `j` processed on machine `i`. -/
  frac : Fin m → Fin n → ℝ
  /-- Fractions are nonnegative. -/
  frac_nonneg : ∀ i j, 0 ≤ frac i j
  /-- Each job is completely processed (`∑_i frac i j = 1`). -/
  frac_sum : ∀ j, ∑ i : Fin m, frac i j = 1
  /-- Each machine processes at most one job at any time. -/
  machine_disjoint : ∀ a b : Fin pieces.length, a ≠ b →
    (pieces[a]).machine = (pieces[b]).machine →
    Disjoint (Set.Ico (pieces[a]).start (pieces[a]).stop)
      (Set.Ico (pieces[b]).start (pieces[b]).stop)
  /-- Each job is processed on at most one machine at any time. -/
  job_disjoint : ∀ a b : Fin pieces.length, a ≠ b →
    (pieces[a]).job = (pieces[b]).job →
    Disjoint (Set.Ico (pieces[a]).start (pieces[a]).stop)
      (Set.Ico (pieces[b]).start (pieces[b]).stop)
  /-- Total duration of job `j` on machine `i` equals `frac i j * p i j`. -/
  duration_eq : ∀ i j,
    (∑ k : Fin pieces.length with (pieces[k]).machine = i ∧ (pieces[k]).job = j,
      ((pieces[k]).stop - (pieces[k]).start)) = frac i j * p i j

/-- Load `L_i^S` of machine `i` under a preemptive schedule: the completion time of the last
piece assigned to machine `i` (or `0` if none). -/
noncomputable def PreemptiveSchedule.load {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) (i : Fin m) : ℝ :=
  S.pieces.foldr (fun e acc ↦ if e.machine = i then max e.stop acc else acc) 0

private theorem foldr_max_nonneg {m n : ℕ} (l : List (ExecPiece m n)) (i : Fin m) :
    0 ≤ l.foldr (fun e acc ↦ if e.machine = i then max e.stop acc else acc) 0 := by
  induction l with
  | nil => exact le_rfl
  | cons e rest ih =>
    dsimp only [List.foldr]
    split_ifs
    · exact le_max_of_le_right ih
    · exact ih

private theorem foldr_max_ge_mem {m n : ℕ} (l : List (ExecPiece m n)) (i : Fin m)
    {e : ExecPiece m n} (he : e ∈ l) (hm : e.machine = i) :
    e.stop ≤ l.foldr (fun e acc ↦ if e.machine = i then max e.stop acc else acc) 0 := by
  induction l with
  | nil => simp at he
  | cons hd tl ih =>
    dsimp only [List.foldr]
    rcases List.mem_cons.mp he with rfl | htl
    · simp only [hm, ↓reduceIte]
      exact le_max_left _ _
    · split_ifs
      · exact le_max_of_le_right (ih htl)
      · exact ih htl

private theorem foldr_max_le {m n : ℕ} (l : List (ExecPiece m n)) (i : Fin m) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ e ∈ l, e.machine = i → e.stop ≤ B) :
    l.foldr (fun e acc ↦ if e.machine = i then max e.stop acc else acc) 0 ≤ B := by
  induction l with
  | nil => exact hB
  | cons hd tl ih =>
    dsimp only [List.foldr]
    split_ifs with hm
    · exact max_le (h hd List.mem_cons_self hm)
        (ih fun e he hem ↦ h e (List.mem_cons_of_mem _ he) hem)
    · exact ih fun e he hem ↦ h e (List.mem_cons_of_mem _ he) hem

/-- Preemptive machine loads are nonnegative. -/
theorem PreemptiveSchedule.load_nonneg {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) (i : Fin m) : 0 ≤ S.load i :=
  foldr_max_nonneg S.pieces i

/-- Every piece executed on machine `i` finishes by `S.load i`. -/
theorem PreemptiveSchedule.stop_le_load {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) {i : Fin m} (k : Fin S.pieces.length)
    (hm : (S.pieces[k]).machine = i) :
    (S.pieces[k]).stop ≤ S.load i :=
  foldr_max_ge_mem S.pieces i (List.getElem_mem k.isLt) hm

/-- If every piece on machine `i` finishes by `B ≥ 0`, then `S.load i ≤ B`. -/
theorem PreemptiveSchedule.load_le {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) (i : Fin m) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k : Fin S.pieces.length, (S.pieces[k]).machine = i → (S.pieces[k]).stop ≤ B) :
    S.load i ≤ B :=
  foldr_max_le S.pieces i hB fun e he hm ↦ by
    rcases List.getElem_of_mem he with ⟨idx, hidx, rfl⟩
    exact h ⟨idx, hidx⟩ hm

/-- A fractional schedule (`FP`): each job `j` is partitioned into fractions `frac i j ≥ 0`
summing to `1` across machines, processed concurrently on different machines. -/
@[ext]
public structure FractionalSchedule (m n : ℕ) where
  /-- Fraction of job `j` assigned to machine `i`. -/
  frac : Fin m → Fin n → ℝ
  /-- Fractions are nonnegative. -/
  frac_nonneg : ∀ i j, 0 ≤ frac i j
  /-- Fractions of each job sum to `1`. -/
  frac_sum : ∀ j, ∑ i : Fin m, frac i j = 1

/-- Load of machine `i` under a fractional schedule. -/
def FractionalSchedule.load {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (S : FractionalSchedule m n) (i : Fin m) : ℝ :=
  ∑ j : Fin n, S.frac i j * p i j

/-- Formula for the machine load under a fractional schedule. -/
theorem FractionalSchedule.load_eq_sum {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (S : FractionalSchedule m n) (i : Fin m) :
    S.load p i = ∑ j : Fin n, S.frac i j * p i j := by
  rfl

/-- Fractional machine loads are nonnegative when `0 ≤ p`. -/
theorem FractionalSchedule.load_nonneg {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (S : FractionalSchedule m n) (i : Fin m) :
    0 ≤ S.load p i :=
  sum_nonneg fun j _ ↦ mul_nonneg (S.frac_nonneg i j) (hp i j)

/-- For identical machines, total fractional load equals total processing time. -/
theorem FractionalSchedule.sum_load_identical {m n : ℕ} (p : Fin n → ℝ)
    (S : FractionalSchedule m n) :
    ∑ i : Fin m, S.load (fun _ j ↦ p j) i = ∑ j : Fin n, p j := by
  simp only [FractionalSchedule.load]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_mul, S.frac_sum j, one_mul]

/-- For related machines, weighted fractional load `∑_i s_i L_i^S` equals `∑_j p_j`. -/
theorem FractionalSchedule.sum_speed_mul_load_related {m n : ℕ} (s : RelatedSpeeds m)
    (p : Fin n → ℝ) (S : FractionalSchedule m n) :
    ∑ i : Fin m, s.speed i * S.load (fun i j ↦ p j / s.speed i) i = ∑ j : Fin n, p j := by
  simp only [FractionalSchedule.load, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin m, s.speed i * (S.frac i j * (p j / s.speed i)) = S.frac i j * p j := by
    intro i
    have hs : s.speed i ≠ 0 := ne_of_gt (s.speed_pos i)
    field_simp
  simp_rw [hterm, ← sum_mul, S.frac_sum j, one_mul]

/-! ### Load-vector sets and problem-level `SAR` / `WAR` definitions -/

/-- Set of load vectors of all feasible non-preemptive schedules for an instance `I`. -/
def loadSetNP {m : ℕ} (I : UnrelatedInstance m) : Set (Fin m → ℝ) :=
  {L | ∃ S : NonPreemptiveSchedule m I.n, L = S.load I.p}

/-- Set of load vectors of all feasible preemptive schedules for an instance `I`. -/
def loadSetPP {m : ℕ} (I : UnrelatedInstance m) : Set (Fin m → ℝ) :=
  {L | ∃ S : PreemptiveSchedule I.p, L = S.load}

/-- Set of load vectors of all feasible fractional schedules for an instance `I`. -/
def loadSetFP {m : ℕ} (I : UnrelatedInstance m) : Set (Fin m → ℝ) :=
  {L | ∃ S : FractionalSchedule m I.n, L = S.load I.p}

/-- Membership characterization for `loadSetNP I`. -/
theorem mem_loadSetNP_iff {m : ℕ} {I : UnrelatedInstance m} {L : Fin m → ℝ} :
    L ∈ loadSetNP I ↔ ∃ S : NonPreemptiveSchedule m I.n, L = S.load I.p :=
  Iff.rfl

/-- Membership characterization for `loadSetPP I`. -/
theorem mem_loadSetPP_iff {m : ℕ} {I : UnrelatedInstance m} {L : Fin m → ℝ} :
    L ∈ loadSetPP I ↔ ∃ S : PreemptiveSchedule I.p, L = S.load :=
  Iff.rfl

/-- Membership characterization for `loadSetFP I`. -/
theorem mem_loadSetFP_iff {m : ℕ} {I : UnrelatedInstance m} {L : Fin m → ℝ} :
    L ∈ loadSetFP I ↔ ∃ S : FractionalSchedule m I.n, L = S.load I.p :=
  Iff.rfl

/-- Every load vector in `loadSetNP I` is nonnegative. -/
theorem loadSetNP_nonneg {m : ℕ} (I : UnrelatedInstance m) {L : Fin m → ℝ}
    (hL : L ∈ loadSetNP I) (i : Fin m) : 0 ≤ L i := by
  rcases hL with ⟨S, rfl⟩
  exact S.load_nonneg I.p_nonneg i

/-- Every load vector in `loadSetPP I` is nonnegative. -/
theorem loadSetPP_nonneg {m : ℕ} (I : UnrelatedInstance m) {L : Fin m → ℝ}
    (hL : L ∈ loadSetPP I) (i : Fin m) : 0 ≤ L i := by
  rcases hL with ⟨S, rfl⟩
  exact S.load_nonneg i

/-- Every load vector in `loadSetFP I` is nonnegative. -/
theorem loadSetFP_nonneg {m : ℕ} (I : UnrelatedInstance m) {L : Fin m → ℝ}
    (hL : L ∈ loadSetFP I) (i : Fin m) : 0 ≤ L i := by
  rcases hL with ⟨S, rfl⟩
  exact S.load_nonneg I.p_nonneg i

/-- Strong simultaneous approximation ratio `SAR(Pm(NP))`. -/
noncomputable def sarPmNP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m, bestCoordRatio (loadSetNP I.toUnrelated)

/-- Strong simultaneous approximation ratio `SAR(Pm(PP))`. -/
noncomputable def sarPmPP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m, bestCoordRatio (loadSetPP I.toUnrelated)

/-- Strong simultaneous approximation ratio `SAR(Pm(FP))`. -/
noncomputable def sarPmFP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m, bestCoordRatio (loadSetFP I.toUnrelated)

/-- Strong simultaneous approximation ratio `SAR(Qm(NP))` for fixed machine speeds `s`. -/
noncomputable def sarQmNPFixed {m : ℕ} (s : RelatedSpeeds m) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m,
    bestCoordRatio (loadSetNP (RelatedInstance.ofIdentical s I).toUnrelated)

/-- Strong simultaneous approximation ratio `SAR(Qm(PP))` for fixed machine speeds `s`. -/
noncomputable def sarQmPPFixed {m : ℕ} (s : RelatedSpeeds m) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m,
    bestCoordRatio (loadSetPP (RelatedInstance.ofIdentical s I).toUnrelated)

/-- Strong simultaneous approximation ratio `SAR(Qm(FP))` for fixed machine speeds `s`. -/
noncomputable def sarQmFPFixed {m : ℕ} (s : RelatedSpeeds m) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m,
    bestCoordRatio (loadSetFP (RelatedInstance.ofIdentical s I).toUnrelated)

/-- Strong simultaneous approximation ratio `SAR(Rm(NP))`. -/
noncomputable def sarRmNP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : UnrelatedInstance m, bestCoordRatio (loadSetNP I)

/-- Strong simultaneous approximation ratio `SAR(Rm(PP))`. -/
noncomputable def sarRmPP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : UnrelatedInstance m, bestCoordRatio (loadSetPP I)

/-- Strong simultaneous approximation ratio `SAR(Rm(FP))`. -/
noncomputable def sarRmFP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : UnrelatedInstance m, bestCoordRatio (loadSetFP I)

/-- Weak simultaneous approximation ratio `WAR(Pm(NP))`. -/
noncomputable def warPmNP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m, bestPrefixRatio (loadSetNP I.toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Pm(PP))`. -/
noncomputable def warPmPP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m, bestPrefixRatio (loadSetPP I.toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Pm(FP))`. -/
noncomputable def warPmFP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m, bestPrefixRatio (loadSetFP I.toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Qm(NP))` for fixed machine speeds `s`. -/
noncomputable def warQmNPFixed {m : ℕ} (s : RelatedSpeeds m) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m,
    bestPrefixRatio (loadSetNP (RelatedInstance.ofIdentical s I).toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Qm(PP))` for fixed machine speeds `s`. -/
noncomputable def warQmPPFixed {m : ℕ} (s : RelatedSpeeds m) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m,
    bestPrefixRatio (loadSetPP (RelatedInstance.ofIdentical s I).toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Qm(FP))` for fixed machine speeds `s`. -/
noncomputable def warQmFPFixed {m : ℕ} (s : RelatedSpeeds m) : ℝ≥0∞ :=
  ⨆ I : IdenticalInstance m,
    bestPrefixRatio (loadSetFP (RelatedInstance.ofIdentical s I).toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Qm(NP))` when machine speeds are part of input. -/
noncomputable def warQmNP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : RelatedInstance m, bestPrefixRatio (loadSetNP I.toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Qm(PP))` when machine speeds are part of input. -/
noncomputable def warQmPP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : RelatedInstance m, bestPrefixRatio (loadSetPP I.toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Qm(FP))` when machine speeds are part of input. -/
noncomputable def warQmFP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : RelatedInstance m, bestPrefixRatio (loadSetFP I.toUnrelated)

/-- Weak simultaneous approximation ratio `WAR(Rm(NP))`. -/
noncomputable def warRmNP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : UnrelatedInstance m, bestPrefixRatio (loadSetNP I)

/-- Weak simultaneous approximation ratio `WAR(Rm(PP))`. -/
noncomputable def warRmPP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : UnrelatedInstance m, bestPrefixRatio (loadSetPP I)

/-- Weak simultaneous approximation ratio `WAR(Rm(FP))`. -/
noncomputable def warRmFP (m : ℕ) : ℝ≥0∞ :=
  ⨆ I : UnrelatedInstance m, bestPrefixRatio (loadSetFP I)

/-- `warQmNP m` equals the supremum of `warQmNPFixed s` over all machine speed vectors `s`. -/
theorem warQmNP_eq_iSup_fixed (m : ℕ) :
    warQmNP m = ⨆ s : RelatedSpeeds m, warQmNPFixed s := by
  apply le_antisymm
  · refine iSup_le fun I ↦ ?_
    refine le_iSup_of_le I.speeds ?_
    exact le_iSup_of_le ⟨I.n, I.p, I.p_nonneg⟩ le_rfl
  · refine iSup_le fun s ↦ iSup_le fun I ↦ ?_
    exact le_iSup_of_le (RelatedInstance.ofIdentical s I) le_rfl

/-- `warQmPP m` equals the supremum of `warQmPPFixed s` over all machine speed vectors `s`. -/
theorem warQmPP_eq_iSup_fixed (m : ℕ) :
    warQmPP m = ⨆ s : RelatedSpeeds m, warQmPPFixed s := by
  apply le_antisymm
  · refine iSup_le fun I ↦ ?_
    refine le_iSup_of_le I.speeds ?_
    exact le_iSup_of_le ⟨I.n, I.p, I.p_nonneg⟩ le_rfl
  · refine iSup_le fun s ↦ iSup_le fun I ↦ ?_
    exact le_iSup_of_le (RelatedInstance.ofIdentical s I) le_rfl

/-- `warQmFP m` equals the supremum of `warQmFPFixed s` over all machine speed vectors `s`. -/
theorem warQmFP_eq_iSup_fixed (m : ℕ) :
    warQmFP m = ⨆ s : RelatedSpeeds m, warQmFPFixed s := by
  apply le_antisymm
  · refine iSup_le fun I ↦ ?_
    refine le_iSup_of_le I.speeds ?_
    exact le_iSup_of_le ⟨I.n, I.p, I.p_nonneg⟩ le_rfl
  · refine iSup_le fun s ↦ iSup_le fun I ↦ ?_
    exact le_iSup_of_le (RelatedInstance.ofIdentical s I) le_rfl

/-- Every `Qm(NP)` instance is an `Rm(NP)` instance, so `WAR(Qm(NP)) ≤ WAR(Rm(NP))`. -/
theorem warQmNP_le_warRmNP (m : ℕ) : warQmNP m ≤ warRmNP m :=
  iSup_le fun I ↦ le_iSup_of_le I.toUnrelated le_rfl

/-- Every `Qm(PP)` instance is an `Rm(PP)` instance, so `WAR(Qm(PP)) ≤ WAR(Rm(PP))`. -/
theorem warQmPP_le_warRmPP (m : ℕ) : warQmPP m ≤ warRmPP m :=
  iSup_le fun I ↦ le_iSup_of_le I.toUnrelated le_rfl

/-- Every `Qm(FP)` instance is an `Rm(FP)` instance, so `WAR(Qm(FP)) ≤ WAR(Rm(FP))`. -/
theorem warQmFP_le_warRmFP (m : ℕ) : warQmFP m ≤ warRmFP m :=
  iSup_le fun I ↦ le_iSup_of_le I.toUnrelated le_rfl

/-- Supremum formula for `sarPmNP`. -/
theorem sarPmNP_eq_iSup (m : ℕ) :
    sarPmNP m = ⨆ I : IdenticalInstance m, bestCoordRatio (loadSetNP I.toUnrelated) := by rfl

/-- Supremum formula for `sarPmPP`. -/
theorem sarPmPP_eq_iSup (m : ℕ) :
    sarPmPP m = ⨆ I : IdenticalInstance m, bestCoordRatio (loadSetPP I.toUnrelated) := by rfl

/-- Supremum formula for `sarPmFP`. -/
theorem sarPmFP_eq_iSup (m : ℕ) :
    sarPmFP m = ⨆ I : IdenticalInstance m, bestCoordRatio (loadSetFP I.toUnrelated) := by rfl

/-- Supremum formula for `sarQmNPFixed`. -/
theorem sarQmNPFixed_eq_iSup {m : ℕ} (s : RelatedSpeeds m) :
    sarQmNPFixed s = ⨆ I : IdenticalInstance m,
      bestCoordRatio (loadSetNP (RelatedInstance.ofIdentical s I).toUnrelated) := by rfl

/-- Supremum formula for `sarQmPPFixed`. -/
theorem sarQmPPFixed_eq_iSup {m : ℕ} (s : RelatedSpeeds m) :
    sarQmPPFixed s = ⨆ I : IdenticalInstance m,
      bestCoordRatio (loadSetPP (RelatedInstance.ofIdentical s I).toUnrelated) := by rfl

/-- Supremum formula for `sarQmFPFixed`. -/
theorem sarQmFPFixed_eq_iSup {m : ℕ} (s : RelatedSpeeds m) :
    sarQmFPFixed s = ⨆ I : IdenticalInstance m,
      bestCoordRatio (loadSetFP (RelatedInstance.ofIdentical s I).toUnrelated) := by rfl

/-- Supremum formula for `sarRmNP`. -/
theorem sarRmNP_eq_iSup (m : ℕ) :
    sarRmNP m = ⨆ I : UnrelatedInstance m, bestCoordRatio (loadSetNP I) := by rfl

/-- Supremum formula for `sarRmPP`. -/
theorem sarRmPP_eq_iSup (m : ℕ) :
    sarRmPP m = ⨆ I : UnrelatedInstance m, bestCoordRatio (loadSetPP I) := by rfl

/-- Supremum formula for `sarRmFP`. -/
theorem sarRmFP_eq_iSup (m : ℕ) :
    sarRmFP m = ⨆ I : UnrelatedInstance m, bestCoordRatio (loadSetFP I) := by rfl

/-- Supremum formula for `warPmNP`. -/
theorem warPmNP_eq_iSup (m : ℕ) :
    warPmNP m = ⨆ I : IdenticalInstance m, bestPrefixRatio (loadSetNP I.toUnrelated) := by rfl

/-- Supremum formula for `warPmPP`. -/
theorem warPmPP_eq_iSup (m : ℕ) :
    warPmPP m = ⨆ I : IdenticalInstance m, bestPrefixRatio (loadSetPP I.toUnrelated) := by rfl

/-- Supremum formula for `warPmFP`. -/
theorem warPmFP_eq_iSup (m : ℕ) :
    warPmFP m = ⨆ I : IdenticalInstance m, bestPrefixRatio (loadSetFP I.toUnrelated) := by rfl

/-- Supremum formula for `warQmNPFixed`. -/
theorem warQmNPFixed_eq_iSup {m : ℕ} (s : RelatedSpeeds m) :
    warQmNPFixed s = ⨆ I : IdenticalInstance m,
      bestPrefixRatio (loadSetNP (RelatedInstance.ofIdentical s I).toUnrelated) := by rfl

/-- Supremum formula for `warQmPPFixed`. -/
theorem warQmPPFixed_eq_iSup {m : ℕ} (s : RelatedSpeeds m) :
    warQmPPFixed s = ⨆ I : IdenticalInstance m,
      bestPrefixRatio (loadSetPP (RelatedInstance.ofIdentical s I).toUnrelated) := by rfl

/-- Supremum formula for `warQmFPFixed`. -/
theorem warQmFPFixed_eq_iSup {m : ℕ} (s : RelatedSpeeds m) :
    warQmFPFixed s = ⨆ I : IdenticalInstance m,
      bestPrefixRatio (loadSetFP (RelatedInstance.ofIdentical s I).toUnrelated) := by rfl

/-- Supremum formula for `warRmNP`. -/
theorem warRmNP_eq_iSup (m : ℕ) :
    warRmNP m = ⨆ I : UnrelatedInstance m, bestPrefixRatio (loadSetNP I) := by rfl

/-- Supremum formula for `warRmPP`. -/
theorem warRmPP_eq_iSup (m : ℕ) :
    warRmPP m = ⨆ I : UnrelatedInstance m, bestPrefixRatio (loadSetPP I) := by rfl

/-- Supremum formula for `warRmFP`. -/
theorem warRmFP_eq_iSup (m : ℕ) :
    warRmFP m = ⨆ I : UnrelatedInstance m, bestPrefixRatio (loadSetFP I) := by rfl

/-- Preemptive load formula in terms of `List.foldr`. -/
theorem PreemptiveSchedule.load_eq_foldr {m n : ℕ} {p : Fin m → Fin n → ℝ}
    (S : PreemptiveSchedule p) (i : Fin m) :
    S.load i = S.pieces.foldr (fun e acc ↦ if e.machine = i then max e.stop acc else acc) 0 := by
  rfl

end Papers.arxiv_1304_4073

end
