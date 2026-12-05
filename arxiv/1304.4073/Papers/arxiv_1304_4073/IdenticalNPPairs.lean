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
public import Papers.arxiv_1304_4073.IdenticalNPBasic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identical Machines (`Pm(NP)`): Two-Job-Per-Machine Pairing Reduction

Provides the three-step majorization reduction underlying Long Wan's LPT prefix-optimality claim
(`arXiv:1304.4073`, `main.tex:322-401`):

1. `exists_card_le_two_prefixSumLe`: eliminate machines with `≥ 3` jobs when `p_{2m-k} < 2 p_{k-1}`.
2. `exists_separated_prefixSumLe`: separate the `m` largest jobs onto distinct machines.
3. `lptPairVec_prefixSumLe_of_separated`: anti-monotone pairing `lptPairVec` dominates every
   separated two-job-per-machine schedule in `⪯_s`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset

/-- If `k ≤ m`, any schedule `T` placing the `k` jobs on `k` distinct machines is `⪯_s` every
other schedule `R` of the same `k` jobs. -/
theorem prefixSumLe_of_distinct_machines {m k : ℕ} {p : Fin k → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) {T R : NonPreemptiveSchedule m k}
    (hinj : Function.Injective T.assign) :
    prefixSumLe (T.load (fun _ j ↦ p j)) (R.load (fun _ j ↦ p j)) := by
  classical
  intro r
  rw [← TauCeti.prefixSum_min r (sortDescVec (T.load (fun _ j ↦ p j))),
    ← TauCeti.prefixSum_min r (sortDescVec (R.load (fun _ j ↦ p j)))]
  set r' := min r m
  have hr' : r' ≤ m := min_le_right r m
  rcases exists_finset_card_sum_eq_prefixSum_sortDescVec (T.load (fun _ j ↦ p j)) hr' with
    ⟨s, hs_card, hs_sum⟩
  rw [← hs_sum]
  let J : Finset (Fin k) := univ.filter (fun j : Fin k ↦ T.assign j ∈ s)
  have hJ_card : J.card ≤ r' := by
    have hsub : J.image T.assign ⊆ s := by
      intro i hi
      rcases mem_image.mp hi with ⟨j, hj, rfl⟩
      exact (mem_filter.mp hj).2
    calc J.card = (J.image T.assign).card := (card_image_of_injective _ hinj).symm
      _ ≤ s.card := card_le_card hsub
      _ = r' := hs_card
  have hT_eq : ∑ i ∈ s, T.load (fun _ j ↦ p j) i = ∑ j ∈ J, p j := by
    simp_rw [NonPreemptiveSchedule.load_eq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := J) (g := T.assign) (t := s)
      (fun j hj ↦ (mem_filter.mp hj).2)]
    refine sum_congr rfl fun i hi ↦ sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [J, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ hi, h⟩, fun h ↦ h.2⟩
  let M : Finset (Fin m) := J.image R.assign
  have hM_card : M.card ≤ r' := (card_image_le).trans hJ_card
  have hJ_le_M : ∑ j ∈ J, p j ≤ ∑ i ∈ M, R.load (fun _ j ↦ p j) i := by
    simp_rw [NonPreemptiveSchedule.load_eq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := J) (g := R.assign) (t := M)
      (fun j hj ↦ mem_image_of_mem _ hj)]
    refine sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      (fun j _ _ ↦ hp_nonneg j)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact hj.2
  rw [hT_eq]
  exact hJ_le_M.trans (sum_finset_le_prefixSum_sortDescVec_of_nonneg
    (R.load_nonneg fun _ j ↦ hp_nonneg j) hM_card)

/-- Pairing vector for `m < k ≤ 2m`: machines `0..2m-k-1` get single jobs `p 0..p (2m-k-1)`,
and machines `i ≥ 2m-k` get `p i + p (2m - 1 - i)`. -/
def lptPairVec (m k : ℕ) (p : Fin k → ℝ) (hmk : m < k) (hk2m : k ≤ 2 * m) :
    Fin m → ℝ :=
  fun i ↦ p ⟨i.val, by omega⟩ +
    if h : 2 * m - k ≤ i.val then p ⟨2 * m - 1 - i.val, by omega⟩ else 0

/-- Coordinate formula for `lptPairVec`. -/
theorem lptPairVec_apply (m k : ℕ) (p : Fin k → ℝ) (hmk : m < k) (hk2m : k ≤ 2 * m) (i : Fin m) :
    lptPairVec m k p hmk hk2m i = p ⟨i.val, by omega⟩ +
      if h : 2 * m - k ≤ i.val then p ⟨2 * m - 1 - i.val, by omega⟩ else 0 := by
  rfl

/-- Two vectors with equal multiset of entries have identical non-increasing sortings. -/
theorem sortDescVec_eq_of_map_eq {m : ℕ} {x y : Fin m → ℝ}
    (h : univ.val.map x = univ.val.map y) : sortDescVec x = sortDescVec y := by
  classical
  have hcount : ∀ a : ℝ, (univ.filter fun i : Fin m ↦ a ≤ sortDescVec x i).card =
      (univ.filter fun i : Fin m ↦ a ≤ sortDescVec y i).card := by
    intro a
    have hx : (univ.filter fun i : Fin m ↦ a ≤ sortDescVec x i).card =
        (univ.filter fun i : Fin m ↦ a ≤ x i).card := by
      refine card_nbij (Tuple.sortDesc x) (fun i hi ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
        rwa [sortDescVec_apply] at hi) (fun _ _ _ _ h' ↦ (Tuple.sortDesc x).injective h')
        (fun j hj ↦ ⟨(Tuple.sortDesc x).symm j, by
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
          rw [sortDescVec_apply, Equiv.apply_symm_apply]
          exact hj, by simp⟩)
    have hy : (univ.filter fun i : Fin m ↦ a ≤ sortDescVec y i).card =
        (univ.filter fun i : Fin m ↦ a ≤ y i).card := by
      refine card_nbij (Tuple.sortDesc y) (fun i hi ↦ by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
        rwa [sortDescVec_apply] at hi) (fun _ _ _ _ h' ↦ (Tuple.sortDesc y).injective h')
        (fun j hj ↦ ⟨(Tuple.sortDesc y).symm j, by
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
          rw [sortDescVec_apply, Equiv.apply_symm_apply]
          exact hj, by simp⟩)
    rw [hx, hy]
    have h1 : (univ.filter fun i : Fin m ↦ a ≤ x i).card =
        ((univ.val.map x).filter fun v ↦ a ≤ v).card := by
      rw [Finset.card, Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
    have h2 : (univ.filter fun i : Fin m ↦ a ≤ y i).card =
        ((univ.val.map y).filter fun v ↦ a ≤ v).card := by
      rw [Finset.card, Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1, h2, h]
  ext i
  apply le_antisymm
  · rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (antitone_sortDescVec y), ← hcount,
      Tuple.lt_card_ge_iff_apply_ge_of_antitone (antitone_sortDescVec x)]
  · rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone (antitone_sortDescVec x), hcount,
      Tuple.lt_card_ge_iff_apply_ge_of_antitone (antitone_sortDescVec y)]

/-- Pure-vector pairing optimality: for antitone `a, b : Fin m → ℝ` and any permutation `σ`,
the anti-monotone pairing `i ↦ a i + b i.rev` is `⪯_s` `i ↦ a i + b (σ i)`. -/
private theorem prefixSumLe_antitone_add_rev_perm {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (σ : Equiv.Perm (Fin m)) :
    prefixSumLe (fun i ↦ a i + b i.rev) (fun i ↦ a i + b (σ i)) := by
  suffices h : ∀ d : ℕ, d ≤ m → ∀ τ : Equiv.Perm (Fin m),
      (∀ i : Fin m, d ≤ i.val → τ i = i.rev) →
      prefixSumLe (fun i ↦ a i + b i.rev) (fun i ↦ a i + b (τ i)) by
    exact h m le_rfl σ (fun i hi ↦ absurd i.isLt (not_lt_of_ge hi))
  intro d
  induction d with
  | zero =>
    intro _ τ hτ
    have heq : (fun i ↦ a i + b (τ i)) = (fun i ↦ a i + b i.rev) := by
      ext i; rw [hτ i (Nat.zero_le _)]
    rw [heq]
    exact prefixSumLe_refl _
  | succ d ih =>
    intro hd τ hτ
    let u : Fin m := ⟨d, by omega⟩
    let target : Fin m := u.rev
    let x : Fin m := τ.symm target
    have hτx : τ x = target := τ.apply_symm_apply target
    by_cases hxu : x = u
    · refine ih (by omega) τ fun i hi ↦ ?_
      rcases eq_or_lt_of_le hi with heq | hlt
      · have hiu : i = u := Fin.ext heq.symm
        rw [hiu]
        conv_lhs => rw [← hxu]
        exact hτx
      · exact hτ i hlt
    · have hx_lt : x.val < d := by
        by_contra hge
        push Not at hge
        have hgt : d + 1 ≤ x.val := by
          have : x.val ≠ d := fun h ↦ hxu (Fin.ext h)
          omega
        have h1 : τ x = x.rev := hτ x hgt
        have h2 : x.rev = u.rev := h1.symm.trans hτx
        have h3 : x = u := Fin.rev_injective h2
        exact hxu h3
      have hτu_ge : target.val ≤ (τ u).val := by
        by_contra hlt
        push Not at hlt
        let w : Fin m := (τ u).rev
        have hw_ge : d + 1 ≤ w.val := by
          simp only [w, Fin.val_rev, target, u] at hlt ⊢
          omega
        have hτw : τ w = w.rev := hτ w hw_ge
        have hτw' : τ w = τ u := by simpa [w] using hτw
        have hwu : w = u := τ.injective hτw'
        have := congrArg Fin.val hwu
        simp only [u] at this
        omega
      let τ' : Equiv.Perm (Fin m) := (Equiv.swap x u).trans τ
      have hstep : prefixSumLe (fun i ↦ a i + b (τ' i)) (fun i ↦ a i + b (τ i)) := by
        refine prefixSumLe_of_two_coord_transfer hxu (fun z hzx hzu ↦ ?_) ?_ ?_ ?_
        · simp [τ', Equiv.swap_apply_of_ne_of_ne hzx hzu]
        · have h1 : τ' x = τ u := by simp [τ']
          have h2 : b (τ u) ≤ b target := hb (Fin.le_def.mpr hτu_ge)
          rw [h1, hτx]
          exact le_max_of_le_left (by linarith)
        · have h1 : τ' u = target := by simp [τ', hτx]
          have h2 : a u ≤ a x := ha (Fin.le_def.mpr (by dsimp [u]; omega))
          rw [h1, hτx]
          exact le_max_of_le_left (by linarith)
        · have h1 : τ' x = τ u := by simp [τ']
          have h2 : τ' u = target := by simp [τ', hτx]
          rw [h1, h2, hτx]
          linarith
      have hinv : ∀ i : Fin m, d ≤ i.val → τ' i = i.rev := by
        intro i hi
        rcases eq_or_lt_of_le hi with heq | hlt
        · have hiu : i = u := Fin.ext heq.symm
          rw [hiu]
          simp [τ', hτx, target]
        · have hix : i ≠ x := fun h ↦ by rw [h] at hlt; omega
          have hiu : i ≠ u := fun h ↦ by rw [h] at hlt; simp [u] at hlt
          simp only [τ', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hix hiu]
          exact hτ i hlt
      exact prefixSumLe_trans (ih (by omega) τ' hinv) hstep

/-- Step 3 of the `s(T) = 1` claim: if `R₂` has `≤ 2` jobs per machine and places
`J_0, ..., J_{m-1}` on distinct machines, then `lptPairVec ⪯_s L(R₂)`. -/
theorem lptPairVec_prefixSumLe_of_separated {m k : ℕ} {p : Fin k → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ j, 0 ≤ p j) (hmk : m < k) (hk2m : k ≤ 2 * m)
    (R₂ : NonPreemptiveSchedule m k)
    (hcard2 : ∀ i : Fin m, (univ.filter fun j : Fin k ↦ R₂.assign j = i).card ≤ 2)
    (hsep : ∀ j₁ j₂ : Fin k, j₁.val < m → j₂.val < m → R₂.assign j₁ = R₂.assign j₂ → j₁ = j₂) :
    prefixSumLe (lptPairVec m k p hmk hk2m) (R₂.load (fun _ j ↦ p j)) := by
  classical
  let fπ : Fin m → Fin m := fun i ↦ R₂.assign ⟨i.val, by omega⟩
  have hfπ_inj : Function.Injective fπ := fun a b hab ↦
    Fin.ext (congrArg (fun x : Fin k ↦ x.val)
      (hsep ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ a.isLt b.isLt hab))
  let π : Equiv.Perm (Fin m) :=
    Equiv.ofBijective fπ ((Fintype.bijective_iff_injective_and_card fπ).mpr ⟨hfπ_inj, rfl⟩)
  let a : Fin m → ℝ := fun i ↦ p ⟨i.val, by omega⟩
  have ha_anti : Antitone a := fun u v huv ↦ hp_anti (Fin.le_def.mpr (Fin.le_def.mp huv))
  let q : Fin m → ℝ := fun r ↦ if h : m + r.val < k then p ⟨m + r.val, h⟩ else 0
  have hq_anti : Antitone q := by
    intro u v huv
    simp only [q]
    have huv' : u.val ≤ v.val := Fin.le_def.mp huv
    split_ifs with hv hu
    · exact hp_anti (Fin.le_def.mpr (by dsimp only; omega))
    · exfalso; omega
    · exact hp_nonneg _
    · exact le_rfl
  let smallToIdx : Fin (k - m) → Fin m := fun r ↦ π.symm (R₂.assign ⟨m + r.val, by omega⟩)
  have hsmall_inj : Function.Injective smallToIdx := by
    intro r₁ r₂ hr
    by_contra hne
    have hmeq : R₂.assign ⟨m + r₁.val, by omega⟩ = R₂.assign ⟨m + r₂.val, by omega⟩ :=
      π.symm.injective hr
    let i := smallToIdx r₁
    let M : Finset (Fin k) := {⟨i.val, by omega⟩, ⟨m + r₁.val, by omega⟩, ⟨m + r₂.val, by omega⟩}
    have hsub : M ⊆ univ.filter (fun j : Fin k ↦ R₂.assign j = π i) := by
      intro j hj
      simp only [M, mem_insert, mem_singleton] at hj
      simp only [mem_filter, mem_univ, true_and]
      rcases hj with rfl | rfl | rfl
      · rfl
      · exact (π.apply_symm_apply _).symm
      · exact hmeq.symm.trans (π.apply_symm_apply _).symm
    have hne1 : (⟨i.val, by omega⟩ : Fin k) ≠ ⟨m + r₁.val, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hne2 : (⟨i.val, by omega⟩ : Fin k) ≠ ⟨m + r₂.val, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hne3 : (⟨m + r₁.val, by omega⟩ : Fin k) ≠ ⟨m + r₂.val, by omega⟩ := by
      intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
    have hcardM : M.card = 3 := by
      rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3]
    have hle := (card_le_card hsub).trans (hcard2 (π i))
    omega
  let imgS : Finset (Fin m) := univ.image smallToIdx
  let lowR : Finset (Fin m) := univ.filter (fun r : Fin m ↦ r.val < k - m)
  have himg_card : imgS.card = k - m := by
    rw [card_image_of_injective _ hsmall_inj, card_fin]
  have hlow_card : lowR.card = k - m := by
    have hEq : lowR = (Finset.range (k - m)).attach.image
        (fun y ↦ ⟨y.1, by have := Finset.mem_range.mp y.2; omega⟩) := by
      ext r
      simp only [lowR, mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
      constructor
      · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr hr⟩, rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
    rw [hEq, card_image_of_injective]
    · simp
    · intro u v h; exact Subtype.ext (congrArg Fin.val h)
  have hcomp_card : (univ \ imgS).card = (univ \ lowR).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
      himg_card, hlow_card]
  let eComp : {i : Fin m // i ∈ univ \ imgS} ≃ {r : Fin m // r ∈ univ \ lowR} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcomp_card])
  let fσ : Fin m → Fin m := fun i ↦
    if hi : i ∈ imgS then
      ⟨(mem_image.mp hi).choose.val, by omega⟩
    else (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩).1
  have hfσ_small : ∀ r : Fin (k - m), fσ (smallToIdx r) = ⟨r.val, by omega⟩ := by
    intro r
    have hmem : smallToIdx r ∈ imgS := mem_image_of_mem _ (mem_univ r)
    simp only [fσ, hmem, ↓reduceDIte]
    have hspec := (mem_image.mp hmem).choose_spec.2
    exact Fin.ext (congrArg (fun x : Fin (k - m) ↦ x.val) (hsmall_inj hspec))
  have hfσ_inj : Function.Injective fσ := by
    intro i₁ i₂ heq
    dsimp only [fσ] at heq
    split_ifs at heq with h1 h2 h2'
    · have hspec1 := (mem_image.mp h1).choose_spec.2
      have hspec2 := (mem_image.mp h2).choose_spec.2
      have hch : (mem_image.mp h1).choose = (mem_image.mp h2).choose :=
        Fin.ext (congrArg (fun x : Fin m ↦ x.val) heq)
      rw [← hspec1, ← hspec2, hch]
    · exfalso
      have hmem := (eComp ⟨i₂, mem_sdiff.mpr ⟨mem_univ i₂, h2⟩⟩).2
      rw [← heq] at hmem
      simp [lowR] at hmem
    · exfalso
      have hmem := (eComp ⟨i₁, mem_sdiff.mpr ⟨mem_univ i₁, h1⟩⟩).2
      rw [heq] at hmem
      simp [lowR] at hmem
    · have := eComp.injective (Subtype.ext heq)
      exact congrArg Subtype.val this
  let σ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective fσ ((Fintype.bijective_iff_injective_and_card fσ).mpr ⟨hfσ_inj, rfl⟩)
  have hload_eq : (R₂.load (fun _ j ↦ p j)) ∘ π = fun i ↦ a i + q (σ i) := by
    ext i
    rw [Function.comp_apply, NonPreemptiveSchedule.load_eq_sum]
    dsimp only [a, q]
    by_cases hi : i ∈ imgS
    · rcases mem_image.mp hi with ⟨r, _, hr_eq⟩
      have hσi : σ i = ⟨r.val, by omega⟩ := by
        rw [← hr_eq]; exact hfσ_small r
      have hfilt : (univ.filter fun j : Fin k ↦ R₂.assign j = π i) =
          {⟨i.val, by omega⟩, ⟨m + r.val, by omega⟩} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · intro hj
          by_cases hjm : j.val < m
          · left
            exact hsep j ⟨i.val, by omega⟩ hjm i.isLt (hj.trans rfl)
          · right
            let r' : Fin (k - m) := ⟨j.val - m, by omega⟩
            have hj_eq : j = ⟨m + r'.val, by omega⟩ := Fin.ext (by simp [r']; omega)
            have hsm : smallToIdx r' = i := by
              simp only [smallToIdx, ← hj_eq, hj, Equiv.symm_apply_apply]
            have hrr' : r' = r := hsmall_inj (hsm.trans hr_eq.symm)
            exact hj_eq.trans (Fin.ext (by simp [hrr']))
        · rintro (rfl | rfl)
          · rfl
          · have : smallToIdx r = i := hr_eq
            simpa [smallToIdx] using congrArg π this
      have hne : (⟨i.val, by omega⟩ : Fin k) ≠ ⟨m + r.val, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have hlt : m + r.val < k := by omega
      rw [hfilt, sum_pair hne, hσi]
      simp only [hlt, ↓reduceDIte]
    · have hσ_ge : k - m ≤ (σ i).val := by
        have hmem := (eComp ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩).2
        simp only [mem_sdiff, mem_univ, lowR, mem_filter, true_and, not_lt] at hmem
        simpa [σ, fσ, hi] using hmem
      have hfilt : (univ.filter fun j : Fin k ↦ R₂.assign j = π i) = {⟨i.val, by omega⟩} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hj
          by_cases hjm : j.val < m
          · exact hsep j ⟨i.val, by omega⟩ hjm i.isLt hj
          · exfalso
            let r' : Fin (k - m) := ⟨j.val - m, by omega⟩
            have hj_eq : j = ⟨m + r'.val, by omega⟩ := Fin.ext (by simp [r']; omega)
            have hsm : smallToIdx r' = i := by
              simp only [smallToIdx, ← hj_eq, hj, Equiv.symm_apply_apply]
            exact hi (mem_image.mpr ⟨r', mem_univ _, hsm⟩)
        · rintro rfl; rfl
      have hnot : ¬ m + (σ i).val < k := by omega
      rw [hfilt, sum_singleton]
      simp only [hnot, ↓reduceDIte, add_zero]
  have hpair_eq : lptPairVec m k p hmk hk2m = fun i ↦ a i + q i.rev := by
    ext i
    simp only [lptPairVec, a, q, Fin.val_rev]
    congr 1
    by_cases h : 2 * m - k ≤ i.val
    · have hlt : m + (m - (i.val + 1)) < k := by omega
      simp only [h, hlt, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · have hnot : ¬ m + (m - (i.val + 1)) < k := by omega
      simp only [h, hnot, ↓reduceDIte]
  rw [hpair_eq, ← prefixSumLe_comp_perm_right π, hload_eq]
  exact prefixSumLe_antitone_add_rev_perm ha_anti hq_anti σ

/-- Step 2 of the `s(T) = 1` claim: from any schedule `R₁` with `≤ 2` jobs per machine, obtain
`R₂` with `≤ 2` jobs per machine, `J_0, ..., J_{m-1}` on distinct machines, and
`L(R₂) ⪯_s L(R₁)`. -/
theorem exists_separated_prefixSumLe {m k : ℕ} {p : Fin k → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ j, 0 ≤ p j) (hmk : m < k)
    (R₁ : NonPreemptiveSchedule m k)
    (hcard2 : ∀ i : Fin m, (univ.filter fun j : Fin k ↦ R₁.assign j = i).card ≤ 2) :
    ∃ R₂ : NonPreemptiveSchedule m k,
      (∀ i : Fin m, (univ.filter fun j : Fin k ↦ R₂.assign j = i).card ≤ 2) ∧
      (∀ j₁ j₂ : Fin k, j₁.val < m → j₂.val < m → R₂.assign j₁ = R₂.assign j₂ → j₁ = j₂) ∧
      prefixSumLe (R₂.load (fun _ j ↦ p j)) (R₁.load (fun _ j ↦ p j)) := by
  classical
  let missing : NonPreemptiveSchedule m k → ℕ := fun R ↦
    m - ((univ.filter fun j : Fin k ↦ j.val < m).image R.assign).card
  suffices h : ∀ d : ℕ, ∀ R : NonPreemptiveSchedule m k,
      missing R = d →
      (∀ i : Fin m, (univ.filter fun j : Fin k ↦ R.assign j = i).card ≤ 2) →
      ∃ R₂ : NonPreemptiveSchedule m k,
        (∀ i : Fin m, (univ.filter fun j : Fin k ↦ R₂.assign j = i).card ≤ 2) ∧
        (∀ j₁ j₂ : Fin k, j₁.val < m → j₂.val < m → R₂.assign j₁ = R₂.assign j₂ → j₁ = j₂) ∧
        prefixSumLe (R₂.load (fun _ j ↦ p j)) (R.load (fun _ j ↦ p j)) by
    exact h (missing R₁) R₁ rfl hcard2
  intro d
  induction d with
  | zero =>
    intro R hmiss hcard
    refine ⟨R, hcard, ?_, prefixSumLe_refl _⟩
    let big : Finset (Fin k) := univ.filter (fun j : Fin k ↦ j.val < m)
    have hbig_card : big.card = m := by
      have hEq : big = (Finset.range m).attach.image
          (fun y ↦ ⟨y.1, lt_trans (Finset.mem_range.mp y.2) hmk⟩) := by
        ext j
        simp only [big, mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hEq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have himg_le : (big.image R.assign).card ≤ m := by
      simpa using card_le_univ (big.image R.assign)
    have himg_eq : (big.image R.assign).card = big.card := by
      change m - (big.image R.assign).card = 0 at hmiss
      omega
    have hinj := (card_image_iff (f := R.assign) (s := big)).mp himg_eq
    intro j₁ j₂ h1 h2 heq
    exact hinj (by simp [big, h1]) (by simp [big, h2]) heq
  | succ d ih =>
    intro R hmiss hcard
    let big : Finset (Fin k) := univ.filter (fun j : Fin k ↦ j.val < m)
    have hbig_card : big.card = m := by
      have hEq : big = (Finset.range m).attach.image
          (fun y ↦ ⟨y.1, lt_trans (Finset.mem_range.mp y.2) hmk⟩) := by
        ext j
        simp only [big, mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
        constructor
        · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hEq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have himg_lt : (big.image R.assign).card < m := by
      change m - (big.image R.assign).card = d + 1 at hmiss; omega
    have hne_y : (univ \ big.image R.assign).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_fin]; omega
    rcases hne_y with ⟨y, hy⟩
    have hy_nobig : ∀ j : Fin k, R.assign j = y → m ≤ j.val := by
      intro j hj
      by_contra hlt
      push Not at hlt
      have : y ∈ big.image R.assign := mem_image.mpr ⟨j, by simp [big, hlt], hj⟩
      exact (mem_sdiff.mp hy).2 this
    have hnotinj : ¬ Set.InjOn R.assign big := by
      intro hinj
      have := card_image_of_injOn hinj
      omega
    simp only [Set.InjOn, mem_coe, not_forall, exists_prop] at hnotinj
    rcases hnotinj with ⟨j₁, hj₁, j₂, hj₂, hassign_eq, hjne⟩
    let x := R.assign j₁
    have hx_ne_y : x ≠ y := by
      intro heq
      have h1 : j₁.val < m := (mem_filter.mp hj₁).2
      have h2 := hy_nobig j₁ heq
      omega
    have hx_jobs : (univ.filter fun j : Fin k ↦ R.assign j = x) = {j₁, j₂} := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        by_contra hnot
        have hsub : insert j {j₁, j₂} ⊆ univ.filter (fun j' : Fin k ↦ R.assign j' = x) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          simp only [mem_filter, mem_univ, true_and]
          rcases hz with rfl | rfl | rfl
          · exact hj
          · rfl
          · exact hassign_eq.symm
        have h3 : (insert j ({j₁, j₂} : Finset (Fin k))).card = 3 := by
          rw [card_insert_of_notMem hnot, card_pair hjne]
        have := (card_le_card hsub).trans (hcard x)
        omega
      · rw [card_pair hjne]
        have hsub : ({j₁, j₂} : Finset (Fin k)) ⊆ univ.filter (fun j : Fin k ↦ R.assign j = x) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          simp only [mem_filter, mem_univ, true_and]
          rcases hz with rfl | rfl
          · rfl
          · exact hassign_eq.symm
        have := card_le_card hsub
        rw [card_pair hjne] at this
        have := hcard x
        omega
    have hLx : R.load (fun _ j ↦ p j) x = p j₁ + p j₂ := by
      rw [NonPreemptiveSchedule.load_eq_sum, hx_jobs, sum_pair hjne]
    have hj1_lt : j₁.val < m := (mem_filter.mp hj₁).2
    have hj2_lt : j₂.val < m := (mem_filter.mp hj₂).2
    have hbig_ge_small : ∀ j : Fin k, m ≤ j.val → p j ≤ p j₁ ∧ p j ≤ p j₂ := fun j hj ↦
      ⟨hp_anti (Fin.le_def.mpr (by omega)), hp_anti (Fin.le_def.mpr (by omega))⟩
    let Sy := univ.filter (fun j : Fin k ↦ R.assign j = y)
    by_cases hSy2 : Sy.card = 2
    · rcases card_eq_two.mp hSy2 with ⟨j₃, j₄, hj34, hSy_eq⟩
      have hj3_mem : R.assign j₃ = y := by
        have : j₃ ∈ Sy := by rw [hSy_eq]; simp
        exact (mem_filter.mp this).2
      have hj4_mem : R.assign j₄ = y := by
        have : j₄ ∈ Sy := by rw [hSy_eq]; simp
        exact (mem_filter.mp this).2
      have hj4_ne_j1 : j₄ ≠ j₁ := fun h ↦ hx_ne_y (by rw [h] at hj4_mem; exact hj4_mem)
      have hj4_ne_j2 : j₄ ≠ j₂ := fun h ↦
        hx_ne_y (by rw [h] at hj4_mem; exact hassign_eq.trans hj4_mem)
      let R' : NonPreemptiveSchedule m k :=
        ⟨fun j ↦ if j = j₂ then y else if j = j₄ then x else R.assign j⟩
      have hRx' : (univ.filter fun j : Fin k ↦ R'.assign j = x) = {j₁, j₄} := by
        ext j
        simp only [R', mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        split_ifs with h1 h2
        · subst h1
          refine ⟨fun h ↦ absurd h.symm hx_ne_y, ?_⟩
          rintro (h | h)
          · exact absurd h.symm hjne
          · exact absurd h.symm hj4_ne_j2
        · subst h2; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
        · constructor
          · intro h
            have : j ∈ ({j₁, j₂} : Finset (Fin k)) := by rw [← hx_jobs]; simp [h]
            simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl h1
          · rintro (rfl | rfl)
            · rfl
            · exact absurd rfl h2
      have hRy' : (univ.filter fun j : Fin k ↦ R'.assign j = y) = {j₃, j₂} := by
        ext j
        simp only [R', mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        split_ifs with h1 h2
        · subst h1; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
        · subst h2
          refine ⟨fun h ↦ absurd h hx_ne_y, ?_⟩
          rintro (h | h)
          · exact absurd h.symm hj34
          · exact absurd h hj4_ne_j2
        · constructor
          · intro h
            have : j ∈ ({j₃, j₄} : Finset (Fin k)) := by rw [← hSy_eq]; simp [Sy, h]
            simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl h2
          · rintro (rfl | rfl)
            · exact hj3_mem
            · exact absurd rfl h1
      have hRother : ∀ z : Fin m, z ≠ x → z ≠ y →
          (univ.filter fun j : Fin k ↦ R'.assign j = z) =
          univ.filter (fun j : Fin k ↦ R.assign j = z) := by
        intro z hzx hzy
        ext j
        simp only [R', mem_filter, mem_univ, true_and]
        split_ifs with h1 h2
        · subst h1
          exact ⟨fun h ↦ absurd h.symm hzy, fun h ↦ absurd (hassign_eq.trans h).symm hzx⟩
        · subst h2
          exact ⟨fun h ↦ absurd h.symm hzx, fun h ↦ absurd (hj4_mem.symm.trans h).symm hzy⟩
        · rfl
      have hj3_ne_j2 : j₃ ≠ j₂ := fun h ↦
        hx_ne_y (by rw [h] at hj3_mem; exact hassign_eq.trans hj3_mem)
      have hcard' : ∀ i : Fin m, (univ.filter fun j : Fin k ↦ R'.assign j = i).card ≤ 2 := by
        intro i
        by_cases hix : i = x
        · subst hix; rw [hRx', card_pair hj4_ne_j1.symm]
        · by_cases hiy : i = y
          · subst hiy; rw [hRy', card_pair hj3_ne_j2]
          · rw [hRother i hix hiy]; exact hcard i
      have hLy : R.load (fun _ j ↦ p j) y = p j₃ + p j₄ := by
        rw [NonPreemptiveSchedule.load_eq_sum]
        change ∑ j ∈ Sy, p j = p j₃ + p j₄
        rw [hSy_eq, sum_pair hj34]
      have hLx' : R'.load (fun _ j ↦ p j) x = p j₁ + p j₄ := by
        rw [NonPreemptiveSchedule.load_eq_sum, hRx', sum_pair hj4_ne_j1.symm]
      have hLy' : R'.load (fun _ j ↦ p j) y = p j₃ + p j₂ := by
        rw [NonPreemptiveSchedule.load_eq_sum, hRy', sum_pair hj3_ne_j2]
      have hother : ∀ z : Fin m, z ≠ x → z ≠ y →
          R'.load (fun _ j ↦ p j) z = R.load (fun _ j ↦ p j) z := fun z hzx hzy ↦ by
        rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum,
          hRother z hzx hzy]
      have hp3 := hbig_ge_small j₃ (hy_nobig j₃ hj3_mem)
      have hp4 := hbig_ge_small j₄ (hy_nobig j₄ hj4_mem)
      have hstep : prefixSumLe (R'.load (fun _ j ↦ p j)) (R.load (fun _ j ↦ p j)) :=
        prefixSumLe_of_two_coord_transfer hx_ne_y hother
          (by rw [hLx', hLx]; exact le_max_of_le_left (by linarith [hp4.2]))
          (by rw [hLy', hLx]; exact le_max_of_le_left (by linarith [hp3.1]))
          (by rw [hLx', hLy', hLx, hLy]; linarith)
      have himg' : big.image R'.assign = insert y (big.image R.assign) := by
        ext i
        simp only [mem_image, mem_insert]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj_ne_j4 : j ≠ j₄ := fun h ↦ by
            have := hy_nobig j₄ hj4_mem
            have := (mem_filter.mp hj).2
            rw [h] at this; omega
          simp only [R', hj_ne_j4, ↓reduceIte]
          split_ifs with hj2'
          · exact Or.inl rfl
          · exact Or.inr ⟨j, hj, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨j₂, hj₂, by simp [R']⟩
          · by_cases hjj2 : j = j₂
            · subst hjj2
              exact ⟨j₁, hj₁, by simp [R', hjne, hj4_ne_j1.symm, hassign_eq]⟩
            · have hj_ne_j4 : j ≠ j₄ := fun h ↦ by
                have := hy_nobig j₄ hj4_mem
                have := (mem_filter.mp hj).2
                rw [h] at this; omega
              exact ⟨j, hj, by simp [R', hjj2, hj_ne_j4]⟩
      have hmiss' : missing R' = d := by
        change m - (big.image R.assign).card = d + 1 at hmiss
        change m - (big.image R'.assign).card = d
        rw [himg', card_insert_of_notMem (mem_sdiff.mp hy).2]
        omega
      rcases ih R' hmiss' hcard' with ⟨R₂, h2a, h2b, h2c⟩
      exact ⟨R₂, h2a, h2b, prefixSumLe_trans h2c hstep⟩
    · have hSy_le1 : Sy.card ≤ 1 := by have : Sy.card ≤ 2 := hcard y; omega
      let R' : NonPreemptiveSchedule m k :=
        ⟨fun j ↦ if j = j₂ then y else R.assign j⟩
      have hRx' : (univ.filter fun j : Fin k ↦ R'.assign j = x) = {j₁} := by
        ext j
        simp only [R', mem_filter, mem_univ, true_and, mem_singleton]
        split_ifs with h1
        · subst h1; exact ⟨fun h ↦ absurd h.symm hx_ne_y, fun h ↦ absurd h.symm hjne⟩
        · constructor
          · intro h
            have : j ∈ ({j₁, j₂} : Finset (Fin k)) := by rw [← hx_jobs]; simp [h]
            simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl
            · rfl
            · exact absurd rfl h1
          · rintro rfl; rfl
      have hRy' : (univ.filter fun j : Fin k ↦ R'.assign j = y) = insert j₂ Sy := by
        ext j
        simp only [R', Sy, mem_filter, mem_univ, true_and, mem_insert]
        split_ifs with h1
        · subst h1; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left h1⟩
      have hRother : ∀ z : Fin m, z ≠ x → z ≠ y →
          (univ.filter fun j : Fin k ↦ R'.assign j = z) =
          univ.filter (fun j : Fin k ↦ R.assign j = z) := by
        intro z hzx hzy
        ext j
        simp only [R', mem_filter, mem_univ, true_and]
        split_ifs with h1
        · subst h1
          exact ⟨fun h ↦ absurd h.symm hzy, fun h ↦ absurd (hassign_eq.trans h).symm hzx⟩
        · rfl
      have hcard' : ∀ i : Fin m, (univ.filter fun j : Fin k ↦ R'.assign j = i).card ≤ 2 := by
        intro i
        by_cases hix : i = x
        · subst hix; rw [hRx', card_singleton]; omega
        · by_cases hiy : i = y
          · subst hiy; rw [hRy']; exact (card_insert_le _ _).trans (by omega)
          · rw [hRother i hix hiy]; exact hcard i
      have hLy_le : R.load (fun _ j ↦ p j) y ≤ p j₁ := by
        rw [NonPreemptiveSchedule.load_eq_sum]
        change ∑ j ∈ Sy, p j ≤ p j₁
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSy_le1 with h0 | h1
        · rw [card_eq_zero.mp h0, sum_empty]
          exact hp_nonneg j₁
        · rcases card_eq_one.mp h1 with ⟨j₃, hEq⟩
          rw [hEq, sum_singleton]
          have hj3 : R.assign j₃ = y := by
            have : j₃ ∈ Sy := by rw [hEq]; simp
            exact (mem_filter.mp this).2
          exact (hbig_ge_small j₃ (hy_nobig j₃ hj3)).1
      have hLx' : R'.load (fun _ j ↦ p j) x = p j₁ := by
        rw [NonPreemptiveSchedule.load_eq_sum, hRx', sum_singleton]
      have hLy' : R'.load (fun _ j ↦ p j) y = R.load (fun _ j ↦ p j) y + p j₂ := by
        rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum, hRy']
        have hnotmem : j₂ ∉ Sy := by
          simp only [Sy, mem_filter, mem_univ, true_and]
          exact fun h ↦ hx_ne_y (hassign_eq.trans h)
        rw [sum_insert hnotmem, add_comm]
      have hother : ∀ z : Fin m, z ≠ x → z ≠ y →
          R'.load (fun _ j ↦ p j) z = R.load (fun _ j ↦ p j) z := fun z hzx hzy ↦ by
        rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum,
          hRother z hzx hzy]
      have hstep : prefixSumLe (R'.load (fun _ j ↦ p j)) (R.load (fun _ j ↦ p j)) :=
        prefixSumLe_of_two_coord_transfer hx_ne_y hother
          (by rw [hLx', hLx]; exact le_max_of_le_left (by linarith [hp_nonneg j₂]))
          (by rw [hLy', hLx]; exact le_max_of_le_left (by linarith))
          (by rw [hLx', hLy', hLx]; linarith)
      have himg' : big.image R'.assign = insert y (big.image R.assign) := by
        ext i
        simp only [mem_image, mem_insert]
        constructor
        · rintro ⟨j, hj, rfl⟩
          simp only [R']
          split_ifs with hj2'
          · exact Or.inl rfl
          · exact Or.inr ⟨j, hj, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨j₂, hj₂, by simp [R']⟩
          · by_cases hjj2 : j = j₂
            · subst hjj2; exact ⟨j₁, hj₁, by simp [R', hjne, hassign_eq]⟩
            · exact ⟨j, hj, by simp [R', hjj2]⟩
      have hmiss' : missing R' = d := by
        change m - (big.image R.assign).card = d + 1 at hmiss
        change m - (big.image R'.assign).card = d
        rw [himg', card_insert_of_notMem (mem_sdiff.mp hy).2]
        omega
      rcases ih R' hmiss' hcard' with ⟨R₂, h2a, h2b, h2c⟩
      exact ⟨R₂, h2a, h2b, prefixSumLe_trans h2c hstep⟩

/-- Step 1 of the `s(T) = 1` claim (`main.tex:340-352`): from any schedule `R` of `k` jobs
(`m < k ≤ 2m`) with `p (2m - k) < 2 * p (k - 1)`, obtain `R₁` with `≤ 2` jobs per machine
and `L(R₁) ⪯_s L(R)`. -/
theorem exists_card_le_two_prefixSumLe {m k : ℕ} {p : Fin k → ℝ}
    (hp_anti : Antitone p) (hp_nonneg : ∀ j, 0 ≤ p j) (hmk : m < k) (hk2m : k ≤ 2 * m)
    (hgap : p ⟨2 * m - k, by omega⟩ < 2 * p ⟨k - 1, by omega⟩)
    (R : NonPreemptiveSchedule m k) :
    ∃ R₁ : NonPreemptiveSchedule m k,
      (∀ i : Fin m, (univ.filter fun j : Fin k ↦ R₁.assign j = i).card ≤ 2) ∧
      prefixSumLe (R₁.load (fun _ j ↦ p j)) (R.load (fun _ j ↦ p j)) := by
  classical
  let excess : NonPreemptiveSchedule m k → ℕ := fun Q ↦
    ∑ i : Fin m, ((univ.filter fun j : Fin k ↦ Q.assign j = i).card - 2)
  suffices h : ∀ d : ℕ, ∀ Q : NonPreemptiveSchedule m k, excess Q = d →
      ∃ R₁ : NonPreemptiveSchedule m k,
        (∀ i : Fin m, (univ.filter fun j : Fin k ↦ R₁.assign j = i).card ≤ 2) ∧
        prefixSumLe (R₁.load (fun _ j ↦ p j)) (Q.load (fun _ j ↦ p j)) by
    exact h (excess R) R rfl
  intro d
  induction d with
  | zero =>
    intro Q hex0
    refine ⟨Q, fun i ↦ ?_, prefixSumLe_refl _⟩
    have h0 := (sum_eq_zero_iff.mp hex0) i (mem_univ i)
    omega
  | succ d ih =>
    intro Q hex_succ
    have hex_pos : 0 < excess Q := by omega
    have hexists_x : ∃ x : Fin m, 3 ≤ (univ.filter fun j : Fin k ↦ Q.assign j = x).card := by
      by_contra hall
      push Not at hall
      have : excess Q = 0 := sum_eq_zero fun i _ ↦ by have := hall i; omega
      omega
    rcases hexists_x with ⟨x, hx3⟩
    let C : Fin m → ℕ := fun i ↦ (univ.filter fun j : Fin k ↦ Q.assign j = i).card
    have hsumC : ∑ i : Fin m, C i = k := by
      simpa [C] using Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
        (t := (univ : Finset (Fin m))) (f := Q.assign) (fun _ _ ↦ mem_univ _) |>.symm
    have hexists_y : ∃ y : Fin m, C y ≤ 1 ∧ Q.load (fun _ j ↦ p j) y ≤ p ⟨2 * m - k, by omega⟩ := by
      let u0 : Finset (Fin m) := univ.filter (fun i ↦ C i = 0)
      by_cases hu0 : u0.Nonempty
      · rcases hu0 with ⟨y, hy⟩
        have hCy : C y = 0 := (mem_filter.mp hy).2
        refine ⟨y, by omega, ?_⟩
        have hempty : (univ.filter fun j : Fin k ↦ Q.assign j = y) = ∅ := card_eq_zero.mp hCy
        rw [NonPreemptiveSchedule.load_eq_sum, hempty, sum_empty]
        exact hp_nonneg _
      · rw [not_nonempty_iff_eq_empty] at hu0
        let u1 : Finset (Fin m) := univ.filter (fun i ↦ C i = 1)
        let u2 : Finset (Fin m) := univ.filter (fun i ↦ 2 ≤ C i)
        have hdisj : Disjoint u1 u2 := by
          rw [disjoint_left]; intro i h1 h2; simp [u1, u2] at h1 h2; omega
        have hunion : u1 ∪ u2 = univ := by
          ext i
          simp only [u1, u2, mem_union, mem_filter, mem_univ, true_and, iff_true]
          have hne0 : C i ≠ 0 := fun h0 ↦ by
            have : i ∈ u0 := mem_filter.mpr ⟨mem_univ i, h0⟩
            rw [hu0] at this; exact notMem_empty i this
          omega
        have hcard_sum : u1.card + u2.card = m := by
          have := congrArg Finset.card hunion
          rwa [card_union_of_disjoint hdisj, card_fin] at this
        have hx_u2 : x ∈ u2 := mem_filter.mpr ⟨mem_univ x, by dsimp [C]; omega⟩
        have hsum_ge : u1.card + 2 * u2.card + 1 ≤ k := by
          rw [← hsumC, ← hunion, sum_union hdisj]
          have hs1 : ∑ i ∈ u1, C i = u1.card := by
            have hval : ∀ i ∈ u1, C i = 1 := fun i hi ↦ (mem_filter.mp hi).2
            rw [sum_congr rfl hval, sum_const, smul_eq_mul, mul_one]
          have hs2 : 2 * u2.card + 1 ≤ ∑ i ∈ u2, C i := by
            rw [← add_sum_erase _ _ hx_u2]
            have hrest : 2 * (u2.erase x).card ≤ ∑ i ∈ u2.erase x, C i := by
              calc 2 * (u2.erase x).card = ∑ _i ∈ u2.erase x, 2 := by
                    rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ i ∈ u2.erase x, C i := sum_le_sum fun i hi ↦
                    (mem_filter.mp (mem_erase.mp hi).2).2
            have hcx : 3 ≤ C x := hx3
            have hcard_er : (u2.erase x).card + 1 = u2.card := card_erase_add_one hx_u2
            omega
          omega
        have hu1_gt : 2 * m - k < u1.card := by omega
        let jobOf : {i : Fin m // i ∈ u1} → Fin k := fun i ↦
          (card_eq_one.mp (mem_filter.mp i.2).2).choose
        have hjob_eq : ∀ i : {i : Fin m // i ∈ u1},
            (univ.filter fun j : Fin k ↦ Q.assign j = i.1) = {jobOf i} := fun i ↦
          (card_eq_one.mp (mem_filter.mp i.2).2).choose_spec
        have hjob_assign : ∀ i : {i : Fin m // i ∈ u1}, Q.assign (jobOf i) = i.1 := fun i ↦ by
          have : jobOf i ∈ univ.filter (fun j : Fin k ↦ Q.assign j = i.1) := by
            rw [hjob_eq i]; simp
          exact (mem_filter.mp this).2
        have hjob_inj : Function.Injective jobOf := fun a b hab ↦
          Subtype.ext ((hjob_assign a).symm.trans ((congrArg Q.assign hab).trans (hjob_assign b)))
        have hex_big : ∃ y : {i : Fin m // i ∈ u1}, 2 * m - k ≤ (jobOf y).val := by
          by_contra hall
          push Not at hall
          have hsub : univ.image jobOf ⊆ univ.filter (fun j : Fin k ↦ j.val < 2 * m - k) := by
            intro j hj
            rcases mem_image.mp hj with ⟨y, _, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, hall y⟩
          have hcard_l : (univ.image jobOf).card = u1.card := by
            rw [card_image_of_injective _ hjob_inj, card_univ, Fintype.card_coe]
          have hcard_r : (univ.filter fun j : Fin k ↦ j.val < 2 * m - k).card = 2 * m - k := by
            have hEq : (univ.filter fun j : Fin k ↦ j.val < 2 * m - k) =
                (Finset.range (2 * m - k)).attach.image
                  (fun z ↦ ⟨z.1, by have := Finset.mem_range.mp z.2; omega⟩) := by
              ext j
              simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
              constructor
              · intro hj; exact ⟨⟨j.val, Finset.mem_range.mpr hj⟩, rfl⟩
              · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
            rw [hEq, card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          have := card_le_card hsub
          omega
        rcases hex_big with ⟨⟨y, hy⟩, hy_ge⟩
        refine ⟨y, by have := (mem_filter.mp hy).2; omega, ?_⟩
        rw [NonPreemptiveSchedule.load_eq_sum, hjob_eq ⟨y, hy⟩, sum_singleton]
        exact hp_anti (Fin.le_def.mpr hy_ge)
    rcases hexists_y with ⟨y, hy1, hLy_le⟩
    have hxy : x ≠ y := fun h ↦ by subst h; dsimp [C] at hy1; omega
    have hx_ne : (univ.filter fun j : Fin k ↦ Q.assign j = x).Nonempty := by
      rw [← card_pos]; omega
    rcases hx_ne with ⟨j0, hj0⟩
    have hj0_assign : Q.assign j0 = x := (mem_filter.mp hj0).2
    let Q' : NonPreemptiveSchedule m k := ⟨fun j ↦ if j = j0 then y else Q.assign j⟩
    have hQx_eq : (univ.filter fun j : Fin k ↦ Q'.assign j = x) =
        (univ.filter fun j : Fin k ↦ Q.assign j = x).erase j0 := by
      ext j
      simp only [Q', mem_filter, mem_univ, true_and, mem_erase]
      split_ifs with h1
      · subst h1; exact ⟨fun h ↦ absurd h.symm hxy, fun h ↦ absurd rfl h.1⟩
      · exact ⟨fun h ↦ ⟨h1, h⟩, fun h ↦ h.2⟩
    have hQy_eq : (univ.filter fun j : Fin k ↦ Q'.assign j = y) =
        insert j0 (univ.filter fun j : Fin k ↦ Q.assign j = y) := by
      ext j
      simp only [Q', mem_filter, mem_univ, true_and, mem_insert]
      split_ifs with h1
      · subst h1; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left h1⟩
    have hnoty : j0 ∉ univ.filter (fun j : Fin k ↦ Q.assign j = y) := by
      simp [hj0_assign, hxy]
    have hQother : ∀ z : Fin m, z ≠ x → z ≠ y →
        (univ.filter fun j : Fin k ↦ Q'.assign j = z) =
        univ.filter (fun j : Fin k ↦ Q.assign j = z) := by
      intro z hzx hzy
      ext j
      simp only [Q', mem_filter, mem_univ, true_and]
      split_ifs with h1
      · subst h1
        exact ⟨fun h ↦ absurd h.symm hzy, fun h ↦ absurd (hj0_assign.symm.trans h).symm hzx⟩
      · rfl
    have hLx'_ge : 2 * p ⟨k - 1, by omega⟩ ≤ Q'.load (fun _ j ↦ p j) x := by
      rw [NonPreemptiveSchedule.load_eq_sum, hQx_eq]
      have hcard2 : 2 ≤ ((univ.filter fun j : Fin k ↦ Q.assign j = x).erase j0).card := by
        rw [card_erase_of_mem hj0]; omega
      calc 2 * p ⟨k - 1, by omega⟩
          ≤ (((univ.filter fun j : Fin k ↦ Q.assign j = x).erase j0).card : ℝ) *
              p ⟨k - 1, by omega⟩ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (hp_nonneg _)
        _ = ∑ _j ∈ (univ.filter fun j : Fin k ↦ Q.assign j = x).erase j0, p ⟨k - 1, by omega⟩ := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (univ.filter fun j : Fin k ↦ Q.assign j = x).erase j0, p j :=
            sum_le_sum fun j _ ↦ hp_anti (Fin.le_def.mpr (by dsimp only; omega))
    have hLx_split : Q.load (fun _ j ↦ p j) x = Q'.load (fun _ j ↦ p j) x + p j0 := by
      rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum, hQx_eq]
      rw [← add_sum_erase _ _ hj0, add_comm]
    have hLy_split : Q'.load (fun _ j ↦ p j) y = Q.load (fun _ j ↦ p j) y + p j0 := by
      rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum, hQy_eq,
        sum_insert hnoty, add_comm]
    have hstep : prefixSumLe (Q'.load (fun _ j ↦ p j)) (Q.load (fun _ j ↦ p j)) :=
      prefixSumLe_of_two_coord_transfer hxy
        (fun z hzx hzy ↦ by
          rw [NonPreemptiveSchedule.load_eq_sum, NonPreemptiveSchedule.load_eq_sum,
            hQother z hzx hzy])
        (by rw [hLx_split]; exact le_max_of_le_left (by linarith [hp_nonneg j0]))
        (by rw [hLy_split, hLx_split]; exact le_max_of_le_left (by linarith))
        (by rw [hLx_split, hLy_split]; linarith)
    have hex' : excess Q' = d := by
      dsimp only [excess] at hex_succ ⊢
      have hpair_sub : ({x, y} : Finset (Fin m)) ⊆ univ := subset_univ _
      have h1 := sum_sdiff hpair_sub (f := fun i ↦
        (univ.filter fun j : Fin k ↦ Q'.assign j = i).card - 2)
      have h2 := sum_sdiff hpair_sub (f := fun i ↦
        (univ.filter fun j : Fin k ↦ Q.assign j = i).card - 2)
      have hrest : ∑ i ∈ univ \ {x, y}, ((univ.filter fun j : Fin k ↦ Q'.assign j = i).card - 2) =
          ∑ i ∈ univ \ {x, y}, ((univ.filter fun j : Fin k ↦ Q.assign j = i).card - 2) :=
        sum_congr rfl fun z hz ↦ by
          simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] at hz
          rw [hQother z hz.1 hz.2]
      rw [sum_pair hxy] at h1 h2
      have hcx' : (univ.filter fun j : Fin k ↦ Q'.assign j = x).card =
          (univ.filter fun j : Fin k ↦ Q.assign j = x).card - 1 := by
        rw [hQx_eq, card_erase_of_mem hj0]
      have hcy' : (univ.filter fun j : Fin k ↦ Q'.assign j = y).card = C y + 1 := by
        rw [hQy_eq, card_insert_of_notMem hnoty]
      rw [hcx', hcy'] at h1
      dsimp only [C] at hy1 h1
      omega
    rcases ih Q' hex' with ⟨R₁, h1a, h1b⟩
    exact ⟨R₁, h1a, prefixSumLe_trans h1b hstep⟩

end Papers.arxiv_1304_4073

end
