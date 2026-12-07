module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v2), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1306_5879.UniformPerturbationBounds

import Mathlib.Tactic

/-!
# Transition-Set Invariance and Uniform Neighborhood Bounds

This module proves that small $C^{1+\varepsilon}$ perturbations `Q` of a regular Cantor
presentation `P` preserve the combinatorial transition finset `presentationTransitions Q =
presentationTransitions P`, map every Markov interval inside a fixed thickening
`[a_i - η₀, b_i + η₀]` where `P.expandingMap` satisfies uniform two-sided MVT expansion bounds, and
belong uniformly to `UniformPerturbBounds.SatisfiedBy` via `exists_thickening_uniform_bounds`.

## Main declarations

* `Papers.arxiv_1306_5879.exists_thickening_uniform_bounds`: combinatorial transition invariance,
  Markov-domain thickening, MVT bounds, and shared `UniformPerturbBounds` around `P`.

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 262–265, Proposition 1): stability of transition combinatorics
  and uniform $C^{1+\varepsilon}$ constants under small perturbations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

section TransitionInvariance

private lemma mem_convexHull_markovIntervals_subset {r : ℕ} (P : RegularCantorPresentation r)
    {S : Finset (Fin r)} (hS : S.Nonempty) {j : Fin r} {x : ℝ}
    (hxj : x ∈ P.markovInterval j)
    (hxch : x ∈ convexHull ℝ (⋃ k ∈ S, P.markovInterval k)) :
    P.markovInterval j ⊆ convexHull ℝ (⋃ k ∈ S, P.markovInterval k) := by
  let a := S.inf' hS P.leftEnd
  let b := S.sup' hS P.rightEnd
  obtain ⟨k₁, hk₁, hk₁_eq⟩ := Finset.exists_mem_eq_inf' hS P.leftEnd
  obtain ⟨k₂, hk₂, hk₂_eq⟩ := Finset.exists_mem_eq_sup' hS P.rightEnd
  have hU_sub : (⋃ k ∈ S, P.markovInterval k) ⊆ Icc a b := by
    intro y hy; obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    rw [RegularCantorPresentation.markovInterval_apply] at hyk
    exact ⟨(Finset.inf'_le P.leftEnd hk).trans hyk.1,
      hyk.2.trans (Finset.le_sup' P.rightEnd hk)⟩
  have hch_eq : convexHull ℝ (⋃ k ∈ S, P.markovInterval k) = Icc a b := by
    refine le_antisymm (convexHull_min hU_sub (convex_Icc a b)) ?_
    have ha_le_b : a ≤ b := by
      have h1 := Finset.inf'_le P.leftEnd hk₁
      have h2 := Finset.le_sup' P.rightEnd hk₁
      linarith [P.lt_end k₁]
    rw [← segment_eq_Icc ha_le_b]
    refine (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨k₁, hk₁, ?_⟩))
      (subset_convexHull ℝ _ (mem_iUnion₂.mpr ⟨k₂, hk₂, ?_⟩))
    · change S.inf' hS P.leftEnd ∈ P.markovInterval k₁
      rw [RegularCantorPresentation.markovInterval_apply, hk₁_eq]
      exact left_mem_Icc.mpr (P.lt_end k₁).le
    · change S.sup' hS P.rightEnd ∈ P.markovInterval k₂
      rw [RegularCantorPresentation.markovInterval_apply, hk₂_eq]
      exact right_mem_Icc.mpr (P.lt_end k₂).le
  rw [hch_eq] at hxch ⊢
  rw [RegularCantorPresentation.markovInterval_apply] at hxj ⊢
  have hk₁_mem : a ∈ Icc (P.leftEnd k₁) (P.rightEnd k₁) := by
    change S.inf' hS P.leftEnd ∈ _
    rw [hk₁_eq]; exact left_mem_Icc.mpr (P.lt_end k₁).le
  have hk₂_mem : b ∈ Icc (P.leftEnd k₂) (P.rightEnd k₂) := by
    change S.sup' hS P.rightEnd ∈ _
    rw [hk₂_eq]; exact right_mem_Icc.mpr (P.lt_end k₂).le
  have hL : a ≤ P.leftEnd j := by
    by_contra hlt; push Not at hlt
    have hne : j ≠ k₁ := fun h ↦ by subst h; exact hlt.ne hk₁_eq.symm
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne) ⟨hlt.le, hxch.1.trans hxj.2⟩ hk₁_mem
  have hR : P.rightEnd j ≤ b := by
    by_contra hlt; push Not at hlt
    have hne : j ≠ k₂ := fun h ↦ by subst h; exact hlt.ne hk₂_eq
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne) ⟨hxj.1.trans hxch.2, hlt.le⟩ hk₂_mem
  exact Icc_subset_Icc hL hR

private lemma image_expandingMap_markovInterval {r : ℕ} (Q : RegularCantorPresentation r)
    (i : Fin r) :
    Q.expandingMap '' Q.markovInterval i =
      Set.Icc (min (Q.expandingMap (Q.leftEnd i)) (Q.expandingMap (Q.rightEnd i)))
        (max (Q.expandingMap (Q.leftEnd i)) (Q.expandingMap (Q.rightEnd i))) := by
  have hle : Q.leftEnd i ≤ Q.rightEnd i := (Q.lt_end i).le
  have hcont : ContinuousOn Q.expandingMap (Q.markovInterval i) :=
    Q.contDiffOn_nbhd.continuousOn.mono (Q.markovInterval_subset_domainNbhd i)
  have hcd : ContinuousOn (deriv Q.expandingMap) (Q.markovInterval i) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) Q.isOpen_domainNbhd).mp
      Q.contDiffOn_nbhd).2.2.continuousOn).mono (Q.markovInterval_subset_domainNbhd i)
  have hne : ∀ x ∈ Q.markovInterval i, deriv Q.expandingMap x ≠ 0 := fun x hx h0 ↦ by
    have hx' : x ∈ Icc (Q.leftEnd i) (Q.rightEnd i) := by
      simpa [RegularCantorPresentation.markovInterval_apply] using hx
    have h1 := Q.one_lt_abs_deriv i x hx'
    rw [h0, abs_zero] at h1; linarith
  have hleft : Q.leftEnd i ∈ Q.markovInterval i := by
    rw [RegularCantorPresentation.markovInterval_apply]; exact left_mem_Icc.mpr hle
  have hconn : IsPreconnected (deriv Q.expandingMap '' Q.markovInterval i) := by
    rw [RegularCantorPresentation.markovInterval_apply]
    have hcd' : ContinuousOn (deriv Q.expandingMap) (Icc (Q.leftEnd i) (Q.rightEnd i)) := by
      simpa [RegularCantorPresentation.markovInterval_apply] using hcd
    exact isPreconnected_Icc.image _ hcd'
  have hsign : (∀ t ∈ Q.markovInterval i, 1 < deriv Q.expandingMap t) ∨
      (∀ t ∈ Q.markovInterval i, deriv Q.expandingMap t < -1) := by
    have hlt1 : ∀ x ∈ Q.markovInterval i, 1 < |deriv Q.expandingMap x| := fun x hx ↦
      Q.one_lt_abs_deriv i x (by simpa [RegularCantorPresentation.markovInterval_apply] using hx)
    rcases lt_abs.mp (hlt1 _ hleft) with hpos | hneg
    · left; intro t ht; rcases lt_abs.mp (hlt1 _ ht) with htpos | _
      · exact htpos
      · exfalso
        rcases hconn.ordConnected.out (mem_image_of_mem _ ht) (mem_image_of_mem _ hleft)
          ⟨by linarith, zero_le_one.trans hpos.le⟩ with ⟨z, hz, hz0⟩
        exact hne z hz hz0
    · right; intro t ht; rcases lt_abs.mp (hlt1 _ ht) with htpos | _
      · exfalso
        rcases hconn.ordConnected.out (mem_image_of_mem _ hleft) (mem_image_of_mem _ ht)
          ⟨by linarith, zero_le_one.trans htpos.le⟩ with ⟨z, hz, hz0⟩
        exact hne z hz hz0
      · linarith
  rw [RegularCantorPresentation.markovInterval_apply] at hcont ⊢
  rcases hsign with hpos | hneg
  · have hm : StrictMonoOn Q.expandingMap (Icc (Q.leftEnd i) (Q.rightEnd i)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦
        zero_lt_one.trans (hpos x ((RegularCantorPresentation.markovInterval_apply Q i).symm ▸
          interior_subset hx))
    have hlt := hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (Q.lt_end i)
    rw [hcont.image_Icc_of_monotoneOn hle hm.monotoneOn, min_eq_left hlt.le, max_eq_right hlt.le]
  · have hm : StrictMonoOn (-Q.expandingMap) (Icc (Q.leftEnd i) (Q.rightEnd i)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.neg fun x hx ↦ by
        rw [deriv.neg]
        linarith [hneg x ((RegularCantorPresentation.markovInterval_apply Q i).symm ▸
          interior_subset hx)]
    have ha : StrictAntiOn Q.expandingMap (Icc (Q.leftEnd i) (Q.rightEnd i)) :=
      fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp (hm hx hy hxy)
    have hlt := ha (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (Q.lt_end i)
    rw [hcont.image_Icc_of_antitoneOn hle ha.antitoneOn, min_eq_right hlt.le, max_eq_left hlt.le]

private lemma exists_thickening_mvt_params {r : ℕ} (P : RegularCantorPresentation r) :
    ∃ (η₀ c_min M_max : ℝ), 0 < η₀ ∧ 1 < c_min ∧ c_min ≤ 2 ∧ 2 ≤ M_max ∧
      (∀ i : Fin r, Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) ⊆ P.domainNbhd) ∧
      (∀ i : Fin r, ∀ x ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
        c_min ≤ |deriv P.expandingMap x| ∧ |deriv P.expandingMap x| ≤ M_max) ∧
      (∀ i : Fin r, ∀ u ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
        ∀ v ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
          c_min * |u - v| ≤ |P.expandingMap u - P.expandingMap v| ∧
          |P.expandingMap u - P.expandingMap v| ≤ M_max * |u - v|) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, 3 / 2, 2, zero_lt_one, by norm_num, by norm_num, le_rfl,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hcd : ContinuousOn (deriv P.expandingMap) P.domainNbhd :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) P.isOpen_domainNbhd).mp
        P.contDiffOn_nbhd).2.2.continuousOn
    have hU_open : IsOpen {x ∈ P.domainNbhd | 1 < |deriv P.expandingMap x|} := by
      rw [isOpen_iff_mem_nhds]
      intro x ⟨hx_dom, hx_gt⟩
      have hcont : ContinuousAt (fun t ↦ |deriv P.expandingMap t|) x :=
        ((hcd x hx_dom).continuousAt (P.isOpen_domainNbhd.mem_nhds hx_dom)).abs
      exact Filter.inter_mem (P.isOpen_domainNbhd.mem_nhds hx_dom)
        (hcont.eventually (isOpen_Ioi.mem_nhds hx_gt))
    have hbranch : ∀ i : Fin r, ∃ η > 0,
        Set.Icc (P.leftEnd i - η) (P.rightEnd i + η) ⊆
          {x ∈ P.domainNbhd | 1 < |deriv P.expandingMap x|} := fun i ↦ by
      refine exists_Icc_thickening_subset_of_isOpen hU_open fun x hx ↦
        ⟨P.markovInterval_subset_domainNbhd i hx, ?_⟩
      have hx' : x ∈ Icc (P.leftEnd i) (P.rightEnd i) := by
        simpa [RegularCantorPresentation.markovInterval_apply] using hx
      exact P.one_lt_abs_deriv i x hx'
    choose ηf hηf_pos hηf_sub using hbranch
    let η₀ : ℝ := min 1 ((Finset.univ : Finset (Fin r)).inf' Finset.univ_nonempty ηf)
    have hη₀_pos : 0 < η₀ :=
      lt_min zero_lt_one ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hηf_pos i)
    have hW_sub : ∀ i : Fin r, Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) ⊆
        {x ∈ P.domainNbhd | 1 < |deriv P.expandingMap x|} := fun i ↦ by
      have hη₀_le : η₀ ≤ ηf i :=
        (min_le_right 1 _).trans (Finset.inf'_le ηf (Finset.mem_univ i))
      exact (Icc_subset_Icc (by linarith) (by linarith)).trans (hηf_sub i)
    have hW_bds : ∀ i : Fin r, ∃ c M : ℝ, 1 < c ∧ c ≤ M ∧
        ∀ x ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
          c ≤ |deriv P.expandingMap x| ∧ |deriv P.expandingMap x| ≤ M := fun i ↦ by
      let W := Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀)
      have hW_ne : W.Nonempty := ⟨P.leftEnd i, by linarith, by linarith [(P.lt_end i).le]⟩
      have hW_comp : IsCompact W := isCompact_Icc
      have hcont : ContinuousOn (fun x ↦ |deriv P.expandingMap x|) W :=
        (hcd.mono ((hW_sub i).trans fun _ hx ↦ hx.1)).abs
      obtain ⟨xmin, hxmin, hmin⟩ := hW_comp.exists_isMinOn hW_ne hcont
      obtain ⟨xmax, hxmax, hmax⟩ := hW_comp.exists_isMaxOn hW_ne hcont
      have hgt1 : 1 < |deriv P.expandingMap xmin| := (hW_sub i hxmin).2
      have hxm : |deriv P.expandingMap xmin| ≤ |deriv P.expandingMap xmax| := hmin hxmax
      exact ⟨(1 + |deriv P.expandingMap xmin|) / 2, |deriv P.expandingMap xmax|,
        by linarith, by linarith, fun x hx ↦
          ⟨by have hxx : |deriv P.expandingMap xmin| ≤ |deriv P.expandingMap x| := hmin hx
              linarith,
            hmax hx⟩⟩
    choose cf Mf hcf_gt hcf_le hcf_bd using hW_bds
    let c_min := min 2 ((Finset.univ : Finset (Fin r)).inf' Finset.univ_nonempty cf)
    let M_max := max 2 ((Finset.univ : Finset (Fin r)).sup' Finset.univ_nonempty Mf)
    have hc_gt : 1 < c_min :=
      lt_min one_lt_two ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hcf_gt i)
    have hc_le : c_min ≤ 2 := min_le_left _ _
    have hM_ge : 2 ≤ M_max := le_max_left _ _
    have hderiv_bd : ∀ i : Fin r, ∀ x ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
        c_min ≤ |deriv P.expandingMap x| ∧ |deriv P.expandingMap x| ≤ M_max := fun i x hx ↦
      ⟨(min_le_right _ _ |>.trans (Finset.inf'_le cf (Finset.mem_univ i))).trans (hcf_bd i x hx).1,
        (hcf_bd i x hx).2.trans ((Finset.le_sup' Mf (Finset.mem_univ i)).trans (le_max_right _ _))⟩
    refine ⟨η₀, c_min, M_max, hη₀_pos, hc_gt, hc_le, hM_ge,
      fun i ↦ (hW_sub i).trans fun _ hx ↦ hx.1, hderiv_bd, fun i u hu v hv ↦ ?_⟩
    have hmvt : ∀ {a b : ℝ}, a ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) →
        b ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) → a ≤ b →
          c_min * |a - b| ≤ |P.expandingMap a - P.expandingMap b| ∧
          |P.expandingMap a - P.expandingMap b| ≤ M_max * |a - b| := by
      intro a b ha hb hab
      rcases hab.eq_or_lt with rfl | hlt
      · simp
      · have hIcc : Set.Icc a b ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) :=
          Icc_subset_Icc ha.1 hb.2
        have hcont_ab : ContinuousOn P.expandingMap (Set.Icc a b) :=
          P.contDiffOn_nbhd.continuousOn.mono (hIcc.trans ((hW_sub i).trans fun _ hx ↦ hx.1))
        have hderiv_ab : ∀ z ∈ Set.Ioo a b,
            HasDerivAt P.expandingMap (deriv P.expandingMap z) z := fun z hz ↦
          ((P.contDiffOn_nbhd.contDiffAt (P.isOpen_domainNbhd.mem_nhds
            ((hW_sub i (hIcc (Ioo_subset_Icc_self hz))).1))).differentiableAt
              one_ne_zero).hasDerivAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope P.expandingMap (deriv P.expandingMap)
          hlt hcont_ab hderiv_ab
        have heq : P.expandingMap b - P.expandingMap a = deriv P.expandingMap ξ * (b - a) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        have hbd := hderiv_bd i ξ (hIcc (Ioo_subset_Icc_self hξ))
        rw [abs_sub_comm a b, abs_sub_comm (P.expandingMap a) (P.expandingMap b), heq, abs_mul,
          abs_of_pos (sub_pos.mpr hlt)]
        exact ⟨mul_le_mul_of_nonneg_right hbd.1 (sub_pos.mpr hlt).le,
          mul_le_mul_of_nonneg_right hbd.2 (sub_pos.mpr hlt).le⟩
    rcases le_total u v with huv | hvu
    · exact hmvt hu hv huv
    · rw [abs_sub_comm u v, abs_sub_comm (P.expandingMap u) (P.expandingMap v)]
      exact hmvt hv hu hvu

/-- Transition-set invariance and uniform bounds on a $C^{1+\varepsilon}$ neighborhood of `P`. -/
theorem exists_thickening_uniform_bounds {r : ℕ} (P : RegularCantorPresentation r) :
    ∃ (η₀ : ℝ) (U : UniformPerturbBounds) (δ₀ : ℝ),
      0 < η₀ ∧ 0 < δ₀ ∧
      (∀ i : Fin r, Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) ⊆ P.domainNbhd) ∧
      (∀ i : Fin r, ∀ u ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
        ∀ v ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
          U.cMin * |u - v| ≤ |P.expandingMap u - P.expandingMap v| ∧
          |P.expandingMap u - P.expandingMap v| ≤ U.MMax * |u - v|) ∧
      (∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ₀ →
        ∃ hB : presentationTransitions Q = presentationTransitions P,
          (∀ i : Fin r, Q.markovInterval i ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀)) ∧
          U.SatisfiedBy (toTypeSigmaExpandingMapOn Q hB)) := by
  obtain ⟨η₀, c_min, M_max, hη₀_pos, hc_gt, _, _, hW_dom, hW_deriv, hW_mvt⟩ :=
    exists_thickening_mvt_params P
  let cMin := (1 + c_min) / 2
  let MMax := M_max + 1
  have hcMin_gt : 1 < cMin := by dsimp [cMin]; linarith
  have hcMin_le : cMin ≤ 2 := by dsimp [cMin]; linarith
  have hMMax_ge : 2 ≤ MMax := by dsimp [MMax]; linarith
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · let epsMin := P.holderExp / 2
    let epsMax := P.holderExp + 1
    let holderConstMax := (P.holderConst : ℝ) + 1
    let rhoMax := cMin⁻¹ ^ epsMin
    have hlam_pos : 0 < cMin⁻¹ := inv_pos.mpr (zero_lt_one.trans hcMin_gt)
    have hlam_lt : cMin⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcMin_gt
    have hepsMin_pos : 0 < epsMin := half_pos P.holderExp_pos
    have hrho_pos : 0 < rhoMax := Real.rpow_pos_of_pos hlam_pos epsMin
    have hrho_lt : rhoMax < 1 := Real.rpow_lt_one hlam_pos.le hlam_lt hepsMin_pos
    let tailConstMax := holderConstMax * (1 : ℝ) ^ epsMax / (1 - rhoMax)
    let U : UniformPerturbBounds :=
      { minL := 1
        maxL := 1
        cMin := cMin
        MMax := MMax
        epsMin := epsMin
        epsMax := epsMax
        holderConstMax := holderConstMax
        tailConstMax := tailConstMax
        rhoMax := rhoMax
        minL_pos := zero_lt_one
        minL_le_one := le_rfl
        one_le_maxL := le_rfl
        one_lt_cMin := hcMin_gt
        cMin_le_two := hcMin_le
        two_le_MMax := hMMax_ge
        epsMin_pos := hepsMin_pos
        epsMin_le_epsMax := by dsimp [epsMin, epsMax]; linarith [P.holderExp_pos]
        holderConstMax_nn := by dsimp [holderConstMax]; positivity
        tailConstMax_nn := by
          dsimp [tailConstMax]
          exact div_nonneg (mul_nonneg (by dsimp [holderConstMax]; positivity)
            (Real.rpow_nonneg zero_le_one _)) (sub_pos.mpr hrho_lt).le
        rhoMax_pos := hrho_pos
        rhoMax_lt_one := hrho_lt }
    refine ⟨η₀, U, min (min η₀ 1) (min ((c_min - 1) / 2) (P.holderExp / 2)),
      hη₀_pos, lt_min (lt_min hη₀_pos zero_lt_one) (lt_min (by linarith) hepsMin_pos),
      hW_dom, fun i ↦ i.elim0, fun Q hQ ↦ ?_⟩
    have hB : presentationTransitions Q = presentationTransitions P :=
      (Finset.eq_empty_of_forall_notMem fun x _ ↦ x.1.elim0).trans
        (Finset.eq_empty_of_forall_notMem fun x _ ↦ x.1.elim0).symm
    have heqB : presentationTransitions P = (∅ : Finset (Fin 0 × Fin 0)) :=
      Finset.eq_empty_of_forall_notMem fun x _ ↦ x.1.elim0
    have hB_not : ¬ (presentationTransitions P).Nonempty := by
      rw [heqB]; exact Finset.not_nonempty_empty
    let gQ := toTypeSigmaExpandingMapOn Q hB
    have hgQ_minE : gQ.minExpansion = 2 := by
      change (if h : (presentationTransitions P).Nonempty then _ else 2) = 2
      exact dite_eq_right hB_not
    have hgQ_lam : gQ.contractionRate = (2 : ℝ)⁻¹ := by
      rw [TypeSigmaExpandingMap.contractionRate_def, hgQ_minE]
    have hgQ_maxL : gQ.maxBaseLength = 1 := by
      change (if h : (Finset.univ : Finset (Fin 0)).Nonempty then _ else 1) = 1
      exact dite_eq_right Finset.not_nonempty_empty
    have hδ₀_one : min (min η₀ 1) (min ((c_min - 1) / 2) (P.holderExp / 2)) ≤ 1 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hδ₀_eps : min (min η₀ 1) (min ((c_min - 1) / 2) (P.holderExp / 2)) ≤ P.holderExp / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have heps1 : epsMin ≤ Q.holderExp ∧ Q.holderExp ≤ epsMax := by
      have habs := abs_lt.mp hQ.2.2.1
      exact ⟨by dsimp [epsMin]; linarith, by dsimp [epsMax]; linarith⟩
    have hc_le_lam : (2 : ℝ)⁻¹ ≤ cMin⁻¹ := inv_anti₀ (zero_lt_one.trans hcMin_gt) hcMin_le
    have hpow_le : (2 : ℝ)⁻¹ ^ Q.holderExp ≤ rhoMax := by
      refine (Real.rpow_le_rpow (by positivity) hc_le_lam Q.holderExp_pos.le).trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_lt.le heps1.1
    refine ⟨hB, fun i ↦ i.elim0, fun a ↦ a.elim0, fun e ↦ e.1.1.elim0, ?_, ?_, ?_, ?_⟩
    · simpa [toTypeSigmaExpandingMapOn_holderExp] using heps1
    · have habs := abs_lt.mp hQ.2.1
      have hhc : (Q.holderConst : ℝ) ≤ (P.holderConst : ℝ) + 1 := by linarith
      simpa [U, toTypeSigmaExpandingMapOn_holderConst] using hhc
    · rw [TypeSigmaExpandingMap.distortionTailConst_def]
      have h1_ge : 1 - rhoMax ≤ 1 - gQ.contractionRate ^ gQ.holderExp := by
        rw [hgQ_lam, toTypeSigmaExpandingMapOn_holderExp]; linarith
      have habs := abs_lt.mp hQ.2.1
      have hhc : (Q.holderConst : ℝ) ≤ holderConstMax := by dsimp [holderConstMax]; linarith
      have hlogc : (gQ.logDerivHolderConst : ℝ) ≤ holderConstMax := by
        rw [TypeSigmaExpandingMap.logDerivHolderConst_coe, hgQ_lam,
          toTypeSigmaExpandingMapOn_holderExp, toTypeSigmaExpandingMapOn_holderConst]
        have hpow1 : (2 : ℝ)⁻¹ ^ Q.holderExp ≤ 1 :=
          Real.rpow_le_one (by positivity) (by norm_num) Q.holderExp_pos.le
        exact (mul_le_of_le_one_right (NNReal.coe_nonneg _) hpow1).trans hhc
      have hhc_nn : 0 ≤ holderConstMax := by dsimp [holderConstMax]; positivity
      rw [hgQ_maxL, Real.one_rpow, mul_one]
      calc
        (gQ.logDerivHolderConst : ℝ) / (1 - gQ.contractionRate ^ gQ.holderExp)
          ≤ holderConstMax / (1 - rhoMax) :=
            div_le_div₀ hhc_nn hlogc (sub_pos.mpr hrho_lt) h1_ge
        _ = tailConstMax := by dsimp [tailConstMax]; simp
    · rw [hgQ_lam, toTypeSigmaExpandingMapOn_holderExp]; exact hpow_le
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    let minL_P := (Finset.univ : Finset (Fin r)).inf' Finset.univ_nonempty
      fun i ↦ P.rightEnd i - P.leftEnd i
    let maxL_P := (Finset.univ : Finset (Fin r)).sup' Finset.univ_nonempty
      fun i ↦ P.rightEnd i - P.leftEnd i
    have hminL_P : 0 < minL_P :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (P.lt_end i)
    let minL := min 1 (minL_P / 2)
    let maxL := max 1 (maxL_P + 1)
    have hminL_pos : 0 < minL := lt_min zero_lt_one (half_pos hminL_P)
    let epsMin := P.holderExp / 2
    let epsMax := P.holderExp + 1
    let holderConstMax := (P.holderConst : ℝ) + 1
    let rhoMax := cMin⁻¹ ^ epsMin
    have hlam_pos : 0 < cMin⁻¹ := inv_pos.mpr (zero_lt_one.trans hcMin_gt)
    have hlam_lt : cMin⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcMin_gt
    have hepsMin_pos : 0 < epsMin := half_pos P.holderExp_pos
    have hrho_pos : 0 < rhoMax := Real.rpow_pos_of_pos hlam_pos epsMin
    have hrho_lt : rhoMax < 1 := Real.rpow_lt_one hlam_pos.le hlam_lt hepsMin_pos
    let tailConstMax := holderConstMax * maxL ^ epsMax / (1 - rhoMax)
    let U : UniformPerturbBounds :=
      { minL := minL
        maxL := maxL
        cMin := cMin
        MMax := MMax
        epsMin := epsMin
        epsMax := epsMax
        holderConstMax := holderConstMax
        tailConstMax := tailConstMax
        rhoMax := rhoMax
        minL_pos := hminL_pos
        minL_le_one := min_le_left _ _
        one_le_maxL := le_max_left _ _
        one_lt_cMin := hcMin_gt
        cMin_le_two := hcMin_le
        two_le_MMax := hMMax_ge
        epsMin_pos := hepsMin_pos
        epsMin_le_epsMax := by dsimp [epsMin, epsMax]; linarith [P.holderExp_pos]
        holderConstMax_nn := by dsimp [holderConstMax]; positivity
        tailConstMax_nn := by
          dsimp [tailConstMax]
          exact div_nonneg (mul_nonneg (by dsimp [holderConstMax]; positivity)
            (Real.rpow_nonneg (by linarith [le_max_left 1 (maxL_P + 1)]) _))
            (sub_pos.mpr hrho_lt).le
        rhoMax_pos := hrho_pos
        rhoMax_lt_one := hrho_lt }
    let imgMin (Q : RegularCantorPresentation r) (i : Fin r) : ℝ :=
      min (Q.expandingMap (Q.leftEnd i)) (Q.expandingMap (Q.rightEnd i))
    let imgMax (Q : RegularCantorPresentation r) (i : Fin r) : ℝ :=
      max (Q.expandingMap (Q.leftEnd i)) (Q.expandingMap (Q.rightEnd i))
    let pairTol (ij : Fin r × Fin r) : ℝ :=
      let i := ij.1; let j := ij.2
      if (i, j) ∈ presentationTransitions P then
        (P.rightEnd j - P.leftEnd j) / (4 * (1 + M_max))
      else
        let gap := if P.rightEnd j < imgMin P i then imgMin P i - P.rightEnd j
          else P.leftEnd j - imgMax P i
        gap / (4 * (1 + M_max))
    have hpairTol_pos : ∀ ij : Fin r × Fin r, 0 < pairTol ij := by
      rintro ⟨i, j⟩
      dsimp only [pairTol]
      by_cases hmem : (i, j) ∈ presentationTransitions P
      · rw [ite_eq_left hmem]
        have : 0 < P.rightEnd j - P.leftEnd j := sub_pos.mpr (P.lt_end j)
        positivity
      · rw [ite_eq_right hmem]
        have hdisj : Disjoint (P.markovInterval j) (Icc (imgMin P i) (imgMax P i)) := by
          rw [Set.disjoint_left]
          intro x hxj hximg
          rw [← image_expandingMap_markovInterval P i] at hximg
          obtain ⟨S, hSne, hS⟩ := P.image_eq_convexHull i
          have hS' : P.expandingMap '' P.markovInterval i =
              convexHull ℝ (⋃ k ∈ S, P.markovInterval k) := by
            simpa [RegularCantorPresentation.markovInterval_apply] using hS
          have hsub := mem_convexHull_markovIntervals_subset P hSne hxj (hS' ▸ hximg)
          rw [← hS'] at hsub
          exact hmem (mem_presentationTransitions_iff.mpr hsub)
        have hgap : P.rightEnd j < imgMin P i ∨ imgMax P i < P.leftEnd j := by
          by_contra hnot; push Not at hnot
          have hle1 : max (P.leftEnd j) (imgMin P i) ≤ min (P.rightEnd j) (imgMax P i) :=
            max_le (le_min (P.lt_end j).le hnot.2) (le_min hnot.1 min_le_max)
          exact Set.disjoint_left.mp hdisj
            ⟨le_max_left _ _, hle1.trans (min_le_left _ _)⟩
            ⟨le_max_right _ _, hle1.trans (min_le_right _ _)⟩
        rcases hgap with hl | hr_gap
        · rw [ite_eq_left hl]
          have : 0 < imgMin P i - P.rightEnd j := by linarith
          positivity
        · by_cases hl : P.rightEnd j < imgMin P i
          · rw [ite_eq_left hl]
            have : 0 < imgMin P i - P.rightEnd j := by linarith
            positivity
          · rw [ite_eq_right hl]
            have : 0 < P.leftEnd j - imgMax P i := by linarith
            positivity
    let δ_trans : ℝ :=
      (Finset.univ : Finset (Fin r × Fin r)).inf' Finset.univ_nonempty pairTol
    have hδ_trans : 0 < δ_trans :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ij _ ↦ hpairTol_pos ij
    let δ₀ : ℝ :=
      min (min η₀ (min (minL_P / 4) (1 / 2)))
        (min ((c_min - 1) / 2) (min (P.holderExp / 2) δ_trans))
    have hδ₀_pos : 0 < δ₀ :=
      lt_min (lt_min hη₀_pos (lt_min (by positivity) (by norm_num)))
        (lt_min (by linarith) (lt_min hepsMin_pos hδ_trans))
    have hW_mvt' : ∀ i : Fin r, ∀ u ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
        ∀ v ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
          U.cMin * |u - v| ≤ |P.expandingMap u - P.expandingMap v| ∧
          |P.expandingMap u - P.expandingMap v| ≤ U.MMax * |u - v| := by
      intro i u hu v hv
      have h := hW_mvt i u hu v hv
      refine ⟨(mul_le_mul_of_nonneg_right (by dsimp [U, cMin]; linarith) (abs_nonneg _)).trans
        h.1, h.2.trans (mul_le_mul_of_nonneg_right (by dsimp [U, MMax]; linarith)
        (abs_nonneg _))⟩
    refine ⟨η₀, U, δ₀, hη₀_pos, hδ₀_pos, hW_dom, hW_mvt', fun Q hQ ↦ ?_⟩
    have hδ_η₀ : δ₀ ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_minL : δ₀ ≤ minL_P / 4 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_half : δ₀ ≤ 1 / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hδ_c : δ₀ ≤ (c_min - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_eps : δ₀ ≤ P.holderExp / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_tr : δ₀ ≤ δ_trans :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hQ_subW : ∀ i : Fin r,
        Q.markovInterval i ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) := fun i x hx ↦ by
      have hli := abs_lt.mp (hQ.1 i).1
      have hri := abs_lt.mp (hQ.1 i).2
      rw [RegularCantorPresentation.markovInterval_apply] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have himg_close : ∀ i : Fin r,
        |imgMin Q i - imgMin P i| < (1 + M_max) * δ₀ ∧
          |imgMax Q i - imgMax P i| < (1 + M_max) * δ₀ := fun i ↦ by
      have hl_mem : Q.leftEnd i ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) :=
        hQ_subW i (left_mem_Icc.mpr (Q.lt_end i).le)
      have hr_mem : Q.rightEnd i ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) :=
        hQ_subW i (right_mem_Icc.mpr (Q.lt_end i).le)
      have hlP_mem : P.leftEnd i ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) :=
        ⟨by linarith, by linarith [(P.lt_end i).le]⟩
      have hrP_mem : P.rightEnd i ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) :=
        ⟨by linarith [(P.lt_end i).le], by linarith⟩
      have hQ_l : |Q.expandingMap (Q.leftEnd i) - P.expandingMap (Q.leftEnd i)| < δ₀ :=
        ((hQ.2.2.2 i).2 (Q.leftEnd i) (left_mem_Icc.mpr (Q.lt_end i).le)).1
      have hQ_r : |Q.expandingMap (Q.rightEnd i) - P.expandingMap (Q.rightEnd i)| < δ₀ :=
        ((hQ.2.2.2 i).2 (Q.rightEnd i) (right_mem_Icc.mpr (Q.lt_end i).le)).1
      have hP_l := (hW_mvt i _ hl_mem _ hlP_mem).2
      have hP_r := (hW_mvt i _ hr_mem _ hrP_mem).2
      have hl_tot : |Q.expandingMap (Q.leftEnd i) - P.expandingMap (P.leftEnd i)| <
          (1 + M_max) * δ₀ := by
        have hm := mul_le_mul_of_nonneg_left (hQ.1 i).1.le (by positivity : 0 ≤ M_max)
        have htr := abs_sub_le (Q.expandingMap (Q.leftEnd i))
          (P.expandingMap (Q.leftEnd i)) (P.expandingMap (P.leftEnd i))
        have heq : δ₀ + M_max * δ₀ = (1 + M_max) * δ₀ := by ring
        linarith
      have hr_tot : |Q.expandingMap (Q.rightEnd i) - P.expandingMap (P.rightEnd i)| <
          (1 + M_max) * δ₀ := by
        have hm := mul_le_mul_of_nonneg_left (hQ.1 i).2.le (by positivity : 0 ≤ M_max)
        have htr := abs_sub_le (Q.expandingMap (Q.rightEnd i))
          (P.expandingMap (Q.rightEnd i)) (P.expandingMap (P.rightEnd i))
        have heq : δ₀ + M_max * δ₀ = (1 + M_max) * δ₀ := by ring
        linarith
      have hmin_le : ∀ a₁ b₁ a₂ b₂ : ℝ, |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| :=
        fun a₁ b₁ a₂ b₂ ↦ by
          rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2 <;>
            simp only [min_eq_left, min_eq_right, h1, h2]
          · exact le_max_left _ _
          · rw [abs_le]
            have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
            have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
            exact ⟨by linarith, by linarith⟩
          · rw [abs_le]
            have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
            have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
            exact ⟨by linarith, by linarith⟩
          · exact le_max_right _ _
      have hmax_le : ∀ a₁ b₁ a₂ b₂ : ℝ, |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| :=
        fun a₁ b₁ a₂ b₂ ↦ by
          rcases le_total a₁ b₁ with h1 | h1 <;> rcases le_total a₂ b₂ with h2 | h2 <;>
            simp only [max_eq_left, max_eq_right, h1, h2]
          · exact le_max_right _ _
          · rw [abs_le]
            have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
            have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
            exact ⟨by linarith, by linarith⟩
          · rw [abs_le]
            have ha := abs_le.mp (le_max_left |a₁ - a₂| |b₁ - b₂|)
            have hb := abs_le.mp (le_max_right |a₁ - a₂| |b₁ - b₂|)
            exact ⟨by linarith, by linarith⟩
          · exact le_max_left _ _
      exact ⟨(hmin_le _ _ _ _).trans_lt (max_lt hl_tot hr_tot),
        (hmax_le _ _ _ _).trans_lt (max_lt hl_tot hr_tot)⟩
    have hδ_le_mul : δ₀ ≤ (1 + M_max) * δ₀ := le_mul_of_one_le_left hδ₀_pos.le (by linarith)
    have hB : presentationTransitions Q = presentationTransitions P := by
      ext ⟨i, j⟩
      simp only [mem_presentationTransitions_iff]
      have htol := le_trans hδ_tr (Finset.inf'_le pairTol (Finset.mem_univ (i, j)))
      constructor
      · intro hQ_sub
        by_contra hP_not
        have hij_not : (i, j) ∉ presentationTransitions P := by
          simpa [mem_presentationTransitions_iff] using hP_not
        dsimp only [pairTol] at htol
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij_not] at htol
        have hdisjP : Disjoint (P.markovInterval j) (Icc (imgMin P i) (imgMax P i)) := by
          rw [Set.disjoint_left]; intro x hxj hximg
          rw [← image_expandingMap_markovInterval P i] at hximg
          obtain ⟨S, hSne, hS⟩ := P.image_eq_convexHull i
          have hS' : P.expandingMap '' P.markovInterval i =
              convexHull ℝ (⋃ k ∈ S, P.markovInterval k) := by
            simpa [RegularCantorPresentation.markovInterval_apply] using hS
          exact hP_not (hS' ▸ mem_convexHull_markovIntervals_subset P hSne hxj (hS' ▸ hximg))
        have hgap : P.rightEnd j < imgMin P i ∨ imgMax P i < P.leftEnd j := by
          by_contra hnot; push Not at hnot
          have hle1 : max (P.leftEnd j) (imgMin P i) ≤ min (P.rightEnd j) (imgMax P i) :=
            max_le (le_min (P.lt_end j).le hnot.2) (le_min hnot.1 min_le_max)
          exact Set.disjoint_left.mp hdisjP
            ⟨le_max_left _ _, hle1.trans (min_le_left _ _)⟩
            ⟨le_max_right _ _, hle1.trans (min_le_right _ _)⟩
        have h1M : 0 < 1 + M_max := by linarith
        have himg := himg_close i
        have hend := hQ.1 j
        have hleft_mem : Q.leftEnd j ∈ Q.markovInterval j := by
          rw [RegularCantorPresentation.markovInterval_apply]
          exact left_mem_Icc.mpr (Q.lt_end j).le
        have hright_mem : Q.rightEnd j ∈ Q.markovInterval j := by
          rw [RegularCantorPresentation.markovInterval_apply]
          exact right_mem_Icc.mpr (Q.lt_end j).le
        have hL_in := (image_expandingMap_markovInterval Q i) ▸ (hQ_sub hleft_mem)
        have hR_in := (image_expandingMap_markovInterval Q i) ▸ (hQ_sub hright_mem)
        rcases hgap with hl | _
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h] at htol
          have hprod : (1 + M_max) * δ₀ ≤ (imgMin P i - P.rightEnd j) / 4 :=
            (mul_le_mul_of_nonneg_left htol h1M.le).trans_eq (by field_simp [h1M.ne'])
          linarith [(abs_lt.mp himg.1).1, (abs_lt.mp hend.2).2, hR_in.1]
        · by_cases hl : P.rightEnd j < imgMin P i
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h] at htol
            have hprod : (1 + M_max) * δ₀ ≤ (imgMin P i - P.rightEnd j) / 4 :=
              (mul_le_mul_of_nonneg_left htol h1M.le).trans_eq (by field_simp [h1M.ne'])
            linarith [(abs_lt.mp himg.1).1, (abs_lt.mp hend.2).2, hR_in.1]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl] at htol
            have hprod : (1 + M_max) * δ₀ ≤ (P.leftEnd j - imgMax P i) / 4 :=
              (mul_le_mul_of_nonneg_left htol h1M.le).trans_eq (by field_simp [h1M.ne'])
            linarith [(abs_lt.mp himg.2).2, (abs_lt.mp hend.1).1, hL_in.2]
      · intro hP_sub
        have hij_mem : (i, j) ∈ presentationTransitions P :=
          mem_presentationTransitions_iff.mpr hP_sub
        dsimp only [pairTol] at htol
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hij_mem h] at htol
        have h1M : 0 < 1 + M_max := by linarith
        have hprod : (1 + M_max) * δ₀ ≤ (P.rightEnd j - P.leftEnd j) / 4 :=
          (mul_le_mul_of_nonneg_left htol h1M.le).trans_eq (by field_simp [h1M.ne'])
        have hδ_len : δ₀ ≤ (P.rightEnd j - P.leftEnd j) / 4 := hδ_le_mul.trans hprod
        let mid := (P.leftEnd j + P.rightEnd j) / 2
        have hmid_Q : mid ∈ Q.markovInterval j := by
          rw [RegularCantorPresentation.markovInterval_apply]
          have hl := abs_lt.mp (hQ.1 j).1; have hr := abs_lt.mp (hQ.1 j).2
          exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
        have hmid_imgQ : mid ∈ Q.expandingMap '' Q.markovInterval i := by
          rw [image_expandingMap_markovInterval Q i]
          have himg := himg_close i
          have h1 : imgMin P i ≤ P.leftEnd j :=
            ((image_expandingMap_markovInterval P i) ▸ hP_sub
              (left_mem_Icc.mpr (P.lt_end j).le)).1
          have h2 : P.rightEnd j ≤ imgMax P i :=
            ((image_expandingMap_markovInterval P i) ▸ hP_sub
              (right_mem_Icc.mpr (P.lt_end j).le)).2
          exact ⟨by dsimp [mid]; linarith [(abs_lt.mp himg.1).2],
            by dsimp [mid]; linarith [(abs_lt.mp himg.2).1]⟩
        obtain ⟨S, hSne, hS⟩ := Q.image_eq_convexHull i
        have hS' : Q.expandingMap '' Q.markovInterval i =
            convexHull ℝ (⋃ k ∈ S, Q.markovInterval k) := by
          simpa [RegularCantorPresentation.markovInterval_apply] using hS
        exact hS' ▸ mem_convexHull_markovIntervals_subset Q hSne hmid_Q (hS' ▸ hmid_imgQ)
    refine ⟨hB, hQ_subW, ?_⟩
    let gQ := toTypeSigmaExpandingMapOn Q hB
    have hgQ_len : ∀ a : Fin r, minL ≤ gQ.baseLength a ∧ gQ.baseLength a ≤ maxL := fun a ↦ by
      rw [toTypeSigmaExpandingMapOn_baseLength]
      have hl := abs_lt.mp (hQ.1 a).1; have hr := abs_lt.mp (hQ.1 a).2
      have hmin_a : minL_P ≤ P.rightEnd a - P.leftEnd a :=
        Finset.inf'_le (fun k ↦ P.rightEnd k - P.leftEnd k) (Finset.mem_univ a)
      have hmax_a : P.rightEnd a - P.leftEnd a ≤ maxL_P :=
        Finset.le_sup' (fun k ↦ P.rightEnd k - P.leftEnd k) (Finset.mem_univ a)
      exact ⟨(min_le_right 1 (minL_P / 2)).trans (by linarith),
        (by linarith : Q.rightEnd a - Q.leftEnd a ≤ maxL_P + 1).trans (le_max_right 1 _)⟩
    have hgQ_deriv : ∀ e : presentationTransitions P, ∀ x ∈ gQ.subInterval e,
        cMin ≤ |deriv (gQ.branch e) x| ∧ |deriv (gQ.branch e) x| ≤ MMax := fun e x hx ↦ by
      have hx_mark : x ∈ Q.markovInterval e.1.1 := by
        rw [toTypeSigmaExpandingMapOn_subInterval] at hx
        exact hx.1
      have hxW := hQ_subW e.1.1 hx_mark
      have hP_bd := hW_deriv e.1.1 x hxW
      rw [toTypeSigmaExpandingMapOn_branch]
      have hdiff₁ := abs_sub_abs_le_abs_sub (deriv Q.expandingMap x) (deriv P.expandingMap x)
      have hdiff₂ := abs_sub_abs_le_abs_sub (deriv P.expandingMap x) (deriv Q.expandingMap x)
      rw [abs_sub_comm] at hdiff₂
      have hle_diff : |deriv Q.expandingMap x - deriv P.expandingMap x| < (c_min - 1) / 2 :=
        ((hQ.2.2.2 e.1.1).2 x hx_mark).2.trans_le hδ_c
      have hle_half : |deriv Q.expandingMap x - deriv P.expandingMap x| < 1 / 2 :=
        ((hQ.2.2.2 e.1.1).2 x hx_mark).2.trans_le hδ_half
      dsimp [cMin, MMax]
      exact ⟨by linarith [hdiff₂, hP_bd.1], by linarith [hdiff₁, hP_bd.2]⟩
    have hgQ_eps : epsMin ≤ gQ.holderExp ∧ gQ.holderExp ≤ epsMax := by
      rw [toTypeSigmaExpandingMapOn_holderExp]
      have habs := abs_lt.mp hQ.2.2.1
      dsimp [epsMin, epsMax]
      exact ⟨by linarith [hδ_eps], by linarith [hδ_half]⟩
    have hgQ_hc : (gQ.holderConst : ℝ) ≤ holderConstMax := by
      rw [toTypeSigmaExpandingMapOn_holderConst]
      have habs := abs_lt.mp hQ.2.1
      dsimp [holderConstMax]
      linarith [hδ_half]
    have hgQ_minE : cMin ≤ gQ.minExpansion := by
      by_cases hBne : (presentationTransitions P).Nonempty
      · exact gQ.le_minExpansion hBne fun e t ht ↦ (hgQ_deriv e t ht).1
      · change cMin ≤ if h : (presentationTransitions P).Nonempty then _ else 2
        rw [dite_eq_right hBne]; exact hcMin_le
    have hgQ_lam : gQ.contractionRate ≤ cMin⁻¹ := by
      rw [TypeSigmaExpandingMap.contractionRate_def]
      exact inv_anti₀ (zero_lt_one.trans hcMin_gt) hgQ_minE
    have hgQ_rho : gQ.contractionRate ^ gQ.holderExp ≤ rhoMax := by
      refine (Real.rpow_le_rpow gQ.contractionRate_pos.le hgQ_lam gQ.holderExp_pos.le).trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_lt.le hgQ_eps.1
    have hgQ_tail : gQ.distortionTailConst ≤ tailConstMax := by
      rw [TypeSigmaExpandingMap.distortionTailConst_def]
      have hmaxB : gQ.maxBaseLength ≤ maxL := by
        change (if h : (Finset.univ : Finset (Fin r)).Nonempty then
          Finset.univ.sup' h gQ.baseLength else 1) ≤ maxL
        rw [dite_eq_left (Finset.univ_nonempty : (Finset.univ : Finset (Fin r)).Nonempty),
          Finset.sup'_le_iff]
        exact fun a _ ↦ (hgQ_len a).2
      have h1_le_maxL : 1 ≤ maxL := le_max_left _ _
      have hmaxB_pow : gQ.maxBaseLength ^ gQ.holderExp ≤ maxL ^ epsMax := by
        refine (Real.rpow_le_rpow gQ.maxBaseLength_pos.le hmaxB gQ.holderExp_pos.le).trans ?_
        exact Real.rpow_le_rpow_of_exponent_le h1_le_maxL hgQ_eps.2
      have hlogc : (gQ.logDerivHolderConst : ℝ) ≤ holderConstMax := by
        rw [TypeSigmaExpandingMap.logDerivHolderConst_coe]
        have hpow1 : gQ.contractionRate ^ gQ.holderExp ≤ 1 :=
          Real.rpow_le_one gQ.contractionRate_pos.le gQ.contractionRate_lt_one.le
            gQ.holderExp_pos.le
        exact (mul_le_of_le_one_right (NNReal.coe_nonneg _) hpow1).trans hgQ_hc
      have hnum : (gQ.logDerivHolderConst : ℝ) * gQ.maxBaseLength ^ gQ.holderExp ≤
          holderConstMax * maxL ^ epsMax :=
        mul_le_mul hlogc hmaxB_pow (Real.rpow_nonneg gQ.maxBaseLength_pos.le _)
          (by dsimp [holderConstMax]; positivity)
      exact div_le_div₀ (by positivity) hnum (sub_pos.mpr hrho_lt) (by linarith [hgQ_rho])
    exact ⟨hgQ_len, hgQ_deriv, hgQ_eps, hgQ_hc, hgQ_tail, hgQ_rho⟩

end TransitionInvariance

end Papers.arxiv_1306_5879
