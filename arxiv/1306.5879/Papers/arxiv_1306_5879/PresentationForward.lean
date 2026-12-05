module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v1), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_1306_5879.ExpandingMaps

import Mathlib.Tactic

/-!
# Forward Equivalence: Regular Cantor Presentations to Type-$\Sigma$ Expanding Maps

This module constructs the canonical `TypeSigmaExpandingMap` induced by a Markov-domain
`RegularCantorPresentation r` (`H.tex`, Section 2, line 205), identifies its Cantor set bijectively
with `P.cantorSet`, and proves that the associated subshift of finite type
`presentationTransitions P` is topologically mixing (`IsMixingSFT`) with every letter occurring in
a bi-infinite orbit (`EveryLetterOccurs`).

## Main declarations

* `Papers.arxiv_1306_5879.presentationTransitions`: transition set $\mathcal{B}(P)$ of pairs
  `(i, j)` satisfying $I_j \subseteq \psi(I_i)$.
* `Papers.arxiv_1306_5879.RegularCantorPresentation.toTypeSigmaExpandingMap`: induced
  `TypeSigmaExpandingMap (presentationTransitions P)` with $I(i) = I_i$ and
  $I(i, j) = I_i \cap \psi^{-1}(I_j)$.
* `Papers.arxiv_1306_5879.RegularCantorPresentation.mem_toTypeSigmaExpandingMap_cantorSet_iff`,
  `Papers.arxiv_1306_5879.RegularCantorPresentation.fst_image_toTypeSigmaExpandingMap_cantorSet`,
  `Papers.arxiv_1306_5879.RegularCantorPresentation.injOn_fst_toTypeSigmaExpandingMap_cantorSet`:
  bijection between the induced Cantor set and `P.cantorSet`.
* `Papers.arxiv_1306_5879.RegularCantorPresentation.isMixingSFT_presentationTransitions`,
  `Papers.arxiv_1306_5879.RegularCantorPresentation.everyLetterOccurs_presentationTransitions`:
  mixing and letter-occurrence properties of $\mathcal{B}(P)$.

## Source correspondence

* Section 2, Part 1 (`H.tex`, line 205): passing from a Markov-domain regular Cantor presentation
  $(\psi, \{K_i\})$ to an expanding map $g$ of type $\Sigma$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function Metric Set Topology
open scoped NNReal

/-- Canonical transition set of a `RegularCantorPresentation r`: pairs `(i, j)` where
`P.markovInterval j ⊆ P.expandingMap '' P.markovInterval i`. -/
noncomputable def presentationTransitions {r : ℕ} (P : RegularCantorPresentation r) :
    Finset (Fin r × Fin r) := by
  classical
  exact Finset.univ.filter fun p : Fin r × Fin r ↦
    P.markovInterval p.2 ⊆ P.expandingMap '' P.markovInterval p.1

lemma presentationTransitions_def {r : ℕ} (P : RegularCantorPresentation r) :
    presentationTransitions P = by
      classical
      exact Finset.univ.filter fun p : Fin r × Fin r ↦
        P.markovInterval p.2 ⊆ P.expandingMap '' P.markovInterval p.1 := rfl

@[simp, grind =]
lemma mem_presentationTransitions_iff {r : ℕ} {P : RegularCantorPresentation r}
    {p : Fin r × Fin r} :
    p ∈ presentationTransitions P ↔
      P.markovInterval p.2 ⊆ P.expandingMap '' P.markovInterval p.1 := by
  classical
  rw [presentationTransitions_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

namespace RegularCantorPresentation

private lemma contDiffAt_expandingMap {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r)
    {x : ℝ} (hx : x ∈ P.markovInterval i) : ContDiffAt ℝ 1 P.expandingMap x :=
  P.contDiffOn_nbhd.contDiffAt
    (P.isOpen_domainNbhd.mem_nhds (P.markovInterval_subset_domainNbhd i hx))

private lemma continuousOn_expandingMap {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    ContinuousOn P.expandingMap (P.markovInterval i) :=
  P.contDiffOn_nbhd.continuousOn.mono (P.markovInterval_subset_domainNbhd i)

private lemma continuousOn_deriv_expandingMap {r : ℕ} (P : RegularCantorPresentation r)
    (i : Fin r) : ContinuousOn (deriv P.expandingMap) (P.markovInterval i) :=
  (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) P.isOpen_domainNbhd).mp
    P.contDiffOn_nbhd).2.2.continuousOn).mono (P.markovInterval_subset_domainNbhd i)

private lemma deriv_expandingMap_ne_zero {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r)
    {x : ℝ} (hx : x ∈ P.markovInterval i) : deriv P.expandingMap x ≠ 0 := by
  intro h0
  have h1 := P.one_lt_abs_deriv i x (by simpa [markovInterval_apply] using hx)
  rw [h0, abs_zero] at h1; linarith

private theorem deriv_sign_dichotomy {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    (∀ t ∈ P.markovInterval i, 1 < deriv P.expandingMap t) ∨
      (∀ t ∈ P.markovInterval i, deriv P.expandingMap t < -1) := by
  have hleft : P.leftEnd i ∈ P.markovInterval i := by
    rw [markovInterval_apply]; exact left_mem_Icc.mpr (P.lt_end i).le
  have hconn : IsPreconnected (deriv P.expandingMap '' P.markovInterval i) := by
    rw [markovInterval_apply]
    exact isPreconnected_Icc.image _
      (by simpa [markovInterval_apply] using P.continuousOn_deriv_expandingMap i)
  have hlt1 : ∀ x ∈ P.markovInterval i, 1 < |deriv P.expandingMap x| := fun x hx ↦
    P.one_lt_abs_deriv i x (by simpa [markovInterval_apply] using hx)
  rcases lt_abs.mp (hlt1 _ hleft) with hpos | hneg
  · left; intro t ht; rcases lt_abs.mp (hlt1 _ ht) with htpos | htneg
    · exact htpos
    · exfalso
      rcases hconn.ordConnected.out (mem_image_of_mem _ ht) (mem_image_of_mem _ hleft)
        ⟨by linarith, zero_le_one.trans hpos.le⟩ with ⟨z, hz, hz0⟩
      exact P.deriv_expandingMap_ne_zero i hz hz0
  · right; intro t ht; rcases lt_abs.mp (hlt1 _ ht) with htpos | htneg
    · exfalso
      rcases hconn.ordConnected.out (mem_image_of_mem _ hleft) (mem_image_of_mem _ ht)
        ⟨by linarith, zero_le_one.trans htpos.le⟩ with ⟨z, hz, hz0⟩
      exact P.deriv_expandingMap_ne_zero i hz hz0
    · linarith

private theorem strictMonoOn_or_strictAntiOn_markovInterval {r : ℕ}
    (P : RegularCantorPresentation r) (i : Fin r) :
    StrictMonoOn P.expandingMap (P.markovInterval i) ∨
      StrictAntiOn P.expandingMap (P.markovInterval i) := by
  rcases P.deriv_sign_dichotomy i with hpos | hneg
  · left; rw [markovInterval_apply]
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (by simpa [markovInterval_apply] using P.continuousOn_expandingMap i) fun x hx ↦
      zero_lt_one.trans (hpos x (by simpa [markovInterval_apply] using interior_subset hx))
  · right
    have hneg_mono : StrictMonoOn (-P.expandingMap) (P.markovInterval i) := by
      rw [markovInterval_apply]
      exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (by simpa [markovInterval_apply] using (P.continuousOn_expandingMap i).neg)
        fun x hx ↦ by
          rw [deriv.neg]
          linarith [hneg x (by simpa [markovInterval_apply] using interior_subset hx)]
    exact fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp (hneg_mono hx hy hxy)

private lemma isCompact_markovInterval_inter_preimage {r : ℕ} (P : RegularCantorPresentation r)
    (i j : Fin r) :
    IsCompact (P.markovInterval i ∩ P.expandingMap ⁻¹' P.markovInterval j) := by
  have hclosed_pre : IsClosed (P.markovInterval i ∩ P.expandingMap ⁻¹' P.markovInterval j) := by
    rw [markovInterval_apply, markovInterval_apply]
    exact (P.continuousOn_expandingMap i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
  have hcomp_i : IsCompact (P.markovInterval i) := by
    rw [markovInterval_apply]; exact isCompact_Icc
  exact hcomp_i.of_isClosed_subset hclosed_pre inter_subset_left

private lemma markovInterval_inter_preimage_eq_Icc {r : ℕ} (P : RegularCantorPresentation r)
    (e : presentationTransitions P) :
    P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2 =
      Icc (sInf (P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2))
        (sSup (P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2)) := by
  let S := P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2
  have he : P.markovInterval e.1.2 ⊆ P.expandingMap '' P.markovInterval e.1.1 :=
    mem_presentationTransitions_iff.mp e.2
  have hL2 : P.leftEnd e.1.2 ∈ P.markovInterval e.1.2 := by
    rw [markovInterval_apply]; exact left_mem_Icc.mpr (P.lt_end e.1.2).le
  rcases he hL2 with ⟨u, hu, hfu⟩
  have hne : S.Nonempty := ⟨u, hu, by rw [mem_preimage, hfu]; exact hL2⟩
  have hcomp : IsCompact S := P.isCompact_markovInterval_inter_preimage e.1.1 e.1.2
  refine le_antisymm (fun x hx ↦ ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩) ?_
  intro z ⟨hz1, hz2⟩
  have hinf : sInf S ∈ S := hcomp.sInf_mem hne
  have hsup : sSup S ∈ S := hcomp.sSup_mem hne
  have hinf1 : sInf S ∈ P.markovInterval e.1.1 := hinf.1
  have hsup1 : sSup S ∈ P.markovInterval e.1.1 := hsup.1
  rw [markovInterval_apply] at hinf1 hsup1
  have hz_int : z ∈ P.markovInterval e.1.1 := by
    rw [markovInterval_apply]; exact ⟨hinf1.1.trans hz1, hz2.trans hsup1.2⟩
  refine ⟨hz_int, ?_⟩
  rw [mem_preimage, markovInterval_apply]
  rcases P.strictMonoOn_or_strictAntiOn_markovInterval e.1.1 with hm | ha
  · have hm1 := hm.monotoneOn hinf.1 hz_int hz1
    have hm2 := hm.monotoneOn hz_int hsup.1 hz2
    have hinf2 := hinf.2; have hsup2 := hsup.2
    rw [mem_preimage, markovInterval_apply] at hinf2 hsup2
    exact ⟨hinf2.1.trans hm1, hm2.trans hsup2.2⟩
  · have ha1 := ha.antitoneOn hinf.1 hz_int hz1
    have ha2 := ha.antitoneOn hz_int hsup.1 hz2
    have hinf2 := hinf.2; have hsup2 := hsup.2
    rw [mem_preimage, markovInterval_apply] at hinf2 hsup2
    exact ⟨hsup2.1.trans ha2, ha1.trans hinf2.2⟩

private lemma lt_sInf_sSup_preimage {r : ℕ} (P : RegularCantorPresentation r)
    (e : presentationTransitions P) :
    sInf (P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2) <
      sSup (P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2) := by
  let S := P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2
  have he : P.markovInterval e.1.2 ⊆ P.expandingMap '' P.markovInterval e.1.1 :=
    mem_presentationTransitions_iff.mp e.2
  have hL2 : P.leftEnd e.1.2 ∈ P.markovInterval e.1.2 := by
    rw [markovInterval_apply]; exact left_mem_Icc.mpr (P.lt_end e.1.2).le
  have hR2 : P.rightEnd e.1.2 ∈ P.markovInterval e.1.2 := by
    rw [markovInterval_apply]; exact right_mem_Icc.mpr (P.lt_end e.1.2).le
  rcases he hL2 with ⟨u, hu, hfu⟩
  rcases he hR2 with ⟨v, hv, hfv⟩
  have huv : u ≠ v := fun h ↦ (P.lt_end e.1.2).ne (hfu ▸ h ▸ hfv)
  have hcomp : IsCompact S := P.isCompact_markovInterval_inter_preimage e.1.1 e.1.2
  have hu_mem : u ∈ S := ⟨hu, by rw [mem_preimage, hfu]; exact hL2⟩
  have hv_mem : v ∈ S := ⟨hv, by rw [mem_preimage, hfv]; exact hR2⟩
  rcases huv.lt_or_gt with hlt | hgt
  · exact (csInf_le hcomp.bddBelow hu_mem).trans_lt (hlt.trans_le (le_csSup hcomp.bddAbove hv_mem))
  · exact (csInf_le hcomp.bddBelow hv_mem).trans_lt (hgt.trans_le (le_csSup hcomp.bddAbove hu_mem))

/-- Canonical `TypeSigmaExpandingMap` induced by any `RegularCantorPresentation` (Section 2,
`H.tex` line 205), taking $I(i) := I_i$ and $I(i, j) := I_i \cap \psi^{-1}(I_j)$. -/
noncomputable def toTypeSigmaExpandingMap {r : ℕ} (P : RegularCantorPresentation r) :
    TypeSigmaExpandingMap (presentationTransitions P) where
  baseLeft i := P.leftEnd i
  baseRight i := P.rightEnd i
  lt_base := P.lt_end
  subLeft e := sInf (P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2)
  subRight e := sSup (P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2)
  lt_sub := fun e ↦ by exact P.lt_sInf_sSup_preimage e
  sub_subset_base e := by
    rw [← P.markovInterval_inter_preimage_eq_Icc e]
    exact inter_subset_left.trans (by rw [markovInterval_apply])
  pairwise_disjoint_sub := by
    intro e₁ e₂ hne heq_fst
    have hj_ne : e₁.1.2 ≠ e₂.1.2 := fun hj ↦ hne (Subtype.ext (Prod.ext heq_fst hj))
    rw [← P.markovInterval_inter_preimage_eq_Icc e₁,
      ← P.markovInterval_inter_preimage_eq_Icc e₂]
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact Set.disjoint_left.mp (P.pairwise_disjoint hj_ne)
      (by simpa [markovInterval_apply] using hx₁.2)
      (by simpa [markovInterval_apply] using hx₂.2)
  branch _ := P.expandingMap
  branchNbhd _ := P.domainNbhd
  isOpen_branchNbhd _ := P.isOpen_domainNbhd
  sub_subset_branchNbhd e := by
    rw [← P.markovInterval_inter_preimage_eq_Icc e]
    exact inter_subset_left.trans (P.markovInterval_subset_domainNbhd e.1.1)
  holderExp := P.holderExp
  holderExp_pos := P.holderExp_pos
  holderConst := P.holderConst
  contDiffOn_branch _ := P.contDiffOn_nbhd
  holderOn_deriv e := by
    rw [← P.markovInterval_inter_preimage_eq_Icc e]
    exact (P.holderOn_deriv e.1.1).mono
      (inter_subset_left.trans (by rw [markovInterval_apply]))
  one_lt_abs_deriv e t ht := by
    rw [← P.markovInterval_inter_preimage_eq_Icc e] at ht
    exact P.one_lt_abs_deriv e.1.1 t (by simpa [markovInterval_apply] using ht.1)
  image_branch e := by
    rw [← P.markovInterval_inter_preimage_eq_Icc e, ← markovInterval_apply]
    refine le_antisymm ?_ ?_
    · rintro y ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro y hy
      rcases (mem_presentationTransitions_iff.mp e.2) hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩

@[simp, grind =] lemma toTypeSigmaExpandingMap_baseLeft {r : ℕ}
    (P : RegularCantorPresentation r) (i : Fin r) :
    P.toTypeSigmaExpandingMap.baseLeft i = P.leftEnd i := rfl

@[simp, grind =] lemma toTypeSigmaExpandingMap_baseRight {r : ℕ}
    (P : RegularCantorPresentation r) (i : Fin r) :
    P.toTypeSigmaExpandingMap.baseRight i = P.rightEnd i := rfl

@[simp, grind =] lemma toTypeSigmaExpandingMap_baseInterval {r : ℕ}
    (P : RegularCantorPresentation r) (i : Fin r) :
    P.toTypeSigmaExpandingMap.baseInterval i = P.markovInterval i := rfl

@[simp, grind =] lemma toTypeSigmaExpandingMap_subInterval {r : ℕ}
    (P : RegularCantorPresentation r) (e : presentationTransitions P) :
    P.toTypeSigmaExpandingMap.subInterval e =
      P.markovInterval e.1.1 ∩ P.expandingMap ⁻¹' P.markovInterval e.1.2 :=
  (P.markovInterval_inter_preimage_eq_Icc e).symm

@[simp, grind =] lemma toTypeSigmaExpandingMap_branch {r : ℕ}
    (P : RegularCantorPresentation r) (e : presentationTransitions P) :
    P.toTypeSigmaExpandingMap.branch e = P.expandingMap := rfl

@[simp, grind =] lemma toTypeSigmaExpandingMap_holderExp {r : ℕ}
    (P : RegularCantorPresentation r) :
    P.toTypeSigmaExpandingMap.holderExp = P.holderExp := rfl

@[simp, grind =] lemma toTypeSigmaExpandingMap_holderConst {r : ℕ}
    (P : RegularCantorPresentation r) :
    P.toTypeSigmaExpandingMap.holderConst = P.holderConst := rfl

private lemma mem_convexHull_markovIntervals_iff {r : ℕ} (P : RegularCantorPresentation r)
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
    rw [markovInterval_apply] at hyk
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
      rw [markovInterval_apply, hk₁_eq]; exact left_mem_Icc.mpr (P.lt_end k₁).le
    · change S.sup' hS P.rightEnd ∈ P.markovInterval k₂
      rw [markovInterval_apply, hk₂_eq]; exact right_mem_Icc.mpr (P.lt_end k₂).le
  rw [hch_eq] at hxch ⊢
  rw [markovInterval_apply] at hxj ⊢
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

private lemma invBranch_toTypeSigmaExpandingMap_apply {r : ℕ}
    (P : RegularCantorPresentation r) (e : presentationTransitions P) {x : ℝ}
    (hx : x ∈ P.markovInterval e.1.2) :
    P.expandingMap (P.toTypeSigmaExpandingMap.invBranch e x) = x :=
  P.toTypeSigmaExpandingMap.branch_invBranch e (by simpa using hx)

private lemma wordInvBranch_iterate_eq {r : ℕ} (P : RegularCantorPresentation r) :
    ∀ {n : ℕ} (w : AdmissibleWord (presentationTransitions P) n) {x : ℝ},
      x ∈ P.markovInterval w.last →
        ∀ k : Fin (n + 1), (P.expandingMap^[k.1]) (P.toTypeSigmaExpandingMap.wordInvBranch w x) ∈
          P.markovInterval (w k)
  | 0, w, x, hx, k => by
    have hk0 : k = 0 := Fin.eq_zero k
    subst hk0
    simpa [TypeSigmaExpandingMap.wordInvBranch_zero_apply] using hx
  | n + 1, w, x, hx, k => by
    refine Fin.cases ?_ (fun m ↦ ?_) k
    · simpa [TypeSigmaExpandingMap.wordInvBranch_zero_apply] using
        P.toTypeSigmaExpandingMap.mapsTo_wordInvBranch w (by simpa using hx)
    · let e : presentationTransitions P := ⟨(w 0, w 1), w.step_mem 0⟩
      have htail : P.toTypeSigmaExpandingMap.wordInvBranch w.tail x ∈ P.markovInterval (w 1) :=
        by simpa using P.toTypeSigmaExpandingMap.mapsTo_wordInvBranch w.tail (by simpa using hx)
      have heval : P.expandingMap (P.toTypeSigmaExpandingMap.wordInvBranch w x) =
          P.toTypeSigmaExpandingMap.wordInvBranch w.tail x := by
        rw [TypeSigmaExpandingMap.wordInvBranch_succ_apply]
        exact P.invBranch_toTypeSigmaExpandingMap_apply e htail
      rw [Fin.val_succ, Function.iterate_succ_apply, heval]
      simpa [AdmissibleWord.tail_apply] using P.wordInvBranch_iterate_eq w.tail hx m

private lemma mem_wordInterval_of_orbit {r : ℕ} (P : RegularCantorPresentation r) :
    ∀ {n : ℕ} (w : AdmissibleWord (presentationTransitions P) n) {x : ℝ},
      (∀ k : Fin (n + 1), (P.expandingMap^[k.1]) x ∈ P.markovInterval (w k)) →
        x ∈ P.toTypeSigmaExpandingMap.wordInterval w
  | 0, w, x, h => by
    simpa [TypeSigmaExpandingMap.wordInterval_zero] using h 0
  | n + 1, w, x, h => by
    let e : presentationTransitions P := ⟨(w 0, w 1), w.step_mem 0⟩
    have hx_sub : x ∈ P.toTypeSigmaExpandingMap.subInterval e := by
      rw [toTypeSigmaExpandingMap_subInterval]
      exact ⟨by simpa using h 0, by simpa [Function.iterate_one] using h 1⟩
    have hfx_mem : P.expandingMap x ∈ P.toTypeSigmaExpandingMap.wordInterval w.tail := by
      refine P.mem_wordInterval_of_orbit w.tail fun k ↦ ?_
      rw [← Function.iterate_succ_apply P.expandingMap k.1 x]
      simpa [AdmissibleWord.tail_apply, Fin.val_succ] using h k.succ
    rw [TypeSigmaExpandingMap.wordInterval_succ_eq_image]
    refine ⟨P.expandingMap x, hfx_mem, ?_⟩
    have hleft := P.toTypeSigmaExpandingMap.invBranch_branch e
      (by simpa [toTypeSigmaExpandingMap_subInterval] using hx_sub)
    simpa using hleft

/-- Exact membership characterization for `P.toTypeSigmaExpandingMap.cantorSet`. -/
theorem mem_toTypeSigmaExpandingMap_cantorSet_iff {r : ℕ} (P : RegularCantorPresentation r)
    {x : ℝ} {i : Fin r} :
    (x, i) ∈ P.toTypeSigmaExpandingMap.cantorSet ↔ x ∈ P.cantorSet ∧ x ∈ P.markovInterval i := by
  rw [TypeSigmaExpandingMap.mem_cantorSet_iff]
  constructor
  · intro h
    obtain ⟨w0, hw0_head, hx0⟩ := h 0
    have hxi : x ∈ P.markovInterval i := by
      rw [TypeSigmaExpandingMap.wordInterval_zero, toTypeSigmaExpandingMap_baseInterval] at hx0
      have hw0' : w0.toFun 0 = i := by simpa [AdmissibleWord.head_def] using hw0_head
      exact hw0' ▸ hx0
    refine ⟨fun n ↦ ?_, hxi⟩
    obtain ⟨wn, _, hxn⟩ := h n
    rcases hxn with ⟨y, hy, rfl⟩
    exact mem_markovDomain.mpr ⟨wn (Fin.last n),
      P.wordInvBranch_iterate_eq wn hy (Fin.last n)⟩
  · rintro ⟨hxK, hxi⟩ n
    have hstep : ∀ k : ℕ, ∃ j : Fin r, (P.expandingMap^[k]) x ∈ P.markovInterval j :=
      fun k ↦ mem_markovDomain.mp (hxK k)
    choose idx hidx using hstep
    have hidx0 : idx 0 = i := by
      by_contra hne
      exact Set.disjoint_left.mp (P.pairwise_disjoint hne)
        (by simpa [markovInterval_apply] using hidx 0)
        (by simpa [markovInterval_apply] using hxi)
    let w : AdmissibleWord (presentationTransitions P) n :=
      { toFun := fun k ↦ idx k.1
        step_mem := fun k ↦ by
          rw [mem_presentationTransitions_iff]
          obtain ⟨S, hSne, hS⟩ := P.image_eq_convexHull (idx k.1)
          have hS' : P.expandingMap '' P.markovInterval (idx k.1) =
              convexHull ℝ (⋃ j ∈ S, P.markovInterval j) := by
            simpa [markovInterval_apply] using hS
          have himg : (P.expandingMap^[k.1 + 1]) x ∈
              P.expandingMap '' P.markovInterval (idx k.1) := by
            rw [Function.iterate_succ_apply']
            exact mem_image_of_mem _ (hidx k.1)
          have hmem_ch : (P.expandingMap^[k.1 + 1]) x ∈
              convexHull ℝ (⋃ j ∈ S, P.markovInterval j) := hS' ▸ himg
          have hsub := P.mem_convexHull_markovIntervals_iff hSne (hidx (k.1 + 1)) hmem_ch
          dsimp only
          rw [Fin.val_castSucc, Fin.val_succ, hS']
          exact hsub }
    refine ⟨w, by simpa [w] using hidx0, P.mem_wordInterval_of_orbit w fun k ↦ hidx k.1⟩

/-- The first projection maps `P.toTypeSigmaExpandingMap.cantorSet` bijectively onto
`P.cantorSet`. -/
theorem fst_image_toTypeSigmaExpandingMap_cantorSet {r : ℕ} (P : RegularCantorPresentation r) :
    Prod.fst '' P.toTypeSigmaExpandingMap.cantorSet = P.cantorSet := by
  ext x; simp only [mem_image, Prod.exists, mem_toTypeSigmaExpandingMap_cantorSet_iff]
  refine ⟨by rintro ⟨_, i, ⟨hxK, _⟩, rfl⟩; exact hxK, fun hxK ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_markovDomain.mp (P.cantorSet_subset_markovDomain hxK)
  exact ⟨x, i, ⟨hxK, hxi⟩, rfl⟩

theorem injOn_fst_toTypeSigmaExpandingMap_cantorSet {r : ℕ} (P : RegularCantorPresentation r) :
    InjOn Prod.fst P.toTypeSigmaExpandingMap.cantorSet := by
  rintro ⟨x₁, i₁⟩ h₁ ⟨x₂, i₂⟩ h₂ heq
  dsimp at heq; subst heq
  rw [mem_toTypeSigmaExpandingMap_cantorSet_iff] at h₁ h₂
  have hi : i₁ = i₂ := by
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne)
      (by simpa [markovInterval_apply] using h₁.2)
      (by simpa [markovInterval_apply] using h₂.2)
  subst hi; rfl

/-- `presentationTransitions P` is topologically mixing when `0 < r`. -/
theorem isMixingSFT_presentationTransitions {r : ℕ} (_hr : 0 < r)
    (P : RegularCantorPresentation r) :
    IsMixingSFT (presentationTransitions P) := by
  obtain ⟨N, hN⟩ := P.mixing
  refine ⟨max N 1, le_max_right N 1, fun n hn a b ↦ ?_⟩
  have hNn : N ≤ n := (le_max_left N 1).trans hn
  have hmix := hN n hNn a
  change (P.expandingMap^[n]) '' (P.cantorSet ∩ P.markovInterval a) = P.cantorSet at hmix
  have hb_mem : P.leftEnd b ∈ P.cantorSet := P.leftEnd_mem_cantorSet b
  rw [← hmix] at hb_mem
  obtain ⟨x, ⟨hxK, hxa⟩, hfx⟩ := hb_mem
  have hstep : ∀ k : ℕ, ∃ j : Fin r, (P.expandingMap^[k]) x ∈ P.markovInterval j :=
    fun k ↦ mem_markovDomain.mp (hxK k)
  choose idx hidx using hstep
  have hidx0 : idx 0 = a := by
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne)
      (by simpa [markovInterval_apply] using hidx 0)
      (by simpa [markovInterval_apply] using hxa)
  have hidxn : idx n = b := by
    have hxb : (P.expandingMap^[n]) x ∈ P.markovInterval b := by
      rw [hfx, markovInterval_apply]; exact left_mem_Icc.mpr (P.lt_end b).le
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne)
      (by simpa [markovInterval_apply] using hidx n)
      (by simpa [markovInterval_apply] using hxb)
  refine ⟨{ toFun := fun k ↦ idx k.1
            step_mem := fun k ↦ by
              rw [mem_presentationTransitions_iff]
              obtain ⟨S, hSne, hS⟩ := P.image_eq_convexHull (idx k.1)
              have hS' : P.expandingMap '' P.markovInterval (idx k.1) =
                  convexHull ℝ (⋃ j ∈ S, P.markovInterval j) := by
                simpa [markovInterval_apply] using hS
              have hmem_ch : (P.expandingMap^[k.1 + 1]) x ∈
                  convexHull ℝ (⋃ j ∈ S, P.markovInterval j) := by
                rw [← hS', Function.iterate_succ_apply']
                exact mem_image_of_mem _ (hidx k.1)
              dsimp only
              rw [Fin.val_castSucc, Fin.val_succ, hS']
              exact P.mem_convexHull_markovIntervals_iff hSne (hidx (k.1 + 1)) hmem_ch },
    by simpa using hidx0, by simpa [AdmissibleWord.last_def] using hidxn⟩

/-- Every letter in `Fin r` appears in a bi-infinite orbit of `presentationTransitions P`. -/
theorem everyLetterOccurs_presentationTransitions {r : ℕ} (P : RegularCantorPresentation r) :
    EveryLetterOccurs (presentationTransitions P) := by
  intro a
  obtain ⟨N, hN1, hmix⟩ := isMixingSFT_presentationTransitions (Fin.pos a) P
  obtain ⟨w, hw0, hwn⟩ := hmix N le_rfl a a
  let ω : ℤ → Fin r := fun z ↦ w ⟨(z % (N : ℤ)).toNat, by
    have h0 : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z (by omega)
    have hlt : z % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos z (by omega)
    omega⟩
  refine ⟨ω, fun z ↦ ?_, 0, ?_⟩
  · have hmod : 0 ≤ z % (N : ℤ) ∧ z % (N : ℤ) < (N : ℤ) :=
      ⟨Int.emod_nonneg z (by omega), Int.emod_lt_of_pos z (by omega)⟩
    by_cases hlast : z % (N : ℤ) = (N : ℤ) - 1
    · have hz1 : (z + 1) % (N : ℤ) = 0 := by
        rw [Int.add_emod, hlast]
        rcases eq_or_lt_of_le hN1 with rfl | hgt
        · simp
        · rw [Int.emod_eq_of_lt zero_le_one (by omega),
            show (N : ℤ) - 1 + 1 = N by ring, Int.emod_self]
      have ha_l : ω z = w (⟨N - 1, by omega⟩ : Fin N).castSucc := by
        dsimp [ω]; congr 1; ext; simp; omega
      have ha_r : ω (z + 1) = w (⟨N - 1, by omega⟩ : Fin N).succ := by
        have hsucc : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := by
          ext; simp; omega
        rw [hsucc, ← AdmissibleWord.last_def, hwn, ← hw0, AdmissibleWord.head_def]
        dsimp [ω]; congr 1; ext; simp [hz1]
      rw [ha_l, ha_r]; exact w.step_mem ⟨N - 1, by omega⟩
    · have hz1 : (z + 1) % (N : ℤ) = z % (N : ℤ) + 1 := by
        rw [Int.add_emod]
        rcases eq_or_lt_of_le hN1 with rfl | hgt
        · exfalso; omega
        · rw [Int.emod_eq_of_lt zero_le_one (by omega),
            Int.emod_eq_of_lt (by omega) (by omega)]
      let k : ℕ := (z % (N : ℤ)).toNat
      have hk : k < N := by omega
      have ha_l : ω z = w (⟨k, hk⟩ : Fin N).castSucc := rfl
      have ha_r : ω (z + 1) = w (⟨k, hk⟩ : Fin N).succ := by
        dsimp [ω]; congr 1; ext; simp [hz1, k]; omega
      rw [ha_l, ha_r]; exact w.step_mem ⟨k, hk⟩
  · have h0 : ω 0 = w 0 := rfl
    exact h0.trans hw0

end RegularCantorPresentation

end Papers.arxiv_1306_5879
