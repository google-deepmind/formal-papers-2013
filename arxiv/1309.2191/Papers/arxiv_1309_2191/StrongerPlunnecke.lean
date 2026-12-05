module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Murphy, Eyvindur Ari Palsson, and
   Giorgis Petridis, "The Cardinality of Sumsets: Different Summands", arXiv:1309.2191 (v3),
   https://arxiv.org/abs/1309.2191. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_2191.PlunneckeSquare

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stronger Ruzsa Analog (Theorem 5.17)

This module formalizes Section 5.4 (Theorem 5.17) of `main.tex`
(`arXiv:1309.2191v3`):

* For any square commutative `Q_h`-hypercube graph `G` (`1 ≤ h`) and any nonempty subset
  `X ⊆ V_0(G)` achieving `μ_1(G)`, `|im_G(X, V_h)| ≤ (μ_1(G) / h)^h * |X|`.

## Main declarations

* `Papers.«arxiv-1309.2191».HypercubeGraph.card_im_top_le_of_achieving_magRatio_one`:
  Theorem 5.17.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 5.4:
  Theorem 5.17 (`main.tex:758–813`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1309_2191

namespace HypercubeGraph

universe u

/-! ### Theorem 5.17 (`main.tex:758–813`) -/

/-- Forward-image cardinalities in `G.forwardReach X` match forward-image cardinalities in `G`. -/
private theorem card_im_forwardReach {h : ℕ} {G : HypercubeGraph.{u} h} [DecidableEq G.V]
    {X : Finset G.V} (Z : Finset (G.forwardReach X).V) (i : Fin (h + 1)) :
    ((G.forwardReach X).toDirectedGraph.im Z ((G.forwardReach X).toLayeredGraph.layerSet i)).card =
      (G.toDirectedGraph.im (Z.image Subtype.val) (G.toLayeredGraph.layerSet i)).card := by
  classical
  let sL := (G.forwardReach X).toDirectedGraph.im Z ((G.forwardReach X).toLayeredGraph.layerSet i)
  let sR := G.toDirectedGraph.im (Z.image Subtype.val) (G.toLayeredGraph.layerSet i)
  let f : sL → sR := fun w ↦
    ⟨w.1.1, by
      obtain ⟨hw_l, z, hzZ, hzw⟩ := DirectedGraph.mem_im_iff.mp w.2
      have hw_lG : w.1.1 ∈ G.toLayeredGraph.layerSet i :=
        LayeredGraph.mem_layerSet_iff.mpr (Fin.ext (by
          have hc := card_idx_eq_of_mem_layerSet (G := G.forwardReach X) hw_l
          exact (G.toLayeredGraph_layer_val w.1.1).trans hc))
      have hzwG : G.Reachable z.1 w.1.1 := reachable_forwardReach_iff.mp hzw
      exact DirectedGraph.mem_im_iff.mpr
        ⟨hw_lG, z.1, Finset.mem_image_of_mem _ hzZ, hzwG⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hval : a.1.1 = b.1.1 := congrArg (fun p : sR ↦ p.1) hab
      exact Subtype.ext (Subtype.ext hval)
    · rintro ⟨v, hv⟩
      have hv_ex : ∃ v' ∈ sL, v'.1 = v := by
        obtain ⟨hv_l, x, hx_img, hxv⟩ := DirectedGraph.mem_im_iff.mp hv
        obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hx_img
        have hv_reach : v ∈ G.forwardReachVerts X := by
          obtain ⟨x₀, hx₀, hx₀z⟩ := mem_forwardReachVerts_iff.mp z.2
          exact mem_forwardReachVerts_iff.mpr ⟨x₀, hx₀, G.reachable_trans hx₀z hxv⟩
        let v' : (G.forwardReach X).V := ⟨v, hv_reach⟩
        have hv'_l : v' ∈ (G.forwardReach X).toLayeredGraph.layerSet i :=
          LayeredGraph.mem_layerSet_iff.mpr (Fin.ext (by
            have hc := card_idx_eq_of_mem_layerSet (G := G) hv_l
            exact ((G.forwardReach X).toLayeredGraph_layer_val v').trans hc))
        have hv'_im : v' ∈ sL := DirectedGraph.mem_im_iff.mpr
          ⟨hv'_l, z, hzZ, reachable_forwardReach_iff.mpr hxv⟩
        exact ⟨v', hv'_im, rfl⟩
      obtain ⟨v', hv'_im, hv'_eq⟩ := hv_ex
      exact ⟨⟨v', hv'_im⟩, Subtype.ext hv'_eq⟩
  rw [← Fintype.card_coe sL, ← Fintype.card_coe sR]
  exact Fintype.card_of_bijective hf_bij

/-- Layer `0` of `G.forwardReach X` when `X ⊆ V_0(G)` has cardinality `X.card`, and subsets `Z` of
layer `0` map injectively to subsets `Z' ⊆ X`. -/
private theorem forwardReach_layerZero_props {h : ℕ} {G : HypercubeGraph.{u} h} [DecidableEq G.V]
    {X : Finset G.V} (hX_sub : X ⊆ G.toLayeredGraph.layerSet 0) :
    ((G.forwardReach X).toLayeredGraph.layerSet 0).card = X.card ∧
      ∀ Z ⊆ (G.forwardReach X).toLayeredGraph.layerSet 0,
        Z.image Subtype.val ⊆ X ∧ (Z.image Subtype.val).card = Z.card := by
  classical
  have hsub : ∀ v ∈ (G.forwardReach X).toLayeredGraph.layerSet 0, v.1 ∈ X := by
    intro v hv
    obtain ⟨x, hx, hxv⟩ := mem_forwardReachVerts_iff.mp v.2
    have hv_idx0 : G.idx v.1 = ∅ := by
      have hc := card_idx_eq_of_mem_layerSet (G := G.forwardReach X) hv
      exact Finset.card_eq_zero.mp hc
    have hx_idx0 : G.idx x = ∅ := mem_layerSet_toLayeredGraph_zero.mp (hX_sub hx)
    have hlayer : G.toLayeredGraph.layer x = G.toLayeredGraph.layer v.1 := by
      rw [toLayeredGraph_layer_eq_iff, hx_idx0, hv_idx0]
    exact (G.toLayeredGraph.eq_of_reachable_same_layer hxv hlayer) ▸ hx
  have hL0 : ((G.forwardReach X).toLayeredGraph.layerSet 0).card = X.card := by
    let e : (G.forwardReach X).toLayeredGraph.layerSet 0 ≃ X :=
      { toFun := fun v ↦ ⟨v.1.1, hsub v.1 v.2⟩
        invFun := fun x ↦ ⟨⟨x.1, mem_forwardReachVerts_iff.mpr ⟨x.1, x.2, G.reachable_refl x.1⟩⟩,
          (mem_layerSet_toLayeredGraph_zero (G := G.forwardReach X)).mpr
            ((mem_layerSet_toLayeredGraph_zero (G := G)).mp (hX_sub x.2))⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_coe ((G.forwardReach X).toLayeredGraph.layerSet 0), ← Fintype.card_coe X]
    exact Fintype.card_congr e
  refine ⟨hL0, fun Z hZ ↦ ⟨?_, Finset.card_image_of_injective Z Subtype.val_injective⟩⟩
  intro x hx
  obtain ⟨v, hvZ, rfl⟩ := Finset.mem_image.mp hx
  exact hsub v (hZ hvZ)

/-- Layer `0` of `G.forwardReach X` achieves `μ_1(G.forwardReach X) = μ_1(G)` whenever
`X ⊆ V_0(G)` is nonempty and achieves `μ_1(G)`. -/
private theorem magRatio_one_forwardReach_eq {h : ℕ} (hh : 1 ≤ h) {G : HypercubeGraph.{u} h}
    {X : Finset G.V} (hX_ne : X.Nonempty) (hX_sub : X ⊆ G.toLayeredGraph.layerSet 0)
    (hX_ach : G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
      ((G.im X (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) / (X.card : ℝ)) :
    (G.forwardReach X).toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
      G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ ∧
    (G.forwardReach X).toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
      (((G.forwardReach X).im ((G.forwardReach X).toLayeredGraph.layerSet 0)
        ((G.forwardReach X).toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) /
        (((G.forwardReach X).toLayeredGraph.layerSet 0).card : ℝ) := by
  classical
  let i1 : Fin (h + 1) := ⟨1, Nat.succ_le_succ hh⟩
  obtain ⟨hV0'_card, h_img_props⟩ := forwardReach_layerZero_props hX_sub
  have hV0'_ne : ((G.forwardReach X).toLayeredGraph.layerSet 0).Nonempty := by
    rw [← Finset.card_pos, hV0'_card]
    exact hX_ne.card_pos
  have hV0'_img_eq : ((G.forwardReach X).toLayeredGraph.layerSet 0).image Subtype.val = X := by
    apply Finset.eq_of_subset_of_card_le
      (h_img_props ((G.forwardReach X).toLayeredGraph.layerSet 0) Finset.Subset.rfl).1
    rw [(h_img_props ((G.forwardReach X).toLayeredGraph.layerSet 0) Finset.Subset.rfl).2,
      hV0'_card]
  have him_V0' : ((G.forwardReach X).toDirectedGraph.im
        ((G.forwardReach X).toLayeredGraph.layerSet 0)
        ((G.forwardReach X).toLayeredGraph.layerSet i1)).card =
      (G.toDirectedGraph.im X (G.toLayeredGraph.layerSet i1)).card := by
    exact (card_im_forwardReach ((G.forwardReach X).toLayeredGraph.layerSet 0) i1).trans
      (congrArg (fun Z ↦ (G.toDirectedGraph.im Z (G.toLayeredGraph.layerSet i1)).card) hV0'_img_eq)
  have hle_all : ∀ Z ⊆ (G.forwardReach X).toLayeredGraph.layerSet 0, Z.Nonempty →
      (((G.forwardReach X).toLayeredGraph.im ((G.forwardReach X).toLayeredGraph.layerSet 0)
          ((G.forwardReach X).toLayeredGraph.layerSet i1)).card : ℝ) /
        (((G.forwardReach X).toLayeredGraph.layerSet 0).card : ℝ) ≤
        (((G.forwardReach X).toLayeredGraph.im Z
          ((G.forwardReach X).toLayeredGraph.layerSet i1)).card : ℝ) /
          (Z.card : ℝ) := by
    intro Z hZ hZ_ne
    have hZ_subX := (h_img_props Z hZ).1
    have hZ_card := (h_img_props Z hZ).2
    have hZ_img_ne : (Z.image Subtype.val).Nonempty := hZ_ne.image Subtype.val
    have hZ_subG := hZ_subX.trans hX_sub
    have hmin_G := (G.toLayeredGraph.magRatio_eq_iff_le hX_ne hX_sub).mp hX_ach
      (Z.image Subtype.val) hZ_subG hZ_img_ne
    have hZ_im : ((G.forwardReach X).toDirectedGraph.im Z
          ((G.forwardReach X).toLayeredGraph.layerSet i1)).card =
        (G.toDirectedGraph.im (Z.image Subtype.val) (G.toLayeredGraph.layerSet i1)).card :=
      card_im_forwardReach Z i1
    have hgoal_eq :
        ((G.toDirectedGraph.im X (G.toLayeredGraph.layerSet i1)).card : ℝ) / (X.card : ℝ) ≤
          ((G.toDirectedGraph.im (Z.image Subtype.val)
            (G.toLayeredGraph.layerSet i1)).card : ℝ) /
            ((Z.image Subtype.val).card : ℝ) := hmin_G
    rw [← hZ_im, hZ_card] at hgoal_eq
    have hV0'_eq_lhs :
        (((G.forwardReach X).toLayeredGraph.im ((G.forwardReach X).toLayeredGraph.layerSet 0)
            ((G.forwardReach X).toLayeredGraph.layerSet i1)).card : ℝ) /
          (((G.forwardReach X).toLayeredGraph.layerSet 0).card : ℝ) =
        ((G.toDirectedGraph.im X (G.toLayeredGraph.layerSet i1)).card : ℝ) / (X.card : ℝ) := by
      change (((G.forwardReach X).toDirectedGraph.im ((G.forwardReach X).toLayeredGraph.layerSet 0)
            ((G.forwardReach X).toLayeredGraph.layerSet i1)).card : ℝ) /
          (((G.forwardReach X).toLayeredGraph.layerSet 0).card : ℝ) = _
      rw [him_V0', hV0'_card]
    rw [hV0'_eq_lhs]
    exact hgoal_eq
  have h_ach : (G.forwardReach X).toLayeredGraph.magRatio i1 =
      (((G.forwardReach X).toLayeredGraph.im ((G.forwardReach X).toLayeredGraph.layerSet 0)
          ((G.forwardReach X).toLayeredGraph.layerSet i1)).card : ℝ) /
        (((G.forwardReach X).toLayeredGraph.layerSet 0).card : ℝ) :=
    ((G.forwardReach X).toLayeredGraph.magRatio_eq_iff_le (i := i1) hV0'_ne Finset.Subset.rfl).mpr
      hle_all
  refine ⟨?_, h_ach⟩
  rw [h_ach]
  change (((G.forwardReach X).toDirectedGraph.im ((G.forwardReach X).toLayeredGraph.layerSet 0)
      ((G.forwardReach X).toLayeredGraph.layerSet i1)).card : ℝ) /
    (((G.forwardReach X).toLayeredGraph.layerSet 0).card : ℝ) = _
  rw [him_V0', hV0'_card, hX_ach]

/-- Minimal-`|V_0|` inductive core of Theorem 5.17:
if `G'` is a square commutative `Q_h`-hypercube graph (`1 ≤ h`) with nonempty `V_0(G')`
achieving `μ_1(G')`, then `|im_{G'}(V_0(G'), V_h(G'))| ≤ (μ_1(G') / h)^h * |V_0(G')|`. -/
private theorem card_im_top_le_of_layerZero_achieving {h : ℕ} (hh : 1 ≤ h) :
    ∀ n : ℕ, ∀ (G' : HypercubeGraph.{u} h),
      G'.IsSquareCommutative →
      (G'.toLayeredGraph.layerSet 0).card = n →
      (G'.toLayeredGraph.layerSet 0).Nonempty →
      G'.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
        ((G'.im (G'.toLayeredGraph.layerSet 0)
          (G'.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) /
          ((G'.toLayeredGraph.layerSet 0).card : ℝ) →
      ((G'.im (G'.toLayeredGraph.layerSet 0)
        (G'.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card : ℝ) ≤
          (G'.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ / (h : ℝ)) ^ h *
            ((G'.toLayeredGraph.layerSet 0).card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G' hsq' hn hV0_ne hD1_eq
    classical
    let i1 : Fin (h + 1) := ⟨1, Nat.succ_le_succ hh⟩
    let ih_idx : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
    let V0 : Finset G'.V := G'.toLayeredGraph.layerSet 0
    let V1 : Finset G'.V := G'.toLayeredGraph.layerSet i1
    let Vh : Finset G'.V := G'.toLayeredGraph.layerSet ih_idx
    let boundRatio : ℝ := (G'.toLayeredGraph.magRatio i1 / (h : ℝ)) ^ h
    by_contra hbad
    push Not at hbad
    let goodSubs : Finset (Finset G'.V) :=
      V0.powerset.filter fun Z ↦ Z.Nonempty ∧ ((G'.im Z Vh).card : ℝ) ≤ boundRatio * (Z.card : ℝ)
    have hgood_ne : goodSubs.Nonempty := by
      obtain ⟨Z, hZ_sub, hZ_ne, hZ_eq⟩ := G'.toLayeredGraph.exists_achieving_magRatio ih_idx hV0_ne
      have hDh_le := G'.magRatio_top_le_magRatio_one_div_pow hh hsq'
      rw [hZ_eq] at hDh_le
      have hZ_pos : (0 : ℝ) < Z.card := Nat.cast_pos.mpr hZ_ne.card_pos
      exact ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ_sub, hZ_ne,
        (div_le_iff₀ hZ_pos).mp hDh_le⟩⟩
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image goodSubs Finset.card hgood_ne
    obtain ⟨hS_pow, hS_ne, hS_bound⟩ := Finset.mem_filter.mp hS_mem
    have hS_sub : S ⊆ V0 := Finset.mem_powerset.mp hS_pow
    have hS_ne_V0 : S ≠ V0 := by
      rintro rfl
      have h1 : ((G'.im (G'.toLayeredGraph.layerSet 0)
            (G'.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card : ℝ) ≤
          (G'.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ / (h : ℝ)) ^ h *
            ((G'.toLayeredGraph.layerSet 0).card : ℝ) := hS_bound
      linarith
    let W0Target : Finset G'.V := V0 \ S
    have hW0T_ne : W0Target.Nonempty := by
      by_contra h_emp
      dsimp only [W0Target] at h_emp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_emp
      exact hS_ne_V0 (Finset.Subset.antisymm hS_sub h_emp)
    let imSVh : Finset G'.V := G'.im S Vh
    let WhTarget : Finset G'.V := Vh \ imSVh
    have hW0_in_ch : ∀ x ∈ W0Target, x ∈ G'.toDirectedGraph.channelVerts W0Target WhTarget := by
      intro x hxW0
      by_contra hx_not
      have hx_notS : x ∉ S := (Finset.mem_sdiff.mp hxW0).2
      have hx_V0 : x ∈ V0 := (Finset.mem_sdiff.mp hxW0).1
      have him_sub : G'.im (insert x S) Vh ⊆ G'.im S Vh := by
        intro y hy
        change y ∈ G'.toDirectedGraph.im (insert x S) Vh at hy
        rw [DirectedGraph.mem_im_iff] at hy ⊢
        obtain ⟨hyVh, z, hz_ins, hzy⟩ := hy
        rcases Finset.mem_insert.mp hz_ins with rfl | hzS
        · by_contra hy_notS
          have hy_not : y ∉ imSVh := by
            intro hyS
            rw [DirectedGraph.mem_im_iff] at hyS
            exact hy_notS hyS
          exact hx_not (DirectedGraph.mem_channelVerts_iff.mpr
            ⟨⟨z, hxW0, G'.reachable_refl z⟩, ⟨y, Finset.mem_sdiff.mpr ⟨hyVh, hy_not⟩, hzy⟩⟩)
        · exact ⟨hyVh, z, hzS, hzy⟩
      have hcard_le : (G'.im (insert x S) Vh).card ≤ (G'.im S Vh).card :=
        Finset.card_le_card him_sub
      have hbound_nonneg : 0 ≤ boundRatio :=
        pow_nonneg (div_nonneg (G'.toLayeredGraph.magRatio_nonneg _) (Nat.cast_nonneg h)) h
      have h_ins_bound : ((G'.im (insert x S) Vh).card : ℝ) ≤
          boundRatio * ((insert x S).card : ℝ) := by
        calc ((G'.im (insert x S) Vh).card : ℝ)
            ≤ (G'.im S Vh).card := by exact_mod_cast hcard_le
          _ ≤ boundRatio * (S.card : ℝ) := hS_bound
          _ ≤ boundRatio * ((insert x S).card : ℝ) :=
              mul_le_mul_of_nonneg_left
                (by exact_mod_cast Finset.card_le_card (Finset.subset_insert x S))
                hbound_nonneg
      have h_ins_mem : insert x S ∈ goodSubs :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx_V0, hS_sub⟩),
            Finset.insert_nonempty x S, h_ins_bound⟩
      have hcard_ins : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hx_notS
      have hcard_max := hS_max (insert x S) h_ins_mem
      omega
    let H : HypercubeGraph.{u} h := G'.channel W0Target WhTarget
    have hsqH : H.IsSquareCommutative := hsq'.channel W0Target WhTarget
    let W0 : Finset H.V := H.toLayeredGraph.layerSet 0
    let W1 : Finset H.V := H.toLayeredGraph.layerSet i1
    let Wh : Finset H.V := H.toLayeredGraph.layerSet ih_idx
    have hW0_val_eq : W0.image (Subtype.val : H.V → G'.V) = W0Target := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        obtain ⟨⟨w, hwW0, hwv⟩, _⟩ := DirectedGraph.mem_channelVerts_iff.mp v.2
        have hv_card : (G'.idx v.1).card = 0 := card_idx_eq_of_mem_layerSet (G := H) hv
        have hw_card : (G'.idx w).card = 0 := card_idx_eq_of_mem_layerSet (G := G')
          (Finset.sdiff_subset hwW0)
        have hlayer : G'.toLayeredGraph.layer w = G'.toLayeredGraph.layer v.1 := by
          rw [toLayeredGraph_layer_eq_iff, hw_card, hv_card]
        exact (G'.toLayeredGraph.eq_of_reachable_same_layer hwv hlayer) ▸ hwW0
      · intro hx
        refine Finset.mem_image.mpr ⟨⟨x, hW0_in_ch x hx⟩, ?_, rfl⟩
        have hx_V0 : x ∈ V0 := (Finset.mem_sdiff.mp hx).1
        exact (mem_layerSet_toLayeredGraph_zero (G := H)).mpr
          ((mem_layerSet_toLayeredGraph_zero (G := G')).mp hx_V0)
    have hW0_card : W0.card = V0.card - S.card := by
      have himg_card : (W0.image (Subtype.val : H.V → G'.V)).card = W0.card :=
        Finset.card_image_of_injective W0 Subtype.val_injective
      rw [← himg_card, hW0_val_eq, Finset.card_sdiff_of_subset hS_sub]
    have hW0_ne : W0.Nonempty := by
      rw [← Finset.card_pos, hW0_card]
      have h1 : S.card < V0.card := by
        by_contra hge
        have hle : V0.card ≤ S.card := Nat.le_of_not_lt hge
        have : S = V0 := Finset.eq_of_subset_of_card_le hS_sub hle
        exact hS_ne_V0 this
      exact Nat.sub_pos_of_lt h1
    have hW0_lt : W0.card < n := by
      have hn' : V0.card = n := hn
      rw [hW0_card, ← hn']
      have hS_pos : 0 < S.card := hS_ne.card_pos
      have hS_le : S.card ≤ V0.card := Finset.card_le_card hS_sub
      omega
    have hW1_sub : W1.image Subtype.val ⊆ G'.im V0 V1 \ G'.im S V1 := by
      intro y hy
      obtain ⟨v, hvW1, rfl⟩ := Finset.mem_image.mp hy
      have hv_card : (G'.idx v.1).card = 1 := card_idx_eq_of_mem_layerSet (G := H) hvW1
      have hv_V1 : v.1 ∈ V1 := LayeredGraph.mem_layerSet_iff.mpr (Fin.ext (by
        exact (G'.toLayeredGraph_layer_val v.1).trans hv_card))
      obtain ⟨⟨w, hwW0, hwv⟩, ⟨z, hzWh, hvz⟩⟩ := DirectedGraph.mem_channelVerts_iff.mp v.2
      have hv_imV0 : v.1 ∈ G'.im V0 V1 :=
        DirectedGraph.mem_im_iff.mpr ⟨hv_V1, w, Finset.sdiff_subset hwW0, hwv⟩
      refine Finset.mem_sdiff.mpr ⟨hv_imV0, ?_⟩
      intro hv_imS
      obtain ⟨_, s, hsS, hsv⟩ := DirectedGraph.mem_im_iff.mp hv_imS
      have hsz : G'.Reachable s z := G'.reachable_trans hsv hvz
      have hz_Vh : z ∈ Vh := Finset.sdiff_subset hzWh
      have hz_im : z ∈ imSVh := DirectedGraph.mem_im_iff.mpr ⟨hz_Vh, s, hsS, hsz⟩
      exact (Finset.mem_sdiff.mp hzWh).2 hz_im
    have hW1_card : W1.card ≤ (G'.im V0 V1).card - (G'.im S V1).card := by
      have himg_card : (W1.image (Subtype.val : H.V → G'.V)).card = W1.card :=
        Finset.card_image_of_injective W1 Subtype.val_injective
      rw [← himg_card]
      have him_sub : G'.im S V1 ⊆ G'.im V0 V1 :=
        DirectedGraph.im_mono_left G'.toDirectedGraph hS_sub
      exact (Finset.card_le_card hW1_sub).trans_eq (Finset.card_sdiff_of_subset him_sub)
    have hW1_le_ratio : (W1.card : ℝ) ≤ G'.toLayeredGraph.magRatio i1 * (W0.card : ℝ) := by
      have him_S_ge : G'.toLayeredGraph.magRatio i1 * (S.card : ℝ) ≤ (G'.im S V1).card :=
        G'.toLayeredGraph.magRatio_mul_card_le hS_sub
      have him_sub : G'.im S V1 ⊆ G'.im V0 V1 :=
        DirectedGraph.im_mono_left G'.toDirectedGraph hS_sub
      have him_le : (G'.im S V1).card ≤ (G'.im V0 V1).card := Finset.card_le_card him_sub
      have hV0_pos : (0 : ℝ) < V0.card := Nat.cast_pos.mpr hV0_ne.card_pos
      have hD1_eq' : G'.toLayeredGraph.magRatio i1 = ((G'.im V0 V1).card : ℝ) / (V0.card : ℝ) :=
        hD1_eq
      have hV1_eq : ((G'.im V0 V1).card : ℝ) = G'.toLayeredGraph.magRatio i1 * (V0.card : ℝ) := by
        rw [hD1_eq', div_mul_cancel₀ _ hV0_pos.ne']
      have hS_le : S.card ≤ V0.card := Finset.card_le_card hS_sub
      calc (W1.card : ℝ)
          ≤ ((G'.im V0 V1).card - (G'.im S V1).card : ℕ) := by exact_mod_cast hW1_card
        _ = ((G'.im V0 V1).card : ℝ) - ((G'.im S V1).card : ℝ) := by
            rw [Nat.cast_sub him_le]
        _ ≤ G'.toLayeredGraph.magRatio i1 * (V0.card : ℝ) -
              G'.toLayeredGraph.magRatio i1 * (S.card : ℝ) := by linarith
        _ = G'.toLayeredGraph.magRatio i1 * ((V0.card : ℝ) - (S.card : ℝ)) := by ring
        _ = G'.toLayeredGraph.magRatio i1 * (W0.card : ℝ) := by
            rw [hW0_card, Nat.cast_sub hS_le]
    -- `μ_1(H) ≤ |im_H(W0, W1)| / |W0| ≤ |W1| / |W0| ≤ μ_1(G')`.
    have hD1H_le : H.toLayeredGraph.magRatio i1 ≤ G'.toLayeredGraph.magRatio i1 := by
      have hW0_pos : (0 : ℝ) < W0.card := Nat.cast_pos.mpr hW0_ne.card_pos
      have h_im_sub_W1 : (H.toDirectedGraph.im W0 W1).card ≤ W1.card :=
        Finset.card_le_card (DirectedGraph.im_subset H.toDirectedGraph W0 W1)
      calc H.toLayeredGraph.magRatio i1
          ≤ ((H.im W0 W1).card : ℝ) / (W0.card : ℝ) :=
            H.toLayeredGraph.magRatio_le_div hW0_ne Finset.Subset.rfl
        _ ≤ (W1.card : ℝ) / (W0.card : ℝ) := by
            gcongr
        _ ≤ G'.toLayeredGraph.magRatio i1 := (div_le_iff₀ hW0_pos).mpr hW1_le_ratio
    -- Pick `T ⊆ W0` achieving `μ_1(H)`.
    obtain ⟨T_raw, hT_sub_raw, hT_ne_raw, hT_ach_raw⟩ :=
      H.toLayeredGraph.exists_achieving_magRatio i1 hW0_ne
    let T : Finset H.V := T_raw
    have hT_sub : T ⊆ W0 := hT_sub_raw
    have hT_ne : T.Nonempty := hT_ne_raw
    have hT_ach : H.toLayeredGraph.magRatio i1 = ((H.im T W1).card : ℝ) / (T.card : ℝ) :=
      hT_ach_raw
    have hT_img_sub : T.image Subtype.val ⊆ W0Target := fun x hx ↦ by
      obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hx
      have ht_in : t ∈ W0 := hT_sub htT
      have hx_in : t.1 ∈ W0.image Subtype.val := Finset.mem_image_of_mem _ ht_in
      rwa [hW0_val_eq] at hx_in
    let T_G : Finset G'.V := T.image Subtype.val
    have hT_G_ne : T_G.Nonempty := hT_ne.image Subtype.val
    have hT_G_card : T_G.card = T.card := Finset.card_image_of_injective T Subtype.val_injective
    have h_disj : Disjoint S T_G := Finset.disjoint_left.mpr fun x hxS hxT ↦
      (Finset.mem_sdiff.mp (hT_img_sub hxT)).2 hxS
    -- Show `|im_{G'}(T_G, Vh) \ im_{G'}(S, Vh)| = |im_H(T, Wh)|` via bijection.
    have him_diff_card : (G'.im T_G Vh \ G'.im S Vh).card = (H.im T Wh).card := by
      let sL := G'.im T_G Vh \ G'.im S Vh
      let sR := H.im T Wh
      let f : sL → sR := fun y ↦
        ⟨⟨y.1, by
            have hy := Finset.mem_sdiff.mp y.2
            obtain ⟨hy_Vh, t₀, ht₀_TG, ht₀y⟩ := DirectedGraph.mem_im_iff.mp hy.1
            have hy_WhT : y.1 ∈ WhTarget := Finset.mem_sdiff.mpr ⟨hy_Vh, hy.2⟩
            have ht₀_W0T : t₀ ∈ W0Target := hT_img_sub ht₀_TG
            exact DirectedGraph.mem_channelVerts_iff.mpr
              ⟨⟨t₀, ht₀_W0T, ht₀y⟩, ⟨y.1, hy_WhT, G'.reachable_refl y.1⟩⟩⟩,
          by
            have hy := Finset.mem_sdiff.mp y.2
            obtain ⟨hy_Vh, t₀, ht₀_TG, ht₀y⟩ := DirectedGraph.mem_im_iff.mp hy.1
            obtain ⟨t, htT, ht_eq⟩ := Finset.mem_image.mp ht₀_TG
            have hy_ch : y.1 ∈ G'.toDirectedGraph.channelVerts W0Target WhTarget := by
              have hy_WhT : y.1 ∈ WhTarget := Finset.mem_sdiff.mpr ⟨hy_Vh, hy.2⟩
              have ht₀_W0T : t₀ ∈ W0Target := hT_img_sub ht₀_TG
              exact DirectedGraph.mem_channelVerts_iff.mpr
                ⟨⟨t₀, ht₀_W0T, ht₀y⟩, ⟨y.1, hy_WhT, G'.reachable_refl y.1⟩⟩
            let yH : H.V := ⟨y.1, hy_ch⟩
            have hyH_Wh : yH ∈ Wh :=
              LayeredGraph.mem_layerSet_iff.mpr (Fin.ext (by
                have hc := card_idx_eq_of_mem_layerSet (G := G') hy_Vh
                exact (H.toLayeredGraph_layer_val yH).trans hc))
            have hty_reach : H.Reachable t yH :=
              reachable_channel_iff.mpr (ht_eq.symm ▸ ht₀y)
            exact DirectedGraph.mem_im_iff.mpr ⟨hyH_Wh, t, htT, hty_reach⟩⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          exact Subtype.ext (congrArg (fun p : sR ↦ p.1.1) hab)
        · rintro ⟨⟨y, hy_ch⟩, hy_im⟩
          obtain ⟨hy_Wh, t, htT, hty⟩ := DirectedGraph.mem_im_iff.mp hy_im
          have hy_Vh : y ∈ Vh := LayeredGraph.mem_layerSet_iff.mpr (Fin.ext (by
            have hc := card_idx_eq_of_mem_layerSet (G := H) hy_Wh
            exact (G'.toLayeredGraph_layer_val y).trans hc))
          have hty_G : G'.Reachable t.1 y := reachable_channel_iff.mp hty
          have hy_imTG : y ∈ G'.im T_G Vh :=
            DirectedGraph.mem_im_iff.mpr ⟨hy_Vh, t.1, Finset.mem_image_of_mem _ htT, hty_G⟩
          have hy_notS : y ∉ G'.im S Vh := by
            intro hyS
            obtain ⟨_, s, hsS, hsy⟩ := DirectedGraph.mem_im_iff.mp hyS
            obtain ⟨_, ⟨z, hzWhT, hyz⟩⟩ := DirectedGraph.mem_channelVerts_iff.mp hy_ch
            have hz_im : z ∈ imSVh := DirectedGraph.mem_im_iff.mpr
              ⟨Finset.sdiff_subset hzWhT, s, hsS, G'.reachable_trans hsy hyz⟩
            exact (Finset.mem_sdiff.mp hzWhT).2 hz_im
          exact ⟨⟨y, Finset.mem_sdiff.mpr ⟨hy_imTG, hy_notS⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
      rw [← Fintype.card_coe sL, ← Fintype.card_coe sR]
      exact Fintype.card_of_bijective hf_bij
    -- Maximality of `S` forces `boundRatio * |T| < |im_H(T, Wh)|`.
    have hST_not_good : ¬ ((G'.im (S ∪ T_G) Vh).card : ℝ) ≤
        boundRatio * ((S ∪ T_G).card : ℝ) := by
      intro hle
      have hST_mem : S ∪ T_G ∈ goodSubs :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hS_sub
          (hT_img_sub.trans Finset.sdiff_subset)),
          Finset.Nonempty.inl hS_ne, hle⟩
      have hcard_le := hS_max (S ∪ T_G) hST_mem
      rw [Finset.card_union_of_disjoint h_disj] at hcard_le
      have hTG_pos : 0 < T_G.card := hT_G_ne.card_pos
      omega
    push Not at hST_not_good
    have him_union_card : (G'.im (S ∪ T_G) Vh).card =
        (G'.im S Vh).card + (G'.im T_G Vh \ G'.im S Vh).card := by
      rw [DirectedGraph.im_union_left G'.toDirectedGraph S T_G Vh]
      have hs : G'.im S Vh ∪ G'.im T_G Vh = G'.im S Vh ∪ (G'.im T_G Vh \ G'.im S Vh) :=
        (Finset.union_sdiff_self_eq_union).symm
      rw [hs, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
    have h_imH_T_gt : boundRatio * (T.card : ℝ) < ((H.im T Wh).card : ℝ) := by
      have hcard_un : (S ∪ T_G).card = S.card + T.card := by
        rw [Finset.card_union_of_disjoint h_disj, hT_G_card]
      rw [him_union_card, him_diff_card, hcard_un] at hST_not_good
      push_cast at hST_not_good
      linarith
    -- Pass to `H' = H.forwardReach T` and contradict minimality of `n`!
    have hsqH' : (H.forwardReach T).IsSquareCommutative := hsqH.forwardReach T
    obtain ⟨hV0_H'_card, h_img_T⟩ := forwardReach_layerZero_props hT_sub
    have hV0_H'_ne : ((H.forwardReach T).toLayeredGraph.layerSet 0).Nonempty := by
      rw [← Finset.card_pos, hV0_H'_card]; exact hT_ne.card_pos
    have hV0_H'_lt : ((H.forwardReach T).toLayeredGraph.layerSet 0).card < n := by
      rw [hV0_H'_card]
      exact (Finset.card_le_card hT_sub).trans_lt hW0_lt
    obtain ⟨hD1_H'_eq, hD1_H'_ach⟩ := magRatio_one_forwardReach_eq hh hT_ne hT_sub hT_ach
    have hV0_H'_img : ((H.forwardReach T).toLayeredGraph.layerSet 0).image Subtype.val = T :=
      Finset.eq_of_subset_of_card_le (h_img_T _ Finset.Subset.rfl).1
        (by rw [(h_img_T _ Finset.Subset.rfl).2, hV0_H'_card])
    have him_H'_top : ((H.forwardReach T).im ((H.forwardReach T).toLayeredGraph.layerSet 0)
        ((H.forwardReach T).toLayeredGraph.layerSet ih_idx)).card = (H.im T Wh).card := by
      have hcard := card_im_forwardReach (G := H) (X := T)
        ((H.forwardReach T).toLayeredGraph.layerSet 0) ih_idx
      exact hcard.trans (congrArg (fun Z ↦ (H.im Z Wh).card) hV0_H'_img)
    have h_ind_T := ih ((H.forwardReach T).toLayeredGraph.layerSet 0).card hV0_H'_lt
      (H.forwardReach T) hsqH' rfl hV0_H'_ne hD1_H'_ach
    rw [him_H'_top, hV0_H'_card, hD1_H'_eq] at h_ind_T
    have hbound_H_le : (H.toLayeredGraph.magRatio i1 / (h : ℝ)) ^ h ≤ boundRatio := by
      dsimp only [boundRatio]
      gcongr
      exact div_nonneg (H.toLayeredGraph.magRatio_nonneg i1) (Nat.cast_nonneg h)
    have h_mul_le : (H.toLayeredGraph.magRatio i1 / (h : ℝ)) ^ h * (T.card : ℝ) ≤
        boundRatio * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_right hbound_H_le (Nat.cast_nonneg _)
    dsimp only [H, i1] at h_mul_le
    linarith

/-- **Theorem 5.17** (`main.tex:758–813`):
for every square commutative `Q_h`-hypercube graph `G` (`1 ≤ h`) and every nonempty subset
`X ⊆ V_0(G)` achieving `μ_1(G)`,
`|im_G(X, V_h)| ≤ (μ_1(G) / h)^h * |X|`. -/
theorem card_im_top_le_of_achieving_magRatio_one {h : ℕ} (hh : 1 ≤ h) (G : HypercubeGraph.{u} h)
    (hsq : G.IsSquareCommutative) {X : Finset G.V} (hX_ne : X.Nonempty)
    (hX_sub : X ⊆ G.toLayeredGraph.layerSet 0)
    (hX_ach : G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
      ((G.im X (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) / (X.card : ℝ)) :
    ((G.im X (G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card : ℝ) ≤
      (G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ / (h : ℝ)) ^ h * (X.card : ℝ) := by
  classical
  have hsq' : (G.forwardReach X).IsSquareCommutative := hsq.forwardReach X
  obtain ⟨hV0'_card, h_img_props⟩ := forwardReach_layerZero_props hX_sub
  have hV0'_ne : ((G.forwardReach X).toLayeredGraph.layerSet 0).Nonempty := by
    rw [← Finset.card_pos, hV0'_card]; exact hX_ne.card_pos
  have hV0'_img : ((G.forwardReach X).toLayeredGraph.layerSet 0).image Subtype.val = X :=
    Finset.eq_of_subset_of_card_le (h_img_props _ Finset.Subset.rfl).1
      (by rw [(h_img_props _ Finset.Subset.rfl).2, hV0'_card])
  obtain ⟨hD1_eq, hD1_ach⟩ := magRatio_one_forwardReach_eq hh hX_ne hX_sub hX_ach
  have hcore := card_im_top_le_of_layerZero_achieving hh
    ((G.forwardReach X).toLayeredGraph.layerSet 0).card (G.forwardReach X) hsq'
    rfl hV0'_ne hD1_ach
  have him_top : ((G.forwardReach X).im ((G.forwardReach X).toLayeredGraph.layerSet 0)
      ((G.forwardReach X).toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card =
      (G.im X (G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card := by
    have hcard := card_im_forwardReach (G := G) (X := X)
      ((G.forwardReach X).toLayeredGraph.layerSet 0) ⟨h, Nat.lt_succ_self h⟩
    exact hcard.trans (congrArg
      (fun Z ↦ (G.im Z (G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩)).card) hV0'_img)
  rw [him_top, hV0'_card, hD1_eq] at hcore
  exact hcore

end HypercubeGraph

end Papers.arxiv_1309_2191
