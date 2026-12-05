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

public import Papers.arxiv_1309_2191.HypercubeProduct

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Top-Level Magnification Multiplicativity (Lemma 5.13 and Claim 5.14)

This module formalizes top-level magnification multiplicativity
`μ_h(G₁ ⊗ G₂) = μ_h(G₁) * μ_h(G₂)` for square commutative `Q_h`-hypercube graphs
(Lemma 5.13 and Claim 5.14), together with a concrete `Q_2` sharpness example confirming the
remark (`main.tex:624`) that ordinary Plünnecke commutativity is insufficient.

## Main declarations

* `Papers.«arxiv-1309.2191».HypercubeGraph.reachable_prod_top_iff`: Claim 5.14; reachability from
  `U_∅` to `U_{univ}` in `G₁ ⊗ G₂` decomposes componentwise under square commutativity.
* `Papers.«arxiv-1309.2191».HypercubeGraph.magRatio_top_prod`: Lemma 5.13.
* `Papers.«arxiv-1309.2191».HypercubeGraph.exists_isCommutative_hypercube_prod_magRatio_ne`:
  sharpness example on `Q_2` showing top-level multiplicativity fails under ordinary Plünnecke
  commutativity alone.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Section 5.3:
  Lemma 5.13 (`main.tex:612–662`) and Claim 5.14 (`main.tex:620–656`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_1309_2191

namespace HypercubeGraph

/-! ### Top-level multiplicativity (Lemma 5.13, Claim 5.14) and sharpness example -/

/-- Move-to-front step in a square commutative hypercube graph: if `u` can reach `w` and
`i₀ ∈ idx w \ idx u`, there is an edge `u → v` inserting `i₀` into `idx u` with `v` reaching `w`. -/
private theorem reachable_move_to_front {h : ℕ} {G : HypercubeGraph h}
    (hsq : G.IsSquareCommutative) {u w : G.V} (huw : G.Reachable u w)
    {i₀ : Fin h} (hi₀ : i₀ ∈ G.idx w \ G.idx u) :
    ∃ v : G.V, G.idx v = insert i₀ (G.idx u) ∧ G.adj u v ∧ G.Reachable v w := by
  induction huw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    simp at hi₀
  | @head a b hab hbw ih =>
    obtain ⟨j, hj_not, hj_eq⟩ := G.adj_idx hab
    by_cases hji : j = i₀
    · subst hji
      exact ⟨b, hj_eq, hab, hbw⟩
    · have hi₀_b : i₀ ∈ G.idx w \ G.idx b := by
        obtain ⟨hi₀_w, hi₀_a⟩ := Finset.mem_sdiff.mp hi₀
        refine Finset.mem_sdiff.mpr ⟨hi₀_w, fun hb_mem ↦ ?_⟩
        rw [hj_eq] at hb_mem
        rcases Finset.mem_insert.mp hb_mem with rfl | ha_mem
        · exact hji rfl
        · exact hi₀_a ha_mem
      obtain ⟨v₁, hv₁_idx, hbv₁, hv₁w⟩ := ih hi₀_b
      have h1 : CubeEdge (G.idx a) (G.idx b) := ⟨j, hj_not, hj_eq⟩
      have hi₀_not_b : i₀ ∉ G.idx b := (Finset.mem_sdiff.mp hi₀_b).2
      have h2 : CubeEdge (G.idx b) (G.idx v₁) := ⟨i₀, hi₀_not_b, hv₁_idx⟩
      obtain ⟨w₀, _, hw₀_mem, hw₀_adj⟩ :=
        hsq.1 h1 h2 (mem_piece_iff.mpr rfl) (mem_piece_iff.mpr rfl) hab 1 (fun _ ↦ v₁)
          (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ mem_piece_iff.mpr rfl) (fun _ ↦ hbv₁)
      have hw₀_idx : G.idx (w₀ 0) = insert i₀ (G.idx a) := by
        have hcomp := mem_piece_iff.mp (hw₀_mem 0)
        rw [hcomp, hv₁_idx, hj_eq]
        exact cubeComplement_insert (G.idx a) (hj_eq ▸ hi₀_not_b)
      exact ⟨w₀ 0, hw₀_idx, (hw₀_adj 0).1,
        G.reachable_trans (G.reachable_single (hw₀_adj 0).2) hv₁w⟩

/-- Canonical ordered path from `U_∅` to `U_{univ}` in a square commutative hypercube graph. -/
private theorem exists_canonical_path_of_reachable {h : ℕ} {G : HypercubeGraph h}
    (hsq : G.IsSquareCommutative) {u₀ uₕ : G.V}
    (hu₀ : G.idx u₀ = ∅) (huₕ : G.idx uₕ = Finset.univ) (hreach : G.Reachable u₀ uₕ) :
    ∃ c : Fin (h + 1) → G.V,
      c 0 = u₀ ∧ c ⟨h, Nat.lt_succ_self h⟩ = uₕ ∧
      (∀ k : Fin (h + 1), G.idx (c k) = Finset.univ.filter (fun i : Fin h ↦ i.val < k.val)) ∧
      (∀ k : Fin h, G.adj (c k.castSucc) (c k.succ)) := by
  let S : ℕ → Finset (Fin h) := fun k ↦ Finset.univ.filter fun i : Fin h ↦ i.val < k
  have hbuild : ∀ k : ℕ, k ≤ h →
      ∃ c : (m : ℕ) → m ≤ k → G.V,
        c 0 (Nat.zero_le k) = u₀ ∧
        (∀ m (hm : m ≤ k), G.idx (c m hm) = S m) ∧
        (∀ m (hm : m + 1 ≤ k), G.adj (c m (Nat.le_of_succ_le hm)) (c (m + 1) hm)) ∧
        G.Reachable (c k le_rfl) uₕ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ _ ↦ u₀, rfl, ?_, fun m hm ↦ absurd hm (Nat.not_succ_le_zero m), hreach⟩
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      simp [S, hu₀]
    | succ k ih =>
      intro hk_le
      obtain ⟨c_prev, hc0, hc_idx, hc_adj, hcreach⟩ := ih (Nat.le_of_succ_le hk_le)
      let ik : Fin h := ⟨k, hk_le⟩
      have hik_not : ik ∉ G.idx (c_prev k le_rfl) := by
        rw [hc_idx k le_rfl]
        simp [S, ik]
      have hik_diff : ik ∈ G.idx uₕ \ G.idx (c_prev k le_rfl) := by
        rw [huₕ]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hik_not⟩
      obtain ⟨v_next, hv_idx, hcv, hvw⟩ :=
        reachable_move_to_front hsq hcreach hik_diff
      have hv_eq_S : G.idx v_next = S (k + 1) := by
        rw [hv_idx, hc_idx k le_rfl]
        ext i
        simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        have hik_val : ik.val = k := rfl
        rw [hik_val]
        omega
      refine ⟨fun m hm ↦ if hmk : m ≤ k then c_prev m hmk else v_next, ?_, ?_, ?_, ?_⟩
      · simp [hc0]
      · intro m hm
        by_cases hmk : m ≤ k
        · simp [hmk, hc_idx m hmk]
        · have hm_eq : m = k + 1 := by omega
          subst hm_eq
          simp [hmk, hv_eq_S]
      · intro m hm
        by_cases hm_lt : m + 1 ≤ k
        · have hm_le : m ≤ k := Nat.le_of_succ_le hm_lt
          simp [hm_le, hm_lt, hc_adj m hm_lt]
        · have hm_eq : m = k := by omega
          subst hm_eq
          simp [hcv]
      · simp [hvw]
  obtain ⟨c_nat, hc0, hc_idx, hc_adj, hcreach⟩ := hbuild h le_rfl
  let c : Fin (h + 1) → G.V := fun k ↦ c_nat k.val (Nat.le_of_lt_succ k.isLt)
  have hch_idx : G.idx (c ⟨h, Nat.lt_succ_self h⟩) = Finset.univ := by
    change G.idx (c_nat h (Nat.le_of_lt_succ (Nat.lt_succ_self h))) = Finset.univ
    rw [hc_idx h (Nat.le_of_lt_succ (Nat.lt_succ_self h))]
    ext i
    simp [S]
  have hch_eq : c ⟨h, Nat.lt_succ_self h⟩ = uₕ := by
    apply G.toLayeredGraph.eq_of_reachable_same_layer hcreach
    rw [toLayeredGraph_layer_eq_iff, hch_idx, huₕ]
  refine ⟨c, hc0, hch_eq, fun k ↦ hc_idx k.val (Nat.le_of_lt_succ k.isLt), fun k ↦ ?_⟩
  exact hc_adj k.val (Nat.succ_le_of_lt k.isLt)

/-- **Claim 5.14** (`main.tex:620–656`): on top-level endpoints `V_0 → V_h`, reachability in
`G₁ ⊗ G₂` is equivalent to componentwise reachability in `G₁` and `G₂` whenever `G₁` and `G₂`
are square commutative. -/
theorem reachable_prod_top_iff {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    (h1 : G₁.IsSquareCommutative) (h2 : G₂.IsSquareCommutative)
    {u : (G₁.prod G₂).V} (hu : u ∈ (G₁.prod G₂).piece ∅)
    {v : (G₁.prod G₂).V} (hv : v ∈ (G₁.prod G₂).piece Finset.univ) :
    (G₁.prod G₂).Reachable u v ↔ G₁.Reachable u.1.1 v.1.1 ∧ G₂.Reachable u.1.2 v.1.2 := by
  constructor
  · exact reachable_prod_fst_snd
  · rintro ⟨hr1, hr2⟩
    have hu1 := mem_piece_iff.mp (mem_piece_prod_iff.mp hu).1
    have hu2 := mem_piece_iff.mp (mem_piece_prod_iff.mp hu).2
    have hv1 := mem_piece_iff.mp (mem_piece_prod_iff.mp hv).1
    have hv2 := mem_piece_iff.mp (mem_piece_prod_iff.mp hv).2
    obtain ⟨c₁, hc₁0, hc₁h, hc₁_idx, hc₁_adj⟩ :=
      exists_canonical_path_of_reachable h1 hu1 hv1 hr1
    obtain ⟨c₂, hc₂0, hc₂h, hc₂_idx, hc₂_adj⟩ :=
      exists_canonical_path_of_reachable h2 hu2 hv2 hr2
    let c : Fin (h + 1) → (G₁.prod G₂).V := fun k ↦
      ⟨(c₁ k, c₂ k), (hc₁_idx k).trans (hc₂_idx k).symm⟩
    have hreach_k : ∀ k : Fin (h + 1), (G₁.prod G₂).Reachable (c 0) (c k) := by
      intro k
      rcases k with ⟨k, hk⟩
      induction k with
      | zero => exact (G₁.prod G₂).reachable_refl _
      | succ k ih =>
        have hk_lt : k < h := Nat.lt_of_succ_lt_succ hk
        exact (G₁.prod G₂).reachable_trans (ih (Nat.lt_succ_of_lt hk_lt))
          ((G₁.prod G₂).reachable_single ⟨hc₁_adj ⟨k, hk_lt⟩, hc₂_adj ⟨k, hk_lt⟩⟩)
    have hc0_eq : c 0 = u := by
      rcases u with ⟨⟨u₁, u₂⟩, hu_eq⟩
      apply Subtype.ext
      ext <;> [exact hc₁0; exact hc₂0]
    have hch_eq : c ⟨h, Nat.lt_succ_self h⟩ = v := by
      rcases v with ⟨⟨v₁, v₂⟩, hv_eq⟩
      apply Subtype.ext
      ext <;> [exact hc₁h; exact hc₂h]
    simpa [hc0_eq, hch_eq] using hreach_k ⟨h, Nat.lt_succ_self h⟩

/-- **Lemma 5.13** (`main.tex:612–662`):
for square commutative `Q_h`-hypercube graphs `G₁, G₂`, `μ_h(G₁ ⊗ G₂) = μ_h(G₁) * μ_h(G₂)`. -/
theorem magRatio_top_prod {h : ℕ} (G₁ G₂ : HypercubeGraph h)
    (h1 : G₁.IsSquareCommutative) (h2 : G₂.IsSquareCommutative) :
    (G₁.prod G₂).toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ =
      G₁.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ *
        G₂.toLayeredGraph.magRatio ⟨h, Nat.lt_succ_self h⟩ := by
  classical
  let ih : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
  by_cases hV0₁ : (G₁.toLayeredGraph.layerSet 0).Nonempty
  swap
  · have hV0P : ¬ ((G₁.prod G₂).toLayeredGraph.layerSet 0).Nonempty := by
      rintro ⟨p, hp⟩
      have hp' := mem_piece_prod_iff.mp (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_zero.mp hp))
      exact hV0₁ ⟨p.1.1, mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp hp'.1)⟩
    rw [LayeredGraph.magRatio_eq_zero_of_not_nonempty _ _ hV0P,
      LayeredGraph.magRatio_eq_zero_of_not_nonempty _ _ hV0₁, zero_mul]
  by_cases hV0₂ : (G₂.toLayeredGraph.layerSet 0).Nonempty
  swap
  · have hV0P : ¬ ((G₁.prod G₂).toLayeredGraph.layerSet 0).Nonempty := by
      rintro ⟨p, hp⟩
      have hp' := mem_piece_prod_iff.mp (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_zero.mp hp))
      exact hV0₂ ⟨p.1.2, mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp hp'.2)⟩
    rw [LayeredGraph.magRatio_eq_zero_of_not_nonempty _ _ hV0P,
      LayeredGraph.magRatio_eq_zero_of_not_nonempty _ _ hV0₂, mul_zero]
  have hV0P : ((G₁.prod G₂).toLayeredGraph.layerSet 0).Nonempty := by
    obtain ⟨x₁, hx₁⟩ := hV0₁
    obtain ⟨x₂, hx₂⟩ := hV0₂
    have hx₁' := mem_layerSet_toLayeredGraph_zero.mp hx₁
    have hx₂' := mem_layerSet_toLayeredGraph_zero.mp hx₂
    refine ⟨⟨(x₁, x₂), hx₁'.trans hx₂'.symm⟩, ?_⟩
    exact mem_layerSet_toLayeredGraph_zero.mpr hx₁'
  -- Upper bound `μ_h(G₁ ⊗ G₂) ≤ μ_h(G₁) * μ_h(G₂)` using achieving subsets `X₁, X₂`.
  have hle : (G₁.prod G₂).toLayeredGraph.magRatio ih ≤
      G₁.toLayeredGraph.magRatio ih * G₂.toLayeredGraph.magRatio ih := by
    obtain ⟨X₁, hX₁_sub, hX₁_ne, hX₁_eq⟩ := G₁.toLayeredGraph.exists_achieving_magRatio ih hV0₁
    obtain ⟨X₂, hX₂_sub, hX₂_ne, hX₂_eq⟩ := G₂.toLayeredGraph.exists_achieving_magRatio ih hV0₂
    let Z : Finset (G₁.prod G₂).V := prodLayerZero X₁ X₂
    have hZ_sub : Z ⊆ (G₁.prod G₂).toLayeredGraph.layerSet 0 := prodLayerZero_subset X₁ X₂
    have hZ_card : Z.card = X₁.card * X₂.card := card_prodLayerZero X₁ X₂ hX₁_sub hX₂_sub
    have hZ_ne : Z.Nonempty := by
      rw [← Finset.card_pos, hZ_card]
      exact Nat.mul_pos hX₁_ne.card_pos hX₂_ne.card_pos
    have him_sub : ((G₁.prod G₂).im Z ((G₁.prod G₂).toLayeredGraph.layerSet ih)).card ≤
        (G₁.im X₁ (G₁.toLayeredGraph.layerSet ih)).card *
          (G₂.im X₂ (G₂.toLayeredGraph.layerSet ih)).card := by
      let imP := (G₁.prod G₂).im Z ((G₁.prod G₂).toLayeredGraph.layerSet ih)
      let im₁ := G₁.im X₁ (G₁.toLayeredGraph.layerSet ih)
      let im₂ := G₂.im X₂ (G₂.toLayeredGraph.layerSet ih)
      let f : imP → im₁ × im₂ := fun v ↦
        ⟨⟨v.1.1.1, by
            obtain ⟨hv_mem, x, hx_mem, hxv⟩ := DirectedGraph.mem_im_iff.mp v.2
            have hv_piece := mem_piece_prod_iff.mp
              (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_top.mp hv_mem))
            have hx_in := mem_prodLayerZero_iff.mp hx_mem
            have hcomp := reachable_prod_fst_snd hxv
            exact DirectedGraph.mem_im_iff.mpr
              ⟨mem_layerSet_toLayeredGraph_top.mpr (mem_piece_iff.mp hv_piece.1),
                x.1.1, hx_in.2.1, hcomp.1⟩⟩,
          ⟨v.1.1.2, by
            obtain ⟨hv_mem, x, hx_mem, hxv⟩ := DirectedGraph.mem_im_iff.mp v.2
            have hv_piece := mem_piece_prod_iff.mp
              (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_top.mp hv_mem))
            have hx_in := mem_prodLayerZero_iff.mp hx_mem
            have hcomp := reachable_prod_fst_snd hxv
            exact DirectedGraph.mem_im_iff.mpr
              ⟨mem_layerSet_toLayeredGraph_top.mpr (mem_piece_iff.mp hv_piece.2),
                x.1.2, hx_in.2.2, hcomp.2⟩⟩⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have ha₁ : a.1.1.1 = b.1.1.1 := congrArg (fun p : im₁ × im₂ ↦ p.1.1) hab
        have ha₂ : a.1.1.2 = b.1.1.2 := congrArg (fun p : im₁ × im₂ ↦ p.2.1) hab
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext ha₁ ha₂
      rw [← Fintype.card_coe imP, ← Fintype.card_coe im₁, ← Fintype.card_coe im₂,
        ← Fintype.card_prod]
      exact Fintype.card_le_of_injective f hf_inj
    calc (G₁.prod G₂).toLayeredGraph.magRatio ih
        ≤ (((G₁.prod G₂).im Z ((G₁.prod G₂).toLayeredGraph.layerSet ih)).card : ℝ) / (Z.card : ℝ) :=
          (G₁.prod G₂).toLayeredGraph.magRatio_le_div hZ_ne hZ_sub
      _ ≤ ((G₁.im X₁ (G₁.toLayeredGraph.layerSet ih)).card *
            (G₂.im X₂ (G₂.toLayeredGraph.layerSet ih)).card : ℝ) /
              ((X₁.card : ℝ) * (X₂.card : ℝ)) := by
          rw [hZ_card, Nat.cast_mul]
          have h1 : (((G₁.prod G₂).im Z ((G₁.prod G₂).toLayeredGraph.layerSet ih)).card : ℝ) ≤
              (G₁.im X₁ (G₁.toLayeredGraph.layerSet ih)).card *
                (G₂.im X₂ (G₂.toLayeredGraph.layerSet ih)).card := by exact_mod_cast him_sub
          have hpos : (0 : ℝ) < (X₁.card : ℝ) * (X₂.card : ℝ) :=
            mul_pos (Nat.cast_pos.mpr hX₁_ne.card_pos) (Nat.cast_pos.mpr hX₂_ne.card_pos)
          exact div_le_div_of_nonneg_right h1 hpos.le
      _ = G₁.toLayeredGraph.magRatio ih * G₂.toLayeredGraph.magRatio ih := by
          rw [hX₁_eq, hX₂_eq, div_mul_div_comm]
          rfl
  -- Lower bound `μ_h(G₁) * μ_h(G₂) ≤ μ_h(G₁ ⊗ G₂)` via double counting.
  have hge : G₁.toLayeredGraph.magRatio ih * G₂.toLayeredGraph.magRatio ih ≤
      (G₁.prod G₂).toLayeredGraph.magRatio ih := by
    obtain ⟨Z, hZ_sub, hZ_ne, hZ_eq⟩ :=
      (G₁.prod G₂).toLayeredGraph.exists_achieving_magRatio ih hV0P
    rw [hZ_eq]
    have hZ_pos : (0 : ℝ) < Z.card := Nat.cast_pos.mpr hZ_ne.card_pos
    rw [le_div_iff₀ hZ_pos]
    let V0₁ : Finset G₁.V := G₁.toLayeredGraph.layerSet 0
    let V0₂ : Finset G₂.V := G₂.toLayeredGraph.layerSet 0
    let Vh₁ : Finset G₁.V := G₁.toLayeredGraph.layerSet ih
    let Vh₂ : Finset G₂.V := G₂.toLayeredGraph.layerSet ih
    let VhP : Finset (G₁.prod G₂).V := (G₁.prod G₂).toLayeredGraph.layerSet ih
    let imP := (G₁.prod G₂).im Z VhP
    let U : G₁.V → Finset G₂.V := fun b₁ ↦
      V0₂.filter fun y ↦ ∃ p ∈ (Z : Finset (G₁.prod G₂).V), p.1.2 = y ∧ G₁.Reachable p.1.1 b₁
    let Zy : G₂.V → Finset G₁.V := fun y ↦
      V0₁.filter fun x ↦ ∃ p ∈ (Z : Finset (G₁.prod G₂).V), p.1.1 = x ∧ p.1.2 = y
    have hU_sub : ∀ b₁, U b₁ ⊆ V0₂ := fun _ ↦ Finset.filter_subset _ _
    have hZy_sub : ∀ y, Zy y ⊆ V0₁ := fun _ ↦ Finset.filter_subset _ _
    have hcard_imP : (imP.card : ℝ) ≥
        G₂.toLayeredGraph.magRatio ih * ∑ b₁ ∈ Vh₁, ((U b₁).card : ℝ) := by
      have hpart : imP.card = ∑ b₁ ∈ Vh₁, (G₂.im (U b₁) Vh₂).card := by
        let fiber : G₁.V → Finset (G₁.prod G₂).V := fun b₁ ↦ imP.filter fun v ↦ v.1.1 = b₁
        have h_eq_biUnion : imP = Vh₁.biUnion fiber := by
          ext v
          rw [Finset.mem_biUnion]
          constructor
          · intro hv
            have hv_piece := mem_piece_prod_iff.mp
              (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_top.mp
                (DirectedGraph.im_subset _ _ _ hv)))
            exact ⟨v.1.1, mem_layerSet_toLayeredGraph_top.mpr (mem_piece_iff.mp hv_piece.1),
              Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
          · rintro ⟨b₁, _, hv⟩
            exact (Finset.mem_filter.mp hv).1
        have hdisj : Set.PairwiseDisjoint (Vh₁ : Set G₁.V) fiber := by
          intro a _ b _ hab
          exact Finset.disjoint_left.mpr fun v hva hvb ↦
            hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
        have hsum_fiber : imP.card = ∑ b₁ ∈ Vh₁, (fiber b₁).card := by
          conv_lhs => rw [h_eq_biUnion]
          exact Finset.card_biUnion hdisj
        rw [hsum_fiber]
        refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
        let e_fib : fiber b₁ ≃ G₂.im (U b₁) Vh₂ :=
          { toFun := fun v ↦
              ⟨v.1.1.2, by
                have hv_im := (Finset.mem_filter.mp v.2).1
                have hvb₁ := (Finset.mem_filter.mp v.2).2
                obtain ⟨hv_VhP, p, hpZ, hpv⟩ := DirectedGraph.mem_im_iff.mp hv_im
                have hv_piece := mem_piece_prod_iff.mp
                  (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_top.mp hv_VhP))
                have hp_piece := mem_piece_prod_iff.mp
                  (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_zero.mp (hZ_sub hpZ)))
                have hcomp := reachable_prod_fst_snd hpv
                exact DirectedGraph.mem_im_iff.mpr
                  ⟨mem_layerSet_toLayeredGraph_top.mpr (mem_piece_iff.mp hv_piece.2),
                    p.1.2,
                    Finset.mem_filter.mpr
                      ⟨mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp hp_piece.2),
                        p, hpZ, rfl, hvb₁ ▸ hcomp.1⟩,
                    hcomp.2⟩⟩
            invFun := fun b₂ ↦
              ⟨⟨(b₁, b₂.1),
                  (mem_layerSet_toLayeredGraph_top.mp hb₁).trans
                    (mem_layerSet_toLayeredGraph_top.mp
                      (DirectedGraph.im_subset _ _ _ b₂.2)).symm⟩,
                by
                  obtain ⟨hb₂_Vh₂, y, hyU, hyb₂⟩ := DirectedGraph.mem_im_iff.mp b₂.2
                  obtain ⟨_, p, hpZ, hpy, hpb₁⟩ := Finset.mem_filter.mp hyU
                  have hb₁_piece : b₁ ∈ G₁.piece Finset.univ :=
                    mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_top.mp hb₁)
                  have hb₂_piece : b₂.1 ∈ G₂.piece Finset.univ :=
                    mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_top.mp hb₂_Vh₂)
                  let v : (G₁.prod G₂).V := ⟨(b₁, b₂.1),
                    (mem_piece_iff.mp hb₁_piece).trans (mem_piece_iff.mp hb₂_piece).symm⟩
                  have hv_VhP : v ∈ VhP :=
                    mem_layerSet_toLayeredGraph_top.mpr
                      (show (G₁.prod G₂).idx v = Finset.univ from
                        (mem_piece_iff (G := G₁)).mp hb₁_piece)
                  have hp_piece : p ∈ (G₁.prod G₂).piece ∅ :=
                    mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_zero.mp (hZ_sub hpZ))
                  have hpv : (G₁.prod G₂).Reachable p v :=
                    (reachable_prod_top_iff h1 h2 hp_piece
                      (mem_piece_prod_iff.mpr ⟨hb₁_piece, hb₂_piece⟩)).mpr ⟨hpb₁, hpy ▸ hyb₂⟩
                  exact Finset.mem_filter.mpr
                    ⟨DirectedGraph.mem_im_iff.mpr ⟨hv_VhP, p, hpZ, hpv⟩, rfl⟩⟩
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hv⟩ ↦ by
              have hvb₁ := (Finset.mem_filter.mp hv).2
              apply Subtype.ext; apply Subtype.ext
              exact Prod.ext hvb₁.symm rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Fintype.card_coe (fiber b₁), Fintype.card_congr e_fib, Fintype.card_coe]
      calc (imP.card : ℝ) = ∑ b₁ ∈ Vh₁, ((G₂.im (U b₁) Vh₂).card : ℝ) := by
            rw [hpart]; push_cast; rfl
        _ ≥ ∑ b₁ ∈ Vh₁, G₂.toLayeredGraph.magRatio ih * ((U b₁).card : ℝ) := by
            refine Finset.sum_le_sum fun b₁ _ ↦ ?_
            exact G₂.toLayeredGraph.magRatio_mul_card_le (hU_sub b₁)
        _ = G₂.toLayeredGraph.magRatio ih * ∑ b₁ ∈ Vh₁, ((U b₁).card : ℝ) := by
            rw [Finset.mul_sum]
    have hdouble : ∑ b₁ ∈ Vh₁, (U b₁).card = ∑ y ∈ V0₂, (G₁.im (Zy y) Vh₁).card := by
      have hl : (∑ b₁ ∈ Vh₁, (U b₁).card) = Fintype.card {p : Vh₁ × V0₂ // p.2.1 ∈ U p.1.1} := by
        have : {p : Vh₁ × V0₂ // p.2.1 ∈ U p.1.1} ≃ (b₁ : Vh₁) × {y : V0₂ // y.1 ∈ U b₁.1} :=
          ⟨fun ⟨⟨b₁, y⟩, hy⟩ ↦ ⟨b₁, y, hy⟩, fun ⟨b₁, y, hy⟩ ↦ ⟨⟨b₁, y⟩, hy⟩,
            fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
        rw [Fintype.card_congr this, Fintype.card_sigma, ← Finset.sum_coe_sort Vh₁]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        let eU : {y : V0₂ // y.1 ∈ U b₁} ≃ U b₁ :=
          ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩, fun ⟨y, hy⟩ ↦ ⟨⟨y, hU_sub b₁ hy⟩, hy⟩,
            fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
        rw [Fintype.card_congr eU, Fintype.card_coe]
      have hr : (∑ y ∈ V0₂, (G₁.im (Zy y) Vh₁).card) =
          Fintype.card {p : V0₂ × Vh₁ // p.2.1 ∈ G₁.im (Zy p.1.1) Vh₁} := by
        have : {p : V0₂ × Vh₁ // p.2.1 ∈ G₁.im (Zy p.1.1) Vh₁} ≃
            (y : V0₂) × {b₁ : Vh₁ // b₁.1 ∈ G₁.im (Zy y.1) Vh₁} :=
          ⟨fun ⟨⟨y, b₁⟩, hb₁⟩ ↦ ⟨y, b₁, hb₁⟩, fun ⟨y, b₁, hb₁⟩ ↦ ⟨⟨y, b₁⟩, hb₁⟩,
            fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
        rw [Fintype.card_congr this, Fintype.card_sigma, ← Finset.sum_coe_sort V0₂]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        let eI : {b₁ : Vh₁ // b₁.1 ∈ G₁.im (Zy y) Vh₁} ≃ G₁.im (Zy y) Vh₁ :=
          ⟨fun ⟨b₁, hb₁⟩ ↦ ⟨b₁.1, hb₁⟩,
            fun ⟨b₁, hb₁⟩ ↦ ⟨⟨b₁, DirectedGraph.im_subset _ _ _ hb₁⟩, hb₁⟩,
            fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
        rw [Fintype.card_congr eI, Fintype.card_coe]
      rw [hl, hr]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨b₁, y⟩, hy⟩ ↦
            ⟨⟨y, b₁⟩, by
              obtain ⟨_, p, hpZ, hpy, hpb₁⟩ := Finset.mem_filter.mp hy
              have hp_piece := mem_piece_prod_iff.mp
                (mem_piece_iff.mpr (mem_layerSet_toLayeredGraph_zero.mp (hZ_sub hpZ)))
              refine DirectedGraph.mem_im_iff.mpr ⟨b₁.2, p.1.1, ?_, hpb₁⟩
              exact Finset.mem_filter.mpr
                ⟨mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp hp_piece.1),
                  p, hpZ, rfl, hpy⟩⟩
          invFun := fun ⟨⟨y, b₁⟩, hb₁⟩ ↦
            ⟨⟨b₁, y⟩, by
              obtain ⟨_, x, hxZy, hxb₁⟩ := DirectedGraph.mem_im_iff.mp hb₁
              obtain ⟨_, p, hpZ, hpx, hpy⟩ := Finset.mem_filter.mp hxZy
              exact Finset.mem_filter.mpr ⟨y.2, p, hpZ, hpy, hpx ▸ hxb₁⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hsum_Zy : ∑ y ∈ V0₂, (Zy y).card = Z.card := by
      rw [← Fintype.card_coe Z]
      let eZ' : Z ≃ {q : V0₂ × V0₁ // q.2.1 ∈ Zy q.1.1} :=
        { toFun := fun p ↦
            ⟨⟨⟨p.1.1.2, mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp
                  (mem_piece_prod_iff.mp (mem_piece_iff.mpr
                    (mem_layerSet_toLayeredGraph_zero.mp (hZ_sub p.2)))).2)⟩,
                ⟨p.1.1.1, mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp
                  (mem_piece_prod_iff.mp (mem_piece_iff.mpr
                    (mem_layerSet_toLayeredGraph_zero.mp (hZ_sub p.2)))).1)⟩⟩,
              Finset.mem_filter.mpr
                ⟨mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp
                  (mem_piece_prod_iff.mp (mem_piece_iff.mpr
                    (mem_layerSet_toLayeredGraph_zero.mp (hZ_sub p.2)))).1),
                  p.1, p.2, rfl, rfl⟩⟩
          invFun := fun q ↦
            ⟨(Finset.mem_filter.mp q.2).2.choose, (Finset.mem_filter.mp q.2).2.choose_spec.1⟩
          left_inv := fun p ↦ by
            have hp_piece := mem_piece_prod_iff.mp (mem_piece_iff.mpr
              (mem_layerSet_toLayeredGraph_zero.mp (hZ_sub p.2)))
            have hx := (Finset.mem_filter.mp (Finset.mem_filter.mpr
              ⟨mem_layerSet_toLayeredGraph_zero.mpr (mem_piece_iff.mp hp_piece.1),
                p.1, p.2, rfl, rfl⟩ : p.1.1.1 ∈ Zy p.1.1.2)).2
            apply Subtype.ext; apply Subtype.ext
            exact Prod.ext hx.choose_spec.2.1 hx.choose_spec.2.2
          right_inv := fun ⟨⟨⟨y, hy⟩, ⟨x, hx⟩⟩, hmem⟩ ↦ by
            have hx_spec := (Finset.mem_filter.mp hmem).2
            apply Subtype.ext; apply Prod.ext
            · exact Subtype.ext hx_spec.choose_spec.2.2
            · exact Subtype.ext hx_spec.choose_spec.2.1 }
      have hr2 : (∑ y ∈ V0₂, (Zy y).card) =
          Fintype.card {q : V0₂ × V0₁ // q.2.1 ∈ Zy q.1.1} := by
        have hfib : {q : V0₂ × V0₁ // q.2.1 ∈ Zy q.1.1} ≃
            (y : V0₂) × {x : V0₁ // x.1 ∈ Zy y.1} :=
          ⟨fun ⟨⟨y, x⟩, hx⟩ ↦ ⟨y, x, hx⟩, fun ⟨y, x, hx⟩ ↦ ⟨⟨y, x⟩, hx⟩,
            fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
        rw [Fintype.card_congr hfib, Fintype.card_sigma, ← Finset.sum_coe_sort V0₂]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        let eZy : {x : V0₁ // x.1 ∈ Zy y} ≃ Zy y :=
          ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hZy_sub y hx⟩, hx⟩,
            fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
        rw [Fintype.card_congr eZy, Fintype.card_coe]
      rw [hr2, Fintype.card_congr eZ']
    have hsum_U : G₁.toLayeredGraph.magRatio ih * (Z.card : ℝ) ≤
        ∑ b₁ ∈ Vh₁, ((U b₁).card : ℝ) := by
      calc G₁.toLayeredGraph.magRatio ih * (Z.card : ℝ)
          = G₁.toLayeredGraph.magRatio ih * ∑ y ∈ V0₂, ((Zy y).card : ℝ) := by
            rw [← hsum_Zy]; push_cast; rfl
        _ = ∑ y ∈ V0₂, G₁.toLayeredGraph.magRatio ih * ((Zy y).card : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ y ∈ V0₂, ((G₁.im (Zy y) Vh₁).card : ℝ) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact G₁.toLayeredGraph.magRatio_mul_card_le (hZy_sub y)
        _ = ∑ b₁ ∈ Vh₁, ((U b₁).card : ℝ) := by
            exact_mod_cast hdouble.symm
    calc G₁.toLayeredGraph.magRatio ih * G₂.toLayeredGraph.magRatio ih * (Z.card : ℝ)
        = G₂.toLayeredGraph.magRatio ih * (G₁.toLayeredGraph.magRatio ih * (Z.card : ℝ)) := by ring
      _ ≤ G₂.toLayeredGraph.magRatio ih * ∑ b₁ ∈ Vh₁, ((U b₁).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_U (G₂.toLayeredGraph.magRatio_nonneg ih)
      _ ≤ (imP.card : ℝ) := hcard_imP
  exact le_antisymm hle hge

/-- **Sharpness remark for Lemma 5.13** (`main.tex:624`):
There exist finite `Q_2`-hypercube graphs `G₁` and `G₂` whose induced layered graphs are both
Plünnecke-commutative (`LayeredGraph.IsCommutative`), yet `μ_2(G₁ ⊗ G₂) ≠ μ_2(G₁) * μ_2(G₂)`:
`G₁` has single-edge chain `∅ → {0} → {0, 1}`, `G₂` has single-edge chain `∅ → {1} → {0, 1}`,
so `μ_2(G₁) = μ_2(G₂) = 1` while `G₁ ⊗ G₂` has no edges from `(∅, ∅)` and `μ_2(G₁ ⊗ G₂) = 0`. -/
theorem exists_isCommutative_hypercube_prod_magRatio_ne :
    ∃ G₁ G₂ : HypercubeGraph.{0} 2,
      G₁.toLayeredGraph.IsCommutative ∧
      G₂.toLayeredGraph.IsCommutative ∧
      (G₁.prod G₂).toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ ≠
        G₁.toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ *
          G₂.toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ := by
  let G₁ : HypercubeGraph.{0} 2 :=
    { V := Finset (Fin 2)
      digraph := ⟨fun I J ↦ (I = ∅ ∧ J = {0}) ∨ (I = {0} ∧ J = {0, 1})⟩
      idx := id
      adj_idx := by
        rintro I J (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨1, by simp, by ext x; fin_cases x <;> simp⟩ }
  let G₂ : HypercubeGraph.{0} 2 :=
    { V := Finset (Fin 2)
      digraph := ⟨fun I J ↦ (I = ∅ ∧ J = {1}) ∨ (I = {1} ∧ J = {0, 1})⟩
      idx := id
      adj_idx := by
        rintro I J (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨1, by simp, rfl⟩
        · exact ⟨0, by simp, by ext x; fin_cases x <;> simp⟩ }
  have hcomm_of_single : ∀ (G : HypercubeGraph.{0} 2),
      (∀ u v : G.V, G.idx u = G.idx v → u = v) → G.toLayeredGraph.IsCommutative := by
    intro G huniq i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩
    · rintro a₁ a₂ ha₁₂ n a₀ hinj ha₀₁
      have hn : n ≤ 1 := by
        by_contra hgt
        have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (Nat.zero_ne_one)
        have ha0_eq : (a₀ ⟨0, by omega⟩).1 = (a₀ ⟨1, by omega⟩).1 := by
          apply huniq
          have h1 := card_idx_eq_of_mem_layerSet (a₀ ⟨0, by omega⟩).2
          have h2 := card_idx_eq_of_mem_layerSet (a₀ ⟨1, by omega⟩).2
          simp only [Fin.val_castSucc] at h1 h2
          have hc1 : G.idx (a₀ ⟨0, by omega⟩).1 = ∅ := Finset.card_eq_zero.mp h1
          have hc2 : G.idx (a₀ ⟨1, by omega⟩).1 = ∅ := Finset.card_eq_zero.mp h2
          exact hc1.trans hc2.symm
        exact h01 (hinj (Subtype.ext ha0_eq))
      refine ⟨fun _ ↦ a₁, ?_, fun k ↦ ha₀₁ k, fun _ ↦ ha₁₂⟩
      intro j k _
      omega
    · rintro a₁ a₀ ha₀₁ n a₂ hinj ha₁₂
      have hn : n ≤ 1 := by
        by_contra hgt
        have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (Nat.zero_ne_one)
        have ha2_eq : (a₂ ⟨0, by omega⟩).1 = (a₂ ⟨1, by omega⟩).1 := by
          apply huniq
          have h1 := card_idx_eq_of_mem_layerSet (a₂ ⟨0, by omega⟩).2
          have h2 := card_idx_eq_of_mem_layerSet (a₂ ⟨1, by omega⟩).2
          simp only [Fin.val_succ] at h1 h2
          have hc1 : (G.idx (a₂ ⟨0, by omega⟩).1).card = 2 := h1
          have hc2 : (G.idx (a₂ ⟨1, by omega⟩).1).card = 2 := h2
          exact (Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hc1)).trans
            (Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hc2)).symm
        exact h01 (hinj (Subtype.ext ha2_eq))
      refine ⟨fun _ ↦ a₁, ?_, fun k ↦ ha₁₂ k, fun _ ↦ ha₀₁⟩
      intro j k _
      omega
  have hcomm₁ : G₁.toLayeredGraph.IsCommutative := hcomm_of_single G₁ fun _ _ h ↦ h
  have hcomm₂ : G₂.toLayeredGraph.IsCommutative := hcomm_of_single G₂ fun _ _ h ↦ h
  have hD2_one : ∀ (adj : Finset (Fin 2) → Finset (Fin 2) → Prop)
      (hadj : ∀ {u v : Finset (Fin 2)}, adj u v → ∃ i ∉ u, v = insert i u),
      let G : HypercubeGraph.{0} 2 :=
        { V := Finset (Fin 2), digraph := ⟨adj⟩, idx := id, adj_idx := hadj }
      G.Reachable (∅ : Finset (Fin 2)) ({0, 1} : Finset (Fin 2)) →
      G.toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ = 1 := by
    intro adj hadj G hreach
    let s0 : Finset G.toLayeredGraph.V := {(∅ : Finset (Fin 2))}
    let s2 : Finset G.toLayeredGraph.V := {({0, 1} : Finset (Fin 2))}
    have hV0_eq : G.toLayeredGraph.layerSet 0 = s0 := by
      ext I
      have hmem := mem_layerSet_toLayeredGraph_zero (G := G) (v := I)
      have hs0 : I ∈ s0 ↔ I = (∅ : Finset (Fin 2)) := Finset.mem_singleton
      exact hmem.trans hs0.symm
    have hV2_eq : G.toLayeredGraph.layerSet ⟨2, Nat.lt_succ_self 2⟩ = s2 := by
      ext I
      have hmem := mem_layerSet_toLayeredGraph_top (G := G) (v := I)
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hs2 : I ∈ s2 ↔ I = ({0, 1} : Finset (Fin 2)) := Finset.mem_singleton
      calc I ∈ G.toLayeredGraph.layerSet ⟨2, Nat.lt_succ_self 2⟩
          ↔ G.idx I = Finset.univ := hmem
        _ ↔ I = ({0, 1} : Finset (Fin 2)) := by change I = Finset.univ ↔ _; rw [huniv]
        _ ↔ I ∈ s2 := hs2.symm
    have him : G.toLayeredGraph.im s0 (G.toLayeredGraph.layerSet ⟨2, Nat.lt_succ_self 2⟩) = s2 := by
      rw [hV2_eq]
      ext I
      rw [DirectedGraph.mem_im_iff]
      constructor
      · rintro ⟨hI, _⟩; exact hI
      · intro hI
        have hI_eq : I = ({0, 1} : Finset (Fin 2)) := Finset.mem_singleton.mp hI
        exact ⟨hI, (∅ : Finset (Fin 2)), Finset.mem_singleton_self _, hI_eq.symm ▸ hreach⟩
    have hsub : s0 ⊆ G.toLayeredGraph.layerSet 0 := by rw [hV0_eq]
    have s0_ne : s0.Nonempty := Finset.singleton_nonempty _
    have hs0_card : s0.card = 1 := Finset.card_singleton _
    have hs2_card : s2.card = 1 := Finset.card_singleton _
    have hle := G.toLayeredGraph.magRatio_le_div (i := ⟨2, Nat.lt_succ_self 2⟩) s0_ne hsub
    rw [him, hs2_card, hs0_card] at hle
    norm_num at hle
    have hge : 1 ≤ G.toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ := by
      have hne : (G.toLayeredGraph.layerSet 0).Nonempty := by
        rw [hV0_eq]
        exact Finset.singleton_nonempty _
      obtain ⟨Z, hZ_sub, hZ_ne, hZ_eq⟩ := G.toLayeredGraph.exists_achieving_magRatio
        ⟨2, Nat.lt_succ_self 2⟩ hne
      rw [hV0_eq] at hZ_sub
      obtain rfl : Z = s0 := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hZ_ne, fun x hx ↦ Finset.mem_singleton.mp (hZ_sub hx)⟩
      rw [hZ_eq, him, hs2_card, hs0_card]
      norm_num
    exact le_antisymm hle hge
  have hD2₁ : G₁.toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ = 1 :=
    hD2_one G₁.adj G₁.adj_idx (G₁.reachable_trans (G₁.reachable_single (Or.inl ⟨rfl, rfl⟩))
      (G₁.reachable_single (Or.inr ⟨rfl, rfl⟩)))
  have hD2₂ : G₂.toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ = 1 :=
    hD2_one G₂.adj G₂.adj_idx (G₂.reachable_trans (G₂.reachable_single (Or.inl ⟨rfl, rfl⟩))
      (G₂.reachable_single (Or.inr ⟨rfl, rfl⟩)))
  have hD2P : (G₁.prod G₂).toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ = 0 := by
    let u₀ : (G₁.prod G₂).V := ⟨(∅, ∅), rfl⟩
    have hu₀_mem : u₀ ∈ (G₁.prod G₂).toLayeredGraph.layerSet 0 :=
      mem_layerSet_toLayeredGraph_zero.mpr rfl
    have him_emp :
        (G₁.prod G₂).im ({u₀} : Finset (G₁.prod G₂).V)
          ((G₁.prod G₂).toLayeredGraph.layerSet ⟨2, Nat.lt_succ_self 2⟩) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hv_l, x, hx, hxv⟩ := DirectedGraph.mem_im_iff.mp hv
      change x ∈ ({u₀} : Finset (G₁.prod G₂).V) at hx
      rw [Finset.mem_singleton] at hx
      subst hx
      have hne_02 : u₀ ≠ v := by
        intro heq
        have h1 := LayeredGraph.mem_layerSet_iff.mp hu₀_mem
        have h2 := LayeredGraph.mem_layerSet_iff.mp hv_l
        rw [← heq] at h2
        have h12 := congrArg Fin.val (h1.symm.trans h2)
        change (0 : ℕ) = 2 at h12
        omega
      cases hxv using Relation.ReflTransGen.head_induction_on with
      | refl => exact hne_02 rfl
      | @head _ b hab _ =>
        rcases hab with ⟨(⟨_, hb1⟩ | ⟨hbad, _⟩), (⟨_, hb2⟩ | ⟨hbad2, _⟩)⟩
        · have hb1' : G₁.idx b.1.1 = {0} := hb1
          have hb2' : G₂.idx b.1.2 = {1} := hb2
          have h01 : ({0} : Finset (Fin 2)) = {1} := hb1'.symm.trans (b.2.trans hb2')
          have h0_mem : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by rw [← h01]; simp
          simp at h0_mem
        · change (∅ : Finset (Fin 2)) = {1} at hbad2
          exact absurd (Finset.mem_singleton_self (1 : Fin 2)) (by rw [← hbad2]; simp)
        · change (∅ : Finset (Fin 2)) = {0} at hbad
          exact absurd (Finset.mem_singleton_self (0 : Fin 2)) (by rw [← hbad]; simp)
        · change (∅ : Finset (Fin 2)) = {0} at hbad
          exact absurd (Finset.mem_singleton_self (0 : Fin 2)) (by rw [← hbad]; simp)
    have hle := (G₁.prod G₂).toLayeredGraph.magRatio_le_div (i := ⟨2, Nat.lt_succ_self 2⟩)
      (Finset.singleton_nonempty u₀) (Finset.singleton_subset_iff.mpr hu₀_mem)
    change (G₁.prod G₂).toLayeredGraph.magRatio ⟨2, Nat.lt_succ_self 2⟩ ≤
        ((G₁.prod G₂).im ({u₀} : Finset (G₁.prod G₂).V)
          ((G₁.prod G₂).toLayeredGraph.layerSet ⟨2, Nat.lt_succ_self 2⟩)).card /
        (({u₀} : Finset (G₁.prod G₂).V).card : ℝ) at hle
    rw [him_emp] at hle
    simp only [Finset.card_empty, Nat.cast_zero, Finset.card_singleton, Nat.cast_one,
      zero_div] at hle
    exact le_antisymm hle ((G₁.prod G₂).toLayeredGraph.magRatio_nonneg _)
  refine ⟨G₁, G₂, hcomm₁, hcomm₂, ?_⟩
  rw [hD2₁, hD2₂, hD2P]
  norm_num

end HypercubeGraph

end Papers.arxiv_1309_2191
