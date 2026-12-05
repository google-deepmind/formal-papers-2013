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

public import Papers.arxiv_1309_2191.GraphCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Products and Piece Magnification Ratios (Definition 5.5, Lemmas 5.9, 5.11, 5.12)

This module formalizes hypercube products `G₁ ⊗ G₂` (Definition 5.5), inheritance of square
commutativity (Lemma 5.9), piece magnification ratios `β_I` and `β_i` (Lemma 5.11), and
multiplicativity of singleton piece magnification ratios on layer-`0` Cartesian products
(Lemma 5.12).

## Main declarations

* `Papers.«arxiv-1309.2191».HypercubeGraph.prod`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.IsSquareCommutative.prod`:
  `G₁ ⊗ G₂` (Definition 5.5) and Lemma 5.9.
* `Papers.«arxiv-1309.2191».HypercubeGraph.beta`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.betaSingle`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.magRatio_le_sum_beta`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.magRatio_eq_sum_beta_iff`:
  piece magnification ratios and Lemma 5.11.
* `Papers.«arxiv-1309.2191».HypercubeGraph.prodLayerZero`,
  `Papers.«arxiv-1309.2191».HypercubeGraph.betaSingle_prod`:
  Lemma 5.12.

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Sections 5.1–5.3:
  Definition 5.5 (`main.tex:479–483`), Lemma 5.9 (`main.tex:521–536`),
  Lemma 5.11 (`main.tex:570–590`), and Lemma 5.12 (`main.tex:592–610`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_1309_2191

namespace HypercubeGraph

/-! ### Hypercube products (Definition 5.5, `main.tex:479–483`, Lemma 5.9) -/

/-- The hypercube product `G₁ ⊗ G₂` of two `Q_h`-hypercube graphs
(Definition 5.5, `main.tex:479–483`): vertices in `U_I(G₁ ⊗ G₂) = U_I(G₁) × U_I(G₂)`
(`{p : G₁.V × G₂.V // G₁.idx p.1 = G₂.idx p.2}`), with `(u, v) → (u', v')` iff `u → u'` in `G₁`
and `v → v'` in `G₂`. -/
def prod {h : ℕ} (G₁ G₂ : HypercubeGraph h) : HypercubeGraph h where
  V := {p : G₁.V × G₂.V // G₁.idx p.1 = G₂.idx p.2}
  digraph := ⟨fun u v ↦ G₁.adj u.1.1 v.1.1 ∧ G₂.adj u.1.2 v.1.2⟩
  idx u := G₁.idx u.1.1
  adj_idx {_ _} huv := G₁.adj_idx huv.1

/-- Membership in `piece I` of `G₁.prod G₂`. -/
theorem mem_piece_prod_iff {h : ℕ} {G₁ G₂ : HypercubeGraph h} {I : Finset (Fin h)}
    {p : (G₁.prod G₂).V} :
    p ∈ (G₁.prod G₂).piece I ↔ p.1.1 ∈ G₁.piece I ∧ p.1.2 ∈ G₂.piece I := by
  rw [mem_piece_iff, mem_piece_iff, mem_piece_iff]
  change G₁.idx p.1.1 = I ↔ G₁.idx p.1.1 = I ∧ G₂.idx p.1.2 = I
  exact ⟨fun h1 ↦ ⟨h1, p.2.symm.trans h1⟩, fun ⟨h1, _⟩ ↦ h1⟩

/-- Every piece `(G₁.prod G₂).piece I` has cardinality `|(G₁.piece I)| * |(G₂.piece I)|`. -/
theorem card_piece_prod {h : ℕ} (G₁ G₂ : HypercubeGraph h) (I : Finset (Fin h)) :
    ((G₁.prod G₂).piece I).card = (G₁.piece I).card * (G₂.piece I).card := by
  classical
  let e : ((G₁.prod G₂).piece I) ≃ (G₁.piece I) × (G₂.piece I) :=
    { toFun := fun p ↦ ⟨⟨p.1.1.1, (mem_piece_prod_iff.mp p.2).1⟩,
        ⟨p.1.1.2, (mem_piece_prod_iff.mp p.2).2⟩⟩
      invFun := fun q ↦ ⟨⟨(q.1.1, q.2.1),
          (mem_piece_iff.mp q.1.2).trans (mem_piece_iff.mp q.2.2).symm⟩,
        mem_piece_prod_iff.mpr ⟨q.1.2, q.2.2⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.card_coe ((G₁.prod G₂).piece I), Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

/-- Reachability in `G₁.prod G₂` implies componentwise reachability in `G₁` and `G₂`. -/
theorem reachable_prod_fst_snd {h : ℕ} {G₁ G₂ : HypercubeGraph h} {u v : (G₁.prod G₂).V}
    (huv : (G₁.prod G₂).Reachable u v) : G₁.Reachable u.1.1 v.1.1 ∧ G₂.Reachable u.1.2 v.1.2 := by
  induction huv with
  | refl => exact ⟨G₁.reachable_refl _, G₂.reachable_refl _⟩
  | @tail _ _ _ hbc ih =>
    exact ⟨G₁.reachable_trans ih.1 (G₁.reachable_single hbc.1),
      G₂.reachable_trans ih.2 (G₂.reachable_single hbc.2)⟩

/-- Componentwise reachability along the same index-step lengths lifts to `G₁.prod G₂` on layers
`0` and `1`. -/
theorem reachable_prod_of_idx_single {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    {u : (G₁.prod G₂).V} (hu : (G₁.prod G₂).idx u = ∅)
    {v : (G₁.prod G₂).V} {i : Fin h} (hv : (G₁.prod G₂).idx v = {i}) :
    (G₁.prod G₂).Reachable u v ↔ G₁.Reachable u.1.1 v.1.1 ∧ G₂.Reachable u.1.2 v.1.2 := by
  constructor
  · exact reachable_prod_fst_snd
  · rintro ⟨h1, h2⟩
    have hv1_idx : G₁.idx v.1.1 = {i} := hv
    have hv2_idx : G₂.idx v.1.2 = {i} := v.2.symm.trans hv
    have hu1_idx : G₁.idx u.1.1 = ∅ := hu
    have hu2_idx : G₂.idx u.1.2 = ∅ := u.2.symm.trans hu
    have hstep1 : G₁.adj u.1.1 v.1.1 :=
      (G₁.toLayeredGraph.reachable_iff_adj_of_layer_succ (by
        simp [hu1_idx, hv1_idx])).mp h1
    have hstep2 : G₂.adj u.1.2 v.1.2 :=
      (G₂.toLayeredGraph.reachable_iff_adj_of_layer_succ (by
        simp [hu2_idx, hv2_idx])).mp h2
    exact (G₁.prod G₂).reachable_single ⟨hstep1, hstep2⟩

/-- **Lemma 5.9** (`main.tex:521–536`): the hypercube product of two square commutative
`Q_h`-hypercube graphs is square commutative. -/
theorem IsSquareCommutative.prod {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    (h1 : G₁.IsSquareCommutative) (h2 : G₂.IsSquareCommutative) :
    (G₁.prod G₂).IsSquareCommutative := by
  have h_prod_ext : ∀ {u₁ u₂ : (G₁.prod G₂).V},
      u₁.1.1 = u₂.1.1 → u₁.1.2 = u₂.1.2 → u₁ = u₂ := by
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ rfl rfl
    rfl
  refine ⟨?_, ?_⟩
  · rintro I I' I'' he1 he2 v v' hv hv' hvv' n v'' hinj hv'' hv'v''
    have hv1 := (mem_piece_prod_iff.mp hv).1
    have hv2 := (mem_piece_prod_iff.mp hv).2
    have hv'1 := (mem_piece_prod_iff.mp hv').1
    have hv'2 := (mem_piece_prod_iff.mp hv').2
    have hv''1 : ∀ k, (v'' k).1.1 ∈ G₁.piece I'' := fun k ↦ (mem_piece_prod_iff.mp (hv'' k)).1
    have hv''2 : ∀ k, (v'' k).1.2 ∈ G₂.piece I'' := fun k ↦ (mem_piece_prod_iff.mp (hv'' k)).2
    classical
    let S₁ : Finset G₁.V := Finset.univ.image fun k ↦ (v'' k).1.1
    let S₂ : Finset G₂.V := Finset.univ.image fun k ↦ (v'' k).1.2
    let e₁ : S₁ ≃ Fin S₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₁)
    let e₂ : S₂ ≃ Fin S₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₂)
    obtain ⟨w₁, hw₁_inj, hw₁_mem, hw₁_adj⟩ :=
      h1.1 he1 he2 hv1 hv'1 hvv'.1 S₁.card (fun t ↦ (e₁.symm t).1)
        (fun a b hab ↦ e₁.symm.injective (Subtype.ext hab))
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₁.symm t).2
          simpa [← hk] using hv''1 k)
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₁.symm t).2
          simpa [← hk] using (hv'v'' k).1)
    obtain ⟨w₂, hw₂_inj, hw₂_mem, hw₂_adj⟩ :=
      h2.1 he1 he2 hv2 hv'2 hvv'.2 S₂.card (fun t ↦ (e₂.symm t).1)
        (fun a b hab ↦ e₂.symm.injective (Subtype.ext hab))
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₂.symm t).2
          simpa [← hk] using hv''2 k)
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₂.symm t).2
          simpa [← hk] using (hv'v'' k).2)
    let t₁ : Fin n → Fin S₁.card :=
      fun k ↦ e₁ ⟨(v'' k).1.1, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    let t₂ : Fin n → Fin S₂.card :=
      fun k ↦ e₂ ⟨(v'' k).1.2, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    let w : Fin n → (G₁.prod G₂).V := fun k ↦
      ⟨(w₁ (t₁ k), w₂ (t₂ k)),
        (mem_piece_iff.mp (hw₁_mem (t₁ k))).trans (mem_piece_iff.mp (hw₂_mem (t₂ k))).symm⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      have hfst : w₁ (t₁ k₁) = w₁ (t₁ k₂) := congrArg (fun p ↦ p.1.1) heq
      have hsnd : w₂ (t₂ k₁) = w₂ (t₂ k₂) := congrArg (fun p ↦ p.1.2) heq
      have ht₁ : t₁ k₁ = t₁ k₂ := hw₁_inj hfst
      have ht₂ : t₂ k₁ = t₂ k₂ := hw₂_inj hsnd
      have hv₁_eq : (v'' k₁).1.1 = (v'' k₂).1.1 := congrArg Subtype.val (e₁.injective ht₁)
      have hv₂_eq : (v'' k₁).1.2 = (v'' k₂).1.2 := congrArg Subtype.val (e₂.injective ht₂)
      exact hinj (h_prod_ext hv₁_eq hv₂_eq)
    · intro k
      exact mem_piece_prod_iff.mpr ⟨hw₁_mem (t₁ k), hw₂_mem (t₂ k)⟩
    · intro k
      have h_adj1 := hw₁_adj (t₁ k)
      have h_adj2 := hw₂_adj (t₂ k)
      have h_eq1 : (e₁.symm (t₁ k)).1 = (v'' k).1.1 := by simp [t₁]
      have h_eq2 : (e₂.symm (t₂ k)).1 = (v'' k).1.2 := by simp [t₂]
      rw [h_eq1] at h_adj1
      rw [h_eq2] at h_adj2
      exact ⟨⟨h_adj1.1, h_adj2.1⟩, ⟨h_adj1.2, h_adj2.2⟩⟩
  · rintro I I' I'' he1 he2 n v hinj v' v'' hv' hv'' hv hvv' hv'v''
    have hv'1 := (mem_piece_prod_iff.mp hv').1
    have hv'2 := (mem_piece_prod_iff.mp hv').2
    have hv''1 := (mem_piece_prod_iff.mp hv'').1
    have hv''2 := (mem_piece_prod_iff.mp hv'').2
    have hv1 : ∀ k, (v k).1.1 ∈ G₁.piece I := fun k ↦ (mem_piece_prod_iff.mp (hv k)).1
    have hv2 : ∀ k, (v k).1.2 ∈ G₂.piece I := fun k ↦ (mem_piece_prod_iff.mp (hv k)).2
    classical
    let S₁ : Finset G₁.V := Finset.univ.image fun k ↦ (v k).1.1
    let S₂ : Finset G₂.V := Finset.univ.image fun k ↦ (v k).1.2
    let e₁ : S₁ ≃ Fin S₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₁)
    let e₂ : S₂ ≃ Fin S₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₂)
    obtain ⟨w₁, hw₁_inj, hw₁_mem, hw₁_adj⟩ :=
      h1.2 he1 he2 S₁.card (fun t ↦ (e₁.symm t).1)
        (fun a b hab ↦ e₁.symm.injective (Subtype.ext hab)) hv'1 hv''1
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₁.symm t).2
          simpa [← hk] using hv1 k)
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₁.symm t).2
          simpa [← hk] using (hvv' k).1)
        hv'v''.1
    obtain ⟨w₂, hw₂_inj, hw₂_mem, hw₂_adj⟩ :=
      h2.2 he1 he2 S₂.card (fun t ↦ (e₂.symm t).1)
        (fun a b hab ↦ e₂.symm.injective (Subtype.ext hab)) hv'2 hv''2
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₂.symm t).2
          simpa [← hk] using hv2 k)
        (fun t ↦ by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e₂.symm t).2
          simpa [← hk] using (hvv' k).2)
        hv'v''.2
    let t₁ : Fin n → Fin S₁.card :=
      fun k ↦ e₁ ⟨(v k).1.1, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    let t₂ : Fin n → Fin S₂.card :=
      fun k ↦ e₂ ⟨(v k).1.2, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    let w : Fin n → (G₁.prod G₂).V := fun k ↦
      ⟨(w₁ (t₁ k), w₂ (t₂ k)),
        (mem_piece_iff.mp (hw₁_mem (t₁ k))).trans (mem_piece_iff.mp (hw₂_mem (t₂ k))).symm⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · intro k₁ k₂ heq
      have hfst : w₁ (t₁ k₁) = w₁ (t₁ k₂) := congrArg (fun p ↦ p.1.1) heq
      have hsnd : w₂ (t₂ k₁) = w₂ (t₂ k₂) := congrArg (fun p ↦ p.1.2) heq
      have ht₁ : t₁ k₁ = t₁ k₂ := hw₁_inj hfst
      have ht₂ : t₂ k₁ = t₂ k₂ := hw₂_inj hsnd
      have hv₁_eq : (v k₁).1.1 = (v k₂).1.1 := congrArg Subtype.val (e₁.injective ht₁)
      have hv₂_eq : (v k₁).1.2 = (v k₂).1.2 := congrArg Subtype.val (e₂.injective ht₂)
      exact hinj (h_prod_ext hv₁_eq hv₂_eq)
    · intro k
      exact mem_piece_prod_iff.mpr ⟨hw₁_mem (t₁ k), hw₂_mem (t₂ k)⟩
    · intro k
      have h_adj1 := hw₁_adj (t₁ k)
      have h_adj2 := hw₂_adj (t₂ k)
      have h_eq1 : (e₁.symm (t₁ k)).1 = (v k).1.1 := by simp [t₁]
      have h_eq2 : (e₂.symm (t₂ k)).1 = (v k).1.2 := by simp [t₂]
      rw [h_eq1] at h_adj1
      rw [h_eq2] at h_adj2
      exact ⟨⟨h_adj1.1, h_adj2.1⟩, ⟨h_adj1.2, h_adj2.2⟩⟩

/-! ### Piece magnification ratios `β_I`, `β_i` and Lemmas 5.11–5.12 -/

/-- Piece magnification ratio `β_I(X) := |im_G(X, U_I)| / |X|` (`main.tex:564–567`). -/
noncomputable def beta {h : ℕ} (G : HypercubeGraph h) (I : Finset (Fin h))
    (X : Finset G.V) : ℝ :=
  ((G.im X (G.piece I)).card : ℝ) / (X.card : ℝ)

/-- Definitional unfolding of `HypercubeGraph.beta`. -/
theorem beta_def {h : ℕ} (G : HypercubeGraph h) (I : Finset (Fin h)) (X : Finset G.V) :
    G.beta I X = ((G.im X (G.piece I)).card : ℝ) / (X.card : ℝ) :=
  rfl

/-- Singleton piece magnification ratio `β_i(X) := β_{i}(X)` (`main.tex:568`). -/
noncomputable def betaSingle {h : ℕ} (G : HypercubeGraph h) (i : Fin h) (X : Finset G.V) : ℝ :=
  G.beta {i} X

/-- Definitional unfolding of `HypercubeGraph.betaSingle`. -/
theorem betaSingle_def {h : ℕ} (G : HypercubeGraph h) (i : Fin h) (X : Finset G.V) :
    G.betaSingle i X = G.beta {i} X :=
  rfl

/-- `beta G I X` is nonnegative. -/
theorem beta_nonneg {h : ℕ} (G : HypercubeGraph h) (I : Finset (Fin h)) (X : Finset G.V) :
    0 ≤ G.beta I X := by
  rw [beta_def]
  positivity

/-- `betaSingle G i X` is nonnegative. -/
theorem betaSingle_nonneg {h : ℕ} (G : HypercubeGraph h) (i : Fin h) (X : Finset G.V) :
    0 ≤ G.betaSingle i X :=
  beta_nonneg G {i} X

/-- **Lemma 5.11** (`main.tex:570–590`): for any nonempty `X ⊆ V_0(G)`,
`μ_i(G) ≤ ∑_{|I| = i} β_I(X)`, with equality iff `X` achieves `μ_i(G)`. -/
theorem magRatio_le_sum_beta {h : ℕ} (G : HypercubeGraph h) (i : Fin (h + 1))
    {X : Finset G.V} (hX_ne : X.Nonempty) (hX_sub : X ⊆ G.toLayeredGraph.layerSet 0) :
    G.toLayeredGraph.magRatio i ≤
      ∑ I ∈ (Finset.univ : Finset (Fin h)).powerset.filter (fun I ↦ I.card = i.val),
        G.beta I X := by
  classical
  let idxSet := (Finset.univ : Finset (Fin h)).powerset.filter fun I ↦ I.card = i.val
  have him_eq :
      G.im X (G.toLayeredGraph.layerSet i) = idxSet.biUnion fun I ↦ G.im X (G.piece I) := by
    rw [layerSet_toLayeredGraph_eq_biUnion]
    ext v
    simp only [DirectedGraph.mem_im_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and, mem_piece_iff, idxSet]
    constructor
    · rintro ⟨⟨I, hI, hvI⟩, x, hx, hxv⟩
      exact ⟨I, hI, hvI, x, hx, hxv⟩
    · rintro ⟨I, hI, hvI, x, hx, hxv⟩
      exact ⟨⟨I, hI, hvI⟩, x, hx, hxv⟩
  have hdisj : Set.PairwiseDisjoint (idxSet : Set (Finset (Fin h))) fun I ↦ G.im X (G.piece I) := by
    intro I₁ _ I₂ _ hne
    exact Disjoint.mono (DirectedGraph.im_subset _ _ _) (DirectedGraph.im_subset _ _ _)
      (G.disjoint_piece hne)
  have hcard_eq : (G.im X (G.toLayeredGraph.layerSet i)).card =
      ∑ I ∈ idxSet, (G.im X (G.piece I)).card := by
    rw [him_eq, Finset.card_biUnion hdisj]
  have hdiv_eq : ((G.im X (G.toLayeredGraph.layerSet i)).card : ℝ) / (X.card : ℝ) =
      ∑ I ∈ idxSet, G.beta I X := by
    rw [hcard_eq]
    push_cast
    rw [Finset.sum_div]
    rfl
  rw [← hdiv_eq]
  exact G.toLayeredGraph.magRatio_le_div hX_ne hX_sub

/-- Equality characterization in Lemma 5.11 (`main.tex:577`):
`μ_i(G) = ∑_{|I| = i} β_I(X)` iff `X` achieves `μ_i(G)`. -/
theorem magRatio_eq_sum_beta_iff {h : ℕ} (G : HypercubeGraph h) (i : Fin (h + 1))
    {X : Finset G.V} :
    G.toLayeredGraph.magRatio i =
        ∑ I ∈ (Finset.univ : Finset (Fin h)).powerset.filter (fun I ↦ I.card = i.val),
          G.beta I X ↔
      G.toLayeredGraph.magRatio i =
        ((G.im X (G.toLayeredGraph.layerSet i)).card : ℝ) / (X.card : ℝ) := by
  classical
  let idxSet := (Finset.univ : Finset (Fin h)).powerset.filter fun I ↦ I.card = i.val
  have him_eq :
      G.im X (G.toLayeredGraph.layerSet i) = idxSet.biUnion fun I ↦ G.im X (G.piece I) := by
    rw [layerSet_toLayeredGraph_eq_biUnion]
    ext v
    simp only [DirectedGraph.mem_im_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and, mem_piece_iff, idxSet]
    constructor
    · rintro ⟨⟨I, hI, hvI⟩, x, hx, hxv⟩
      exact ⟨I, hI, hvI, x, hx, hxv⟩
    · rintro ⟨I, hI, hvI, x, hx, hxv⟩
      exact ⟨⟨I, hI, hvI⟩, x, hx, hxv⟩
  have hdisj : Set.PairwiseDisjoint (idxSet : Set (Finset (Fin h))) fun I ↦ G.im X (G.piece I) := by
    intro I₁ _ I₂ _ hne
    exact Disjoint.mono (DirectedGraph.im_subset _ _ _) (DirectedGraph.im_subset _ _ _)
      (G.disjoint_piece hne)
  have hdiv_eq : ((G.im X (G.toLayeredGraph.layerSet i)).card : ℝ) / (X.card : ℝ) =
      ∑ I ∈ idxSet, G.beta I X := by
    rw [him_eq, Finset.card_biUnion hdisj]
    push_cast
    rw [Finset.sum_div]
    rfl
  rw [hdiv_eq]

/-- Specialization of Lemma 5.11 to layer `1`: `μ_1(G) ≤ ∑ i, β_i(X)`. -/
theorem magRatio_one_le_sum_betaSingle {h : ℕ} (hh : 1 ≤ h) (G : HypercubeGraph h)
    {X : Finset G.V} (hX_ne : X.Nonempty) (hX_sub : X ⊆ G.toLayeredGraph.layerSet 0) :
    G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ ≤
      ∑ i : Fin h, G.betaSingle i X := by
  classical
  have hle := magRatio_le_sum_beta G ⟨1, Nat.succ_le_succ hh⟩ hX_ne hX_sub
  let idxSet := (Finset.univ : Finset (Fin h)).powerset.filter fun I ↦ I.card = 1
  have hsum : ∑ I ∈ idxSet, G.beta I X = ∑ i : Fin h, G.betaSingle i X := by
    refine Finset.sum_bij (fun I hI ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hI).2).choose)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hI₁).2).choose_spec
      have h2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hI₂).2).choose_spec
      rw [h1, h2, heq]
    · intro i _
      refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩,
        ?_⟩
      have h1 := (Finset.card_eq_one.mp (by simp : ({i} : Finset (Fin h)).card = 1)).choose_spec
      exact (Finset.singleton_injective h1).symm
    · intro I hI
      have h1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hI).2).choose_spec
      rw [betaSingle, ← h1]
  exact hle.trans_eq hsum

/-- Equality form at layer `1` when `X` achieves `μ_1(G)`. -/
theorem magRatio_one_eq_sum_betaSingle_of_achieving {h : ℕ} (hh : 1 ≤ h) (G : HypercubeGraph h)
    {X : Finset G.V} (hX_eq : G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ =
      ((G.im X (G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩)).card : ℝ) / (X.card : ℝ)) :
    G.toLayeredGraph.magRatio ⟨1, Nat.succ_le_succ hh⟩ = ∑ i : Fin h, G.betaSingle i X := by
  classical
  have h1 := (magRatio_eq_sum_beta_iff G ⟨1, Nat.succ_le_succ hh⟩).mpr hX_eq
  let idxSet := (Finset.univ : Finset (Fin h)).powerset.filter fun I ↦ I.card = 1
  have hsum : ∑ I ∈ idxSet, G.beta I X = ∑ i : Fin h, G.betaSingle i X := by
    refine Finset.sum_bij (fun I hI ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hI).2).choose)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      have ha := (Finset.card_eq_one.mp (Finset.mem_filter.mp hI₁).2).choose_spec
      have hb := (Finset.card_eq_one.mp (Finset.mem_filter.mp hI₂).2).choose_spec
      rw [ha, hb, heq]
    · intro i _
      refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp⟩,
        ?_⟩
      have ha := (Finset.card_eq_one.mp (by simp : ({i} : Finset (Fin h)).card = 1)).choose_spec
      exact (Finset.singleton_injective ha).symm
    · intro I hI
      have ha := (Finset.card_eq_one.mp (Finset.mem_filter.mp hI).2).choose_spec
      rw [betaSingle, ← ha]
  exact h1.trans hsum

/-- Product of subsets of `V_0(G₁)` and `V_0(G₂)` inside `V_0(G₁ ⊗ G₂)`. -/
noncomputable def prodLayerZero {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    (Z₁ : Finset G₁.V) (Z₂ : Finset G₂.V) : Finset (G₁.prod G₂).V := by
  classical
  exact ((G₁.prod G₂).piece ∅).filter fun p ↦ p.1.1 ∈ Z₁ ∧ p.1.2 ∈ Z₂

/-- Membership in `prodLayerZero Z₁ Z₂`. -/
@[simp]
theorem mem_prodLayerZero_iff {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    {Z₁ : Finset G₁.V} {Z₂ : Finset G₂.V} {p : (G₁.prod G₂).V} :
    p ∈ prodLayerZero Z₁ Z₂ ↔ p ∈ (G₁.prod G₂).piece ∅ ∧ p.1.1 ∈ Z₁ ∧ p.1.2 ∈ Z₂ := by
  classical simp [prodLayerZero]

/-- Cardinality of `prodLayerZero Z₁ Z₂` when `Z₁ ⊆ V_0(G₁)` and `Z₂ ⊆ V_0(G₂)`. -/
theorem card_prodLayerZero {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    (Z₁ : Finset G₁.V) (Z₂ : Finset G₂.V)
    (hZ₁ : Z₁ ⊆ G₁.toLayeredGraph.layerSet 0)
    (hZ₂ : Z₂ ⊆ G₂.toLayeredGraph.layerSet 0) :
    (prodLayerZero Z₁ Z₂).card = Z₁.card * Z₂.card := by
  classical
  let e : prodLayerZero Z₁ Z₂ ≃ Z₁ × Z₂ :=
    { toFun := fun p ↦
        ⟨⟨p.1.1.1, (mem_prodLayerZero_iff.mp p.2).2.1⟩,
          ⟨p.1.1.2, (mem_prodLayerZero_iff.mp p.2).2.2⟩⟩
      invFun := fun q ↦
        have hq₁ : G₁.idx q.1.1 = ∅ := mem_layerSet_toLayeredGraph_zero.mp (hZ₁ q.1.2)
        have hq₂ : G₂.idx q.2.1 = ∅ := mem_layerSet_toLayeredGraph_zero.mp (hZ₂ q.2.2)
        ⟨⟨(q.1.1, q.2.1), hq₁.trans hq₂.symm⟩,
          mem_prodLayerZero_iff.mpr ⟨mem_piece_prod_iff.mpr
            ⟨mem_piece_iff.mpr hq₁, mem_piece_iff.mpr hq₂⟩, q.1.2, q.2.2⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.card_coe (prodLayerZero Z₁ Z₂), Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

/-- Subset property `prodLayerZero Z₁ Z₂ ⊆ V_0(G₁ ⊗ G₂)`. -/
theorem prodLayerZero_subset {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    (Z₁ : Finset G₁.V) (Z₂ : Finset G₂.V) :
    prodLayerZero Z₁ Z₂ ⊆ (G₁.prod G₂).toLayeredGraph.layerSet 0 := by
  rw [layerSet_toLayeredGraph_zero]
  intro p hp
  exact (mem_prodLayerZero_iff.mp hp).1

/-- Nonemptiness of `prodLayerZero Z₁ Z₂` when `Z₁ ⊆ V_0(G₁)` and `Z₂ ⊆ V_0(G₂)` are nonempty. -/
theorem prodLayerZero_nonempty {h : ℕ} {G₁ G₂ : HypercubeGraph h}
    {Z₁ : Finset G₁.V} {Z₂ : Finset G₂.V}
    (hZ₁_ne : Z₁.Nonempty) (hZ₂_ne : Z₂.Nonempty)
    (hZ₁ : Z₁ ⊆ G₁.toLayeredGraph.layerSet 0)
    (hZ₂ : Z₂ ⊆ G₂.toLayeredGraph.layerSet 0) :
    (prodLayerZero Z₁ Z₂).Nonempty := by
  rw [← Finset.card_pos, card_prodLayerZero Z₁ Z₂ hZ₁ hZ₂]
  exact Nat.mul_pos hZ₁_ne.card_pos hZ₂_ne.card_pos

/-- **Lemma 5.12** (`main.tex:592–610`): for any `Z₁ ⊆ V_0(G₁)` and `Z₂ ⊆ V_0(G₂)`,
`β_i(Z₁ × Z₂) = β_i(Z₁) * β_i(Z₂)`. -/
theorem betaSingle_prod {h : ℕ} (G₁ G₂ : HypercubeGraph h) (i : Fin h)
    {Z₁ : Finset G₁.V} {Z₂ : Finset G₂.V}
    (hZ₁ : Z₁ ⊆ G₁.toLayeredGraph.layerSet 0)
    (hZ₂ : Z₂ ⊆ G₂.toLayeredGraph.layerSet 0) :
    (G₁.prod G₂).betaSingle i (prodLayerZero Z₁ Z₂) =
      G₁.betaSingle i Z₁ * G₂.betaSingle i Z₂ := by
  classical
  let im₁ := G₁.im Z₁ (G₁.piece {i})
  let im₂ := G₂.im Z₂ (G₂.piece {i})
  let imP := (G₁.prod G₂).im (prodLayerZero Z₁ Z₂) ((G₁.prod G₂).piece {i})
  let e : imP ≃ im₁ × im₂ :=
    { toFun := fun v ↦
        ⟨⟨v.1.1.1, by
            obtain ⟨hv_mem, x, hx_mem, hxv⟩ := DirectedGraph.mem_im_iff.mp v.2
            have hv_piece := mem_piece_prod_iff.mp hv_mem
            have hx_in := mem_prodLayerZero_iff.mp hx_mem
            have hx_idx : (G₁.prod G₂).idx x = ∅ := mem_piece_iff.mp hx_in.1
            have hv_idx : (G₁.prod G₂).idx v.1 = {i} := mem_piece_iff.mp hv_mem
            have hcomp := (reachable_prod_of_idx_single hx_idx hv_idx).mp hxv
            exact DirectedGraph.mem_im_iff.mpr ⟨hv_piece.1, x.1.1, hx_in.2.1, hcomp.1⟩⟩,
          ⟨v.1.1.2, by
            obtain ⟨hv_mem, x, hx_mem, hxv⟩ := DirectedGraph.mem_im_iff.mp v.2
            have hv_piece := mem_piece_prod_iff.mp hv_mem
            have hx_in := mem_prodLayerZero_iff.mp hx_mem
            have hx_idx : (G₁.prod G₂).idx x = ∅ := mem_piece_iff.mp hx_in.1
            have hv_idx : (G₁.prod G₂).idx v.1 = {i} := mem_piece_iff.mp hv_mem
            have hcomp := (reachable_prod_of_idx_single hx_idx hv_idx).mp hxv
            exact DirectedGraph.mem_im_iff.mpr ⟨hv_piece.2, x.1.2, hx_in.2.2, hcomp.2⟩⟩⟩
      invFun := fun q ↦
        ⟨⟨(q.1.1, q.2.1),
            (mem_piece_iff.mp (DirectedGraph.im_subset _ _ _ q.1.2)).trans
              (mem_piece_iff.mp (DirectedGraph.im_subset _ _ _ q.2.2)).symm⟩,
          by
            obtain ⟨hq₁_mem, x₁, hx₁_mem, hx₁⟩ := DirectedGraph.mem_im_iff.mp q.1.2
            obtain ⟨hq₂_mem, x₂, hx₂_mem, hx₂⟩ := DirectedGraph.mem_im_iff.mp q.2.2
            have hx₁_idx : G₁.idx x₁ = ∅ := mem_layerSet_toLayeredGraph_zero.mp (hZ₁ hx₁_mem)
            have hx₂_idx : G₂.idx x₂ = ∅ := mem_layerSet_toLayeredGraph_zero.mp (hZ₂ hx₂_mem)
            let x : (G₁.prod G₂).V := ⟨(x₁, x₂), hx₁_idx.trans hx₂_idx.symm⟩
            let v : (G₁.prod G₂).V := ⟨(q.1.1, q.2.1),
              (mem_piece_iff.mp hq₁_mem).trans (mem_piece_iff.mp hq₂_mem).symm⟩
            have hx_in : x ∈ prodLayerZero Z₁ Z₂ :=
              mem_prodLayerZero_iff.mpr ⟨mem_piece_prod_iff.mpr
                ⟨mem_piece_iff.mpr hx₁_idx, mem_piece_iff.mpr hx₂_idx⟩, hx₁_mem, hx₂_mem⟩
            have hv_piece : v ∈ (G₁.prod G₂).piece {i} := mem_piece_prod_iff.mpr ⟨hq₁_mem, hq₂_mem⟩
            have hxv : (G₁.prod G₂).Reachable x v :=
              (reachable_prod_of_idx_single (u := x) (v := v)
                (mem_piece_iff.mp (mem_prodLayerZero_iff.mp hx_in).1)
                (mem_piece_iff.mp hv_piece)).mpr ⟨hx₁, hx₂⟩
            exact DirectedGraph.mem_im_iff.mpr ⟨hv_piece, x, hx_in, hxv⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have himP_card : imP.card = im₁.card * im₂.card := by
    rw [← Fintype.card_coe imP, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe]
  simp only [betaSingle, beta]
  rw [himP_card, card_prodLayerZero Z₁ Z₂ hZ₁ hZ₂]
  push_cast
  ring

end HypercubeGraph

end Papers.arxiv_1309_2191
