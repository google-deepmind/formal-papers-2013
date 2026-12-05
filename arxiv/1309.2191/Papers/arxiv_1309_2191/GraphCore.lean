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

public import Papers.arxiv_1309_2191.PlunneckeGeneral
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Fintype.EquivFin

/-!
# Hypercube Graphs and Square Commutativity (Definitions 5.1 and 5.6)

This module formalizes `Q_h`-indexed hypercube graphs (Definition 5.1), piece decompositions `U_I`,
induced layered graphs `toLayeredGraph`, square commutativity (`IsSquareCommutative`, Definition
5.6), and the proof that every square commutative hypercube graph is Plünnecke commutative
(`main.tex:503–504`).

## Main declarations

* `Papers.«arxiv-1309.2191».HypercubeGraph`: finite `Q_h`-indexed hypercube directed graph
  (Definition 5.1).
* `Papers.«arxiv-1309.2191».HypercubeGraph.piece`: the vertex piece `U_I` indexed by
  `I : Finset (Fin h)`.
* `Papers.«arxiv-1309.2191».HypercubeGraph.toLayeredGraph`: `(h + 1)`-layer directed graph
  induced by cardinality of hypercube indices.
* `Papers.«arxiv-1309.2191».HypercubeGraph.IsSquareCommutative`: upward and downward square
  commutativity on `Q_h`-hypercube graphs (Definition 5.6).
* `Papers.«arxiv-1309.2191».HypercubeGraph.IsSquareCommutative.isCommutative`: every square
  commutative hypercube graph is Plünnecke commutative as a layered graph (`main.tex:503–504`).

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Sections 5.1–5.2:
  Definition 5.1 (`main.tex:437–445`) and Definition 5.6 (`main.tex:495–504`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1309_2191

/-! ### Hypercube graphs and induced layered graphs -/

/-- A finite directed hypercube graph indexed by `Q_h = 𝒫(Fin h)` (Definition 5.1,
`main.tex:437–445`). Each vertex `v` belongs to a unique piece `U_I` given by
`idx v : Finset (Fin h)`, and every edge `u → v` steps from `I` to `I ∪ {i}` for some `i ∉ I`. -/
structure HypercubeGraph (h : ℕ) extends DirectedGraph where
  /-- The subset index `I ∈ Q_h` of each vertex. -/
  idx : V → Finset (Fin h)
  /-- Every edge steps from `U_I` to `U_{I ∪ {i}}` with `i ∉ I`. -/
  adj_idx : ∀ {u v : V}, digraph.Adj u v → ∃ i : Fin h, i ∉ idx u ∧ idx v = insert i (idx u)

namespace HypercubeGraph

/-- The hypercube index-set relation `I → I'` (`I' = I ∪ {i}` with `i ∉ I`). -/
def CubeEdge {h : ℕ} (I I' : Finset (Fin h)) : Prop :=
  ∃ i : Fin h, i ∉ I ∧ I' = insert i I

/-- The piece `U_I` of vertices in `G` indexed by `I ∈ Q_h`. -/
noncomputable def piece {h : ℕ} (G : HypercubeGraph h) (I : Finset (Fin h)) : Finset G.V := by
  classical exact Finset.univ.filter fun v ↦ G.idx v = I

/-- Definitional unfolding of `HypercubeGraph.piece`. -/
theorem piece_def {h : ℕ} (G : HypercubeGraph h) (I : Finset (Fin h)) :
    G.piece I = by classical exact Finset.univ.filter fun v ↦ G.idx v = I :=
  rfl

/-- Membership characterization for `HypercubeGraph.piece`. -/
@[simp]
theorem mem_piece_iff {h : ℕ} {G : HypercubeGraph h} {I : Finset (Fin h)} {v : G.V} :
    v ∈ G.piece I ↔ G.idx v = I := by
  classical simp [piece]

/-- Distinct index sets give disjoint pieces. -/
theorem disjoint_piece {h : ℕ} (G : HypercubeGraph h) {I₁ I₂ : Finset (Fin h)} (hne : I₁ ≠ I₂) :
    Disjoint (G.piece I₁) (G.piece I₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((mem_piece_iff.mp hv₁).symm.trans (mem_piece_iff.mp hv₂))

/-- Along any directed path in `G`, the hypercube index set grows monotonically:
`G.idx u ⊆ G.idx v`. -/
theorem idx_subset_of_reachable {h : ℕ} {G : HypercubeGraph h} {u v : G.V}
    (huv : G.Reachable u v) : G.idx u ⊆ G.idx v := by
  induction huv with
  | refl => exact Subset.rfl
  | @tail _ c _ hbc ih =>
    obtain ⟨i, _, hi⟩ := G.adj_idx hbc
    exact ih.trans (by rw [hi]; exact Finset.subset_insert i _)

/-- The `(h + 1)`-layer directed graph induced by a `Q_h`-hypercube graph
(`V_i = ⨄_{|I| = i} U_I`). -/
def toLayeredGraph {h : ℕ} (G : HypercubeGraph h) : LayeredGraph h where
  toDirectedGraph := G.toDirectedGraph
  layer v := ⟨(G.idx v).card, Nat.lt_succ_of_le
    ((Finset.card_le_univ (G.idx v)).trans_eq (Fintype.card_fin h))⟩
  adj_layer {u v} huv := by
    obtain ⟨i, hi_not, hi_eq⟩ := G.adj_idx huv
    dsimp only
    rw [hi_eq, Finset.card_insert_of_notMem hi_not]

/-- Layer index of a vertex in `G.toLayeredGraph`. -/
@[simp]
theorem toLayeredGraph_layer_val {h : ℕ} (G : HypercubeGraph h) (v : G.V) :
    (G.toLayeredGraph.layer v).val = (G.idx v).card :=
  rfl

/-- `G.toLayeredGraph.layer` equals `⟨(G.idx v).card, _⟩`. -/
theorem toLayeredGraph_layer_eq_iff {h : ℕ} (G : HypercubeGraph h) {u v : G.V} :
    G.toLayeredGraph.layer u = G.toLayeredGraph.layer v ↔ (G.idx u).card = (G.idx v).card := by
  simp [Fin.ext_iff]

/-- Cardinality of `G.idx v` when `v` lies in layer `i` of `G.toLayeredGraph`. -/
theorem card_idx_eq_of_mem_layerSet {h : ℕ} {G : HypercubeGraph h}
    {i : Fin (h + 1)} {v : G.V} (hv : v ∈ G.toLayeredGraph.layerSet i) :
    (G.idx v).card = i.val := by
  have hmem : G.toLayeredGraph.layer v = i := LayeredGraph.mem_layerSet_iff.mp hv
  exact (G.toLayeredGraph_layer_val v).symm.trans (congrArg Fin.val hmem)

/-- Membership characterization for layer `0` of `G.toLayeredGraph`. -/
theorem mem_layerSet_toLayeredGraph_zero {h : ℕ} {G : HypercubeGraph h} {v : G.V} :
    v ∈ G.toLayeredGraph.layerSet (0 : Fin (h + 1)) ↔ G.idx v = ∅ := by
  exact (LayeredGraph.mem_layerSet_iff (G := G.toLayeredGraph) (i := 0) (v := v)).trans
    (by simp [toLayeredGraph, Fin.ext_iff])

/-- Layer `0` of `G.toLayeredGraph` is `U_∅`. -/
@[simp]
theorem layerSet_toLayeredGraph_zero {h : ℕ} (G : HypercubeGraph h) :
    G.toLayeredGraph.layerSet 0 = G.piece ∅ := by
  ext v
  exact mem_layerSet_toLayeredGraph_zero.trans mem_piece_iff.symm

/-- Membership characterization for top layer `h` of `G.toLayeredGraph`. -/
theorem mem_layerSet_toLayeredGraph_top {h : ℕ} {G : HypercubeGraph h} {v : G.V} :
    v ∈ G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩ ↔ G.idx v = Finset.univ := by
  refine (LayeredGraph.mem_layerSet_iff (G := G.toLayeredGraph)
    (i := ⟨h, Nat.lt_succ_self h⟩) (v := v)).trans ?_
  simp only [toLayeredGraph, Fin.ext_iff]
  constructor
  · intro hcard
    exact Finset.eq_univ_of_card (G.idx v) (by simpa [Fintype.card_fin] using hcard)
  · intro huniv
    simp [huniv]

/-- Top layer `h` of `G.toLayeredGraph` is `U_{Finset.univ}`. -/
@[simp]
theorem layerSet_toLayeredGraph_top {h : ℕ} (G : HypercubeGraph h) :
    G.toLayeredGraph.layerSet ⟨h, Nat.lt_succ_self h⟩ = G.piece Finset.univ := by
  ext v
  exact mem_layerSet_toLayeredGraph_top.trans mem_piece_iff.symm

/-- Layer `i` of `G.toLayeredGraph` is the disjoint union of `G.piece I` over `I` with
`|I| = i`. -/
theorem layerSet_toLayeredGraph_eq_biUnion {h : ℕ} (G : HypercubeGraph h) [DecidableEq G.V]
    (i : Fin (h + 1)) :
    G.toLayeredGraph.layerSet i =
      ((Finset.univ : Finset (Fin h)).powerset.filter fun I ↦ I.card = i.val).biUnion G.piece := by
  ext v
  rw [LayeredGraph.mem_layerSet_iff]
  dsimp [toLayeredGraph]
  rw [Fin.ext_iff]
  constructor
  · intro hcard
    exact Finset.mem_biUnion.mpr ⟨G.idx v,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcard⟩,
      mem_piece_iff.mpr rfl⟩
  · intro hv
    obtain ⟨I, hI, hvI⟩ := Finset.mem_biUnion.mp hv
    simp [mem_piece_iff.mp hvI, (Finset.mem_filter.mp hI).2]

/-- Every vertex in `G.toLayeredGraph.layerSet 1` lies in `G.piece {i}` for a unique `i : Fin h`. -/
theorem layerSet_toLayeredGraph_one_eq_biUnion {h : ℕ} (hh : 1 ≤ h) (G : HypercubeGraph h)
    [DecidableEq G.V] :
    G.toLayeredGraph.layerSet ⟨1, Nat.succ_le_succ hh⟩ =
      (Finset.univ : Finset (Fin h)).biUnion fun i ↦ G.piece {i} := by
  ext v
  rw [LayeredGraph.mem_layerSet_iff]
  dsimp [toLayeredGraph]
  rw [Fin.ext_iff]
  constructor
  · intro hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_piece_iff.mpr hi⟩
  · intro hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    simp [mem_piece_iff.mp hvi]

/-! ### Square commutativity -/

/-- The complementary index set `I'_c := I ∪ (I'' \ I')` when `I → I' → I''`. -/
def cubeComplement {h : ℕ} (I I' I'' : Finset (Fin h)) : Finset (Fin h) :=
  I ∪ (I'' \ I')

/-- Basic properties of `cubeComplement` along a two-step hypercube edge `I → I' → I''`. -/
theorem cubeComplement_spec {h : ℕ} {I I' I'' : Finset (Fin h)}
    (h1 : CubeEdge I I') (h2 : CubeEdge I' I'') :
    CubeEdge I (cubeComplement I I' I'') ∧
      CubeEdge (cubeComplement I I' I'') I'' ∧
      cubeComplement I I' I'' ≠ I' := by
  obtain ⟨i₁, hi₁_not, rfl⟩ := h1
  obtain ⟨i₂, hi₂_not, rfl⟩ := h2
  have hne : i₂ ≠ i₁ := fun heq ↦ hi₂_not (by simp [heq])
  have hi₂_notI : i₂ ∉ I := fun hmem ↦ hi₂_not (Finset.mem_insert_of_mem hmem)
  have hcomp_eq : cubeComplement I (insert i₁ I) (insert i₂ (insert i₁ I)) = insert i₂ I := by
    rw [cubeComplement, Finset.insert_sdiff_of_notMem _ hi₂_not, Finset.sdiff_self]
    simp
  rw [hcomp_eq]
  refine ⟨⟨i₂, hi₂_notI, rfl⟩, ⟨i₁, ?_, ?_⟩, ?_⟩
  · simp [hne.symm, hi₁_not]
  · exact Finset.insert_comm i₂ i₁ I
  · intro heq
    have : i₂ ∈ insert i₁ I := by rw [← heq]; exact Finset.mem_insert_self _ _
    exact hi₂_not this

/-- Explicit formula for `cubeComplement` when `I' = insert i₁ I` and `I'' = insert i₂ I'`. -/
@[simp]
theorem cubeComplement_insert {h : ℕ} (I : Finset (Fin h)) {i₁ i₂ : Fin h}
    (hi₂ : i₂ ∉ insert i₁ I) :
    cubeComplement I (insert i₁ I) (insert i₂ (insert i₁ I)) = insert i₂ I := by
  rw [cubeComplement, Finset.insert_sdiff_of_notMem _ hi₂, Finset.sdiff_self]
  simp

/-- Upward and downward **square commutativity** for `Q_h`-hypercube graphs
(Definition 5.6, `main.tex:495–502`). -/
def IsSquareCommutative {h : ℕ} (G : HypercubeGraph h) : Prop :=
  (∀ ⦃I I' I'' : Finset (Fin h)⦄, CubeEdge I I' → CubeEdge I' I'' →
    ∀ ⦃v v' : G.V⦄, v ∈ G.piece I → v' ∈ G.piece I' → G.adj v v' →
    ∀ (n : ℕ) (v'' : Fin n → G.V), Function.Injective v'' →
      (∀ k, v'' k ∈ G.piece I'') → (∀ k, G.adj v' (v'' k)) →
      ∃ w : Fin n → G.V, Function.Injective w ∧
        (∀ k, w k ∈ G.piece (cubeComplement I I' I'')) ∧
        (∀ k, G.adj v (w k) ∧ G.adj (w k) (v'' k))) ∧
  (∀ ⦃I I' I'' : Finset (Fin h)⦄, CubeEdge I I' → CubeEdge I' I'' →
    ∀ (n : ℕ) (v : Fin n → G.V), Function.Injective v →
    ∀ ⦃v' v'' : G.V⦄, v' ∈ G.piece I' → v'' ∈ G.piece I'' →
      (∀ k, v k ∈ G.piece I) → (∀ k, G.adj (v k) v') → G.adj v' v'' →
      ∃ w : Fin n → G.V, Function.Injective w ∧
        (∀ k, w k ∈ G.piece (cubeComplement I I' I'')) ∧
        (∀ k, G.adj (v k) (w k) ∧ G.adj (w k) v''))

/-- Definitional unfolding of `HypercubeGraph.IsSquareCommutative`. -/
theorem isSquareCommutative_def {h : ℕ} (G : HypercubeGraph h) :
    G.IsSquareCommutative =
      ((∀ ⦃I I' I'' : Finset (Fin h)⦄, CubeEdge I I' → CubeEdge I' I'' →
        ∀ ⦃v v' : G.V⦄, v ∈ G.piece I → v' ∈ G.piece I' → G.adj v v' →
        ∀ (n : ℕ) (v'' : Fin n → G.V), Function.Injective v'' →
          (∀ k, v'' k ∈ G.piece I'') → (∀ k, G.adj v' (v'' k)) →
          ∃ w : Fin n → G.V, Function.Injective w ∧
            (∀ k, w k ∈ G.piece (cubeComplement I I' I'')) ∧
            (∀ k, G.adj v (w k) ∧ G.adj (w k) (v'' k))) ∧
      (∀ ⦃I I' I'' : Finset (Fin h)⦄, CubeEdge I I' → CubeEdge I' I'' →
        ∀ (n : ℕ) (v : Fin n → G.V), Function.Injective v →
        ∀ ⦃v' v'' : G.V⦄, v' ∈ G.piece I' → v'' ∈ G.piece I'' →
          (∀ k, v k ∈ G.piece I) → (∀ k, G.adj (v k) v') → G.adj v' v'' →
          ∃ w : Fin n → G.V, Function.Injective w ∧
            (∀ k, w k ∈ G.piece (cubeComplement I I' I'')) ∧
            (∀ k, G.adj (v k) (w k) ∧ G.adj (w k) v''))) :=
  rfl

/-- Every square commutative `Q_h`-hypercube graph is Plünnecke commutative as a layered graph
(`main.tex:503–504`). -/
theorem IsSquareCommutative.isCommutative {h : ℕ} {G : HypercubeGraph h}
    (hsq : G.IsSquareCommutative) : G.toLayeredGraph.IsCommutative := by
  classical
  intro i hi
  refine ⟨?_, ?_⟩
  · -- Downward diamond condition for `G.toLayeredGraph.layerRel`
    rintro v' v'' hv'v'' n v hinj hvv'
    have hI'I'' : CubeEdge (G.idx v'.1) (G.idx v''.1) := G.adj_idx hv'v''
    obtain ⟨j, hj_not, hj_eq⟩ := hI'I''
    have hfiber : ∀ I : Finset (Fin h),
        ∃ w : {k : Fin n // G.idx (v k).1 = I} → G.V,
          Function.Injective w ∧
          (∀ x, w x ∈ G.piece (cubeComplement I (G.idx v'.1) (G.idx v''.1))) ∧
          (∀ x, G.adj (v x.1).1 (w x) ∧ G.adj (w x) v''.1) := by
      intro I
      let S := {k : Fin n // G.idx (v k).1 = I}
      by_cases hS_ne : Nonempty S
      · obtain ⟨k₀⟩ := hS_ne
        have hI_I' : CubeEdge I (G.idx v'.1) := k₀.2 ▸ G.adj_idx (hvv' k₀.1)
        let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
        obtain ⟨w₀, hw₀_inj, hw₀_mem, hw₀_adj⟩ :=
          hsq.2 hI_I' ⟨j, hj_not, hj_eq⟩ (Fintype.card S) (fun t ↦ (v (e.symm t).1).1)
            (fun a b hab ↦ e.symm.injective (Subtype.ext (hinj (Subtype.ext hab))))
            (mem_piece_iff.mpr rfl) (mem_piece_iff.mpr rfl)
            (fun t ↦ mem_piece_iff.mpr (e.symm t).2)
            (fun t ↦ hvv' (e.symm t).1) hv'v''
        refine ⟨fun x ↦ w₀ (e x), fun a b hab ↦ e.injective (hw₀_inj hab),
          fun x ↦ hw₀_mem (e x), fun x ↦ by simpa using hw₀_adj (e x)⟩
      · refine ⟨fun x ↦ absurd ⟨x⟩ hS_ne, fun x ↦ absurd ⟨x⟩ hS_ne,
          fun x ↦ absurd ⟨x⟩ hS_ne, fun x ↦ absurd ⟨x⟩ hS_ne⟩
    choose wf hwf_inj hwf_mem hwf_adj using hfiber
    let b_val : Fin n → G.V := fun k ↦ wf (G.idx (v k).1) ⟨k, rfl⟩
    have hb_layer : ∀ k, b_val k ∈ G.toLayeredGraph.layerSet ⟨i + 1, Nat.lt_succ_of_lt hi⟩ := by
      intro k
      have hb_adj := (hwf_adj (G.idx (v k).1) ⟨k, rfl⟩).1
      have hl_v : (G.idx (v k).1).card = i :=
        congrArg Fin.val (LayeredGraph.mem_layerSet_iff.mp (v k).2)
      have hl_step : (G.idx (v k).1).card + 1 = (G.idx (b_val k)).card :=
        G.toLayeredGraph.adj_layer hb_adj
      exact LayeredGraph.mem_layerSet_iff.mpr (Fin.ext (by
        change (G.idx (b_val k)).card = i + 1; omega))
    refine ⟨fun k ↦ ⟨b_val k, hb_layer k⟩, ?_,
      fun k ↦ (hwf_adj (G.idx (v k).1) ⟨k, rfl⟩).1,
      fun k ↦ (hwf_adj (G.idx (v k).1) ⟨k, rfl⟩).2⟩
    intro k₁ k₂ heq
    have heq_val : b_val k₁ = b_val k₂ := congrArg Subtype.val heq
    by_cases hidx_eq : G.idx (v k₁).1 = G.idx (v k₂).1
    · have h_subst : ∀ {I₁ I₂ : Finset (Fin h)} (hI : I₁ = I₂) (x : Fin n)
          (hx₁ : G.idx (v x).1 = I₁) (hx₂ : G.idx (v x).1 = I₂),
          wf I₁ ⟨x, hx₁⟩ = wf I₂ ⟨x, hx₂⟩ := by
        rintro I₁ _ rfl x hx₁ hx₂; rfl
      have h2 : wf (G.idx (v k₂).1) ⟨k₂, rfl⟩ = wf (G.idx (v k₁).1) ⟨k₂, hidx_eq.symm⟩ :=
        h_subst hidx_eq.symm k₂ rfl hidx_eq.symm
      change wf (G.idx (v k₁).1) ⟨k₁, rfl⟩ = wf (G.idx (v k₂).1) ⟨k₂, rfl⟩ at heq_val
      rw [h2] at heq_val
      exact congrArg Subtype.val (hwf_inj _ heq_val)
    · exfalso
      have hm₁ : G.idx (wf (G.idx (v k₁).1) ⟨k₁, rfl⟩) =
          cubeComplement (G.idx (v k₁).1) (G.idx v'.1) (G.idx v''.1) :=
        mem_piece_iff.mp (hwf_mem (G.idx (v k₁).1) ⟨k₁, rfl⟩)
      have hm₂ : G.idx (wf (G.idx (v k₂).1) ⟨k₂, rfl⟩) =
          cubeComplement (G.idx (v k₂).1) (G.idx v'.1) (G.idx v''.1) :=
        mem_piece_iff.mp (hwf_mem (G.idx (v k₂).1) ⟨k₂, rfl⟩)
      change wf (G.idx (v k₁).1) ⟨k₁, rfl⟩ = wf (G.idx (v k₂).1) ⟨k₂, rfl⟩ at heq_val
      have hcomp_eq : cubeComplement (G.idx (v k₁).1) (G.idx v'.1) (G.idx v''.1) =
          cubeComplement (G.idx (v k₂).1) (G.idx v'.1) (G.idx v''.1) := by
        rw [← hm₁, ← hm₂, heq_val]
      have hsdiff : G.idx v''.1 \ G.idx v'.1 = {j} := by
        rw [hj_eq, Finset.insert_sdiff_of_notMem _ hj_not, Finset.sdiff_self]
        simp
      rw [cubeComplement, cubeComplement, hsdiff, Finset.union_singleton,
        Finset.union_singleton] at hcomp_eq
      obtain ⟨i₁, hi₁_not, hi₁_eq⟩ := G.adj_idx (hvv' k₁)
      obtain ⟨i₂, hi₂_not, hi₂_eq⟩ := G.adj_idx (hvv' k₂)
      have hj_not₁ : j ∉ G.idx (v k₁).1 := fun hmem ↦
        hj_not (by rw [hi₁_eq]; exact Finset.mem_insert_of_mem hmem)
      have hj_not₂ : j ∉ G.idx (v k₂).1 := fun hmem ↦
        hj_not (by rw [hi₂_eq]; exact Finset.mem_insert_of_mem hmem)
      have hidx_same : G.idx (v k₁).1 = G.idx (v k₂).1 := by
        ext a
        by_cases ha : a = j
        · subst ha; simp [hj_not₁, hj_not₂]
        · have := congrArg (a ∈ ·) hcomp_eq
          simpa [ha] using this
      exact hidx_eq hidx_same
  · -- Upward diamond condition for `G.toLayeredGraph.layerRel`
    rintro v' v hvv' n v'' hinj hv'v''
    have hII' : CubeEdge (G.idx v.1) (G.idx v'.1) := G.adj_idx hvv'
    obtain ⟨i₁, hi₁_not, hi₁_eq⟩ := hII'
    have hfiber : ∀ I'' : Finset (Fin h),
        ∃ w : {k : Fin n // G.idx (v'' k).1 = I''} → G.V,
          Function.Injective w ∧
          (∀ x, w x ∈ G.piece (cubeComplement (G.idx v.1) (G.idx v'.1) I'')) ∧
          (∀ x, G.adj v.1 (w x) ∧ G.adj (w x) (v'' x.1).1) := by
      intro I''
      let S := {k : Fin n // G.idx (v'' k).1 = I''}
      by_cases hS_ne : Nonempty S
      · obtain ⟨k₀⟩ := hS_ne
        have hI'I'' : CubeEdge (G.idx v'.1) I'' := k₀.2 ▸ G.adj_idx (hv'v'' k₀.1)
        let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
        obtain ⟨w₀, hw₀_inj, hw₀_mem, hw₀_adj⟩ :=
          hsq.1 ⟨i₁, hi₁_not, hi₁_eq⟩ hI'I'' (mem_piece_iff.mpr rfl) (mem_piece_iff.mpr rfl) hvv'
            (Fintype.card S) (fun t ↦ (v'' (e.symm t).1).1)
            (fun a b hab ↦ e.symm.injective (Subtype.ext (hinj (Subtype.ext hab))))
            (fun t ↦ mem_piece_iff.mpr (e.symm t).2)
            (fun t ↦ hv'v'' (e.symm t).1)
        refine ⟨fun x ↦ w₀ (e x), fun a b hab ↦ e.injective (hw₀_inj hab),
          fun x ↦ hw₀_mem (e x), fun x ↦ by simpa using hw₀_adj (e x)⟩
      · refine ⟨fun x ↦ absurd ⟨x⟩ hS_ne, fun x ↦ absurd ⟨x⟩ hS_ne,
          fun x ↦ absurd ⟨x⟩ hS_ne, fun x ↦ absurd ⟨x⟩ hS_ne⟩
    choose wf hwf_inj hwf_mem hwf_adj using hfiber
    let b_val : Fin n → G.V := fun k ↦ wf (G.idx (v'' k).1) ⟨k, rfl⟩
    have hb_layer : ∀ k, b_val k ∈ G.toLayeredGraph.layerSet ⟨i + 1, Nat.lt_succ_of_lt hi⟩ := by
      intro k
      have hb_adj := (hwf_adj (G.idx (v'' k).1) ⟨k, rfl⟩).1
      have hl_v : (G.idx v.1).card = i :=
        congrArg Fin.val (LayeredGraph.mem_layerSet_iff.mp v.2)
      have hl_step : (G.idx v.1).card + 1 = (G.idx (b_val k)).card :=
        G.toLayeredGraph.adj_layer hb_adj
      exact LayeredGraph.mem_layerSet_iff.mpr (Fin.ext (by
        change (G.idx (b_val k)).card = i + 1; omega))
    refine ⟨fun k ↦ ⟨b_val k, hb_layer k⟩, ?_,
      fun k ↦ (hwf_adj (G.idx (v'' k).1) ⟨k, rfl⟩).2,
      fun k ↦ (hwf_adj (G.idx (v'' k).1) ⟨k, rfl⟩).1⟩
    intro k₁ k₂ heq
    have heq_val : b_val k₁ = b_val k₂ := congrArg Subtype.val heq
    by_cases hidx_eq : G.idx (v'' k₁).1 = G.idx (v'' k₂).1
    · have h_subst : ∀ {I₁ I₂ : Finset (Fin h)} (hI : I₁ = I₂) (x : Fin n)
          (hx₁ : G.idx (v'' x).1 = I₁) (hx₂ : G.idx (v'' x).1 = I₂),
          wf I₁ ⟨x, hx₁⟩ = wf I₂ ⟨x, hx₂⟩ := by
        rintro I₁ _ rfl x hx₁ hx₂; rfl
      have h2 : wf (G.idx (v'' k₂).1) ⟨k₂, rfl⟩ = wf (G.idx (v'' k₁).1) ⟨k₂, hidx_eq.symm⟩ :=
        h_subst hidx_eq.symm k₂ rfl hidx_eq.symm
      change wf (G.idx (v'' k₁).1) ⟨k₁, rfl⟩ = wf (G.idx (v'' k₂).1) ⟨k₂, rfl⟩ at heq_val
      rw [h2] at heq_val
      exact congrArg Subtype.val (hwf_inj _ heq_val)
    · exfalso
      have hm₁ : G.idx (wf (G.idx (v'' k₁).1) ⟨k₁, rfl⟩) =
          cubeComplement (G.idx v.1) (G.idx v'.1) (G.idx (v'' k₁).1) :=
        mem_piece_iff.mp (hwf_mem (G.idx (v'' k₁).1) ⟨k₁, rfl⟩)
      have hm₂ : G.idx (wf (G.idx (v'' k₂).1) ⟨k₂, rfl⟩) =
          cubeComplement (G.idx v.1) (G.idx v'.1) (G.idx (v'' k₂).1) :=
        mem_piece_iff.mp (hwf_mem (G.idx (v'' k₂).1) ⟨k₂, rfl⟩)
      change wf (G.idx (v'' k₁).1) ⟨k₁, rfl⟩ = wf (G.idx (v'' k₂).1) ⟨k₂, rfl⟩ at heq_val
      have hcomp_eq : cubeComplement (G.idx v.1) (G.idx v'.1) (G.idx (v'' k₁).1) =
          cubeComplement (G.idx v.1) (G.idx v'.1) (G.idx (v'' k₂).1) := by
        rw [← hm₁, ← hm₂, heq_val]
      obtain ⟨j₁, hj₁_not, hj₁_eq⟩ := G.adj_idx (hv'v'' k₁)
      obtain ⟨j₂, hj₂_not, hj₂_eq⟩ := G.adj_idx (hv'v'' k₂)
      have hsdiff₁ : G.idx (v'' k₁).1 \ G.idx v'.1 = {j₁} := by
        rw [hj₁_eq, Finset.insert_sdiff_of_notMem _ hj₁_not, Finset.sdiff_self]
        simp
      have hsdiff₂ : G.idx (v'' k₂).1 \ G.idx v'.1 = {j₂} := by
        rw [hj₂_eq, Finset.insert_sdiff_of_notMem _ hj₂_not, Finset.sdiff_self]
        simp
      rw [cubeComplement, cubeComplement, hsdiff₁, hsdiff₂, Finset.union_singleton,
        Finset.union_singleton] at hcomp_eq
      have hj₁_notI : j₁ ∉ G.idx v.1 := fun hmem ↦
        hj₁_not (by rw [hi₁_eq]; exact Finset.mem_insert_of_mem hmem)
      have hj_eq : j₁ = j₂ := by
        have hmem : j₁ ∈ insert j₂ (G.idx v.1) := by
          rw [← hcomp_eq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hbad
        · rfl
        · exact absurd hbad hj₁_notI
      exact hidx_eq (by rw [hj₁_eq, hj₂_eq, hj_eq])

end HypercubeGraph

end Papers.arxiv_1309_2191
