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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Positivity

/-!
# Finite Directed Graphs, Channels, Layered Graphs, and Magnification Ratios

This module defines the graph-theoretic carriers and magnification ratios used in Section 5 of
`main.tex` (`arXiv:1309.2191v3`), built on Mathlib's `Digraph`:

* `Papers.«arxiv-1309.2191».DirectedGraph`: finite directed graph bundling a vertex type `V`
  with `[Fintype V]` and `digraph : Digraph V`, together with path reachability `Reachable`,
  reachability images `im`, and path-induced channels `channel` (Definition 5.3).
* `Papers.«arxiv-1309.2191».HasForwardDiamonds`,
  `Papers.«arxiv-1309.2191».IsPlunneckeCommutative`: Plünnecke commutativity for pairs of
  consecutive bipartite layer relations, together with finite out-neighborhoods `outNeighbors`
  and forward images `forwardImage`.
* `Papers.«arxiv-1309.2191».LayeredGraph`: finite `(h + 1)`-layer directed graph with layers
  `0, ..., h`, Plünnecke commutativity `LayeredGraph.IsCommutative`, and `i`-th magnification
  ratios `μ_i(G) := min_{∅ ≠ Z ⊆ V_0} |im_G(Z, V_i)| / |Z|` (`LayeredGraph.magRatio`).

## Main declarations

* `Papers.«arxiv-1309.2191».DirectedGraph`,
  `Papers.«arxiv-1309.2191».DirectedGraph.Reachable`,
  `Papers.«arxiv-1309.2191».DirectedGraph.im`,
  `Papers.«arxiv-1309.2191».DirectedGraph.channelVerts`,
  `Papers.«arxiv-1309.2191».DirectedGraph.channel`
* `Papers.«arxiv-1309.2191».HasForwardDiamonds`,
  `Papers.«arxiv-1309.2191».IsPlunneckeCommutative`,
  `Papers.«arxiv-1309.2191».outNeighbors`,
  `Papers.«arxiv-1309.2191».forwardImage`
* `Papers.«arxiv-1309.2191».LayeredGraph`,
  `Papers.«arxiv-1309.2191».LayeredGraph.layerSet`,
  `Papers.«arxiv-1309.2191».LayeredGraph.IsCommutative`,
  `Papers.«arxiv-1309.2191».LayeredGraph.magRatio`,
  `Papers.«arxiv-1309.2191».LayeredGraph.exists_achieving_magRatio`

## Source correspondence

* `main.tex` (`arXiv:1309.2191v3`), Sections 5.1 & 5.3:
  Definition 5.3 (channels of directed graphs, `main.tex:461–463`), reachability images
  (`main.tex:547`), and `i`-th magnification ratios `μ_i` (`main.tex:549–553`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1309_2191

/-! ### Finite directed graphs, reachability images, and channels -/

/-- A finite directed graph on vertex type `V` with underlying `Digraph V`. -/
structure DirectedGraph where
  /-- The vertex type. -/
  V : Type*
  /-- Finiteness instance for the vertex type `V`. -/
  [fintypeV : Fintype V]
  /-- The underlying directed graph on `V`. -/
  digraph : Digraph V

/-- Typeclass instance exposing `DirectedGraph.fintypeV`. -/
instance DirectedGraph.instFintypeV (G : DirectedGraph) : Fintype G.V :=
  G.fintypeV

namespace DirectedGraph

/-- Directed adjacency in `G`, delegating to `G.digraph.Adj`. -/
abbrev adj (G : DirectedGraph) (u v : G.V) : Prop :=
  G.digraph.Adj u v

/-- Reachability by a finite directed path in `G`. -/
def Reachable (G : DirectedGraph) (u v : G.V) : Prop :=
  Relation.ReflTransGen G.adj u v

/-- Definitional unfolding of `DirectedGraph.Reachable`. -/
theorem reachable_def (G : DirectedGraph) (u v : G.V) :
    G.Reachable u v = Relation.ReflTransGen G.adj u v :=
  rfl

/-- Reflexivity of `DirectedGraph.Reachable`. -/
@[simp]
theorem reachable_refl (G : DirectedGraph) (u : G.V) : G.Reachable u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of `DirectedGraph.Reachable`. -/
theorem reachable_trans {G : DirectedGraph} {u v w : G.V}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) : G.Reachable u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Single-edge reachability. -/
theorem reachable_single {G : DirectedGraph} {u v : G.V} (huv : G.adj u v) :
    G.Reachable u v :=
  Relation.ReflTransGen.single huv

/-- The image `im_G(X, Y)` consisting of vertices in `Y` reachable from `X` in `G`. -/
noncomputable def im (G : DirectedGraph) (X Y : Finset G.V) : Finset G.V := by
  classical exact Y.filter fun y ↦ ∃ x ∈ X, G.Reachable x y

/-- Definitional unfolding of `DirectedGraph.im`. -/
theorem im_def (G : DirectedGraph) (X Y : Finset G.V) :
    G.im X Y = by classical exact Y.filter fun y ↦ ∃ x ∈ X, G.Reachable x y :=
  rfl

/-- Membership characterization for `DirectedGraph.im`. -/
@[simp]
theorem mem_im_iff {G : DirectedGraph} {X Y : Finset G.V} {y : G.V} :
    y ∈ G.im X Y ↔ y ∈ Y ∧ ∃ x ∈ X, G.Reachable x y := by
  classical simp [im]

/-- Every element of `im G X Y` belongs to `Y`. -/
theorem im_subset (G : DirectedGraph) (X Y : Finset G.V) : G.im X Y ⊆ Y := by
  intro y hy
  exact (mem_im_iff.mp hy).1

/-- Monotonicity of `im G X Y` in `X`. -/
theorem im_mono_left (G : DirectedGraph) {X₁ X₂ Y : Finset G.V} (hX : X₁ ⊆ X₂) :
    G.im X₁ Y ⊆ G.im X₂ Y := by
  intro y hy
  obtain ⟨hyY, x, hx, hxy⟩ := mem_im_iff.mp hy
  exact mem_im_iff.mpr ⟨hyY, x, hX hx, hxy⟩

/-- Monotonicity of `im G X Y` in `Y`. -/
theorem im_mono_right (G : DirectedGraph) {X Y₁ Y₂ : Finset G.V} (hY : Y₁ ⊆ Y₂) :
    G.im X Y₁ ⊆ G.im X Y₂ := by
  intro y hy
  obtain ⟨hyY, x, hx, hxy⟩ := mem_im_iff.mp hy
  exact mem_im_iff.mpr ⟨hY hyY, x, hx, hxy⟩

/-- The image of the empty set is empty. -/
@[simp]
theorem im_empty_left (G : DirectedGraph) (Y : Finset G.V) : G.im ∅ Y = ∅ := by
  ext y
  simp

/-- The image into the empty set is empty. -/
@[simp]
theorem im_empty_right (G : DirectedGraph) (X : Finset G.V) : G.im X ∅ = ∅ := by
  ext y
  simp

/-- Union distributivity on the left for `im`. -/
theorem im_union_left (G : DirectedGraph) [DecidableEq G.V] (X₁ X₂ Y : Finset G.V) :
    G.im (X₁ ∪ X₂) Y = G.im X₁ Y ∪ G.im X₂ Y := by
  ext y
  simp only [mem_im_iff, mem_union]
  constructor
  · rintro ⟨hyY, x, hx | hx, hxy⟩
    · exact Or.inl ⟨hyY, x, hx, hxy⟩
    · exact Or.inr ⟨hyY, x, hx, hxy⟩
  · rintro (⟨hyY, x, hx, hxy⟩ | ⟨hyY, x, hx, hxy⟩)
    · exact ⟨hyY, x, Or.inl hx, hxy⟩
    · exact ⟨hyY, x, Or.inr hx, hxy⟩

/-- The finset of vertices lying on at least one directed path from `X` to `Y` in `G`. -/
noncomputable def channelVerts (G : DirectedGraph) (X Y : Finset G.V) : Finset G.V := by
  classical exact Finset.univ.filter fun v ↦
    (∃ x ∈ X, G.Reachable x v) ∧ (∃ y ∈ Y, G.Reachable v y)

/-- Definitional unfolding of `DirectedGraph.channelVerts`. -/
theorem channelVerts_def (G : DirectedGraph) (X Y : Finset G.V) :
    G.channelVerts X Y = by
      classical exact Finset.univ.filter fun v ↦
        (∃ x ∈ X, G.Reachable x v) ∧ (∃ y ∈ Y, G.Reachable v y) :=
  rfl

/-- Membership characterization for `DirectedGraph.channelVerts`. -/
@[simp]
theorem mem_channelVerts_iff {G : DirectedGraph} {X Y : Finset G.V} {v : G.V} :
    v ∈ G.channelVerts X Y ↔ (∃ x ∈ X, G.Reachable x v) ∧ (∃ y ∈ Y, G.Reachable v y) := by
  classical simp [channelVerts]

/-- The channel `channel G X Y` between `X` and `Y`, induced on `channelVerts G X Y`. -/
noncomputable def channel (G : DirectedGraph) (X Y : Finset G.V) : DirectedGraph where
  V := {v : G.V // v ∈ G.channelVerts X Y}
  digraph := ⟨fun u v ↦ G.adj u.1 v.1⟩

/-- Reachability in a channel `G.channel X Y` is equivalent to reachability in `G`, because any
intermediate vertex on a path between two channel vertices also lies in the channel. -/
@[simp]
theorem reachable_channel_iff {G : DirectedGraph} {X Y : Finset G.V}
    {u v : (G.channel X Y).V} :
    (G.channel X Y).Reachable u v ↔ G.Reachable u.1 v.1 := by
  constructor
  · intro huv
    induction huv with
    | refl => exact G.reachable_refl u.1
    | @tail b c _ hbc ih => exact G.reachable_trans ih (G.reachable_single hbc)
  · intro huv
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    dsimp only at huv
    induction huv with
    | refl => exact (G.channel X Y).reachable_refl ⟨u, hu⟩
    | @tail b c hub hbc ih =>
      have hb_in : b ∈ G.channelVerts X Y := by
        obtain ⟨⟨x, hx, hxu⟩, _⟩ := mem_channelVerts_iff.mp hu
        obtain ⟨_, ⟨y, hy, hcy⟩⟩ := mem_channelVerts_iff.mp hv
        exact mem_channelVerts_iff.mpr
          ⟨⟨x, hx, G.reachable_trans hxu hub⟩,
            ⟨y, hy, G.reachable_trans (G.reachable_single hbc) hcy⟩⟩
      exact (G.channel X Y).reachable_trans (ih hb_in)
        ((G.channel X Y).reachable_single (u := ⟨b, hb_in⟩) (v := ⟨c, hv⟩) hbc)

end DirectedGraph

/-! ### Abstract Plünnecke commutativity for three-layer bipartite graphs -/

section PlunneckeCommutativity

variable {A₀ A₁ A₂ : Type*}

/-- A pair of directed bipartite graphs `(G₁, G₂)` satisfies the *forward diamond property* if
for every edge `(a₁, a₂) ∈ G₂` and every injective family `a₀ : Fin n → A₀` of in-neighbors of
`a₁`, there exists an injective family `b : Fin n → A₁` with `(a₀ i, b i) ∈ G₁` and
`(b i, a₂) ∈ G₂` for every `i`. -/
def HasForwardDiamonds (G₁ : A₀ → A₁ → Prop) (G₂ : A₁ → A₂ → Prop) : Prop :=
  ∀ ⦃a₁ : A₁⦄ ⦃a₂ : A₂⦄, G₂ a₁ a₂ →
    ∀ (n : ℕ) (a₀ : Fin n → A₀), Function.Injective a₀ → (∀ i, G₁ (a₀ i) a₁) →
      ∃ b : Fin n → A₁, Function.Injective b ∧ (∀ i, G₁ (a₀ i) (b i)) ∧ (∀ i, G₂ (b i) a₂)

/-- Definitional unfolding of `HasForwardDiamonds`. -/
theorem hasForwardDiamonds_def (G₁ : A₀ → A₁ → Prop) (G₂ : A₁ → A₂ → Prop) :
    HasForwardDiamonds G₁ G₂ =
      (∀ ⦃a₁ : A₁⦄ ⦃a₂ : A₂⦄, G₂ a₁ a₂ →
        ∀ (n : ℕ) (a₀ : Fin n → A₀), Function.Injective a₀ → (∀ i, G₁ (a₀ i) a₁) →
          ∃ b : Fin n → A₁, Function.Injective b ∧ (∀ i, G₁ (a₀ i) (b i)) ∧
            (∀ i, G₂ (b i) a₂)) :=
  rfl

/-- Logical characterization of `HasForwardDiamonds`. -/
theorem hasForwardDiamonds_iff {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop} :
    HasForwardDiamonds G₁ G₂ ↔
      ∀ ⦃a₁ : A₁⦄ ⦃a₂ : A₂⦄, G₂ a₁ a₂ →
        ∀ (n : ℕ) (a₀ : Fin n → A₀), Function.Injective a₀ → (∀ i, G₁ (a₀ i) a₁) →
          ∃ b : Fin n → A₁, Function.Injective b ∧ (∀ i, G₁ (a₀ i) (b i)) ∧
            (∀ i, G₂ (b i) a₂) :=
  Iff.rfl

/-- A pair of directed bipartite graphs `(G₁, G₂)` is *Plünnecke commutative* if both `(G₁, G₂)`
and its transpose `(Function.swap G₂, Function.swap G₁)` satisfy the forward diamond property. -/
def IsPlunneckeCommutative (G₁ : A₀ → A₁ → Prop) (G₂ : A₁ → A₂ → Prop) : Prop :=
  HasForwardDiamonds G₁ G₂ ∧ HasForwardDiamonds (Function.swap G₂) (Function.swap G₁)

/-- Definitional unfolding of `IsPlunneckeCommutative`. -/
theorem isPlunneckeCommutative_def (G₁ : A₀ → A₁ → Prop) (G₂ : A₁ → A₂ → Prop) :
    IsPlunneckeCommutative G₁ G₂ =
      (HasForwardDiamonds G₁ G₂ ∧ HasForwardDiamonds (Function.swap G₂) (Function.swap G₁)) :=
  rfl

/-- Logical characterization of `IsPlunneckeCommutative`. -/
@[simp]
theorem isPlunneckeCommutative_iff {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop} :
    IsPlunneckeCommutative G₁ G₂ ↔
      HasForwardDiamonds G₁ G₂ ∧ HasForwardDiamonds (Function.swap G₂) (Function.swap G₁) :=
  Iff.rfl

/-- Plünnecke commutativity is preserved under reversing all edges and swapping the two layers. -/
theorem IsPlunneckeCommutative.symm {G₁ : A₀ → A₁ → Prop} {G₂ : A₁ → A₂ → Prop}
    (h : IsPlunneckeCommutative G₁ G₂) :
    IsPlunneckeCommutative (Function.swap G₂) (Function.swap G₁) :=
  ⟨h.2, h.1⟩

/-- The finite out-neighborhood `{a₁ : A₁ | G a₀ a₁}` of `a₀` in a bipartite graph `G`. -/
def outNeighbors [Fintype A₁] (G : A₀ → A₁ → Prop) [DecidableRel G] (a₀ : A₀) : Finset A₁ :=
  Finset.univ.filter fun a₁ ↦ G a₀ a₁

/-- Definitional unfolding of `outNeighbors`. -/
theorem outNeighbors_def [Fintype A₁] (G : A₀ → A₁ → Prop) [DecidableRel G] (a₀ : A₀) :
    outNeighbors G a₀ = Finset.univ.filter fun a₁ ↦ G a₀ a₁ :=
  rfl

/-- Membership characterization for `outNeighbors`. -/
@[simp]
theorem mem_outNeighbors_iff [Fintype A₁] {G : A₀ → A₁ → Prop} [DecidableRel G]
    {a₀ : A₀} {a₁ : A₁} :
    a₁ ∈ outNeighbors G a₀ ↔ G a₀ a₁ := by
  simp [outNeighbors]

/-- The forward image `{a₁ : A₁ | ∃ a₀ ∈ S, G a₀ a₁}` of a subset `S ⊆ A₀` under `G`. -/
def forwardImage [Fintype A₁] (G : A₀ → A₁ → Prop) [DecidableRel G] (S : Finset A₀) : Finset A₁ :=
  Finset.univ.filter fun a₁ ↦ ∃ a₀ ∈ S, G a₀ a₁

/-- Definitional unfolding of `forwardImage`. -/
theorem forwardImage_def [Fintype A₁] (G : A₀ → A₁ → Prop) [DecidableRel G] (S : Finset A₀) :
    forwardImage G S = Finset.univ.filter fun a₁ ↦ ∃ a₀ ∈ S, G a₀ a₁ :=
  rfl

/-- Membership characterization for `forwardImage`. -/
theorem mem_forwardImage_iff [Fintype A₁] {G : A₀ → A₁ → Prop} [DecidableRel G]
    {S : Finset A₀} {a₁ : A₁} :
    a₁ ∈ forwardImage G S ↔ ∃ a₀ ∈ S, G a₀ a₁ := by
  simp [forwardImage]

end PlunneckeCommutativity

/-! ### Layered directed graphs and Plünnecke commutativity -/

/-- A finite `(h + 1)`-layer directed graph with layers `0, ..., h` and edges only from layer
`i` to layer `i + 1`. -/
structure LayeredGraph (h : ℕ) extends DirectedGraph where
  /-- Layer assignment `V → Fin (h + 1)`. -/
  layer : V → Fin (h + 1)
  /-- Every edge steps from layer `i` to layer `i + 1`. -/
  adj_layer : ∀ {u v : V}, digraph.Adj u v → (layer u).val + 1 = (layer v).val

namespace LayeredGraph

/-- The finset of vertices in layer `i` of `G`. -/
noncomputable def layerSet {h : ℕ} (G : LayeredGraph h) (i : Fin (h + 1)) : Finset G.V := by
  classical exact Finset.univ.filter fun v ↦ G.layer v = i

/-- Definitional unfolding of `LayeredGraph.layerSet`. -/
theorem layerSet_def {h : ℕ} (G : LayeredGraph h) (i : Fin (h + 1)) :
    G.layerSet i = by classical exact Finset.univ.filter fun v ↦ G.layer v = i :=
  rfl

/-- Membership characterization for `LayeredGraph.layerSet`. -/
@[simp]
theorem mem_layerSet_iff {h : ℕ} {G : LayeredGraph h} {i : Fin (h + 1)} {v : G.V} :
    v ∈ G.layerSet i ↔ G.layer v = i := by
  classical simp [layerSet]

/-- Layer index along a path increases by the exact length of the path; in particular,
reachability within layer `i` is equality, and reachability implies `layer u ≤ layer v`. -/
theorem layer_le_of_reachable {h : ℕ} {G : LayeredGraph h} {u v : G.V}
    (huv : G.Reachable u v) : (G.layer u).val ≤ (G.layer v).val := by
  induction huv with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    have hstep := G.adj_layer hbc
    omega

/-- Any edge or path inside the same layer must be trivial (`u = v`). -/
theorem eq_of_reachable_same_layer {h : ℕ} {G : LayeredGraph h} {u v : G.V}
    (huv : G.Reachable u v) (hl : G.layer u = G.layer v) : u = v := by
  induction huv with
  | refl => rfl
  | @tail b c h_ub hbc _ =>
    have h1 := G.layer_le_of_reachable h_ub
    have h2 := G.adj_layer hbc
    have h3 : (G.layer u).val = (G.layer c).val := congrArg Fin.val hl
    omega

/-- Splitting a path from layer `i` to layer `j` (with `i < j`) at an intermediate layer `k`
(`i ≤ k ≤ j`). -/
theorem exists_mem_layer_of_reachable {h : ℕ} {G : LayeredGraph h} {u w : G.V}
    (huw : G.Reachable u w) {k : ℕ} (huk : (G.layer u).val ≤ k) (hkw : k ≤ (G.layer w).val) :
    ∃ v : G.V, (G.layer v).val = k ∧ G.Reachable u v ∧ G.Reachable v w := by
  induction huw with
  | refl =>
    have hk : (G.layer u).val = k := by omega
    exact ⟨u, hk, G.reachable_refl u, G.reachable_refl u⟩
  | @tail b c hub hbc ih =>
    have hstep := G.adj_layer hbc
    by_cases hk : k = (G.layer c).val
    · exact ⟨c, hk.symm, G.reachable_trans hub (G.reachable_single hbc), G.reachable_refl c⟩
    · have hkb : k ≤ (G.layer b).val := by omega
      obtain ⟨v, hv_l, huv, hvb⟩ := ih hkb
      exact ⟨v, hv_l, huv, G.reachable_trans hvb (G.reachable_single hbc)⟩

/-- One-step layer equality: reachability between layer `i` and layer `i + 1` is adjacency. -/
theorem reachable_iff_adj_of_layer_succ {h : ℕ} {G : LayeredGraph h} {u v : G.V}
    (hstep : (G.layer u).val + 1 = (G.layer v).val) :
    G.Reachable u v ↔ G.adj u v := by
  constructor
  · intro huv
    induction huv with
    | refl => omega
    | @tail b c hub hbc _ =>
      have hbc_l := G.adj_layer hbc
      have hub_l := G.layer_le_of_reachable hub
      have hbu : G.layer u = G.layer b := Fin.ext (by omega)
      obtain rfl := G.eq_of_reachable_same_layer hub hbu
      exact hbc
  · exact G.reachable_single

/-- The bipartite relation induced between layer `i` and layer `i + 1`. -/
def layerRel {h : ℕ} (G : LayeredGraph h) (i : Fin h)
    (u : {v : G.V // v ∈ G.layerSet i.castSucc})
    (v : {v : G.V // v ∈ G.layerSet i.succ}) : Prop :=
  G.adj u.1 v.1

/-- A `(h + 1)`-layer directed graph is *Plünnecke commutative* if every consecutive triple of
layers `(V_i, V_{i+1}, V_{i+2})` satisfies `IsPlunneckeCommutative`. -/
def IsCommutative {h : ℕ} (G : LayeredGraph h) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < h),
    IsPlunneckeCommutative
      (G.layerRel ⟨i, Nat.lt_of_succ_lt hi⟩)
      (G.layerRel ⟨i + 1, hi⟩)

/-- Definitional unfolding of `LayeredGraph.IsCommutative`. -/
theorem isCommutative_def {h : ℕ} (G : LayeredGraph h) :
    G.IsCommutative =
      (∀ (i : ℕ) (hi : i + 1 < h),
        IsPlunneckeCommutative
          (G.layerRel ⟨i, Nat.lt_of_succ_lt hi⟩)
          (G.layerRel ⟨i + 1, hi⟩)) :=
  rfl

/-- Logical characterization of `LayeredGraph.IsCommutative`. -/
@[simp]
theorem isCommutative_iff {h : ℕ} {G : LayeredGraph h} :
    G.IsCommutative ↔
      ∀ (i : ℕ) (hi : i + 1 < h),
        IsPlunneckeCommutative
          (G.layerRel ⟨i, Nat.lt_of_succ_lt hi⟩)
          (G.layerRel ⟨i + 1, hi⟩) :=
  Iff.rfl

/-- The `i`-th magnification ratio `μ_i(G) := min_{∅ ≠ Z ⊆ V_0} |im_G(Z, V_i)| / |Z|`,
returning `0` when `V_0` is empty. -/
noncomputable def magRatio {h : ℕ} (G : LayeredGraph h) (i : Fin (h + 1)) : ℝ :=
  if hne : (G.layerSet 0).Nonempty then
    ((G.layerSet 0).powerset.filter Finset.Nonempty).inf'
      ⟨G.layerSet 0, mem_filter.mpr ⟨mem_powerset_self _, hne⟩⟩
      (fun Z ↦ ((G.im Z (G.layerSet i)).card : ℝ) / (Z.card : ℝ))
  else 0

/-- Definitional unfolding of `LayeredGraph.magRatio`. -/
theorem magRatio_def {h : ℕ} (G : LayeredGraph h) (i : Fin (h + 1)) :
    G.magRatio i =
      if hne : (G.layerSet 0).Nonempty then
        ((G.layerSet 0).powerset.filter Finset.Nonempty).inf'
          ⟨G.layerSet 0, mem_filter.mpr ⟨mem_powerset_self _, hne⟩⟩
          (fun Z ↦ ((G.im Z (G.layerSet i)).card : ℝ) / (Z.card : ℝ))
      else 0 :=
  rfl

/-- `magRatio G i` is nonnegative. -/
theorem magRatio_nonneg {h : ℕ} (G : LayeredGraph h) (i : Fin (h + 1)) : 0 ≤ G.magRatio i := by
  by_cases hne : (G.layerSet 0).Nonempty
  · simp only [magRatio, hne, ↓reduceDIte]
    refine Finset.le_inf' _ _ fun Z _ ↦ ?_
    positivity
  · simp [magRatio, hne]

/-- If `V_0(G)` is empty, `magRatio G i = 0`. -/
theorem magRatio_eq_zero_of_not_nonempty {h : ℕ} (G : LayeredGraph h) (i : Fin (h + 1))
    (hne : ¬ (G.layerSet 0).Nonempty) : G.magRatio i = 0 := by
  simp [magRatio, hne]

/-- For every nonempty `Z ⊆ V_0`, `μ_i(G) ≤ |im_G(Z, V_i)| / |Z|`. -/
theorem magRatio_le_div {h : ℕ} {G : LayeredGraph h} {i : Fin (h + 1)}
    {Z : Finset G.V} (hZ_ne : Z.Nonempty) (hZ_sub : Z ⊆ G.layerSet 0) :
    G.magRatio i ≤ ((G.im Z (G.layerSet i)).card : ℝ) / (Z.card : ℝ) := by
  have hne : (G.layerSet 0).Nonempty := ⟨hZ_ne.choose, hZ_sub hZ_ne.choose_spec⟩
  simp only [magRatio, hne, ↓reduceDIte]
  exact Finset.inf'_le _ (mem_filter.mpr ⟨mem_powerset.mpr hZ_sub, hZ_ne⟩)

/-- Cross-multiplied form: `μ_i(G) * |Z| ≤ |im_G(Z, V_i)|` for any `Z ⊆ V_0`. -/
theorem magRatio_mul_card_le {h : ℕ} {G : LayeredGraph h} {i : Fin (h + 1)}
    {Z : Finset G.V} (hZ_sub : Z ⊆ G.layerSet 0) :
    G.magRatio i * (Z.card : ℝ) ≤ (G.im Z (G.layerSet i)).card := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  · have hle : G.magRatio i ≤ ((G.im Z (G.layerSet i)).card : ℝ) / (Z.card : ℝ) :=
      magRatio_le_div hZ_ne hZ_sub
    have hpos : (0 : ℝ) < Z.card := Nat.cast_pos.mpr hZ_ne.card_pos
    exact (le_div_iff₀ hpos).mp hle

/-- Whenever `V_0` is nonempty, there exists a nonempty `X ⊆ V_0` achieving `μ_i(G)`. -/
theorem exists_achieving_magRatio {h : ℕ} (G : LayeredGraph h) (i : Fin (h + 1))
    (hne : (G.layerSet 0).Nonempty) :
    ∃ X ⊆ G.layerSet 0, X.Nonempty ∧
      G.magRatio i = ((G.im X (G.layerSet i)).card : ℝ) / (X.card : ℝ) := by
  let col := (G.layerSet 0).powerset.filter Finset.Nonempty
  have hcol : col.Nonempty := ⟨G.layerSet 0, mem_filter.mpr ⟨mem_powerset_self _, hne⟩⟩
  obtain ⟨X, hX_mem, hX_min⟩ :=
    Finset.exists_min_image col (fun Z ↦ ((G.im Z (G.layerSet i)).card : ℝ) / (Z.card : ℝ)) hcol
  obtain ⟨hX_sub, hX_ne⟩ := by simpa [col] using hX_mem
  refine ⟨X, hX_sub, hX_ne, ?_⟩
  simp only [magRatio, hne, ↓reduceDIte]
  exact le_antisymm (Finset.inf'_le _ hX_mem) (Finset.le_inf' _ _ fun Z hZ ↦ hX_min Z hZ)

/-- Equality characterization for achieving `μ_i(G)`. -/
theorem magRatio_eq_iff_le {h : ℕ} {G : LayeredGraph h} {i : Fin (h + 1)}
    {X : Finset G.V} (hX_ne : X.Nonempty) (hX_sub : X ⊆ G.layerSet 0) :
    G.magRatio i = ((G.im X (G.layerSet i)).card : ℝ) / (X.card : ℝ) ↔
      ∀ Z ⊆ G.layerSet 0, Z.Nonempty →
        ((G.im X (G.layerSet i)).card : ℝ) / (X.card : ℝ) ≤
          ((G.im Z (G.layerSet i)).card : ℝ) / (Z.card : ℝ) := by
  have hne : (G.layerSet 0).Nonempty := ⟨hX_ne.choose, hX_sub hX_ne.choose_spec⟩
  constructor
  · intro heq Z hZ_sub hZ_ne
    rw [← heq]
    exact magRatio_le_div hZ_ne hZ_sub
  · intro hmin
    simp only [magRatio, hne, ↓reduceDIte]
    refine le_antisymm (Finset.inf'_le _ (mem_filter.mpr ⟨mem_powerset.mpr hX_sub, hX_ne⟩)) ?_
    refine Finset.le_inf' _ _ fun Z hZ ↦ ?_
    obtain ⟨hZ_sub, hZ_ne⟩ := by simpa using hZ
    exact hmin Z hZ_sub hZ_ne

end LayeredGraph

end Papers.arxiv_1309_2191
