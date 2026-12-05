module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. N. Davtyan, R. R. Kamalian, "An
   inequality for the number of vertices with an interval spectrum in edge labelings of regular
   graphs", arXiv:1307.1392v1, https://arxiv.org/abs/1307.1392. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_1307_1392.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Upper Bounds for the Number of Interval-Spectrum Vertices in Regular Graphs

Formalization of the surrounding-subgraph edge-counting argument, main inequality, and regular and
cubic corollaries for the number of vertices with an interval incident spectrum in bijective edge
labelings of finite regular simple graphs (`arXiv:1307.1392v1`,
`main.tex`, lines 79--82 and 128--200).

## Main declarations

- `Papers.«arxiv-1307.1392».componentSubgraph`: the induced subgraph $P_i \subseteq G$ spanned by a
  connected component `C` of an induced subgraph `G.induce S`, together with the graph isomorphism
  `componentSubgraphCoeIso : C.toSimpleGraph ≃g (componentSubgraph G S C).coe`.
- `Papers.«arxiv-1307.1392».ncard_surroundingSubgraph_componentSubgraph_edgeSet`: for each connected
  component $P_i$ of $G[V_{\mathrm{int}}(G, \varphi)]$ in an $r$-regular graph $G$ ($r \ge 2$),
  $|E(\mathrm{Surr}[P_i\text{ in }G])| = (r - 1) \cdot |V(P_i)| + 1$.
- `Papers.«arxiv-1307.1392».disjoint_surroundingSubgraph_componentSubgraph_edgeSet`: pairwise
  disjointness $E(\mathrm{Surr}[P_{i'}\text{ in }G]) \cap E(\mathrm{Surr}[P_{i''}\text{ in }G]) =
  \emptyset$ for distinct connected components $P_{i'} \ne P_{i''}$.
- `Papers.«arxiv-1307.1392».ncard_intervalSpectrumVerts_le_floor_of_isRegularOfDegree`: for any
  finite $r$-regular simple graph $G$ with $r \ge 2$ and $\varphi \in \tau(G)$,
  $|V_{\mathrm{int}}(G, \varphi)| \le \lfloor (r |V(G)| - 2 \eta(G[V_{\mathrm{int}}(G, \varphi)]))
  / (2 (r - 1)) \rfloor$.
- `Papers.«arxiv-1307.1392».ncard_intervalSpectrumVerts_le_floor_sub_two_of_isRegularOfDegree`:
  component-independent upper bound $\lfloor (r |V(G)| - 2) / (2 (r - 1)) \rfloor$ on nonempty
  finite $r$-regular graphs ($r \ge 2$).
- `Papers.«arxiv-1307.1392».ncard_intervalSpectrumVerts_le_floor_of_cubic` and
  `Papers.«arxiv-1307.1392».ncard_intervalSpectrumVerts_le_floor_sub_two_of_cubic`: specializations
  to cubic ($3$-regular) graphs.

## Source correspondence

- `main.tex`, lines 79--82: component-count parameter $\eta(H)$
  modeled by `Nat.card H.ConnectedComponent` (`natCard_connectedComponent_eq_zero_of_isEmpty`,
  `one_le_natCard_connectedComponent_induce_of_nonempty`).
- `main.tex`, lines 128--179 (Theorem 1):
  `ncard_surroundingSubgraph_componentSubgraph_edgeSet`,
  `disjoint_surroundingSubgraph_componentSubgraph_edgeSet`,
  `natCard_components_add_mul_ncard_intervalSpectrumVerts_le_ncard_edgeSet`,
  `ncard_intervalSpectrumVerts_le_floor_of_isRegularOfDegree`, and
  `ncard_intervalSpectrumVerts_le_div_of_isRegularOfDegree`.
- `main.tex`, lines 181--186 (Corollary 1):
  `ncard_intervalSpectrumVerts_le_floor_sub_two_of_isRegularOfDegree` and
  `ncard_intervalSpectrumVerts_le_div_sub_two_of_isRegularOfDegree`.
- `main.tex`, lines 188--193 (Corollary 2):
  `ncard_intervalSpectrumVerts_le_floor_of_cubic` and
  `ncard_intervalSpectrumVerts_le_div_of_cubic`.
- `main.tex`, lines 195--200 (Corollary 3):
  `ncard_intervalSpectrumVerts_le_floor_sub_two_of_cubic` and
  `ncard_intervalSpectrumVerts_le_div_sub_two_of_cubic`.
-/

public section

namespace Papers.arxiv_1307_1392

open SimpleGraph

/-! ### 1. Connected-Component Count $\eta$ and Induced Component Partition -/

section ComponentCount

variable {V : Type*}

/-- On a graph whose vertex type is empty, the number of connected components
`Nat.card H.ConnectedComponent` is `0`. -/
theorem natCard_connectedComponent_eq_zero_of_isEmpty [IsEmpty V] (H : SimpleGraph V) :
    Nat.card H.ConnectedComponent = 0 := by
  simp

/-- Inducing on the empty vertex subset yields `0` connected components
($\eta(G[\emptyset]) = 0$). -/
theorem natCard_connectedComponent_induce_empty (G : SimpleGraph V) :
    Nat.card (G.induce (∅ : Set V)).ConnectedComponent = 0 :=
  natCard_connectedComponent_eq_zero_of_isEmpty (G.induce (∅ : Set V))

/-- Inducing on a nonempty finite vertex subset yields at least one connected component
($\eta(G[V_0]) \ge 1$). -/
theorem one_le_natCard_connectedComponent_induce_of_nonempty [Finite V] (G : SimpleGraph V)
    {S : Set V} (hS : S.Nonempty) :
    1 ≤ Nat.card (G.induce S).ConnectedComponent := by
  have : Nonempty S := hS.to_subtype
  have : Nonempty (G.induce S).ConnectedComponent :=
    (G.induce S).nonempty_connectedComponent_iff.mpr inferInstance
  exact Nat.card_pos

/-- The cardinality of a subset `S : Set V` equals the sum of the vertex counts of the connected
components of `G.induce S`. -/
theorem sum_natCard_connectedComponent_induce_eq_ncard [Finite V] (G : SimpleGraph V)
    (S : Set V) [Fintype (G.induce S).ConnectedComponent] :
    (∑ C : (G.induce S).ConnectedComponent, Nat.card C) = S.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let H := G.induce S
  have : Fintype S := Fintype.ofFinite S
  have : ∀ C : H.ConnectedComponent, Fintype C := fun C ↦ Fintype.ofFinite C
  have hcard : Fintype.card S = ∑ C : H.ConnectedComponent, Fintype.card C := by
    rw [Fintype.card_congr H.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
  have hS : S.ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hS, hcard]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  exact Nat.card_eq_fintype_card

end ComponentCount

/-! ### 2. Induced Subgraphs of Connected Components $P_i \subseteq G$ -/

section ComponentSubgraph

variable {V : Type*}

/-- The induced subgraph $P_C \subseteq G$ spanned by the vertices of a connected component `C` of
`G.induce S`. -/
def componentSubgraph (G : SimpleGraph V) (S : Set V)
    (C : (G.induce S).ConnectedComponent) : G.Subgraph where
  verts := Subtype.val '' C.supp
  Adj x y := G.Adj x y ∧ x ∈ Subtype.val '' C.supp ∧ y ∈ Subtype.val '' C.supp
  adj_sub h := h.1
  edge_vert h := h.2.1
  symm := ⟨fun _ _ ⟨hG, hx, hy⟩ ↦ ⟨hG.symm, hy, hx⟩⟩

lemma componentSubgraph_def (G : SimpleGraph V) (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    (componentSubgraph G S C).verts = Subtype.val '' C.supp := by
  rw [componentSubgraph]

@[simp]
lemma componentSubgraph_verts (G : SimpleGraph V) (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    (componentSubgraph G S C).verts = Subtype.val '' C.supp := by
  rw [componentSubgraph]

/-- A vertex `x : V` lies in `(componentSubgraph G S C).verts` if and only if `x ∈ S` and `⟨x, hx⟩`
belongs to the connected component `C` of `G.induce S`. -/
theorem mem_componentSubgraph_verts_iff {G : SimpleGraph V} {S : Set V}
    {C : (G.induce S).ConnectedComponent} {x : V} :
    x ∈ (componentSubgraph G S C).verts ↔
      ∃ hx : x ∈ S, (G.induce S).connectedComponentMk ⟨x, hx⟩ = C := by
  rw [componentSubgraph_verts]
  constructor
  · rintro ⟨⟨y, hyS⟩, hyC, rfl⟩
    exact ⟨hyS, by simpa [ConnectedComponent.supp] using hyC⟩
  · rintro ⟨hxS, hxC⟩
    exact ⟨⟨x, hxS⟩, by simpa [ConnectedComponent.supp] using hxC, rfl⟩

@[simp]
lemma componentSubgraph_adj {G : SimpleGraph V} {S : Set V}
    {C : (G.induce S).ConnectedComponent} {x y : V} :
    (componentSubgraph G S C).Adj x y ↔
      G.Adj x y ∧ x ∈ (componentSubgraph G S C).verts ∧ y ∈ (componentSubgraph G S C).verts := by
  rw [componentSubgraph]

/-- Each `componentSubgraph G S C` is an induced subgraph of `G`. -/
theorem componentSubgraph_isInduced (G : SimpleGraph V) (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    (componentSubgraph G S C).IsInduced :=
  fun _ hx _ hy hG ↦ componentSubgraph_adj.mpr ⟨hG, hx, hy⟩

/-- Canonical graph isomorphism between `C.toSimpleGraph` and the coerced graph
`(componentSubgraph G S C).coe`. -/
noncomputable def componentSubgraphCoeIso (G : SimpleGraph V) (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    C.toSimpleGraph ≃g (componentSubgraph G S C).coe where
  toFun u := ⟨u.1.1, by
    rw [componentSubgraph_verts]
    exact ⟨u.1, u.2, rfl⟩⟩
  invFun x :=
    let hx := mem_componentSubgraph_verts_iff.mp x.2
    ⟨⟨x.1, hx.choose⟩, (C.mem_supp_iff _).mpr hx.choose_spec⟩
  left_inv u := by
    ext1
    ext1
    rfl
  right_inv x := by
    ext1
    rfl
  map_rel_iff' := by
    intro u v
    rw [C.toSimpleGraph_adj u.2 v.2, induce_adj]
    simp only [Equiv.coe_fn_mk, Subgraph.coe_adj, componentSubgraph_adj, componentSubgraph_verts]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨u.1, u.2, rfl⟩, ⟨v.1, v.2, rfl⟩⟩⟩

@[simp]
lemma componentSubgraphCoeIso_apply_coe (G : SimpleGraph V) (S : Set V)
    (C : (G.induce S).ConnectedComponent) (u : C) :
    ((componentSubgraphCoeIso G S C u : (componentSubgraph G S C).verts) : V) = u.1.1 := by
  rw [componentSubgraphCoeIso]
  rfl

/-- The vertex count of `componentSubgraph G S C` equals `Nat.card C`. -/
theorem ncard_componentSubgraph_verts (G : SimpleGraph V) (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    (componentSubgraph G S C).verts.ncard = Nat.card C := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (componentSubgraphCoeIso G S C).toEquiv.symm

end ComponentSubgraph

/-! ### 3. Surrounding Edge Count and Pairwise Disjointness (`main.tex`, lines 154--170) -/

section SurroundingCountAndDisjointness

variable {V : Type*}

private lemma ncard_edgeSet_eq_card_coe_edgeFinset {G : SimpleGraph V}
    (P : G.Subgraph) [Fintype P.coe.edgeSet] :
    P.edgeSet.ncard = P.coe.edgeFinset.card := by
  have himg : P.edgeSet = Sym2.map Subtype.val '' P.coe.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Subgraph.mem_edgeSet, Set.mem_image]
      constructor
      · intro hxy
        refine ⟨s((⟨x, P.edge_vert hxy⟩ : P.verts), ⟨y, P.edge_vert (P.adj_symm hxy)⟩), ?_, rfl⟩
        exact P.coe.mem_edgeSet.mpr hxy
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ a b =>
          have hab : P.Adj a.1 b.1 := P.coe.mem_edgeSet.mp he'
          change s(a.1, b.1) = s(x, y) at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact P.adj_symm hab
  rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, P.coe.edgeFinset_card]

/-- For any induced tree subgraph `P` of a finite `r`-regular simple graph `G` with `1 ≤ r`, the
surrounding subgraph `surroundingSubgraph G P` has `(r - 1) * P.verts.ncard + 1` edges. -/
theorem ncard_surroundingSubgraph_edgeSet_of_isInduced_isTree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    {P : G.Subgraph} (hInd : P.IsInduced) (hTree : P.coe.IsTree) :
    (surroundingSubgraph G P).edgeSet.ncard = (r - 1) * P.verts.ncard + 1 := by
  classical
  let VP : Finset V := P.verts.toFinset
  let EP : Finset (Sym2 V) := P.edgeSet.toFinset
  let ES : Finset (Sym2 V) := (surroundingSubgraph G P).edgeSet.toFinset
  have hVP_card : VP.card = P.verts.ncard := (Set.ncard_eq_toFinset_card' P.verts).symm
  have hEP_card : EP.card = P.edgeSet.ncard := (Set.ncard_eq_toFinset_card' P.edgeSet).symm
  have hES_card : ES.card = (surroundingSubgraph G P).edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card' (surroundingSubgraph G P).edgeSet).symm
  have hEP_sub_ES : EP ⊆ ES := by
    intro e he
    simp only [EP, ES, Set.mem_toFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
      rw [Subgraph.mem_edgeSet] at he ⊢
      exact surroundingSubgraph_adj.mpr (Or.inl he)
  -- Double-count pairs `(x, e) ∈ VP × ES` with `x ∈ e`.
  have hsum_left :
      (∑ x ∈ VP, (ES.filter fun e ↦ x ∈ e).card) = r * VP.card := by
    have hpt : ∀ x ∈ VP, (ES.filter fun e ↦ x ∈ e) = G.incidenceFinset x := by
      intro x hx
      have hxP : x ∈ P.verts := Set.mem_toFinset.mp hx
      ext e
      simp only [ES, Finset.mem_filter, Set.mem_toFinset,
        surroundingSubgraph_edgeSet_of_isInduced hInd, Set.mem_ofPred_eq,
        mem_incidenceFinset]
      refine ⟨fun ⟨⟨heG, _⟩, hxe⟩ ↦ ⟨heG, hxe⟩, fun ⟨heG, hxe⟩ ↦ ⟨⟨heG, x, hxP, hxe⟩, hxe⟩⟩
    calc
      (∑ x ∈ VP, (ES.filter fun e ↦ x ∈ e).card)
          = ∑ x ∈ VP, (G.incidenceFinset x).card := by
            refine Finset.sum_congr rfl fun x hx ↦ congrArg Finset.card (hpt x hx)
      _ = ∑ x ∈ VP, r := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [G.card_incidenceFinset_eq_degree, hreg x]
      _ = VP.card * r := by simp
      _ = r * VP.card := Nat.mul_comm _ _
  have hsum_comm :
      (∑ x ∈ VP, (ES.filter fun e ↦ x ∈ e).card) =
        ∑ e ∈ ES, (VP.filter fun x ↦ x ∈ e).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hpt_right : ∀ e ∈ ES,
      (VP.filter fun x ↦ x ∈ e).card = 1 + (if e ∈ EP then 1 else 0) := by
    intro e he
    have heS : e ∈ (surroundingSubgraph G P).edgeSet := Set.mem_toFinset.mp he
    rw [surroundingSubgraph_edgeSet_of_isInduced hInd] at heS
    rcases heS with ⟨heG, y₀, hy₀P, hy₀e⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp heG
      have hne : u ≠ v := huv.ne
      have hmemEP : s(u, v) ∈ EP ↔ u ∈ P.verts ∧ v ∈ P.verts := by
        simp only [EP, Set.mem_toFinset, Subgraph.mem_edgeSet]
        exact ⟨fun hP ↦ ⟨P.edge_vert hP, P.edge_vert (P.adj_symm hP)⟩,
          fun ⟨hu, hv⟩ ↦ hInd hu hv huv⟩
      by_cases hu : u ∈ P.verts <;> by_cases hv : v ∈ P.verts
      · have hfilt : (VP.filter fun x ↦ x ∈ s(u, v)) = {u, v} := by
          ext x
          simp only [VP, Finset.mem_filter, Set.mem_toFinset, Sym2.mem_iff,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, by rintro (rfl | rfl) <;> simp [hu, hv]⟩
        have hmem : s(u, v) ∈ EP := hmemEP.mpr ⟨hu, hv⟩
        rw [hfilt, Finset.card_pair hne]
        simp [hmem]
      · have hfilt : (VP.filter fun x ↦ x ∈ s(u, v)) = {u} := by
          ext x
          simp only [VP, Finset.mem_filter, Set.mem_toFinset, Sym2.mem_iff, Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨hxP, rfl | rfl⟩
            · rfl
            · exact absurd hxP hv
          · rintro rfl
            exact ⟨hu, Or.inl rfl⟩
        have hnmem : s(u, v) ∉ EP := fun h ↦ hv (hmemEP.mp h).2
        rw [hfilt, Finset.card_singleton]
        simp [hnmem]
      · have hfilt : (VP.filter fun x ↦ x ∈ s(u, v)) = {v} := by
          ext x
          simp only [VP, Finset.mem_filter, Set.mem_toFinset, Sym2.mem_iff, Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨hxP, rfl | rfl⟩
            · exact absurd hxP hu
            · rfl
          · rintro rfl
            exact ⟨hv, Or.inr rfl⟩
        have hnmem : s(u, v) ∉ EP := fun h ↦ hu (hmemEP.mp h).1
        rw [hfilt, Finset.card_singleton]
        simp [hnmem]
      · rcases Sym2.mem_iff.mp hy₀e with rfl | rfl
        · exact absurd hy₀P hu
        · exact absurd hy₀P hv
  have hsum_right :
      (∑ e ∈ ES, (VP.filter fun x ↦ x ∈ e).card) = ES.card + EP.card := by
    calc
      (∑ e ∈ ES, (VP.filter fun x ↦ x ∈ e).card)
          = ∑ e ∈ ES, (1 + (if e ∈ EP then 1 else 0)) :=
            Finset.sum_congr rfl hpt_right
      _ = (∑ _e ∈ ES, 1) + ∑ e ∈ ES, (if e ∈ EP then 1 else 0) :=
            Finset.sum_add_distrib
      _ = ES.card + (ES.filter fun e ↦ e ∈ EP).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_filter]
      _ = ES.card + EP.card := by
            congr 1
            have hfeq : (ES.filter fun e ↦ e ∈ EP) = EP := by
              ext e
              simp only [Finset.mem_filter]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hEP_sub_ES h, h⟩⟩
            rw [hfeq]
  have htree_edges : EP.card + 1 = VP.card := by
    have h1 := hTree.card_edgeFinset
    have h2 : P.edgeSet.ncard = P.coe.edgeFinset.card :=
      ncard_edgeSet_eq_card_coe_edgeFinset P
    have h3 : Fintype.card P.verts = VP.card := by
      rw [hVP_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  have hVP_pos : 1 ≤ VP.card := by
    have : Nonempty P.verts := hTree.connected.nonempty
    have hpos : 0 < Fintype.card P.verts := Fintype.card_pos
    have h3 : Fintype.card P.verts = VP.card := by
      rw [hVP_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    omega
  have hbalance : r * VP.card = ES.card + EP.card := by
    rw [← hsum_left, hsum_comm, hsum_right]
  rw [← hES_card, ← hVP_card]
  have hmul : r * VP.card = (r - 1) * VP.card + VP.card := by
    have hr1 : (r - 1) + 1 = r := by omega
    calc
      r * VP.card = ((r - 1) + 1) * VP.card := by rw [hr1]
      _ = (r - 1) * VP.card + VP.card := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- For each connected component `C` of `G.induce (intervalSpectrumVerts G φ)` in a finite
`r`-regular simple graph `G` with `2 ≤ r` and `φ ∈ τ(G)`, the induced component subgraph
`P_C = componentSubgraph G (intervalSpectrumVerts G φ) C` is isomorphic to `pathGraph (Nat.card C)`
and its surrounding subgraph in `G` has `(r - 1) * (componentSubgraph ...).verts.ncard + 1`
edges. -/
theorem ncard_surroundingSubgraph_componentSubgraph_edgeSet [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ)
    (C : (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent) :
    Nonempty ((componentSubgraph G (intervalSpectrumVerts G φ) C).coe ≃g pathGraph (Nat.card C)) ∧
      (surroundingSubgraph G (componentSubgraph G (intervalSpectrumVerts G φ) C)).edgeSet.ncard =
        (r - 1) * (componentSubgraph G (intervalSpectrumVerts G φ) C).verts.ncard + 1 := by
  classical
  obtain ⟨⟨v₀, hv₀⟩⟩ : Nonempty (intervalSpectrumVerts G φ) := ⟨C.exists_rep.choose⟩
  have : Nonempty V := ⟨v₀⟩
  have hne : (intervalSpectrumVerts G φ).Nonempty := ⟨v₀, hv₀⟩
  have hδ : 2 ≤ G.minDegree := by
    rw [hreg.minDegree_eq]
    exact hr
  obtain ⟨_, hacyc, hpath⟩ :=
    intervalSpectrumVerts_induce_isAcyclic_and_components_path G hδ hφ hne
  let P := componentSubgraph G (intervalSpectrumVerts G φ) C
  let isoC : C.toSimpleGraph ≃g P.coe := componentSubgraphCoeIso G (intervalSpectrumVerts G φ) C
  obtain ⟨isoPath⟩ := hpath C
  have hTreeC : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
  have hTreeP : P.coe.IsTree := isoC.symm.isTree_iff.mpr hTreeC
  refine ⟨⟨isoC.symm.trans isoPath⟩, ?_⟩
  exact ncard_surroundingSubgraph_edgeSet_of_isInduced_isTree G hreg (by omega)
    (componentSubgraph_isInduced G (intervalSpectrumVerts G φ) C) hTreeP

/-- Surrounding edge sets of distinct connected components of `G.induce S` are pairwise disjoint in
`G`. -/
theorem disjoint_surroundingSubgraph_componentSubgraph_edgeSet (G : SimpleGraph V) (S : Set V)
    {C₁ C₂ : (G.induce S).ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint (surroundingSubgraph G (componentSubgraph G S C₁)).edgeSet
      (surroundingSubgraph G (componentSubgraph G S C₂)).edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  rw [surroundingSubgraph_edgeSet_of_isInduced (componentSubgraph_isInduced G S C₁)] at he₁
  rw [surroundingSubgraph_edgeSet_of_isInduced (componentSubgraph_isInduced G S C₂)] at he₂
  rcases he₁ with ⟨heG, y₁, hy₁, hy₁e⟩
  rcases he₂ with ⟨_, y₂, hy₂, hy₂e⟩
  obtain ⟨hy₁S, hmk₁⟩ := mem_componentSubgraph_verts_iff.mp hy₁
  obtain ⟨hy₂S, hmk₂⟩ := mem_componentSubgraph_verts_iff.mp hy₂
  apply hne
  by_cases hy_eq : y₁ = y₂
  · subst hy_eq
    exact hmk₁.symm.trans hmk₂
  · have hpair : e = s(y₁, y₂) := (Sym2.mem_and_mem_iff hy_eq).mp ⟨hy₁e, hy₂e⟩
    subst hpair
    have hadj_G : G.Adj y₁ y₂ := G.mem_edgeSet.mp heG
    have hadj_ind : (G.induce S).Adj ⟨y₁, hy₁S⟩ ⟨y₂, hy₂S⟩ := hadj_G
    have hconn : (G.induce S).connectedComponentMk ⟨y₁, hy₁S⟩ =
        (G.induce S).connectedComponentMk ⟨y₂, hy₂S⟩ :=
      ConnectedComponent.eq.mpr hadj_ind.reachable
    exact hmk₁.symm.trans (hconn.trans hmk₂)

/-- The union of the surrounding edge sets over all connected components of `G.induce S` is a subset
of `G.edgeSet`. -/
theorem iUnion_surroundingSubgraph_componentSubgraph_edgeSet_subset (G : SimpleGraph V)
    (S : Set V) :
    (⋃ C : (G.induce S).ConnectedComponent,
      (surroundingSubgraph G (componentSubgraph G S C)).edgeSet) ⊆ G.edgeSet := by
  refine Set.iUnion_subset fun C e he ↦ ?_
  exact (surroundingSubgraph G (componentSubgraph G S C)).edgeSet_subset he

/-- Handshaking identity in `Set.ncard` form for a finite `r`-regular simple graph:
`2 * G.edgeSet.ncard = r * Fintype.card V`. -/
theorem two_mul_ncard_edgeSet_eq_mul_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    2 * G.edgeSet.ncard = r * Fintype.card V := by
  have hsum : (∑ v : V, G.degree v) = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : V, G.degree v) = Fintype.card V * r := by
    calc
      (∑ v : V, G.degree v) = ∑ _v : V, r := Finset.sum_congr rfl fun v _ ↦ hreg v
      _ = Fintype.card V * r := by simp
  have hedge : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]
  rw [hedge, ← hsum, hdeg, Nat.mul_comm]

/-- Edge-counting inequality from the proof of the main theorem (`main.tex`, lines 164--170):
`Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent +
  (r - 1) * (intervalSpectrumVerts G φ).ncard ≤ G.edgeSet.ncard`. -/
theorem natCard_components_add_mul_ncard_intervalSpectrumVerts_le_ncard_edgeSet [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent +
      (r - 1) * (intervalSpectrumVerts G φ).ncard ≤ G.edgeSet.ncard := by
  classical
  let S := intervalSpectrumVerts G φ
  let Comp := (G.induce S).ConnectedComponent
  have : Fintype Comp := Fintype.ofFinite Comp
  let F : Comp → Finset (Sym2 V) := fun C ↦
    (surroundingSubgraph G (componentSubgraph G S C)).edgeSet.toFinset
  have hsub : Finset.univ.biUnion F ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨C, _, heC⟩
    have heS : e ∈ (surroundingSubgraph G (componentSubgraph G S C)).edgeSet :=
      Set.mem_toFinset.mp heC
    exact G.mem_edgeFinset.mpr
      (iUnion_surroundingSubgraph_componentSubgraph_edgeSet_subset G S
        (Set.mem_iUnion.mpr ⟨C, heS⟩))
  have hdisj : ((Finset.univ : Finset Comp) : Set Comp).PairwiseDisjoint F := by
    intro C₁ _ C₂ _ hne
    change Disjoint (F C₁) (F C₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact Set.disjoint_left.mp
      (disjoint_surroundingSubgraph_componentSubgraph_edgeSet G S hne)
      (Set.mem_toFinset.mp he₁) (Set.mem_toFinset.mp he₂)
  have hcard_le : (∑ C : Comp, (F C).card) ≤ G.edgeSet.ncard := by
    have hedge : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset]
    rw [hedge, ← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hF_card : ∀ C : Comp, (F C).card = (r - 1) * Nat.card C + 1 := by
    intro C
    have hcount := (ncard_surroundingSubgraph_componentSubgraph_edgeSet G hreg hr hφ C).2
    rw [ncard_componentSubgraph_verts] at hcount
    rw [← Set.ncard_eq_toFinset_card'
      (surroundingSubgraph G (componentSubgraph G S C)).edgeSet, hcount]
  have hsum_eval :
      (∑ C : Comp, (F C).card) =
        Nat.card Comp + (r - 1) * S.ncard := by
    calc
      (∑ C : Comp, (F C).card)
          = ∑ C : Comp, ((r - 1) * Nat.card C + 1) :=
            Finset.sum_congr rfl fun C _ ↦ hF_card C
      _ = (∑ C : Comp, (r - 1) * Nat.card C) + ∑ _C : Comp, 1 :=
            Finset.sum_add_distrib
      _ = (r - 1) * (∑ C : Comp, Nat.card C) + Fintype.card Comp := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = (r - 1) * S.ncard + Nat.card Comp := by
            rw [sum_natCard_connectedComponent_induce_eq_ncard G S, Nat.card_eq_fintype_card]
      _ = Nat.card Comp + (r - 1) * S.ncard := Nat.add_comm _ _
  rwa [← hsum_eval]

/-- Twice the number of connected components of `G.induce (intervalSpectrumVerts G φ)` never exceeds
`r * Fintype.card V`. -/
theorem two_mul_natCard_components_le_mul_card [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    2 * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent ≤
      r * Fintype.card V := by
  have h1 := natCard_components_add_mul_ncard_intervalSpectrumVerts_le_ncard_edgeSet G hreg hr hφ
  have h2 := two_mul_ncard_edgeSet_eq_mul_card G hreg
  nlinarith

end SurroundingCountAndDisjointness

/-! ### 4. Main Inequality and Regular / Cubic Corollaries (`main.tex`, lines 128--200) -/

section MainTheorems

variable {V : Type*}

/-- **Davtyan--Kamalian upper bound**: in any finite `r`-regular simple graph `G` with `2 ≤ r` and
any bijective `[1, |E(G)|]` edge labeling `φ`, the number of vertices with an interval spectrum
satisfies
$$|V_{\mathrm{int}}(G, \varphi)| \le \left\lfloor \frac{r \cdot |V(G)| - 2 \cdot
\eta(G[V_{\mathrm{int}}(G, \varphi)])}{2 \cdot (r - 1)} \right\rfloor.$$ -/
theorem ncard_intervalSpectrumVerts_le_floor_of_isRegularOfDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    ((intervalSpectrumVerts G φ).ncard : ℤ) ≤
      ⌊((r : ℚ) * Fintype.card V -
          2 * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent) /
        (2 * ((r : ℚ) - 1))⌋ := by
  rw [Int.le_floor]
  have hcount :=
    natCard_components_add_mul_ncard_intervalSpectrumVerts_le_ncard_edgeSet G hreg hr hφ
  have hhand := two_mul_ncard_edgeSet_eq_mul_card G hreg
  have hnat :
      2 * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent +
        2 * (r - 1) * (intervalSpectrumVerts G φ).ncard ≤
      r * Fintype.card V := by
    nlinarith
  have hcast :
      (2 : ℚ) * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent +
        2 * ((r : ℚ) - 1) * (intervalSpectrumVerts G φ).ncard ≤
      (r : ℚ) * Fintype.card V := by
    have hr_sub : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
    have hnatQ : ((2 * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent +
        2 * (r - 1) * (intervalSpectrumVerts G φ).ncard : ℕ) : ℚ) ≤
        ((r * Fintype.card V : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [hr_sub] at hnatQ
    exact hnatQ
  have hden : (0 : ℚ) < 2 * ((r : ℚ) - 1) := by
    have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
    linarith
  rw [le_div_iff₀ hden]
  push_cast
  linarith

/-- Natural-number division form of `ncard_intervalSpectrumVerts_le_floor_of_isRegularOfDegree`
(nonnegativity of `r * Fintype.card V - 2 * η` is certified by
`two_mul_natCard_components_le_mul_card`). -/
theorem ncard_intervalSpectrumVerts_le_div_of_isRegularOfDegree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    (intervalSpectrumVerts G φ).ncard ≤
      (r * Fintype.card V -
        2 * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent) /
      (2 * (r - 1)) := by
  have hcount :=
    natCard_components_add_mul_ncard_intervalSpectrumVerts_le_ncard_edgeSet G hreg hr hφ
  have hhand := two_mul_ncard_edgeSet_eq_mul_card G hreg
  have hpos : 0 < 2 * (r - 1) := by omega
  rw [Nat.le_div_iff_mul_le hpos,
    Nat.le_sub_iff_add_le (two_mul_natCard_components_le_mul_card G hreg hr hφ)]
  nlinarith

/-- First corollary (`main.tex`, lines 181--186): in any nonempty finite `r`-regular simple graph
`G` with `2 ≤ r` and `φ ∈ τ(G)`,
$$|V_{\mathrm{int}}(G, \varphi)| \le \left\lfloor \frac{r \cdot |V(G)| - 2}{2 \cdot (r - 1)}
\right\rfloor.$$ -/
theorem ncard_intervalSpectrumVerts_le_floor_sub_two_of_isRegularOfDegree
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    ((intervalSpectrumVerts G φ).ncard : ℤ) ≤
      ⌊((r : ℚ) * Fintype.card V - 2) / (2 * ((r : ℚ) - 1))⌋ := by
  have hden : (0 : ℚ) < 2 * ((r : ℚ) - 1) := by
    have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
    linarith
  rcases (intervalSpectrumVerts G φ).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Set.ncard_empty, Nat.cast_zero, Int.le_floor, le_div_iff₀ hden]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcardV : r + 1 ≤ Fintype.card V := by
      have hlt := G.degree_lt_card_verts v₀
      rw [hreg v₀] at hlt
      omega
    have h6 : 6 ≤ r * Fintype.card V := by nlinarith
    have h6Q : (6 : ℚ) ≤ (r : ℚ) * Fintype.card V := by exact_mod_cast h6
    push_cast
    linarith
  · have h1 : 1 ≤ Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent :=
      one_le_natCard_connectedComponent_induce_of_nonempty G hne
    have h1Q : (1 : ℚ) ≤ Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent := by
      exact_mod_cast h1
    refine le_trans (ncard_intervalSpectrumVerts_le_floor_of_isRegularOfDegree G hreg hr hφ) ?_
    apply Int.floor_mono
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)

/-- Natural-number division form of
`ncard_intervalSpectrumVerts_le_floor_sub_two_of_isRegularOfDegree`, together with `2 ≤ r * |V(G)|`
guarding subtraction. -/
theorem ncard_intervalSpectrumVerts_le_div_sub_two_of_isRegularOfDegree
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    2 ≤ r * Fintype.card V ∧
      (intervalSpectrumVerts G φ).ncard ≤ (r * Fintype.card V - 2) / (2 * (r - 1)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcardV : r + 1 ≤ Fintype.card V := by
    have hlt := G.degree_lt_card_verts v₀
    rw [hreg v₀] at hlt
    omega
  have h6 : 6 ≤ r * Fintype.card V := by nlinarith
  refine ⟨by omega, ?_⟩
  rcases (intervalSpectrumVerts G φ).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have h1 : 1 ≤ Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent :=
      one_le_natCard_connectedComponent_induce_of_nonempty G hne
    refine le_trans (ncard_intervalSpectrumVerts_le_div_of_isRegularOfDegree G hreg hr hφ) ?_
    exact Nat.div_le_div_right (by omega)

/-- Second corollary (`main.tex`, lines 188--193): in any finite cubic (`3`-regular) simple graph
`G` and any `φ ∈ τ(G)`,
$$|V_{\mathrm{int}}(G, \varphi)| \le \left\lfloor \frac{3 \cdot |V(G)| - 2 \cdot
\eta(G[V_{\mathrm{int}}(G, \varphi)])}{4} \right\rfloor.$$ -/
theorem ncard_intervalSpectrumVerts_le_floor_of_cubic [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    ((intervalSpectrumVerts G φ).ncard : ℤ) ≤
      ⌊(3 * (Fintype.card V : ℚ) -
          2 * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent) / 4⌋ := by
  have h := ncard_intervalSpectrumVerts_le_floor_of_isRegularOfDegree G hcubic (by decide) hφ
  norm_num at h
  exact h

/-- Natural-number division form of `ncard_intervalSpectrumVerts_le_floor_of_cubic`. -/
theorem ncard_intervalSpectrumVerts_le_div_of_cubic [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    (intervalSpectrumVerts G φ).ncard ≤
      (3 * Fintype.card V -
        2 * Nat.card (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent) / 4 := by
  simpa using ncard_intervalSpectrumVerts_le_div_of_isRegularOfDegree G hcubic (by decide) hφ

/-- Third corollary (`main.tex`, lines 195--200): in any nonempty finite cubic (`3`-regular) simple
graph `G` and any `φ ∈ τ(G)`,
$$|V_{\mathrm{int}}(G, \varphi)| \le \left\lfloor \frac{3 \cdot |V(G)| - 2}{4} \right\rfloor.$$ -/
theorem ncard_intervalSpectrumVerts_le_floor_sub_two_of_cubic
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    ((intervalSpectrumVerts G φ).ncard : ℤ) ≤
      ⌊(3 * (Fintype.card V : ℚ) - 2) / 4⌋ := by
  have h :=
    ncard_intervalSpectrumVerts_le_floor_sub_two_of_isRegularOfDegree G hcubic (by decide) hφ
  norm_num at h
  exact h

/-- Natural-number division form of `ncard_intervalSpectrumVerts_le_floor_sub_two_of_cubic`. -/
theorem ncard_intervalSpectrumVerts_le_div_sub_two_of_cubic
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    2 ≤ 3 * Fintype.card V ∧
      (intervalSpectrumVerts G φ).ncard ≤ (3 * Fintype.card V - 2) / 4 := by
  simpa using
    ncard_intervalSpectrumVerts_le_div_sub_two_of_isRegularOfDegree G hcubic (by decide) hφ

end MainTheorems

end Papers.arxiv_1307_1392
