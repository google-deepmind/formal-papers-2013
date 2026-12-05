module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Cai Gong, Ju-Li Zhang, Guang-Hui Xu,
   "On the determinant of the distance matrix of a bicyclic graph", arXiv:1308.2281v1,
   https://arxiv.org/abs/1308.2281. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1308_2281.BaseDeterminants

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Edge-Disjoint Cycles and Induced `\infty(p, k, q)` Decomposition

This module proves that every finite bicyclic graph `G` containing two edge-disjoint simple cycles
`γ₁` and `γ₂` contains `\infty(γ₁.length, k, γ₂.length)` as an induced subgraph for some
`k ≥ 1`, verified under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_inftyGraph_embedding_of_disjoint_simpleCycles`

## Source correspondence

Corresponds to Sections 1 and 3 of `main.tex` (`arXiv:1308.2281v1`):
- Section 1 (`L83-91`) and Section 3 (`L325-327`):
  `exists_inftyGraph_embedding_of_disjoint_simpleCycles`.
-/

public section

namespace Papers.arxiv_1308_2281

section DisjointCyclesCharacterization

private lemma isTree_deleteTwoCycleEdges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hBicyc : G.IsBicyclic)
    {γ₁ γ₂ : SimpleGraph.SimpleCycle G} (hdisj : Disjoint γ₁.edges γ₂.edges)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ γ₁.edges) (he₂ : e₂ ∈ γ₂.edges) :
    (G.deleteEdges {e₁, e₂}).IsTree := by
  classical
  have hne : e₁ ≠ e₂ := fun heq ↦ Finset.disjoint_left.mp hdisj he₁ (heq ▸ he₂)
  obtain ⟨u₁, c₁, hc₁, hc₁_eq⟩ := γ₁.exists_ofWalk_eq
  have he₁_c₁ : e₁ ∈ c₁.edges := by
    rw [← hc₁_eq, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he₁
    exact he₁
  have hnb₁ : ¬G.IsBridge e₁ := fun hbr ↦ hbr.notMem_edges_of_isCycle hc₁ he₁_c₁
  let G₁ : SimpleGraph V := G.deleteEdges {e₁}
  have hG₁_conn : G₁.Connected := hBicyc.1.preconnected.connected_deleteEdges_of_not_isBridge hnb₁
  obtain ⟨u₂, c₂, hc₂, hc₂_eq⟩ := γ₂.exists_ofWalk_eq
  have he₂_c₂ : e₂ ∈ c₂.edges := by
    rw [← hc₂_eq, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he₂
    exact he₂
  have hnot_e₁ : ∀ e ∈ c₂.edges, e ∉ ({e₁} : Set (Sym2 V)) := by
    intro e he hmem
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    have he_γ₂ : e ∈ γ₂.edges := by
      rw [← hc₂_eq, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
      exact he
    exact Finset.disjoint_left.mp hdisj he₁ he_γ₂
  let c₂' : G₁.Walk u₂ u₂ := c₂.toDeleteEdges {e₁} hnot_e₁
  have hc₂'_cyc : c₂'.IsCycle := hc₂.transfer _
  have hc₂'_map : c₂'.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le {e₁})) = c₂ :=
    c₂.mapLe_toDeleteEdges_eq {e₁} hnot_e₁
  have he₂_c₂' : e₂ ∈ c₂'.edges := by
    have hmem : e₂ ∈ (c₂'.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le {e₁}))).edges :=
      hc₂'_map.symm ▸ he₂_c₂
    simpa [SimpleGraph.Walk.edges_map] using hmem
  have hnb₂ : ¬G₁.IsBridge e₂ := fun hbr ↦ hbr.notMem_edges_of_isCycle hc₂'_cyc he₂_c₂'
  have hG₂_conn : (G₁.deleteEdges {e₂}).Connected :=
    hG₁_conn.preconnected.connected_deleteEdges_of_not_isBridge hnb₂
  have hdel_eq : G.deleteEdges {e₁, e₂} = G₁.deleteEdges {e₂} := by
    rw [SimpleGraph.deleteEdges_deleteEdges, Set.singleton_union, Set.pair_comm]
  have hConn : (G.deleteEdges {e₁, e₂}).Connected := hdel_eq ▸ hG₂_conn
  have he₁G : e₁ ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (γ₁.edges_subset_edgeSet he₁)
  have he₂G : e₂ ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (γ₂.edges_subset_edgeSet he₂)
  have hsub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcardE : (G.deleteEdges {e₁, e₂}).edgeFinset.card + 2 = G.edgeFinset.card := by
    have hle : 2 ≤ G.edgeFinset.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    have hset : (G.deleteEdges ({e₁, e₂} : Set (Sym2 V))).edgeFinset =
        G.edgeFinset \ ({e₁, e₂} : Finset (Sym2 V)) := by
      ext x
      simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
    rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_pair hne]
    omega
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hConn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hB : G.edgeFinset.card = Fintype.card V + 1 := hBicyc.2
  omega

private lemma mem_edges_cycleWalk_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    s(c.penultimate, u) ∈ c.edges ∧
      ∀ e ∈ c.dropLast.edges, e ≠ s(c.penultimate, u) := by
  have hconc := SimpleGraph.Walk.concat_dropLast (c.adj_penultimate hc.not_nil)
  have hnodup := hc.isTrail.edges_nodup
  rw [← congrArg SimpleGraph.Walk.edges hconc, SimpleGraph.Walk.edges_concat,
    List.nodup_concat] at hnodup
  refine ⟨?_, fun e he heq ↦ hnodup.1 (heq ▸ he)⟩
  rw [← congrArg SimpleGraph.Walk.edges hconc, SimpleGraph.Walk.edges_concat]
  simp

private lemma edges_dropLast_subset_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} : p.dropLast.edges ⊆ p.edges := by
  rw [SimpleGraph.Walk.edges_dropLast]
  exact List.dropLast_subset p.edges

private lemma getVert_succ_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {m : ℕ} (hm : m < p.length) :
    s(p.getVert m, p.getVert (m + 1)) ∈ p.edges := by
  induction p generalizing m with
  | nil => simp at hm
  | cons hadj q ih =>
    cases m with
    | zero => simp
    | succ m' =>
      simp only [SimpleGraph.Walk.length_cons, Nat.add_lt_add_iff_right] at hm
      exact List.mem_cons_of_mem _ (ih hm)

private lemma mem_cycleEdges_of_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ e ∈ (SimpleGraph.SimpleCycle.ofWalk c hc).edges, v ∈ e := by
  rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hv
  obtain ⟨m, rfl, hm⟩ := hv
  rcases Nat.eq_or_lt_of_le hm with rfl | hmlt
  · have hget : c.getVert c.length = c.getVert 0 := by
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have hpos : 0 < c.length := by have := hc.three_le_length; omega
    refine ⟨s(c.getVert 0, c.getVert 1),
      (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr (getVert_succ_mem_edges c hpos), ?_⟩
    rw [hget]
    exact Sym2.mem_mk_left _ _
  · exact ⟨s(c.getVert m, c.getVert (m + 1)),
      (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr (getVert_succ_mem_edges c hmlt),
      Sym2.mem_mk_left _ _⟩

private lemma cycle_edges_notMem_other {V : Type*} {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleGraph.SimpleCycle G} (hdisj : Disjoint γ₁.edges γ₂.edges)
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hc₁_eq : SimpleGraph.SimpleCycle.ofWalk c₁ hc₁ = γ₁)
    (hc₂_eq : SimpleGraph.SimpleCycle.ofWalk c₂ hc₂ = γ₂) :
    (∀ e ∈ c₁.dropLast.edges,
      e ∉ ({s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)} : Set (Sym2 V))) ∧
    (∀ e ∈ c₂.dropLast.edges,
      e ∉ ({s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)} : Set (Sym2 V))) := by
  have h₁ := mem_edges_cycleWalk_of_isCycle hc₁
  have h₂ := mem_edges_cycleWalk_of_isCycle hc₂
  refine ⟨fun e he hm ↦ ?_, fun e he hm ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact h₁.2 _ he rfl
    · have ha : s(c₂.penultimate, u₂) ∈ γ₁.edges :=
        hc₁_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
          (edges_dropLast_subset_edges he)
      have hb : s(c₂.penultimate, u₂) ∈ γ₂.edges :=
        hc₂_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr h₂.1
      exact Finset.disjoint_left.mp hdisj ha hb
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · have ha : s(c₁.penultimate, u₁) ∈ γ₁.edges :=
        hc₁_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr h₁.1
      have hb : s(c₁.penultimate, u₁) ∈ γ₂.edges :=
        hc₂_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
          (edges_dropLast_subset_edges he)
      exact Finset.disjoint_left.mp hdisj ha hb
    · exact h₂.2 _ he rfl

private lemma support_dropLast_eq_support_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (x : V) :
    x ∈ c.dropLast.support ↔ x ∈ c.support := by
  have hconc := SimpleGraph.Walk.concat_dropLast (c.adj_penultimate hc.not_nil)
  have hsupp : c.support = c.dropLast.support ++ [u] := by
    conv_lhs => rw [← hconc, SimpleGraph.Walk.support_concat]
  rw [hsupp, List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ .inl h, fun h ↦ h.elim id fun hxu ↦ hxu ▸ c.dropLast.start_mem_support⟩

private lemma penultimate_mem_support_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.penultimate ∈ c.support := by
  have hconc := SimpleGraph.Walk.concat_dropLast (c.adj_penultimate hc.not_nil)
  have hlen : c.dropLast.length = c.length - 1 := by
    have := congrArg SimpleGraph.Walk.length hconc
    rw [SimpleGraph.Walk.length_concat] at this; omega
  have hp : c.penultimate = c.getVert (c.length - 1) := by
    rw [← c.dropLast.getVert_length, hlen, SimpleGraph.Walk.getVert_dropLast (by
      have := hc.three_le_length; omega)]
  rw [hp]
  exact c.getVert_mem_support _

private lemma isPath_deleteEdges_cycle {V : Type*} {G : SimpleGraph V}
    {s : Set (Sym2 V)} {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hs : ∀ e ∈ c.dropLast.edges, e ∉ s) :
    (c.dropLast.toDeleteEdges s hs).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_transfer]
  exact hc.isPath_dropLast.support_nodup

private lemma extractSubpath_from_isPath {V : Type*} {H : SimpleGraph V}
    {a b x y : V} (p : H.Walk a b) (hp : p.IsPath) (hxy : x ≠ y)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : H.Walk x y, q.IsPath ∧ ¬q.Nil ∧ ∀ e ∈ q.edges, e ∈ p.edges := by
  classical
  have hdrop_mem : ∀ {z w : V} (hz : z ∈ p.support) (hw : w ∈ p.support),
      p.support.idxOf z < p.support.idxOf w → w ∈ (p.dropUntil z hz).support := by
    intro z w hz hw hlt
    have hdrop := SimpleGraph.Walk.dropUntil_eq_drop p hz
    have hidx_w : p.support.idxOf w < p.support.length := List.idxOf_lt_length_iff.mpr hw
    have hlen_z : p.support.idxOf z ≤ p.length := by
      have : p.support.length = p.length + 1 := p.length_support
      omega
    have hsupp : (p.dropUntil z hz).support = p.support.drop (p.support.idxOf z) := by
      rw [hdrop, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.drop_support_eq_support_drop_min,
        Nat.min_eq_left hlen_z]
    rw [hsupp]
    refine List.mem_iff_getElem.mpr ⟨p.support.idxOf w - p.support.idxOf z, ?_, ?_⟩
    · rw [List.length_drop]; omega
    · simp only [List.getElem_drop, Nat.add_sub_cancel' hlt.le]
      exact List.getElem_idxOf hidx_w
  rcases lt_trichotomy (p.support.idxOf x) (p.support.idxOf y) with hlt | heq | hgt
  · let r := p.dropUntil x hx
    have hr : r.IsPath := hp.dropUntil hx
    have hy_r : y ∈ r.support := hdrop_mem hx hy hlt
    let q := r.takeUntil y hy_r
    refine ⟨q, hr.takeUntil hy_r, fun hnil ↦ hxy hnil.eq, fun e he ↦ ?_⟩
    exact p.edges_dropUntil_subset_edges hx (r.edges_takeUntil_subset_edges hy_r he)
  · exact absurd ((List.idxOf_inj hx).mp heq) hxy
  · let r := p.dropUntil y hy
    have hr : r.IsPath := hp.dropUntil hy
    have hx_r : x ∈ r.support := hdrop_mem hy hx hgt
    let q := (r.takeUntil x hx_r).reverse
    refine ⟨q, (hr.takeUntil hx_r).reverse, fun hnil ↦ hxy hnil.eq, fun e he ↦ ?_⟩
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact p.edges_dropUntil_subset_edges hy (r.edges_takeUntil_subset_edges hx_r he)

private lemma cycle_supports_subsingleton_inter_of_disjoint {V : Type*}
    {G : SimpleGraph V}
    {γ₁ γ₂ : SimpleGraph.SimpleCycle G} (hdisj : Disjoint γ₁.edges γ₂.edges)
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hc₁_eq : SimpleGraph.SimpleCycle.ofWalk c₁ hc₁ = γ₁)
    (hc₂_eq : SimpleGraph.SimpleCycle.ofWalk c₂ hc₂ = γ₂)
    {s : Set (Sym2 V)} (hs₁ : ∀ e ∈ c₁.dropLast.edges, e ∉ s)
    (hs₂ : ∀ e ∈ c₂.dropLast.edges, e ∉ s) (hT : (G.deleteEdges s).IsTree) :
    ∀ x ∈ c₁.support, ∀ y ∈ c₁.support, x ∈ c₂.support → y ∈ c₂.support → x = y := by
  classical
  intro x hx₁ y hy₁ hx₂ hy₂
  by_contra hxy
  let p₁ : (G.deleteEdges s).Walk u₁ c₁.penultimate := c₁.dropLast.toDeleteEdges s hs₁
  let p₂ : (G.deleteEdges s).Walk u₂ c₂.penultimate := c₂.dropLast.toDeleteEdges s hs₂
  have hp₁ : p₁.IsPath := isPath_deleteEdges_cycle hc₁ hs₁
  have hp₂ : p₂.IsPath := isPath_deleteEdges_cycle hc₂ hs₂
  have hxp₁ : x ∈ p₁.support := by
    simpa [p₁, SimpleGraph.Walk.support_transfer, support_dropLast_eq_support_isCycle hc₁] using hx₁
  have hyp₁ : y ∈ p₁.support := by
    simpa [p₁, SimpleGraph.Walk.support_transfer, support_dropLast_eq_support_isCycle hc₁] using hy₁
  have hxp₂ : x ∈ p₂.support := by
    simpa [p₂, SimpleGraph.Walk.support_transfer, support_dropLast_eq_support_isCycle hc₂] using hx₂
  have hyp₂ : y ∈ p₂.support := by
    simpa [p₂, SimpleGraph.Walk.support_transfer, support_dropLast_eq_support_isCycle hc₂] using hy₂
  obtain ⟨q₁, hq₁, hq₁_nn, hq₁_edges⟩ := extractSubpath_from_isPath p₁ hp₁ hxy hxp₁ hyp₁
  obtain ⟨q₂, hq₂, hq₂_nn, hq₂_edges⟩ := extractSubpath_from_isPath p₂ hp₂ hxy hxp₂ hyp₂
  have hq_eq : q₁ = q₂ := (hT.existsUnique_path x y).unique hq₁ hq₂
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil q₁.edges (by simp [hq₁_nn])
  have he₁ : e ∈ c₁.dropLast.edges := by
    have := hq₁_edges e he
    simpa [p₁, SimpleGraph.Walk.edges_transfer] using this
  have he₂ : e ∈ c₂.dropLast.edges := by
    have := hq₂_edges e (hq_eq ▸ he)
    simpa [p₂, SimpleGraph.Walk.edges_transfer] using this
  have hmem₁ : e ∈ γ₁.edges :=
    hc₁_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
      (edges_dropLast_subset_edges he₁)
  have hmem₂ : e ∈ γ₂.edges :=
    hc₂_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
      (edges_dropLast_subset_edges he₂)
  exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂

private lemma cycle_edges_pair_not_eq_of_subsingleton_inter {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₂ : c₂.IsCycle)
    (hsub : ∀ x ∈ c₁.support, ∀ y ∈ c₁.support, x ∈ c₂.support → y ∈ c₂.support → x = y)
    {a b : V} (ha : a ∈ c₁.support) (hb : b ∈ c₁.support) (hab : a ≠ b) :
    s(a, b) ≠ s(c₂.penultimate, u₂) := by
  intro heq
  have hpen := penultimate_mem_support_isCycle hc₂
  have hu₂ : u₂ ∈ c₂.support := c₂.start_mem_support
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab (hsub _ ha _ hb hpen hu₂)
  · exact hab (hsub _ ha _ hb hu₂ hpen)

private lemma rotate_cycle_for_infty {V : Type*} {G : SimpleGraph V}
    {γ : SimpleGraph.SimpleCycle G} (v₀ : V)
    (hv₀ : ∃ e ∈ γ.edges, v₀ ∈ e) :
    ∃ (c : G.Walk v₀ v₀) (hc : c.IsCycle), SimpleGraph.SimpleCycle.ofWalk c hc = γ := by
  classical
  obtain ⟨u, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq
  rcases hv₀ with ⟨e, he, hve⟩
  rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he
  have hv_supp : v₀ ∈ c₀.support := c₀.mem_support_of_mem_edges he hve
  refine ⟨c₀.rotate v₀ hv_supp, hc₀.rotate hv_supp, ?_⟩
  exact SimpleGraph.SimpleCycle.ofWalk_rotate c₀ hc₀ hv_supp

private lemma cycleWalk_induced_cycleGraph {V : Type*}
    {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hsub : ∀ x ∈ c₁.support, ∀ y ∈ c₁.support, x ∈ c₂.support → y ∈ c₂.support → x = y)
    {s : Set (Sym2 V)} (hs₁ : ∀ e ∈ c₁.dropLast.edges, e ∉ s)
    (hs_eq : s = {s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)})
    (hT : (G.deleteEdges s).IsTree)
    {i j : Fin c₁.length} :
    G.Adj (c₁.getVert i.val) (c₁.getVert j.val) ↔ (SimpleGraph.cycleGraph c₁.length).Adj i j := by
  have hlen3 : 3 ≤ c₁.length := hc₁.three_le_length
  have hconc := SimpleGraph.Walk.concat_dropLast (c₁.adj_penultimate hc₁.not_nil)
  have hlen_drop : c₁.dropLast.length = c₁.length - 1 := by
    have := congrArg SimpleGraph.Walk.length hconc
    rw [SimpleGraph.Walk.length_concat] at this; omega
  have hpen_eq : c₁.penultimate = c₁.getVert (c₁.length - 1) := by
    rw [← c₁.dropLast.getVert_length, hlen_drop, SimpleGraph.Walk.getVert_dropLast (by omega)]
  have hinj : Function.Injective (fun a : Fin c₁.length ↦ c₁.getVert a.val) := fun a b hab ↦
    Fin.ext (hc₁.getVert_injOn' (Nat.le_sub_one_of_lt a.isLt) (Nat.le_sub_one_of_lt b.isLt) hab)
  have : NeZero c₁.length := ⟨by omega⟩
  have h1val : (1 : Fin c₁.length).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hadj_succ : ∀ a : Fin c₁.length, G.Adj (c₁.getVert a.val) (c₁.getVert (a + 1).val) :=
    fun a ↦ by
      by_cases hlast : a.val + 1 < c₁.length
      · simpa [Fin.val_add, h1val, Nat.mod_eq_of_lt hlast] using c₁.adj_getVert_succ a.isLt
      · have ha1 : a + 1 = 0 := by
          ext; rw [Fin.val_add, h1val]; simp [show a.val + 1 = c₁.length by omega]
        have hget : c₁.getVert c₁.length = c₁.getVert 0 := by
          rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        simpa [ha1, ← hget, show a.val + 1 = c₁.length by omega] using c₁.adj_getVert_succ a.isLt
  constructor
  · intro hadj
    wlog hlt : i.val < j.val generalizing i j
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with heq | hgt
      · obtain rfl := Fin.ext heq.symm; exact absurd hadj (G.loopless.irrefl _)
      · exact (this hadj.symm hgt).symm
    by_cases hwrap : i.val = 0 ∧ j.val = c₁.length - 1
    · have hj_eq : j + 1 = 0 := by
        ext; rw [Fin.val_add, h1val, hwrap.2, Nat.sub_add_cancel (by omega : 1 ≤ c₁.length),
          Nat.mod_self]; rfl
      have hi_eq : i = 0 := Fin.ext hwrap.1
      rw [hi_eq, ← hj_eq]
      exact (TauCeti.cycleGraph_adj_add_one hlen3 j).symm
    · have hne1 : s(c₁.getVert i.val, c₁.getVert j.val) ≠ s(c₁.penultimate, u₁) := by
        intro heq
        have hf0 : c₁.getVert (0 : Fin c₁.length).val = u₁ := c₁.getVert_zero
        let il : Fin c₁.length := ⟨c₁.length - 1, by omega⟩
        have hfl' : c₁.getVert il.val = c₁.penultimate := hpen_eq.symm
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi' := congrArg Fin.val (hinj (h1.trans hfl'.symm))
          have hj' := congrArg Fin.val (hinj (h2.trans hf0.symm))
          dsimp [il] at hi' hj'; omega
        · exact hwrap ⟨congrArg Fin.val (hinj (h1.trans hf0.symm)),
            by have := congrArg Fin.val (hinj (h2.trans hfl'.symm)); dsimp [il] at this; exact this⟩
      have hne2 : s(c₁.getVert i.val, c₁.getVert j.val) ≠ s(c₂.penultimate, u₂) :=
        cycle_edges_pair_not_eq_of_subsingleton_inter hc₂ hsub
          (c₁.getVert_mem_support i.val) (c₁.getVert_mem_support j.val) hadj.ne
      have hnot_s : s(c₁.getVert i.val, c₁.getVert j.val) ∉ s := by
        rw [hs_eq]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hne1, hne2⟩
      let p_del := c₁.dropLast.toDeleteEdges s hs₁
      have hp_del : p_del.IsPath := isPath_deleteEdges_cycle hc₁ hs₁
      have hp_map' : p_del.mapLe (G.deleteEdges_le s) = c₁.dropLast :=
        SimpleGraph.Walk.mapLe_toDeleteEdges_eq s hs₁
      have hp_del_len : p_del.length = c₁.length - 1 := by
        rw [← SimpleGraph.Walk.length_map _ p_del]
        change (p_del.mapLe (G.deleteEdges_le s)).length = c₁.length - 1
        rw [hp_map']
        exact hlen_drop
      have hp_del_getVert : ∀ k : ℕ, k < c₁.length → p_del.getVert k = c₁.getVert k :=
        fun k hk ↦ by
          have hmap : (p_del.mapLe (G.deleteEdges_le s)).getVert k = p_del.getVert k :=
            SimpleGraph.Walk.getVert_map _ p_del k
          rw [← hmap, hp_map', SimpleGraph.Walk.getVert_dropLast hk]
      have hadj_del : (G.deleteEdges s).Adj (p_del.getVert i.val) (p_del.getVert j.val) := by
        rw [hp_del_getVert i.val i.isLt, hp_del_getVert j.val j.isLt]
        exact SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot_s⟩
      have hnot : ¬ i.val + 1 < j.val := fun hgt ↦
        hT.isAcyclic.not_adj_getVert_of_add_one_lt hp_del hgt (by omega) hadj_del
      rw [show j = i + 1 by ext; rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]; omega]
      exact TauCeti.cycleGraph_adj_add_one hlen3 i
  · intro hab
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
    · exact hadj_succ i
    · exact (hadj_succ j).symm

private lemma path_shortest_endpoint_unique {V : Type*} {H : SimpleGraph V}
    {S₁ S₂ : Set V} {v₁ v₂ : V} (hv₁ : v₁ ∈ S₁) (hv₂ : v₂ ∈ S₂)
    (hmin : ∀ x ∈ S₁ ×ˢ S₂, H.dist v₁ v₂ ≤ H.dist x.1 x.2)
    (q : H.Walk v₁ v₂) (hq_len : q.length = H.dist v₁ v₂) :
    (∀ z ∈ q.support, z ∈ S₁ → z = v₁) ∧
    (∀ z ∈ q.support, z ∈ S₂ → z = v₂) := by
  classical
  refine ⟨fun z hz hz₁ ↦ ?_, fun z hz hz₂ ↦ ?_⟩
  · by_contra hzv₁
    have hsplit := congrArg SimpleGraph.Walk.length (q.take_spec hz)
    rw [SimpleGraph.Walk.length_append] at hsplit
    have hpos : 0 < (q.takeUntil z hz).length := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length.symm]
      intro hnil
      exact hzv₁ hnil.eq.symm
    have hle : H.dist z v₂ ≤ (q.dropUntil z hz).length := H.dist_le (q.dropUntil z hz)
    have hmin_z := hmin (z, v₂) ⟨hz₁, hv₂⟩
    dsimp only at hmin_z
    omega
  · by_contra hzv₂
    have hsplit := congrArg SimpleGraph.Walk.length (q.take_spec hz)
    rw [SimpleGraph.Walk.length_append] at hsplit
    have hpos : 0 < (q.dropUntil z hz).length := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length.symm]
      intro hnil
      exact hzv₂ hnil.eq
    have hle : H.dist v₁ z ≤ (q.takeUntil z hz).length := H.dist_le (q.takeUntil z hz)
    have hmin_z := hmin (v₁, z) ⟨hv₁, hz₂⟩
    dsimp only at hmin_z
    omega

private lemma cycle_supports_inter_min {V : Type*}
    {S₁ S₂ : Set V} {u₁ u₂ : V} {H : SimpleGraph V}
    (hu₁ : u₁ ∈ S₁) (hu₂ : u₂ ∈ S₂)
    (hmin : ∀ x ∈ S₁ ×ˢ S₂, H.dist u₁ u₂ ≤ H.dist x.1 x.2)
    (hconn : H.Connected)
    (hsub : ∀ x ∈ S₁, ∀ y ∈ S₁, x ∈ S₂ → y ∈ S₂ → x = y) :
    ∀ x ∈ S₁, x ∈ S₂ → u₁ = u₂ ∧ x = u₁ := by
  intro x hx₁ hx₂
  have hle : H.dist u₁ u₂ ≤ H.dist x x := hmin (x, x) ⟨hx₁, hx₂⟩
  rw [H.dist_self] at hle
  have h12 : u₁ = u₂ := (hconn.dist_eq_zero_iff).mp (Nat.le_zero.mp hle)
  subst h12
  exact ⟨rfl, hsub x hx₁ u₁ hu₁ hx₂ hu₂⟩

private lemma cycleWalk_subpath_in_tree {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) {s : Set (Sym2 V)}
    (hs : ∀ e ∈ c.dropLast.edges, e ∉ s) (x : V) (hx : x ∈ c.support) :
    ∃ p : (G.deleteEdges s).Walk u x, p.IsPath ∧ ∀ z ∈ p.support, z ∈ c.support := by
  classical
  have hx' : x ∈ (c.dropLast.toDeleteEdges s hs).support := by
    simpa [SimpleGraph.Walk.support_transfer, support_dropLast_eq_support_isCycle hc] using hx
  let p_del := c.dropLast.toDeleteEdges s hs
  have hp_del : p_del.IsPath := isPath_deleteEdges_cycle hc hs
  refine ⟨p_del.takeUntil x hx', hp_del.takeUntil hx', fun z hz ↦ ?_⟩
  have hz' := p_del.support_takeUntil_subset_support hx' hz
  simpa [p_del, SimpleGraph.Walk.support_transfer, support_dropLast_eq_support_isCycle hc] using hz'

private lemma tree_bridge_cross_adj_eq {V : Type*} {G : SimpleGraph V}
    {s : Set (Sym2 V)} (hT : (G.deleteEdges s).IsTree)
    {u v x y : V}
    (p₁ : (G.deleteEdges s).Walk u x) (hp₁ : p₁.IsPath)
    (q : (G.deleteEdges s).Walk u v) (hq : q.IsPath)
    (p₂ : (G.deleteEdges s).Walk v y) (hp₂ : p₂.IsPath)
    (hdisj₁q : ∀ z ∈ p₁.support, z ∈ q.support → z = u)
    (hdisjq₂ : ∀ z ∈ q.support, z ∈ p₂.support → z = v)
    (hdisj₁₂ : ∀ z ∈ p₁.support, z ∈ p₂.support → u = v ∧ z = u)
    (hadj : (G.deleteEdges s).Adj x y) :
    (p₁.Nil ∧ x = u ∧ q.length = 1 ∧ y = v ∧ p₂.Nil) ∨
    (p₁.Nil ∧ x = u ∧ q.Nil ∧ u = v ∧ p₂.length = 1) ∨
    (q.Nil ∧ u = v ∧ p₁.length = 1 ∧ y = v ∧ p₂.Nil) := by
  classical
  have hfull : (p₁.reverse.append (q.append p₂)).IsPath := by
    rw [SimpleGraph.Walk.isPath_append']
    have hp₁r : p₁.reverse.IsPath := hp₁.reverse
    have hqp₂ : (q.append p₂).IsPath := by
      rw [SimpleGraph.Walk.isPath_append']
      refine ⟨hq.dropLast, hp₂, fun z hz₁ hz₂ ↦ ?_⟩
      have hq_mem : z ∈ q.support := List.dropLast_subset q.support hz₁
      have hzv := hdisjq₂ z hq_mem hz₂
      subst hzv
      have hnd := hq.support_nodup
      have hdq : q.support = q.support.dropLast ++ [z] :=
        (SimpleGraph.Walk.dropLast_support_concat q).symm
      rw [hdq, List.nodup_append] at hnd
      exact hnd.2.2 _ hz₁ z (by simp) rfl
    refine ⟨hp₁r.dropLast, hqp₂, fun z hz₁ hz₂ ↦ ?_⟩
    have hz₁' : z ∈ p₁.support := by
      have := List.dropLast_subset p₁.reverse.support hz₁
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    rw [SimpleGraph.Walk.support_append] at hz₂
    rcases List.mem_append.mp hz₂ with hz_q | hz_p₂
    · have hzu := hdisj₁q z hz₁' hz_q
      subst hzu
      have hnd := hp₁r.support_nodup
      have hdl : p₁.reverse.support = p₁.reverse.support.dropLast ++ [z] :=
        (SimpleGraph.Walk.dropLast_support_concat p₁.reverse).symm
      rw [hdl, List.nodup_append] at hnd
      exact hnd.2.2 _ hz₁ z (by simp) rfl
    · have hz_p₂' : z ∈ p₂.support := List.mem_of_mem_tail hz_p₂
      obtain ⟨rfl, hzu⟩ := hdisj₁₂ z hz₁' hz_p₂'
      subst hzu
      have hnd := hp₁r.support_nodup
      have hdl : p₁.reverse.support = p₁.reverse.support.dropLast ++ [z] :=
        (SimpleGraph.Walk.dropLast_support_concat p₁.reverse).symm
      rw [hdl, List.nodup_append] at hnd
      exact hnd.2.2 _ hz₁ z (by simp) rfl
  have heq := (hT.existsUnique_path x y).unique hfull hadj.isPath_toWalk
  have hlen := congrArg SimpleGraph.Walk.length heq
  have hlen1 : hadj.toWalk.length = 1 := rfl
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hlen1] at hlen
  rcases Nat.eq_zero_or_pos p₁.length with h1 | h1 <;>
    rcases Nat.eq_zero_or_pos q.length with hq0 | hq0 <;>
      rcases Nat.eq_zero_or_pos p₂.length with h2 | h2
  · omega
  · have hp₁nil : p₁.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp h1
    have hqnil : q.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hq0
    exact .inr (.inl ⟨hp₁nil, hp₁nil.eq.symm, hqnil, hqnil.eq, by omega⟩)
  · have hp₁nil : p₁.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp h1
    have hp₂nil : p₂.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp h2
    exact .inl ⟨hp₁nil, hp₁nil.eq.symm, by omega, hp₂nil.eq.symm, hp₂nil⟩
  · omega
  · have hqnil : q.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hq0
    have hp₂nil : p₂.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp h2
    exact .inr (.inr ⟨hqnil, hqnil.eq, by omega, hp₂nil.eq.symm, hp₂nil⟩)
  · omega
  · omega
  · omega

private lemma adj_cycle_to_bridge_iff {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    {s : Set (Sym2 V)} (hs₁ : ∀ e ∈ c₁.dropLast.edges, e ∉ s)
    (hs_eq : s = {s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)})
    (hT : (G.deleteEdges s).IsTree)
    {q : (G.deleteEdges s).Walk u₁ u₂} (hq : q.IsPath)
    (hS₁ : ∀ z ∈ q.support, z ∈ c₁.support → z = u₁)
    (hS₂ : ∀ z ∈ q.support, z ∈ c₂.support → z = u₂)
    (hinter : ∀ x ∈ c₁.support, x ∈ c₂.support → u₁ = u₂ ∧ x = u₁)
    {a : Fin c₁.length} {b : {w : Fin (q.length + 1) // w ≠ 0}} :
    G.Adj (c₁.getVert a.val) (q.getVert b.1.val) ↔
      a = ⟨0, by have := hc₁.three_le_length; omega⟩ ∧
        (SimpleGraph.pathGraph (q.length + 1)).Adj 0 b.1 := by
  classical
  have hlen3 : 3 ≤ c₁.length := hc₁.three_le_length
  have hinj₁ : Function.Injective (fun x : Fin c₁.length ↦ c₁.getVert x.val) := fun x y hxy ↦
    Fin.ext (hc₁.getVert_injOn' (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt) hxy)
  constructor
  · intro hadj
    have hqb_mem : q.getVert b.1.val ∈ q.support := q.getVert_mem_support b.1.val
    have hqb_ne_u₁ : q.getVert b.1.val ≠ u₁ := fun heq ↦ by
      have : b.1.val = 0 := hq.getVert_injOn (Nat.le_of_lt_succ b.1.isLt) (Nat.zero_le _)
        (heq.trans q.getVert_zero.symm)
      exact b.2 (Fin.ext this)
    have hqb_not_c₁ : q.getVert b.1.val ∉ c₁.support := fun hmem ↦
      hqb_ne_u₁ (hS₁ _ hqb_mem hmem)
    have hne1 : s(c₁.getVert a.val, q.getVert b.1.val) ≠ s(c₁.penultimate, u₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact hqb_ne_u₁ h2
      · exact hqb_not_c₁ (h2 ▸ penultimate_mem_support_isCycle hc₁)
    have hne2 : s(c₁.getVert a.val, q.getVert b.1.val) ≠ s(c₂.penultimate, u₂) := by
      intro heq
      have hpen₂_mem : c₂.penultimate ∈ c₂.support := penultimate_mem_support_isCycle hc₂
      have hpen₂_ne : c₂.penultimate ≠ u₂ := (c₂.adj_penultimate hc₂.not_nil).ne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, _⟩ := hinter _ (h1 ▸ c₁.getVert_mem_support a.val) hpen₂_mem
        exact hqb_ne_u₁ h2
      · exact hpen₂_ne (h2.symm.trans (hS₂ _ hqb_mem (h2.symm ▸ hpen₂_mem)))
    have hnot_s : s(c₁.getVert a.val, q.getVert b.1.val) ∉ s := by
      intro hmem
      have hmem' : s(c₁.getVert a.val, q.getVert b.1.val) ∈
          ({s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)} : Set (Sym2 V)) := hs_eq ▸ hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
      rcases hmem' with h1 | h2
      · exact hne1 h1
      · exact hne2 h2
    have hadj_del : (G.deleteEdges s).Adj (c₁.getVert a.val) (q.getVert b.1.val) :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot_s⟩
    obtain ⟨p₁, hp₁, hp₁_sub⟩ := cycleWalk_subpath_in_tree hc₁ hs₁ (c₁.getVert a.val)
      (c₁.getVert_mem_support a.val)
    have hq_take_len : (q.takeUntil (q.getVert b.1.val) hqb_mem).length = b.1.val := by
      rw [SimpleGraph.Walk.length_takeUntil]
      have hblt : b.1.val < q.support.length := by rw [q.length_support]; exact b.1.isLt
      have hget : q.support[b.1.val] = q.getVert b.1.val := q.support_getElem_eq_getVert _
      rw [← hget]
      exact hq.support_nodup.idxOf_getElem b.1.val hblt
    have hq_take_sub : ∀ z ∈ (q.takeUntil (q.getVert b.1.val) hqb_mem).support, z ∈ q.support :=
      q.support_takeUntil_subset_support hqb_mem
    have hnot_nil : ¬(q.takeUntil (q.getVert b.1.val) hqb_mem).Nil := fun hnil ↦
      hqb_ne_u₁ hnil.eq.symm
    have hcases := tree_bridge_cross_adj_eq hT p₁ hp₁ SimpleGraph.Walk.nil
      SimpleGraph.Walk.IsPath.nil (q.takeUntil (q.getVert b.1.val) hqb_mem) (hq.takeUntil hqb_mem)
      (fun z _ hz ↦ by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz)
      (fun z hz _ ↦ by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz)
      (fun z hz₁ hz₂ ↦ ⟨rfl, hS₁ z (hq_take_sub z hz₂) (hp₁_sub z hz₁)⟩)
      hadj_del
    rcases hcases with ⟨_, _, hq0, _, _⟩ | ⟨_, hxu, _, _, hqt1⟩ | ⟨_, _, _, _, hqn⟩
    · simp at hq0
    · have ha0 : a = ⟨0, by omega⟩ := hinj₁ (hxu.trans c₁.getVert_zero.symm)
      have hb1 : b.1.val = 1 := by omega
      refine ⟨ha0, ?_⟩
      rw [SimpleGraph.pathGraph_adj]
      left
      exact hb1.symm
    · exact (hnot_nil hqn).elim
  · rintro ⟨rfl, hadj_p⟩
    rw [c₁.getVert_zero]
    rw [SimpleGraph.pathGraph_adj] at hadj_p
    have hb1 : b.1.val = 1 := by
      have : (0 : Fin (q.length + 1)).val = 0 := rfl
      omega
    have h1lt : 0 < q.length := by have := b.1.isLt; omega
    have hstep := q.adj_getVert_succ h1lt
    rw [q.getVert_zero, show (0 : ℕ) + 1 = b.1.val by omega] at hstep
    exact G.deleteEdges_le s hstep

private lemma adj_bridge_internal_iff {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ : V} {s : Set (Sym2 V)} (hT : (G.deleteEdges s).IsTree)
    {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₂ : c₂.IsCycle)
    (hs_eq : s = {s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)})
    {q : (G.deleteEdges s).Walk u₁ u₂} (hq : q.IsPath)
    (hS₂ : ∀ z ∈ q.support, z ∈ c₂.support → z = u₂)
    {b₁ b₂ : {w : Fin (q.length + 1) // w ≠ 0}} :
    G.Adj (q.getVert b₁.1.val) (q.getVert b₂.1.val) ↔
      (SimpleGraph.pathGraph (q.length + 1)).Adj b₁.1 b₂.1 := by
  constructor
  · intro hadj
    have hqb_ne_u₁ : ∀ b : {w : Fin (q.length + 1) // w ≠ 0}, q.getVert b.1.val ≠ u₁ :=
      fun b heq ↦ b.2 (Fin.ext (hq.getVert_injOn (Nat.le_of_lt_succ b.1.isLt) (Nat.zero_le _)
        (heq.trans q.getVert_zero.symm)))
    have hpen₂_mem : c₂.penultimate ∈ c₂.support := penultimate_mem_support_isCycle hc₂
    have hpen₂_ne : c₂.penultimate ≠ u₂ := (c₂.adj_penultimate hc₂.not_nil).ne
    have hnot_s : ∀ x y : {w : Fin (q.length + 1) // w ≠ 0},
        s(q.getVert x.1.val, q.getVert y.1.val) ∉ s := fun x y hmem ↦ by
      have hmem' : s(q.getVert x.1.val, q.getVert y.1.val) ∈
          ({s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)} : Set (Sym2 V)) := hs_eq ▸ hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
      rcases hmem' with heq | heq
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hqb_ne_u₁ y h2
        · exact hqb_ne_u₁ x h1
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hpen₂_ne (h1.symm.trans (hS₂ _ (q.getVert_mem_support x.1.val)
            (h1.symm ▸ hpen₂_mem)))
        · exact hpen₂_ne (h2.symm.trans (hS₂ _ (q.getVert_mem_support y.1.val)
            (h2.symm ▸ hpen₂_mem)))
    rw [SimpleGraph.pathGraph_adj]
    wlog hlt : b₁.1.val < b₂.1.val generalizing b₁ b₂
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with heq | hgt
      · exact absurd (congrArg q.getVert heq).symm hadj.ne
      · exact (this hadj.symm hgt).symm
    have hadj_del : (G.deleteEdges s).Adj (q.getVert b₁.1.val) (q.getVert b₂.1.val) :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot_s b₁ b₂⟩
    have hnot : ¬ b₁.1.val + 1 < b₂.1.val := fun hgt ↦
      hT.isAcyclic.not_adj_getVert_of_add_one_lt hq hgt (by omega) hadj_del
    left; omega
  · intro hadj_p
    rw [SimpleGraph.pathGraph_adj] at hadj_p
    rcases hadj_p with h1 | h2
    · have hlt : b₁.1.val < q.length := by have := b₂.1.isLt; omega
      have hstep := q.adj_getVert_succ hlt
      rw [show b₁.1.val + 1 = b₂.1.val by omega] at hstep
      exact G.deleteEdges_le s hstep
    · have hlt : b₂.1.val < q.length := by have := b₁.1.isLt; omega
      have hstep := q.adj_getVert_succ hlt
      rw [show b₂.1.val + 1 = b₁.1.val by omega] at hstep
      exact (G.deleteEdges_le s hstep).symm

private lemma adj_cycle_to_right_iff {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    {s : Set (Sym2 V)} (hs₁ : ∀ e ∈ c₁.dropLast.edges, e ∉ s)
    (hs₂ : ∀ e ∈ c₂.dropLast.edges, e ∉ s)
    (hs_eq : s = {s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)})
    (hT : (G.deleteEdges s).IsTree)
    {q : (G.deleteEdges s).Walk u₁ u₂} (hq : q.IsPath)
    (hS₁ : ∀ z ∈ q.support, z ∈ c₁.support → z = u₁)
    (hS₂ : ∀ z ∈ q.support, z ∈ c₂.support → z = u₂)
    (hinter : ∀ x ∈ c₁.support, x ∈ c₂.support → u₁ = u₂ ∧ x = u₁)
    {a : Fin c₁.length}
    {d : {w : Fin c₂.length // w ≠ ⟨0, by have := hc₂.three_le_length; omega⟩}} :
    G.Adj (c₁.getVert a.val) (c₂.getVert d.1.val) ↔
      (q.Nil ∧ a = ⟨0, by have := hc₁.three_le_length; omega⟩ ∧
        (SimpleGraph.cycleGraph c₂.length).Adj ⟨0, by have := hc₂.three_le_length; omega⟩ d.1) := by
  have hlen3₁ : 3 ≤ c₁.length := hc₁.three_le_length
  have hlen3₂ : 3 ≤ c₂.length := hc₂.three_le_length
  have : NeZero c₂.length := ⟨by omega⟩
  have h1val₂ : (1 : Fin c₂.length).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hinj₁ : Function.Injective (fun x : Fin c₁.length ↦ c₁.getVert x.val) := fun x y hxy ↦
    Fin.ext (hc₁.getVert_injOn' (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt) hxy)
  have hinj₂ : Function.Injective (fun x : Fin c₂.length ↦ c₂.getVert x.val) := fun x y hxy ↦
    Fin.ext (hc₂.getVert_injOn' (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt) hxy)
  have hadj_succ₂ : ∀ x : Fin c₂.length, G.Adj (c₂.getVert x.val) (c₂.getVert (x + 1).val) :=
    fun x ↦ by
      by_cases hlast : x.val + 1 < c₂.length
      · simpa [Fin.val_add, h1val₂, Nat.mod_eq_of_lt hlast] using c₂.adj_getVert_succ x.isLt
      · have hx1 : x + 1 = 0 := by
          ext; rw [Fin.val_add, h1val₂]; simp [show x.val + 1 = c₂.length by omega]
        have hget : c₂.getVert c₂.length = c₂.getVert 0 := by
          rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        simpa [hx1, ← hget, show x.val + 1 = c₂.length by omega] using c₂.adj_getVert_succ x.isLt
  have hconc₂ := SimpleGraph.Walk.concat_dropLast (c₂.adj_penultimate hc₂.not_nil)
  have hlen_drop₂ : c₂.dropLast.length = c₂.length - 1 := by
    have := congrArg SimpleGraph.Walk.length hconc₂
    rw [SimpleGraph.Walk.length_concat] at this; omega
  have hpen₂_eq : c₂.penultimate = c₂.getVert (c₂.length - 1) := by
    rw [← c₂.dropLast.getVert_length, hlen_drop₂, SimpleGraph.Walk.getVert_dropLast (by omega)]
  constructor
  · intro hadj
    have hd_mem : c₂.getVert d.1.val ∈ c₂.support := c₂.getVert_mem_support d.1.val
    have hd_ne_u₂ : c₂.getVert d.1.val ≠ u₂ := fun heq ↦
      d.2 (hinj₂ (heq.trans c₂.getVert_zero.symm))
    have hd_not_c₁ : c₂.getVert d.1.val ∉ c₁.support := fun hmem ↦
      hd_ne_u₂ (hinter _ hmem hd_mem |>.2.trans (hinter _ hmem hd_mem).1)
    have hne1 : s(c₁.getVert a.val, c₂.getVert d.1.val) ≠ s(c₁.penultimate, u₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have hd_u₁ : c₂.getVert d.1.val = u₁ := h2
        obtain ⟨rfl, _⟩ := hinter _ c₁.start_mem_support (hd_u₁ ▸ hd_mem)
        exact hd_ne_u₂ hd_u₁
      · exact hd_not_c₁ (h2 ▸ penultimate_mem_support_isCycle hc₁)
    by_cases hne2 : s(c₁.getVert a.val, c₂.getVert d.1.val) = s(c₂.penultimate, u₂)
    · rcases Sym2.eq_iff.mp hne2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; exact hd_ne_u₂ h2
      · have ha_u₂ : c₁.getVert a.val = u₂ := h1
        have hd_pen₂ : c₂.getVert d.1.val = c₂.penultimate := h2
        obtain ⟨hu12, ha_u1⟩ := hinter _ (c₁.getVert_mem_support a.val)
          (ha_u₂ ▸ c₂.start_mem_support)
        subst hu12
        have hqnil : q.Nil := hq.nil_iff_eq.mpr rfl
        have ha0 : a = ⟨0, by omega⟩ := hinj₁ (ha_u1.trans c₁.getVert_zero.symm)
        have hd_last : d.1 = ⟨c₂.length - 1, by omega⟩ := hinj₂ (hd_pen₂.trans hpen₂_eq)
        have hd_adj : (SimpleGraph.cycleGraph c₂.length).Adj ⟨0, by omega⟩ d.1 := by
          have hd1 : d.1 + 1 = 0 := by
            ext; rw [Fin.val_add, h1val₂, hd_last]; dsimp
            rw [Nat.sub_add_cancel (by omega : 1 ≤ c₂.length), Nat.mod_self]
          change (SimpleGraph.cycleGraph c₂.length).Adj 0 d.1
          rw [← hd1]
          exact (TauCeti.cycleGraph_adj_add_one hlen3₂ d.1).symm
        exact ⟨hqnil, ha0, hd_adj⟩
    · have hnot_s : s(c₁.getVert a.val, c₂.getVert d.1.val) ∉ s := by
        intro hmem
        have hmem' : s(c₁.getVert a.val, c₂.getVert d.1.val) ∈
            ({s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)} : Set (Sym2 V)) := hs_eq ▸ hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
        rcases hmem' with h1 | h2
        · exact hne1 h1
        · exact hne2 h2
      have hadj_del : (G.deleteEdges s).Adj (c₁.getVert a.val) (c₂.getVert d.1.val) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot_s⟩
      obtain ⟨p₁, hp₁, hp₁_sub⟩ := cycleWalk_subpath_in_tree hc₁ hs₁ (c₁.getVert a.val)
        (c₁.getVert_mem_support a.val)
      obtain ⟨p₂, hp₂, hp₂_sub⟩ := cycleWalk_subpath_in_tree hc₂ hs₂ (c₂.getVert d.1.val)
        hd_mem
      have hcases := tree_bridge_cross_adj_eq hT p₁ hp₁ q hq p₂ hp₂
        (fun z hz₁ hz₂ ↦ hS₁ z hz₂ (hp₁_sub z hz₁))
        (fun z hz₁ hz₂ ↦ hS₂ z hz₁ (hp₂_sub z hz₂))
        (fun z hz₁ hz₂ ↦ hinter z (hp₁_sub z hz₁) (hp₂_sub z hz₂))
        hadj_del
      rcases hcases with ⟨_, _, _, hdv, hp₂n⟩ | ⟨_, hxu, hqn, hu, _⟩ | ⟨_, _, _, _, hp₂n⟩
      · exact absurd hdv hd_ne_u₂
      · refine ⟨hqn, hinj₁ (hxu.trans c₁.getVert_zero.symm), ?_⟩
        have hadj_u₂ : G.Adj u₂ (c₂.getVert d.1.val) := by
          have hadj_u₁ : G.Adj u₁ (c₂.getVert d.1.val) := hxu ▸ hadj
          exact hu ▸ hadj_u₁
        have hstep : G.Adj (c₂.getVert (⟨0, by omega⟩ : Fin c₂.length).val)
            (c₂.getVert d.1.val) := by
          simpa [c₂.getVert_zero] using hadj_u₂
        exact (cycleWalk_induced_cycleGraph hc₂ hc₁
          (fun x hx₁ y hy₁ hx₂ hy₂ ↦ (hinter x hx₂ hx₁).2.trans (hinter y hy₂ hy₁).2.symm)
          hs₂ (by rw [hs_eq, Set.pair_comm]) hT).mp hstep
      · exact absurd hp₂n.eq.symm hd_ne_u₂
  · rintro ⟨hqn, rfl, hadj_c⟩
    have hu : u₁ = u₂ := hqn.eq
    have hstep : G.Adj (c₂.getVert (⟨0, by omega⟩ : Fin c₂.length).val) (c₂.getVert d.1.val) := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_c with hadd | hadd
      · rw [hadd]; exact hadj_succ₂ ⟨0, by omega⟩
      · change G.Adj (c₂.getVert (0 : Fin c₂.length).val) (c₂.getVert d.1.val)
        rw [show (0 : Fin c₂.length) = d.1 + 1 from hadd]
        exact (hadj_succ₂ d.1).symm
    have hstep' : G.Adj u₂ (c₂.getVert d.1.val) := by
      simpa [c₂.getVert_zero] using hstep
    have hstep'' : G.Adj u₁ (c₂.getVert d.1.val) := hu ▸ hstep'
    simpa [c₁.getVert_zero] using hstep''

private lemma adj_bridge_to_right_iff {V : Type*} {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    {s : Set (Sym2 V)} (hs₂ : ∀ e ∈ c₂.dropLast.edges, e ∉ s)
    (hs_eq : s = {s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)})
    (hT : (G.deleteEdges s).IsTree)
    {q : (G.deleteEdges s).Walk u₁ u₂} (hq : q.IsPath)
    (hS₁ : ∀ z ∈ q.support, z ∈ c₁.support → z = u₁)
    (hS₂ : ∀ z ∈ q.support, z ∈ c₂.support → z = u₂)
    (hinter : ∀ x ∈ c₁.support, x ∈ c₂.support → u₁ = u₂ ∧ x = u₁)
    {b : {w : Fin (q.length + 1) // w ≠ 0}}
    {d : {w : Fin c₂.length // w ≠ ⟨0, by have := hc₂.three_le_length; omega⟩}} :
    G.Adj (q.getVert b.1.val) (c₂.getVert d.1.val) ↔
      (b.1.val = q.length ∧
        (SimpleGraph.cycleGraph c₂.length).Adj ⟨0, by have := hc₂.three_le_length; omega⟩ d.1) := by
  classical
  have hlen3₂ : 3 ≤ c₂.length := hc₂.three_le_length
  have : NeZero c₂.length := ⟨by omega⟩
  have h1val₂ : (1 : Fin c₂.length).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hinj₂ : Function.Injective (fun x : Fin c₂.length ↦ c₂.getVert x.val) := fun x y hxy ↦
    Fin.ext (hc₂.getVert_injOn' (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt) hxy)
  have hadj_succ₂ : ∀ x : Fin c₂.length, G.Adj (c₂.getVert x.val) (c₂.getVert (x + 1).val) :=
    fun x ↦ by
      by_cases hlast : x.val + 1 < c₂.length
      · simpa [Fin.val_add, h1val₂, Nat.mod_eq_of_lt hlast] using c₂.adj_getVert_succ x.isLt
      · have hx1 : x + 1 = 0 := by
          ext; rw [Fin.val_add, h1val₂]; simp [show x.val + 1 = c₂.length by omega]
        have hget : c₂.getVert c₂.length = c₂.getVert 0 := by
          rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        simpa [hx1, ← hget, show x.val + 1 = c₂.length by omega] using c₂.adj_getVert_succ x.isLt
  have hconc₂ := SimpleGraph.Walk.concat_dropLast (c₂.adj_penultimate hc₂.not_nil)
  have hlen_drop₂ : c₂.dropLast.length = c₂.length - 1 := by
    have := congrArg SimpleGraph.Walk.length hconc₂
    rw [SimpleGraph.Walk.length_concat] at this; omega
  have hpen₂_eq : c₂.penultimate = c₂.getVert (c₂.length - 1) := by
    rw [← c₂.dropLast.getVert_length, hlen_drop₂, SimpleGraph.Walk.getVert_dropLast (by omega)]
  constructor
  · intro hadj
    have hqb_mem : q.getVert b.1.val ∈ q.support := q.getVert_mem_support b.1.val
    have hqb_ne_u₁ : q.getVert b.1.val ≠ u₁ := fun heq ↦
      b.2 (Fin.ext (hq.getVert_injOn (Nat.le_of_lt_succ b.1.isLt) (Nat.zero_le _)
        (heq.trans q.getVert_zero.symm)))
    have hd_mem : c₂.getVert d.1.val ∈ c₂.support := c₂.getVert_mem_support d.1.val
    have hd_ne_u₂ : c₂.getVert d.1.val ≠ u₂ := fun heq ↦
      d.2 (hinj₂ (heq.trans c₂.getVert_zero.symm))
    have hne1 : s(q.getVert b.1.val, c₂.getVert d.1.val) ≠ s(c₁.penultimate, u₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have hd_u₁ : c₂.getVert d.1.val = u₁ := h2
        obtain ⟨rfl, _⟩ := hinter _ c₁.start_mem_support (hd_u₁ ▸ hd_mem)
        exact hd_ne_u₂ hd_u₁
      · exact hqb_ne_u₁ h1
    by_cases hne2 : s(q.getVert b.1.val, c₂.getVert d.1.val) = s(c₂.penultimate, u₂)
    · rcases Sym2.eq_iff.mp hne2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; exact hd_ne_u₂ h2
      · have hqb_u₂ : q.getVert b.1.val = u₂ := h1
        have hd_pen₂ : c₂.getVert d.1.val = c₂.penultimate := h2
        have hbq : b.1.val = q.length :=
          hq.getVert_injOn (Nat.le_of_lt_succ b.1.isLt) (Nat.le_refl q.length)
            (hqb_u₂.trans q.getVert_length.symm)
        have hd_last : d.1 = ⟨c₂.length - 1, by omega⟩ := hinj₂ (hd_pen₂.trans hpen₂_eq)
        have hd_adj : (SimpleGraph.cycleGraph c₂.length).Adj ⟨0, by omega⟩ d.1 := by
          have hd1 : d.1 + 1 = 0 := by
            ext; rw [Fin.val_add, h1val₂, hd_last]; dsimp
            rw [Nat.sub_add_cancel (by omega : 1 ≤ c₂.length), Nat.mod_self]
          change (SimpleGraph.cycleGraph c₂.length).Adj 0 d.1
          rw [← hd1]
          exact (TauCeti.cycleGraph_adj_add_one hlen3₂ d.1).symm
        exact ⟨hbq, hd_adj⟩
    · have hnot_s : s(q.getVert b.1.val, c₂.getVert d.1.val) ∉ s := by
        intro hmem
        have hmem' : s(q.getVert b.1.val, c₂.getVert d.1.val) ∈
            ({s(c₁.penultimate, u₁), s(c₂.penultimate, u₂)} : Set (Sym2 V)) := hs_eq ▸ hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
        rcases hmem' with h1 | h2
        · exact hne1 h1
        · exact hne2 h2
      have hadj_del : (G.deleteEdges s).Adj (q.getVert b.1.val) (c₂.getVert d.1.val) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnot_s⟩
      let q_drop := q.dropUntil (q.getVert b.1.val) hqb_mem
      have hq_drop : q_drop.IsPath := hq.dropUntil hqb_mem
      have hq_drop_sub : ∀ z ∈ q_drop.support, z ∈ q.support :=
        q.support_dropUntil_subset_support hqb_mem
      obtain ⟨p₂, hp₂, hp₂_sub⟩ := cycleWalk_subpath_in_tree hc₂ hs₂ (c₂.getVert d.1.val)
        hd_mem
      have hcases := tree_bridge_cross_adj_eq hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
        q_drop hq_drop p₂ hp₂
        (fun z hz _ ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz)
        (fun z hz₁ hz₂ ↦ hS₂ z (hq_drop_sub z hz₁) (hp₂_sub z hz₂))
        (fun z hz₁ hz₂ ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz₁
          subst hz₁
          exact ⟨hS₂ _ hqb_mem (hp₂_sub _ hz₂), rfl⟩)
        hadj_del
      rcases hcases with ⟨_, _, _, hdv, hp₂n⟩ | ⟨_, hqb_eq, hqdn, hu_eq, _⟩ | ⟨_, _, hlen, _, _⟩
      · exact absurd hdv hd_ne_u₂
      · have hbq : b.1.val = q.length :=
          hq.getVert_injOn (Nat.le_of_lt_succ b.1.isLt) (Nat.le_refl q.length)
            (hu_eq.trans q.getVert_length.symm)
        have hstep : G.Adj (c₂.getVert (⟨0, by omega⟩ : Fin c₂.length).val)
            (c₂.getVert d.1.val) := by
          simpa [c₂.getVert_zero, ← hu_eq] using hadj
        exact ⟨hbq, (cycleWalk_induced_cycleGraph hc₂ hc₁
          (fun x hx₁ y hy₁ hx₂ hy₂ ↦ (hinter x hx₂ hx₁).2.trans (hinter y hy₂ hy₁).2.symm)
          hs₂ (by rw [hs_eq, Set.pair_comm]) hT).mp hstep⟩
      · simp at hlen
  · rintro ⟨hbq, hadj_c⟩
    have hqb : q.getVert b.1.val = c₂.getVert (⟨0, by omega⟩ : Fin c₂.length).val := by
      rw [hbq, q.getVert_length, show (⟨0, by omega⟩ : Fin c₂.length).val = 0 from rfl,
        c₂.getVert_zero]
    rw [hqb]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_c with hadd | hadd
    · rw [hadd]; exact hadj_succ₂ ⟨0, by omega⟩
    · change G.Adj (c₂.getVert (0 : Fin c₂.length).val) (c₂.getVert d.1.val)
      rw [show (0 : Fin c₂.length) = d.1 + 1 from hadd]
      exact (hadj_succ₂ d.1).symm

private lemma cycleGraph_adj_cast {m n : ℕ} (h : m = n) (i j : Fin m) :
    (SimpleGraph.cycleGraph m).Adj i j ↔
      (SimpleGraph.cycleGraph n).Adj (Fin.cast h i) (Fin.cast h j) := by
  subst h; rfl

/-- **Edge-disjoint cycles characterization (`main.tex:83-91, 325-327`)**: if `G` is a finite
bicyclic graph with two edge-disjoint simple cycles `γ₁` and `γ₂`, then there exist `k ≥ 1` and
an induced graph embedding `\infty(γ₁.length, k, γ₂.length) ↪g G`. -/
theorem exists_inftyGraph_embedding_of_disjoint_simpleCycles
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hBicyc : G.IsBicyclic) (γ₁ γ₂ : SimpleGraph.SimpleCycle G)
    (hdisj : Disjoint γ₁.edges γ₂.edges) :
    ∃ (k : ℕ) (hk : 1 ≤ k),
      Nonempty (inftyGraph γ₁.length k γ₂.length (by have := γ₁.three_le_length; omega) hk
        (by have := γ₂.three_le_length; omega) ↪g G) := by
  classical
  obtain ⟨u₁₀, c₁₀, hc₁₀, hc₁₀_eq⟩ := γ₁.exists_ofWalk_eq
  obtain ⟨u₂₀, c₂₀, hc₂₀, hc₂₀_eq⟩ := γ₂.exists_ofWalk_eq
  let e₁₀ := s(c₁₀.penultimate, u₁₀)
  let e₂₀ := s(c₂₀.penultimate, u₂₀)
  have he₁₀ : e₁₀ ∈ γ₁.edges :=
    hc₁₀_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
      (mem_edges_cycleWalk_of_isCycle hc₁₀).1
  have he₂₀ : e₂₀ ∈ γ₂.edges :=
    hc₂₀_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
      (mem_edges_cycleWalk_of_isCycle hc₂₀).1
  let T₀ := G.deleteEdges {e₁₀, e₂₀}
  have hT₀ : T₀.IsTree := isTree_deleteTwoCycleEdges hBicyc hdisj he₁₀ he₂₀
  let S₁ : Set V := {x | x ∈ c₁₀.support}
  let S₂ : Set V := {x | x ∈ c₂₀.support}
  have hpairs : (S₁ ×ˢ S₂).Nonempty := ⟨(u₁₀, u₂₀), c₁₀.start_mem_support, c₂₀.start_mem_support⟩
  have hfin : (S₁ ×ˢ S₂).Finite := Set.toFinite _
  obtain ⟨⟨v₁, v₂⟩, ⟨hv₁_mem, hv₂_mem⟩, hmin⟩ :=
    Set.exists_min_image (S₁ ×ˢ S₂) (fun p ↦ T₀.dist p.1 p.2) hfin hpairs
  obtain ⟨c₁, hc₁, hc₁_eq⟩ :=
    rotate_cycle_for_infty v₁ (mem_cycleEdges_of_mem_support hc₁₀ hv₁_mem |>
      fun ⟨e, he, hve⟩ ↦ ⟨e, hc₁₀_eq ▸ he, hve⟩)
  obtain ⟨c₂, hc₂, hc₂_eq⟩ :=
    rotate_cycle_for_infty v₂ (mem_cycleEdges_of_mem_support hc₂₀ hv₂_mem |>
      fun ⟨e, he, hve⟩ ↦ ⟨e, hc₂₀_eq ▸ he, hve⟩)
  have hc₁_len : c₁.length = γ₁.length := by
    rw [← SimpleGraph.SimpleCycle.length_ofWalk c₁ hc₁, hc₁_eq]
  have hc₂_len : c₂.length = γ₂.length := by
    rw [← SimpleGraph.SimpleCycle.length_ofWalk c₂ hc₂, hc₂_eq]
  let e₁ := s(c₁.penultimate, v₁)
  let e₂ := s(c₂.penultimate, v₂)
  have he₁ : e₁ ∈ γ₁.edges :=
    hc₁_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
      (mem_edges_cycleWalk_of_isCycle hc₁).1
  have he₂ : e₂ ∈ γ₂.edges :=
    hc₂_eq ▸ (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr
      (mem_edges_cycleWalk_of_isCycle hc₂).1
  let s : Set (Sym2 V) := {e₁, e₂}
  have hT : (G.deleteEdges s).IsTree := isTree_deleteTwoCycleEdges hBicyc hdisj he₁ he₂
  obtain ⟨hs₁, hs₂⟩ := cycle_edges_notMem_other hdisj hc₁ hc₂ hc₁_eq hc₂_eq
  have hsub₀ : ∀ x ∈ c₁₀.support, ∀ y ∈ c₁₀.support,
      x ∈ c₂₀.support → y ∈ c₂₀.support → x = y := by
    obtain ⟨hs₁₀, hs₂₀⟩ := cycle_edges_notMem_other hdisj hc₁₀ hc₂₀ hc₁₀_eq hc₂₀_eq
    exact cycle_supports_subsingleton_inter_of_disjoint hdisj hc₁₀ hc₂₀ hc₁₀_eq hc₂₀_eq
      hs₁₀ hs₂₀ hT₀
  have hS₁_eq : ∀ x, x ∈ c₁.support ↔ x ∈ c₁₀.support := fun x ↦ by
    have := SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff c₁₀ hc₁₀ c₁ hc₁ |>.mp
      (hc₁₀_eq.trans hc₁_eq.symm)
    rcases this with ⟨hw, rfl | rfl⟩
    · exact c₁₀.mem_support_rotate_iff v₁ hw
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact c₁₀.mem_support_rotate_iff v₁ hw
  have hS₂_eq : ∀ x, x ∈ c₂.support ↔ x ∈ c₂₀.support := fun x ↦ by
    have := SimpleGraph.SimpleCycle.ofWalk_eq_ofWalk_iff c₂₀ hc₂₀ c₂ hc₂ |>.mp
      (hc₂₀_eq.trans hc₂_eq.symm)
    rcases this with ⟨hw, rfl | rfl⟩
    · exact c₂₀.mem_support_rotate_iff v₂ hw
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact c₂₀.mem_support_rotate_iff v₂ hw
  have hsub : ∀ x ∈ c₁.support, ∀ y ∈ c₁.support,
      x ∈ c₂.support → y ∈ c₂.support → x = y := fun x hx₁ y hy₁ hx₂ hy₂ ↦
    hsub₀ x ((hS₁_eq x).mp hx₁) y ((hS₁_eq y).mp hy₁)
      ((hS₂_eq x).mp hx₂) ((hS₂_eq y).mp hy₂)
  obtain ⟨q₀, hq₀_path, hq₀_len⟩ := hT₀.connected.exists_path_of_dist v₁ v₂
  obtain ⟨hS₁₀, hS₂₀⟩ := path_shortest_endpoint_unique hv₁_mem hv₂_mem hmin q₀ hq₀_len
  have hS₁' : ∀ z ∈ q₀.support, z ∈ c₁.support → z = v₁ := fun z hz hzc ↦
    hS₁₀ z hz ((hS₁_eq z).mp hzc)
  have hS₂' : ∀ z ∈ q₀.support, z ∈ c₂.support → z = v₂ := fun z hz hzc ↦
    hS₂₀ z hz ((hS₂_eq z).mp hzc)
  have hq₀_not_s : ∀ e ∈ q₀.edges, e ∉ s := by
    intro e he hmem
    have hpen₁_ne : c₁.penultimate ≠ v₁ := (c₁.adj_penultimate hc₁.not_nil).ne
    have hpen₂_ne : c₂.penultimate ≠ v₂ := (c₂.adj_penultimate hc₂.not_nil).ne
    simp only [s, e₁, e₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact hpen₁_ne
        (hS₁' _ (q₀.fst_mem_support_of_mem_edges he) (penultimate_mem_support_isCycle hc₁))
    · exact hpen₂_ne
        (hS₂' _ (q₀.fst_mem_support_of_mem_edges he) (penultimate_mem_support_isCycle hc₂))
  let q_G : G.Walk v₁ v₂ := q₀.mapLe (G.deleteEdges_le {e₁₀, e₂₀})
  have hqG_edges : q_G.edges = q₀.edges := by simp [q_G, SimpleGraph.Walk.edges_map]
  have hqG_supp : q_G.support = q₀.support := by simp [q_G, SimpleGraph.Walk.support_map]
  have hqG_not_s : ∀ e ∈ q_G.edges, e ∉ s := fun e he ↦ hq₀_not_s e (hqG_edges ▸ he)
  let q : (G.deleteEdges s).Walk v₁ v₂ := q_G.toDeleteEdges s hqG_not_s
  have hq_path : q.IsPath :=
    (SimpleGraph.Walk.isPath_def _).mpr (by
      rw [SimpleGraph.Walk.support_transfer, hqG_supp]
      exact hq₀_path.support_nodup)
  have hq_supp : q.support = q₀.support := by
    rw [SimpleGraph.Walk.support_transfer, hqG_supp]
  have hS₁ : ∀ z ∈ q.support, z ∈ c₁.support → z = v₁ := fun z hz ↦
    hS₁' z (hq_supp ▸ hz)
  have hS₂ : ∀ z ∈ q.support, z ∈ c₂.support → z = v₂ := fun z hz ↦
    hS₂' z (hq_supp ▸ hz)
  have hinter : ∀ x ∈ c₁.support, x ∈ c₂.support → v₁ = v₂ ∧ x = v₁ := fun x hx₁ hx₂ ↦
    cycle_supports_inter_min hv₁_mem hv₂_mem hmin hT₀.connected hsub₀ x
      ((hS₁_eq x).mp hx₁) ((hS₂_eq x).mp hx₂)
  let k := q.length + 1
  have hk : 1 ≤ k := by omega
  have hp : 1 ≤ γ₁.length := by have := γ₁.three_le_length; omega
  have hq_pos : 1 ≤ γ₂.length := by have := γ₂.three_le_length; omega
  refine ⟨k, hk, ⟨?_⟩⟩
  let toFun : InftyVert γ₁.length k γ₂.length hk hq_pos → V
    | .inl (.inl a) => c₁.getVert a.val
    | .inl (.inr b) => q.getVert b.1.val
    | .inr d => c₂.getVert d.1.val
  have hinj₁ : Function.Injective (fun x : Fin γ₁.length ↦ c₁.getVert x.val) :=
    fun x y hxy ↦
      Fin.ext (hc₁.getVert_injOn' (Nat.le_sub_one_of_lt (hc₁_len.symm ▸ x.isLt))
        (Nat.le_sub_one_of_lt (hc₁_len.symm ▸ y.isLt)) hxy)
  have hinj_q : Function.Injective (fun x : Fin k ↦ q.getVert x.val) :=
    fun x y hxy ↦
      Fin.ext (hq_path.getVert_injOn (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ y.isLt) hxy)
  have hinj₂ : Function.Injective (fun x : Fin γ₂.length ↦ c₂.getVert x.val) :=
    fun x y hxy ↦
      Fin.ext (hc₂.getVert_injOn' (Nat.le_sub_one_of_lt (hc₂_len.symm ▸ x.isLt))
        (Nat.le_sub_one_of_lt (hc₂_len.symm ▸ y.isLt)) hxy)
  refine
    { toFun := toFun
      inj' := ?_
      map_rel_iff' := ?_ }
  · rintro ((a₁ | b₁) | d₁) ((a₂ | b₂) | d₂) h
    · exact congrArg (fun a : Fin γ₁.length ↦
        (Sum.inl (Sum.inl a) : InftyVert γ₁.length k γ₂.length hk hq_pos)) (hinj₁ h)
    · exfalso
      have hmem := q.getVert_mem_support b₂.1.val
      have hne : q.getVert b₂.1.val ≠ v₁ := fun heq ↦
        b₂.2 (Fin.ext (hq_path.getVert_injOn (Nat.le_of_lt_succ b₂.1.isLt) (Nat.zero_le _)
          (heq.trans q.getVert_zero.symm)))
      have hc1 : q.getVert b₂.1.val ∈ c₁.support := by
        change toFun (.inl (.inr b₂)) ∈ c₁.support
        rw [← h]; exact c₁.getVert_mem_support a₁.val
      exact hne (hS₁ _ hmem hc1)
    · exfalso
      have hd₂_ne : c₂.getVert d₂.1.val ≠ v₂ := fun heq ↦
        d₂.2 (Fin.ext (congrArg Fin.val (hinj₂ (heq.trans c₂.getVert_zero.symm))))
      have hc1 : c₂.getVert d₂.1.val ∈ c₁.support := by
        change toFun (.inr d₂) ∈ c₁.support
        rw [← h]; exact c₁.getVert_mem_support a₁.val
      obtain ⟨hv12, hx⟩ := hinter _ hc1 (c₂.getVert_mem_support d₂.1.val)
      exact hd₂_ne (hx.trans hv12)
    · exfalso
      have hmem := q.getVert_mem_support b₁.1.val
      have hne : q.getVert b₁.1.val ≠ v₁ := fun heq ↦
        b₁.2 (Fin.ext (hq_path.getVert_injOn (Nat.le_of_lt_succ b₁.1.isLt) (Nat.zero_le _)
          (heq.trans q.getVert_zero.symm)))
      have hc1 : q.getVert b₁.1.val ∈ c₁.support := by
        change toFun (.inl (.inr b₁)) ∈ c₁.support
        rw [h]; exact c₁.getVert_mem_support a₂.val
      exact hne (hS₁ _ hmem hc1)
    · exact congrArg (fun b : {w : Fin k // w ≠ 0} ↦
        (Sum.inl (Sum.inr b) : InftyVert γ₁.length k γ₂.length hk hq_pos))
        (Subtype.ext (hinj_q h))
    · exfalso
      have hd₂_ne : c₂.getVert d₂.1.val ≠ v₂ := fun heq ↦
        d₂.2 (Fin.ext (congrArg Fin.val (hinj₂ (heq.trans c₂.getVert_zero.symm))))
      have hqmem : c₂.getVert d₂.1.val ∈ q.support := by
        change toFun (.inr d₂) ∈ q.support
        rw [← h]; exact q.getVert_mem_support b₁.1.val
      exact hd₂_ne (hS₂ _ hqmem (c₂.getVert_mem_support d₂.1.val))
    · exfalso
      have hd₁_ne : c₂.getVert d₁.1.val ≠ v₂ := fun heq ↦
        d₁.2 (Fin.ext (congrArg Fin.val (hinj₂ (heq.trans c₂.getVert_zero.symm))))
      have hc1 : c₂.getVert d₁.1.val ∈ c₁.support := by
        change toFun (.inr d₁) ∈ c₁.support
        rw [h]; exact c₁.getVert_mem_support a₂.val
      obtain ⟨hv12, hx⟩ := hinter _ hc1 (c₂.getVert_mem_support d₁.1.val)
      exact hd₁_ne (hx.trans hv12)
    · exfalso
      have hd₁_ne : c₂.getVert d₁.1.val ≠ v₂ := fun heq ↦
        d₁.2 (Fin.ext (congrArg Fin.val (hinj₂ (heq.trans c₂.getVert_zero.symm))))
      have hqmem : c₂.getVert d₁.1.val ∈ q.support := by
        change toFun (.inr d₁) ∈ q.support
        rw [h]; exact q.getVert_mem_support b₂.1.val
      exact hd₁_ne (hS₂ _ hqmem (c₂.getVert_mem_support d₁.1.val))
    · exact congrArg (fun d : {w : Fin γ₂.length // w ≠ ⟨0, hq_pos⟩} ↦
        (Sum.inr d : InftyVert γ₁.length k γ₂.length hk hq_pos))
        (Subtype.ext (hinj₂ h))
  · rintro ((a₁ | b₁) | d₁) ((a₂ | b₂) | d₂)
    · rw [inftyGraph_adj_inl_inl_inl_inl]
      have hcyc := cycleWalk_induced_cycleGraph hc₁ hc₂ hsub hs₁ rfl hT
        (i := Fin.cast hc₁_len.symm a₁) (j := Fin.cast hc₁_len.symm a₂)
      exact hcyc.trans (cycleGraph_adj_cast hc₁_len _ _)
    · rw [inftyGraph_adj_inl_inl_inl_inr]
      have hadj := adj_cycle_to_bridge_iff hc₁ hc₂ hs₁ rfl hT hq_path hS₁ hS₂ hinter
        (a := Fin.cast hc₁_len.symm a₁) (b := b₂)
      simpa [toFun, hc₁_len, k, Fin.ext_iff] using hadj
    · rw [inftyGraph_adj_inl_inr]
      have hadj := adj_cycle_to_right_iff hc₁ hc₂ hs₁ hs₂ rfl hT hq_path hS₁ hS₂ hinter
        (a := Fin.cast hc₁_len.symm a₁) (d := ⟨Fin.cast hc₂_len.symm d₂.1, fun h0 ↦
          d₂.2 (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h0))⟩)
      change G.Adj (c₁.getVert (Fin.cast hc₁_len.symm a₁).val)
        (c₂.getVert (Fin.cast hc₂_len.symm d₂.1).val) ↔ _
      rw [hadj]
      constructor
      · rintro ⟨hqn, ha0, hadj_c⟩
        have hq0 : q.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hqn
        have hk1 : k = 1 := by omega
        refine ⟨?_, ?_⟩
        · simp only [inftyJoinVert_def, hk1, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val ha0))
        · exact (cycleGraph_adj_cast hc₂_len _ _).mp hadj_c
      · rintro ⟨hj, hadj_c⟩
        by_cases hk1 : k = 1
        · have hq0 : q.length = 0 := by omega
          have hqn : q.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hq0
          simp only [inftyJoinVert_def, hk1, ↓reduceDIte, Sum.inl.injEq] at hj
          refine ⟨hqn, Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hj), ?_⟩
          exact (cycleGraph_adj_cast hc₂_len.symm _ _).mp hadj_c
        · simp [inftyJoinVert_def, hk1] at hj
    · rw [inftyGraph_adj_inl_inr_inl_inl, G.adj_comm]
      have hadj := adj_cycle_to_bridge_iff hc₁ hc₂ hs₁ rfl hT hq_path hS₁ hS₂ hinter
        (a := Fin.cast hc₁_len.symm a₂) (b := b₁)
      simpa [toFun, hc₁_len, k, Fin.ext_iff] using hadj
    · rw [inftyGraph_adj_inl_inr_inl_inr]
      exact adj_bridge_internal_iff hT hc₂ rfl hq_path hS₂ (b₁ := b₁) (b₂ := b₂)
    · rw [inftyGraph_adj_inl_inr]
      have hadj := adj_bridge_to_right_iff hc₁ hc₂ hs₂ rfl hT hq_path hS₁ hS₂ hinter
        (b := b₁) (d := ⟨Fin.cast hc₂_len.symm d₂.1, fun h0 ↦
          d₂.2 (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h0))⟩)
      change G.Adj (q.getVert b₁.1.val) (c₂.getVert (Fin.cast hc₂_len.symm d₂.1).val) ↔ _
      rw [hadj]
      constructor
      · rintro ⟨hbq, hadj_c⟩
        have hk2 : k ≠ 1 := by
          have hb_pos : 0 < b₁.1.val := Nat.pos_of_ne_zero (fun h0 ↦ b₁.2 (Fin.ext h0))
          have hlt := b₁.1.isLt
          omega
        refine ⟨?_, ?_⟩
        · simp only [inftyJoinVert_def, hk2, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simp [k, hbq])))
        · exact (cycleGraph_adj_cast hc₂_len _ _).mp hadj_c
      · rintro ⟨hj, hadj_c⟩
        by_cases hk1 : k = 1
        · simp [inftyJoinVert_def, hk1] at hj
        · simp only [inftyJoinVert_def, hk1, ↓reduceDIte, Sum.inr.injEq] at hj
          have hval := congrArg (fun x : {w : Fin k // w ≠ ⟨0, hk⟩} ↦ x.1.val) hj
          dsimp at hval
          refine ⟨by omega, ?_⟩
          exact (cycleGraph_adj_cast hc₂_len.symm _ _).mp hadj_c
    · rw [inftyGraph_adj_inr_inl, G.adj_comm]
      have hadj := adj_cycle_to_right_iff hc₁ hc₂ hs₁ hs₂ rfl hT hq_path hS₁ hS₂ hinter
        (a := Fin.cast hc₁_len.symm a₂) (d := ⟨Fin.cast hc₂_len.symm d₁.1, fun h0 ↦
          d₁.2 (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h0))⟩)
      change G.Adj (c₁.getVert (Fin.cast hc₁_len.symm a₂).val)
        (c₂.getVert (Fin.cast hc₂_len.symm d₁.1).val) ↔ _
      rw [hadj]
      constructor
      · rintro ⟨hqn, ha0, hadj_c⟩
        have hq0 : q.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hqn
        have hk1 : k = 1 := by omega
        refine ⟨?_, ?_⟩
        · simp only [inftyJoinVert_def, hk1, ↓reduceDIte]
          exact congrArg Sum.inl (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val ha0))
        · exact (cycleGraph_adj_cast hc₂_len _ _).mp hadj_c
      · rintro ⟨hj, hadj_c⟩
        by_cases hk1 : k = 1
        · have hq0 : q.length = 0 := by omega
          have hqn : q.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hq0
          simp only [inftyJoinVert_def, hk1, ↓reduceDIte, Sum.inl.injEq] at hj
          refine ⟨hqn, Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hj), ?_⟩
          exact (cycleGraph_adj_cast hc₂_len.symm _ _).mp hadj_c
        · simp [inftyJoinVert_def, hk1] at hj
    · rw [inftyGraph_adj_inr_inl, G.adj_comm]
      have hadj := adj_bridge_to_right_iff hc₁ hc₂ hs₂ rfl hT hq_path hS₁ hS₂ hinter
        (b := b₂) (d := ⟨Fin.cast hc₂_len.symm d₁.1, fun h0 ↦
          d₁.2 (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h0))⟩)
      change G.Adj (q.getVert b₂.1.val) (c₂.getVert (Fin.cast hc₂_len.symm d₁.1).val) ↔ _
      rw [hadj]
      constructor
      · rintro ⟨hbq, hadj_c⟩
        have hk2 : k ≠ 1 := by
          have hb_pos : 0 < b₂.1.val := Nat.pos_of_ne_zero (fun h0 ↦ b₂.2 (Fin.ext h0))
          have hlt := b₂.1.isLt
          omega
        refine ⟨?_, ?_⟩
        · simp only [inftyJoinVert_def, hk2, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simp [k, hbq])))
        · exact (cycleGraph_adj_cast hc₂_len _ _).mp hadj_c
      · rintro ⟨hj, hadj_c⟩
        by_cases hk1 : k = 1
        · simp [inftyJoinVert_def, hk1] at hj
        · simp only [inftyJoinVert_def, hk1, ↓reduceDIte, Sum.inr.injEq] at hj
          have hval := congrArg (fun x : {w : Fin k // w ≠ ⟨0, hk⟩} ↦ x.1.val) hj
          dsimp at hval
          refine ⟨by omega, ?_⟩
          exact (cycleGraph_adj_cast hc₂_len.symm _ _).mp hadj_c
    · rw [inftyGraph_adj_inr_inr]
      have hcyc := cycleWalk_induced_cycleGraph hc₂ hc₁
        (fun x hx₁ y hy₁ hx₂ hy₂ ↦ hsub x hx₂ y hy₂ hx₁ hy₁) hs₂
        (by rw [Set.pair_comm]) hT
        (i := Fin.cast hc₂_len.symm d₁.1) (j := Fin.cast hc₂_len.symm d₂.1)
      exact hcyc.trans (cycleGraph_adj_cast hc₂_len _ _)

end DisjointCyclesCharacterization

end Papers.arxiv_1308_2281
