module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingqing Zhai, Huiqiu Lin, Shicai Gong, "Spectral conditions for the existence of specified paths
and cycles in graphs", arXiv:1309.6700 (v1, 2013-09-25), https://arxiv.org/abs/1309.6700.
Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Section 1 Notations and Structural/Spectral Tools for `arXiv:1309.6700`

This module formalizes the core Section 1 notations and reusable structural and matrix-spectral
tools for Zhai--Lin--Gong (`arXiv:1309.6700v1`), building on `Mathlib` and
`PaperLib.Combinatorics.SimpleGraph.Spanner.Basic`:

1. **Distance layers `N^d(u)`** (re-exporting `SimpleGraph.metricSphereFinset` and its basic API
   from `PaperLib.Combinatorics.SimpleGraph.Spanner.Basic`): `metricSphereFinset_zero`,
   `metricSphereFinset_one`, `pairwise_disjoint_metricSphereFinset`,
   `not_adj_of_edist_eq_of_isBipartite`, `not_adj_within_metricSphereFinset_of_isBipartite`,
   `isIndepSet_metricSphereFinset_of_isBipartite`, `edist_adj_cases`, `edist_adj_of_isBipartite`,
   `eq_self_or_mem_metricSphereFinset_two_of_adj_of_isBipartite`,
   `exists_adj_metricSphereFinset_of_succ`, `mem_metricBallFinset_two_iff`,
   `nonempty_metricSphereFinset_of_le_edist`,
   `card_neighborFinset_add_card_metricSphereFinset_two_le`,
   `card_neighborFinset_add_card_metricSphereFinset_two_eq_iff`.
2. **Cross-edge count `e(V₁, V₂)`**: `crossEdgeCount`, `crossEdgeCount_def`,
   `crossEdgeCount_comm`, `crossEdgeCount_empty_left`, `crossEdgeCount_empty_right`,
   `crossEdgeCount_le_card_mul_card`, `crossEdgeCount_le_card_edgeFinset`,
   `crossEdgeCount_mono_left`, `crossEdgeCount_mono_right`, `crossEdgeCount_eq_sum_card_filter`,
   `crossEdgeCount_eq_sum_card_filter'`,
   `crossEdgeCount_eq_card_edgeFinset_of_isBipartiteWith`,
   `isBipartiteWith_induce_union_of_isIndepSet`, `card_edgeFinset_induce_union_eq_crossEdgeCount`,
   `crossEdgeCount_erase_add`, `crossEdgeCount_erase_right_add`, `crossEdgeCount_union_left`,
   `crossEdgeCount_union_right`, `crossEdgeCount_biUnion_eq_sum`,
   `crossEdgeCount_eq_sum_connectedComponent`, `card_edgeFinset_eq_sum_connectedComponent`.
3. **Bipartite `A(G)^2` row-sum and eigenvalue identities**: `sum_adjMatrix_sq_row_eq_sum_degree`,
   `sum_adjMatrix_sq_row_eq_of_isBipartite`, `adjSpectralRadius_sq_sub_mul_sum_eq`.
4. **Paths with endpoints in `X` & bipartite alternation**: `HasPathEndpointsIn`,
   `hasPathEndpointsIn_def`, `hasPathEndpointsIn_iff`, `hasPathEndpointsIn_zero`,
   `hasPathEndpointsIn_iff_exists_walk`, `HasPathEndpointsIn.isContained`,
   `HasPathEndpointsIn.mono`, `not_hasPathEndpointsIn_induce_of_free_cycleGraph`,
   `IsBipartiteWith.walk_mem_parts`, `IsBipartiteWith.countP_support_eq_of_mem_left_left`,
   `IsBipartiteWith.countP_support_eq_of_mem_right_right`,
   `IsBipartiteWith.countP_support_eq_of_mem_left_right`, `IsBipartiteWith.countP_support_le`,
   `Walk.IsPath.card_filter_mem_support_eq_countP`, `IsBipartiteWith.card_filter_mem_support_le`.
5. **Complete bipartite edge count and cycle/path freeness**:
   `card_edgeFinset_completeBipartiteGraph`, `card_edgeFinset_completeBipartiteGraph_fin`,
   `free_cycleGraph_odd_of_isBipartite`, `free_cycleGraph_completeBipartiteGraph_of_lt`,
   `free_cycleGraph_completeBipartiteGraph_fin_of_lt`, `free_pathGraph_completeBipartiteGraph`,
   `free_pathGraph_completeBipartiteGraph_fin`,
   `free_pathGraph_two_mul_add_two_completeBipartiteGraph_fin`,
   `free_pathGraph_two_mul_add_three_completeBipartiteGraph_fin`, `free_of_card_lt`,
   `free_sum_of_connected`, `free_pathGraph_five_completeBipartiteGraph_two_two_sum_bot_one`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (`N^d(u)`, `e(V₁, V₂)`,
`H`-freeness, `P_t`, `C_t`, bipartite path parity, `K_{k,n-k}` and `K_{2,2} ∪ K_1` freeness)
and Section 2 (`(A(G)^2)_u`, `b(u)` row-sum identity, and eigenvalue quadratic identity).

## Formalization Notes

In `main.tex` (`arXiv:1309.6700v1`), lines 342--343 state that if `G` is `C_{2k+2}`-free then `G`
does not contain a copy of `P_{2k+1}` with both endpoints in `N(u)`. A `P_{2k+1}` in `G` with both
endpoints in `N(u)` may pass through `u` (e.g., for `k = 2`, the 5-vertex `C_6`-free bipartite graph
`X = {u, z}`, `Y = {x, b, y}` with edges `u-x, u-b, u-y, b-z, z-y` contains `x-u-b-z-y`), whereas
the `u`-avoiding induced subgraph `G.induce S` (`u ∉ S`, such as `G[N(u) ∪ N^2(u)]` or `G - u`)
cannot contain `P_{2k+1}` with both endpoints in `N(u)`
(`Papers.arxiv_1309_6700.not_hasPathEndpointsIn_induce_of_free_cycleGraph`).
-/

public section

namespace Papers.arxiv_1309_6700

open SimpleGraph Finset
open scoped Matrix

/-! ### 1. Distance Layers `N^d(u)` (`metricSphereFinset`) -/

section DistanceLayers

variable {V : Type*}

/-- The metric sphere of radius `0` around `u` is the singleton `{u}`. -/
@[simp]
theorem metricSphereFinset_zero [Fintype V] (G : SimpleGraph V) (u : V) :
    G.metricSphereFinset u 0 = {u} := by
  ext v; simp only [mem_metricSphereFinset_iff, Nat.cast_zero, edist_eq_zero_iff,
    Finset.mem_singleton]; exact eq_comm

/-- The metric sphere of radius `1` around `u` is `G.neighborFinset u`. -/
@[simp]
theorem metricSphereFinset_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.metricSphereFinset u 1 = G.neighborFinset u := by ext v; simp [mem_neighborFinset]

/-- Metric spheres around a common center `u` at distinct radii are pairwise disjoint. -/
theorem pairwise_disjoint_metricSphereFinset [Fintype V] (G : SimpleGraph V) (u : V) :
    Pairwise (Function.onFun Disjoint (G.metricSphereFinset u)) :=
  fun _ _ h ↦ G.disjoint_metricSphereFinset h

/-- In a bipartite graph, no two vertices at the same finite distance from `u` are adjacent. -/
theorem not_adj_of_edist_eq_of_isBipartite {G : SimpleGraph V} (hbip : G.IsBipartite)
    {u x y : V} {d : ℕ} (hx : G.edist u x = (d : ℕ∞)) (hy : G.edist u y = (d : ℕ∞)) :
    ¬ G.Adj x y := by
  obtain ⟨px, hpx⟩ := exists_walk_of_edist_eq_coe hx
  obtain ⟨py, hpy⟩ := exists_walk_of_edist_eq_coe hy
  intro hadj
  have hev := isBipartite_iff_forall_walk_even_length.mp hbip u
    ((px.concat hadj).append py.reverse)
  have hlen : ((px.concat hadj).append py.reverse).length = 2 * d + 1 := by simp [hpx, hpy]; omega
  exact Nat.not_even_two_mul_add_one d (hlen ▸ hev)

/-- In a finite bipartite graph, no two vertices in `G.metricSphereFinset u d` are adjacent. -/
theorem not_adj_within_metricSphereFinset_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (u : V) (d : ℕ) {x y : V}
    (hx : x ∈ G.metricSphereFinset u d) (hy : y ∈ G.metricSphereFinset u d) : ¬ G.Adj x y :=
  not_adj_of_edist_eq_of_isBipartite hbip
    (mem_metricSphereFinset_iff.mp hx) (mem_metricSphereFinset_iff.mp hy)

/-- In a finite bipartite graph, every distance sphere `G.metricSphereFinset u d` (in particular
`N(u)` for `d = 1` and `N^2(u)` for `d = 2`) is an independent set. -/
theorem isIndepSet_metricSphereFinset_of_isBipartite [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (u : V) (d : ℕ) :
    G.IsIndepSet (G.metricSphereFinset u d : Set V) :=
  fun _ hx _ hy _ ↦ not_adj_within_metricSphereFinset_of_isBipartite hbip u d hx hy

/-- Stepping across an edge from a vertex at finite distance `d` from `u` reaches distance `d - 1`,
`d`, or `d + 1`. -/
theorem edist_adj_cases {G : SimpleGraph V} {u x y : V} {d : ℕ}
    (hx : G.edist u x = (d : ℕ∞)) (hadj : G.Adj x y) :
    (1 ≤ d ∧ G.edist u y = ((d - 1 : ℕ) : ℕ∞)) ∨
      G.edist u y = (d : ℕ∞) ∨ G.edist u y = ((d + 1 : ℕ) : ℕ∞) := by
  have h1 : G.edist u y ≤ (d : ℕ∞) + 1 :=
    G.edist_triangle.trans (by rw [hx, edist_eq_one_iff_adj.mpr hadj])
  have hne : G.edist u y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist u y = (s : ℕ∞) :=
    ⟨(G.edist u y).toNat, (ENat.natCast_toNat hne).symm⟩
  have h2 : (d : ℕ∞) ≤ (s : ℕ∞) + 1 :=
    hx.symm.le.trans (G.edist_triangle.trans (by rw [hs, edist_eq_one_iff_adj.mpr hadj.symm]))
  have hs1 : s ≤ d + 1 := by rw [hs] at h1; exact_mod_cast h1
  have hs2 : d ≤ s + 1 := by exact_mod_cast h2
  rcases (by omega : (1 ≤ d ∧ s = d - 1) ∨ s = d ∨ s = d + 1) with ⟨hd, rfl⟩ | rfl | rfl
  exacts [Or.inl ⟨hd, hs⟩, Or.inr (Or.inl hs), Or.inr (Or.inr hs)]

/-- In a bipartite graph, stepping across an edge from a vertex at finite distance `d` from `u`
changes the distance to `d - 1` (when `1 ≤ d`) or `d + 1`. -/
theorem edist_adj_of_isBipartite {G : SimpleGraph V} (hbip : G.IsBipartite) {u x y : V} {d : ℕ}
    (hx : G.edist u x = (d : ℕ∞)) (hadj : G.Adj x y) :
    (1 ≤ d ∧ G.edist u y = ((d - 1 : ℕ) : ℕ∞)) ∨ G.edist u y = ((d + 1 : ℕ) : ℕ∞) := by
  rcases edist_adj_cases hx hadj with h | h | h
  exacts [Or.inl h, False.elim (not_adj_of_edist_eq_of_isBipartite hbip hx h hadj), Or.inr h]

/-- In a finite bipartite graph, every neighbor `y` of a neighbor `x` of `u` is either `u` itself
or lies in `G.metricSphereFinset u 2`. -/
theorem eq_self_or_mem_metricSphereFinset_two_of_adj_of_isBipartite [Fintype V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {u x y : V} (hux : G.Adj u x) (hxy : G.Adj x y) :
    y = u ∨ y ∈ G.metricSphereFinset u 2 := by
  have hx : G.edist u x = (1 : ℕ) := by simpa using edist_eq_one_iff_adj.mpr hux
  rcases edist_adj_of_isBipartite hbip hx hxy with ⟨_, hy⟩ | hy
  · left; simp only [Nat.sub_self, Nat.cast_zero, edist_eq_zero_iff] at hy; exact hy.symm
  · right; simpa [mem_metricSphereFinset_iff] using hy

/-- Every vertex at distance `d + 1` from `u` has an adjacent predecessor at distance `d` from
`u`. -/
theorem exists_adj_metricSphereFinset_of_succ [Fintype V] {G : SimpleGraph V} {u y : V} {d : ℕ}
    (hy : y ∈ G.metricSphereFinset u (d + 1)) :
    ∃ x ∈ G.metricSphereFinset u d, G.Adj x y := by
  have hed : G.edist u y = ((d + 1 : ℕ) : ℕ∞) := mem_metricSphereFinset_iff.mp hy
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hed
  have hnil : ¬ p.Nil := fun h ↦ by have := h.length_eq_zero; omega
  refine ⟨p.penultimate, mem_metricSphereFinset_iff.mpr (le_antisymm ?_ ?_), p.adj_penultimate hnil⟩
  · simpa [Walk.length_dropLast, hp] using (p.dropLast.edist_le : G.edist u p.penultimate ≤ _)
  · have htri : ((d + 1 : ℕ) : ℕ∞) ≤ G.edist u p.penultimate + 1 :=
      hed.symm.le.trans (G.edist_triangle.trans
        (by rw [edist_eq_one_iff_adj.mpr (p.adj_penultimate hnil)]))
    cases h : G.edist u p.penultimate with
    | top => exact le_top
    | coe s =>
      rw [h] at htri; have : d + 1 ≤ s + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : d ≤ s)

/-- Membership in the closed metric ball of radius `2` splits into `{u}`, `N(u)`, and `N^2(u)`. -/
theorem mem_metricBallFinset_two_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} :
    v ∈ G.metricBallFinset u 2 ↔
      v = u ∨ v ∈ G.neighborFinset u ∨ v ∈ G.metricSphereFinset u 2 := by
  rw [mem_metricBallFinset_iff, mem_neighborFinset, mem_metricSphereFinset_iff]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hv
    obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist u v = (s : ℕ∞) :=
      ⟨(G.edist u v).toNat, (ENat.natCast_toNat hne).symm⟩
    have hs2 : s ≤ 2 := by rw [hs] at hv; exact_mod_cast hv
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · left; simp only [Nat.cast_zero, edist_eq_zero_iff] at hs; exact hs.symm
    · right; left; simpa only [Nat.cast_one, edist_eq_one_iff_adj] using hs
    · right; right; exact hs
  · rintro (rfl | h | h)
    exacts [by simp, (edist_eq_one_iff_adj.mpr h).le.trans (by decide), h.le]

/-- If `G.Reachable u v` and `(d : ℕ∞) ≤ G.edist u v`, then `G.metricSphereFinset u d` is
nonempty. -/
theorem nonempty_metricSphereFinset_of_le_edist [Fintype V] {G : SimpleGraph V} {u v : V} {d : ℕ}
    (hreach : G.Reachable u v) (hle : (d : ℕ∞) ≤ G.edist u v) :
    (G.metricSphereFinset u d).Nonempty := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hdist : G.edist u v = (p.length : ℕ∞) := by rw [hp, hreach.coe_dist_eq_edist]
  have hd_len : d ≤ p.length := by rw [hdist] at hle; exact_mod_cast hle
  refine ⟨p.getVert d, mem_metricSphereFinset_iff.mpr (le_antisymm ?_ ?_)⟩
  · exact ((p.take d).edist_le).trans (by simp [Walk.take_length, hd_len])
  · have htri : G.edist u v ≤ G.edist u (p.getVert d) + G.edist (p.getVert d) v := G.edist_triangle
    have hdrop : G.edist (p.getVert d) v ≤ ((p.length - d : ℕ) : ℕ∞) := by
      simpa [Walk.drop_length] using (p.drop d).edist_le
    have hsum := htri.trans (add_le_add le_rfl hdrop)
    cases h : G.edist u (p.getVert d) with
    | top => exact le_top
    | coe s =>
      rw [h, hdist] at hsum; have : p.length ≤ s + (p.length - d) := by exact_mod_cast hsum
      exact_mod_cast (by omega : d ≤ s)

private lemma card_insert_neighborFinset_union_metricSphereFinset_two [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (insert u (G.neighborFinset u ∪ G.metricSphereFinset u 2)).card =
      1 + ((G.neighborFinset u).card + (G.metricSphereFinset u 2).card) := by
  have h01 : Disjoint ({u} : Finset V) (G.neighborFinset u) := by
    rw [← metricSphereFinset_zero, ← metricSphereFinset_one]
    exact G.disjoint_metricSphereFinset (by decide)
  have h02 : Disjoint ({u} : Finset V) (G.metricSphereFinset u 2) := by
    rw [← metricSphereFinset_zero]; exact G.disjoint_metricSphereFinset (by decide)
  have h12 : Disjoint (G.neighborFinset u) (G.metricSphereFinset u 2) := by
    rw [← metricSphereFinset_one]; exact G.disjoint_metricSphereFinset (by decide)
  rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp
    (Finset.disjoint_union_right.mpr ⟨h01, h02⟩) (Finset.mem_singleton_self u)),
    Finset.card_union_of_disjoint h12]; omega

/-- In a finite graph, `|N(u)| + |N^2(u)| ≤ |V| - 1`. -/
theorem card_neighborFinset_add_card_metricSphereFinset_two_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (G.neighborFinset u).card + (G.metricSphereFinset u 2).card ≤ Fintype.card V - 1 := by
  classical
  have hsub := Finset.card_le_univ (insert u (G.neighborFinset u ∪ G.metricSphereFinset u 2))
  rw [card_insert_neighborFinset_union_metricSphereFinset_two] at hsub; omega

/-- For any vertex `u` in a finite graph, `|N(u)| + |N^2(u)| = |V| - 1` iff every vertex lies in
`{u} ∪ N(u) ∪ N^2(u)`. -/
theorem card_neighborFinset_add_card_metricSphereFinset_two_eq_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (G.neighborFinset u).card + (G.metricSphereFinset u 2).card = Fintype.card V - 1 ↔
      ∀ v : V, v = u ∨ v ∈ G.neighborFinset u ∨ v ∈ G.metricSphereFinset u 2 := by
  classical
  let S : Finset V := insert u (G.neighborFinset u ∪ G.metricSphereFinset u 2)
  have hS_card := card_insert_neighborFinset_union_metricSphereFinset_two G u
  change S.card = 1 + ((G.neighborFinset u).card + (G.metricSphereFinset u 2).card) at hS_card
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  refine ⟨fun heq v ↦ ?_, fun hall ↦ ?_⟩
  · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
    have hv : v ∈ S := hSuniv ▸ Finset.mem_univ v
    simpa [S, Finset.mem_insert, Finset.mem_union] using hv
  · have hSuniv : S = Finset.univ := Finset.ext fun v ↦ by
      simpa [S, Finset.mem_insert, Finset.mem_union] using hall v
    have hc : S.card = Fintype.card V := by rw [hSuniv, Finset.card_univ]
    omega
end DistanceLayers

/-! ### 2. Cross-Edge Count `e(V₁, V₂)` (`crossEdgeCount`) -/

section CrossEdgeCount
variable {V : Type*}

/-- The number `e(V₁, V₂)` of edges of `G` with one endpoint in `V₁` and the other in `V₂`. -/
@[nolint defsWithUnderscore]
noncomputable def crossEdgeCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) : ℕ := by
  classical exact (G.edgeFinset.filter fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)).card

/-- Definitional expansion of `crossEdgeCount`. -/
lemma crossEdgeCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) [DecidablePred fun e : Sym2 V ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)] :
    crossEdgeCount G V₁ V₂ =
      (G.edgeFinset.filter fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)).card := by
  classical dsimp only [crossEdgeCount]; congr 1; ext e; simp

/-- Cross-edge count is symmetric in the two vertex sets. -/
theorem crossEdgeCount_comm (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) : crossEdgeCount G V₁ V₂ = crossEdgeCount G V₂ V₁ := by
  classical
  rw [crossEdgeCount_def, crossEdgeCount_def]; congr 1; ext e
  simp only [Finset.mem_filter, mem_edgeFinset, and_congr_right_iff]
  exact fun _ ↦ ⟨fun ⟨u, hu, v, hv, he⟩ ↦ ⟨v, hv, u, hu, he.trans Sym2.eq_swap⟩,
    fun ⟨v, hv, u, hu, he⟩ ↦ ⟨u, hu, v, hv, he.trans Sym2.eq_swap⟩⟩

/-- Cross-edge count with an empty left set is `0`. -/
@[simp]
theorem crossEdgeCount_empty_left (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (V₂ : Finset V) : crossEdgeCount G ∅ V₂ = 0 := by classical simp [crossEdgeCount_def]

/-- Cross-edge count with an empty right set is `0`. -/
@[simp]
theorem crossEdgeCount_empty_right (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (V₁ : Finset V) : crossEdgeCount G V₁ ∅ = 0 := by
  rw [crossEdgeCount_comm, crossEdgeCount_empty_left]

/-- Cross-edge count is at most `|V₁| * |V₂|`. -/
theorem crossEdgeCount_le_card_mul_card (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) : crossEdgeCount G V₁ V₂ ≤ V₁.card * V₂.card := by
  classical
  rw [crossEdgeCount_def]
  have hsub : G.edgeFinset.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)) ⊆
      (V₁ ×ˢ V₂).image (fun p ↦ s(p.1, p.2)) := fun e he ↦ by
    obtain ⟨_, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_product _ _))

/-- Cross-edge count is at most the total number of edges of `G`. -/
theorem crossEdgeCount_le_card_edgeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) : crossEdgeCount G V₁ V₂ ≤ G.edgeFinset.card := by
  classical rw [crossEdgeCount_def]; exact Finset.card_filter_le _ _

/-- Cross-edge count is monotone in the left vertex set. -/
theorem crossEdgeCount_mono_left (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {V₁ V₁' V₂ : Finset V} (h : V₁ ⊆ V₁') :
    crossEdgeCount G V₁ V₂ ≤ crossEdgeCount G V₁' V₂ := by
  classical
  rw [crossEdgeCount_def, crossEdgeCount_def]
  exact Finset.card_le_card fun e he ↦ by
    obtain ⟨heG, u, hu, v, hv, heq⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨heG, u, h hu, v, hv, heq⟩

/-- Cross-edge count is monotone in the right vertex set. -/
theorem crossEdgeCount_mono_right (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {V₁ V₂ V₂' : Finset V} (h : V₂ ⊆ V₂') :
    crossEdgeCount G V₁ V₂ ≤ crossEdgeCount G V₁ V₂' := by
  rw [crossEdgeCount_comm G V₁ V₂, crossEdgeCount_comm G V₁ V₂']
  exact crossEdgeCount_mono_left G h

/-- For disjoint `V₁, V₂`, `e(V₁, V₂)` equals `∑ u ∈ V₁, |{v ∈ V₂ | G.Adj u v}|`. -/
theorem crossEdgeCount_eq_sum_card_filter (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) :
    crossEdgeCount G V₁ V₂ = ∑ u ∈ V₁, (V₂.filter (G.Adj u)).card := by
  classical
  rw [crossEdgeCount_def]
  have hprod : ∑ u ∈ V₁, (V₂.filter (G.Adj u)).card =
      ((V₁ ×ˢ V₂).filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hprod]
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp; rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hp.2, p.1, hp.1.1, p.2, hp.1.2, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Prod.ext h1 h2, False.elim (Finset.disjoint_left.mp hdisj hp₁.1.1 (h1 ▸ hp₂.1.2))]
  · intro e he; obtain ⟨heG, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
    rw [mem_edgeFinset, mem_edgeSet] at heG
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, heG⟩, rfl⟩

/-- For disjoint `V₁, V₂`, `e(V₁, V₂)` equals `∑ v ∈ V₂, |{u ∈ V₁ | G.Adj v u}|`. -/
theorem crossEdgeCount_eq_sum_card_filter' (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) :
    crossEdgeCount G V₁ V₂ = ∑ v ∈ V₂, (V₁.filter (G.Adj v)).card := by
  rw [crossEdgeCount_comm, crossEdgeCount_eq_sum_card_filter G hdisj.symm]

/-- If `G.IsBipartiteWith V₁ V₂`, then `e(V₁, V₂) = |E(G)|`. -/
theorem crossEdgeCount_eq_card_edgeFinset_of_isBipartiteWith (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {V₁ V₂ : Finset V} (hbip : G.IsBipartiteWith (V₁ : Set V) (V₂ : Set V)) :
    crossEdgeCount G V₁ V₂ = G.edgeFinset.card := by
  classical
  rw [crossEdgeCount_def]; congr 1; rw [Finset.filter_eq_self]
  intro e he; induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeFinset, mem_edgeSet] at he
  rcases hbip.mem_of_adj he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  exacts [⟨a, ha, b, hb, rfl⟩, ⟨b, hb, a, ha, Sym2.eq_swap⟩]

/-- If `V₁` and `V₂` are disjoint independent sets, then `G.induce (V₁ ∪ V₂)` is bipartite with
parts `{x | x.1 ∈ V₁}` and `{x | x.1 ∈ V₂}`. -/
theorem isBipartiteWith_induce_union_of_isIndepSet [DecidableEq V] (G : SimpleGraph V)
    {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) (h1 : G.IsIndepSet (V₁ : Set V))
    (h2 : G.IsIndepSet (V₂ : Set V)) :
    (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).IsBipartiteWith
      {x : (V₁ ∪ V₂ : Finset V) | x.1 ∈ V₁} {x : (V₁ ∪ V₂ : Finset V) | x.1 ∈ V₂} := by
  refine ⟨Set.disjoint_left.mpr fun x hx1 hx2 ↦ Finset.disjoint_left.mp hdisj hx1 hx2, ?_⟩
  intro x y hadj
  rcases Finset.mem_union.mp x.2 with hx1 | hx2 <;> rcases Finset.mem_union.mp y.2 with hy1 | hy2
  · exact False.elim (h1 hx1 hy1 (Subtype.coe_ne_coe.mpr hadj.ne) hadj)
  · exact Or.inl ⟨hx1, hy2⟩
  · exact Or.inr ⟨hx2, hy1⟩
  · exact False.elim (h2 hx2 hy2 (Subtype.coe_ne_coe.mpr hadj.ne) hadj)

/-- If `V₁` and `V₂` are disjoint independent sets, then the edge count of `G.induce (V₁ ∪ V₂)`
equals `crossEdgeCount G V₁ V₂`. -/
theorem card_edgeFinset_induce_union_eq_crossEdgeCount [DecidableEq V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂)
    (h1 : G.IsIndepSet (V₁ : Set V)) (h2 : G.IsIndepSet (V₂ : Set V)) :
    (G.induce ((V₁ ∪ V₂ : Finset V) : Set V)).edgeFinset.card = crossEdgeCount G V₁ V₂ := by
  classical
  let H := G.induce ((V₁ ∪ V₂ : Finset V) : Set V)
  let A : Finset (V₁ ∪ V₂ : Finset V) := Finset.univ.filter fun x ↦ x.1 ∈ V₁
  let B : Finset (V₁ ∪ V₂ : Finset V) := Finset.univ.filter fun x ↦ x.1 ∈ V₂
  have hbip : H.IsBipartiteWith (A : Set (V₁ ∪ V₂ : Finset V)) (B : Set (V₁ ∪ V₂ : Finset V)) := by
    simpa [A, B] using isBipartiteWith_induce_union_of_isIndepSet G hdisj h1 h2
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbip, crossEdgeCount_eq_sum_card_filter G hdisj]
  refine Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ by simpa [A] using hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, Finset.mem_union_left V₂ hu⟩, by simp [A, hu], rfl⟩)
    (fun ⟨u, hu⟩ hx ↦ ?_)
  have hu1 : u ∈ V₁ := by simpa [A] using hx
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, Finset.mem_union_right V₁ (Finset.mem_filter.mp hw).1⟩,
      (mem_neighborFinset H ⟨u, hu⟩ _).mpr (Finset.mem_filter.mp hw).2, rfl⟩)
  rw [mem_neighborFinset] at hw
  exact Finset.mem_filter.mpr
    ⟨(Finset.mem_union.mp w.2).resolve_left fun hw1 ↦
      h1 hu1 hw1 (Subtype.coe_ne_coe.mpr hw.ne) hw, hw⟩

/-- Deleting a vertex `v ∈ V₁` decreases `e(V₁, V₂)` by `|{w ∈ V₂ | G.Adj v w}|` when
`Disjoint V₁ V₂`. -/
theorem crossEdgeCount_erase_add [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) {v : V} (hv : v ∈ V₁) :
    crossEdgeCount G (V₁.erase v) V₂ + (V₂.filter (G.Adj v)).card =
      crossEdgeCount G V₁ V₂ := by
  have hdisj' : Disjoint (V₁.erase v) V₂ := hdisj.mono_left (Finset.erase_subset v V₁)
  rw [crossEdgeCount_eq_sum_card_filter G hdisj', crossEdgeCount_eq_sum_card_filter G hdisj,
    ← Finset.add_sum_erase V₁ (fun u ↦ (V₂.filter (G.Adj u)).card) hv, add_comm]

/-- Deleting a vertex `v ∈ V₂` decreases `e(V₁, V₂)` by `|{u ∈ V₁ | G.Adj v u}|` when
`Disjoint V₁ V₂`. -/
theorem crossEdgeCount_erase_right_add [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {V₁ V₂ : Finset V} (hdisj : Disjoint V₁ V₂) {v : V} (hv : v ∈ V₂) :
    crossEdgeCount G V₁ (V₂.erase v) + (V₁.filter (G.Adj v)).card =
      crossEdgeCount G V₁ V₂ := by
  rw [crossEdgeCount_comm G V₁ (V₂.erase v), crossEdgeCount_comm G V₁ V₂,
    crossEdgeCount_erase_add G hdisj.symm hv]

/-- Additivity of `crossEdgeCount` in the left argument under disjoint union, provided the union is
disjoint from the right set. -/
theorem crossEdgeCount_union_left [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {A B V₂ : Finset V} (hAB : Disjoint A B) (hdisj : Disjoint (A ∪ B) V₂) :
    crossEdgeCount G (A ∪ B) V₂ = crossEdgeCount G A V₂ + crossEdgeCount G B V₂ := by
  rw [crossEdgeCount_eq_sum_card_filter G hdisj,
    crossEdgeCount_eq_sum_card_filter G (hdisj.mono_left Finset.subset_union_left),
    crossEdgeCount_eq_sum_card_filter G (hdisj.mono_left Finset.subset_union_right),
    Finset.sum_union hAB]

/-- Additivity of `crossEdgeCount` in the right argument under disjoint union, provided the union
is disjoint from the left set. -/
theorem crossEdgeCount_union_right [DecidableEq V] (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {V₁ A B : Finset V} (hAB : Disjoint A B) (hdisj : Disjoint V₁ (A ∪ B)) :
    crossEdgeCount G V₁ (A ∪ B) = crossEdgeCount G V₁ A + crossEdgeCount G V₁ B := by
  rw [crossEdgeCount_comm G V₁ (A ∪ B), crossEdgeCount_comm G V₁ A, crossEdgeCount_comm G V₁ B]
  exact crossEdgeCount_union_left G hAB hdisj.symm

/-- Additivity of `crossEdgeCount` over a family of vertex parts with no edges between distinct
indices. -/
theorem crossEdgeCount_biUnion_eq_sum {ι : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (I : Finset ι) (A B : ι → Finset V)
    (hA : (I : Set ι).PairwiseDisjoint A) (hdisj : Disjoint (I.biUnion A) (I.biUnion B))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ u ∈ A i, ∀ v ∈ B j, ¬ G.Adj u v) :
    crossEdgeCount G (I.biUnion A) (I.biUnion B) =
      ∑ i ∈ I, crossEdgeCount G (A i) (B i) := by
  classical
  rw [crossEdgeCount_eq_sum_card_filter G hdisj, Finset.sum_biUnion hA]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hdisj_i : Disjoint (A i) (B i) :=
    hdisj.mono (Finset.subset_biUnion_of_mem A hi) (Finset.subset_biUnion_of_mem B hi)
  rw [crossEdgeCount_eq_sum_card_filter G hdisj_i]
  refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
  ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]
  refine ⟨?_, fun ⟨hv, hadj⟩ ↦ ⟨⟨i, hi, hv⟩, hadj⟩⟩
  rintro ⟨⟨j, hj, hvj⟩, hadj⟩
  by_cases hij : i = j
  · subst hij; exact ⟨hvj, hadj⟩
  · exact False.elim (hcross i hi j hj hij u hu v hvj hadj)

/-- Cross-edge count splits additively across the connected components of `G`. -/
theorem crossEdgeCount_eq_sum_connectedComponent (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (V₁ V₂ : Finset V) :
    crossEdgeCount G V₁ V₂ =
      ∑ c : G.ConnectedComponent,
        crossEdgeCount G (V₁.filter fun v ↦ G.connectedComponentMk v = c)
          (V₂.filter fun v ↦ G.connectedComponentMk v = c) := by
  classical
  have hpart : ∀ c : G.ConnectedComponent,
      crossEdgeCount G (V₁.filter fun v ↦ G.connectedComponentMk v = c)
        (V₂.filter fun v ↦ G.connectedComponentMk v = c) =
      (G.edgeFinset.filter fun e ↦
        (∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)) ∧ ∀ v ∈ e, G.connectedComponentMk v = c).card := by
    intro c; rw [crossEdgeCount_def]; congr 1; ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq]
    constructor
    · rintro ⟨hab, u, ⟨hu1, huc⟩, v, ⟨hv2, hvc⟩, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hab, ⟨_, hu1, _, hv2, rfl⟩, huc, hvc⟩,
        ⟨hab, ⟨_, hu1, _, hv2, Sym2.eq_swap⟩, hvc, huc⟩]
    · rintro ⟨hab, ⟨u, hu1, v, hv2, heq⟩, hac, hbc⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hab, _, ⟨hu1, hac⟩, _, ⟨hv2, hbc⟩, rfl⟩,
        ⟨hab, _, ⟨hu1, hbc⟩, _, ⟨hv2, hac⟩, Sym2.eq_swap⟩]
  simp_rw [hpart]; rw [crossEdgeCount_def, ← Finset.card_biUnion]
  · congr 1; ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    exact ⟨fun ⟨hab, hUV⟩ ↦ ⟨G.connectedComponentMk a, hab, hUV, rfl,
        (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm⟩,
      fun ⟨_, hab, hUV, _, _⟩ ↦ ⟨hab, hUV⟩⟩
  · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he₁ he₂
    exact hne (he₁.2.2.1.symm.trans he₂.2.2.1)

/-- Total edge count splits additively across the connected components `c.toSimpleGraph`. -/
theorem card_edgeFinset_eq_sum_connectedComponent (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ c : G.ConnectedComponent, Fintype c.toSimpleGraph.edgeSet] :
    G.edgeFinset.card = ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card := by
  simp_rw [edgeFinset_card]
  rw [Fintype.card_congr G.edgeSetEquivSigmaConnectedComponent, Fintype.card_sigma]
end CrossEdgeCount

/-! ### 3. Bipartite `A(G)^2` Row-Sum Identity and Eigenvalue Quadratic Identity -/

section AdjMatrixSq
variable {V : Type*} [Fintype V]

/-- For any finite simple graph `G` and vertex `u`, the `u`-th row sum of `G.adjMatrix ℝ ^ 2`
equals `∑ v ∈ G.neighborFinset u, G.degree v`. -/
theorem sum_adjMatrix_sq_row_eq_sum_degree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    ∑ w : V, (G.adjMatrix ℝ ^ 2) u w = ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) := by
  calc ∑ w : V, (G.adjMatrix ℝ ^ 2) u w
      = ∑ w : V, (G.adjMatrix ℝ * G.adjMatrix ℝ) u w := by simp only [sq]
    _ = ∑ w : V, ∑ v ∈ G.neighborFinset u, (G.adjMatrix ℝ) v w :=
        Finset.sum_congr rfl fun w _ ↦ adjMatrix_mul_apply G (G.adjMatrix ℝ) u w
    _ = ∑ v ∈ G.neighborFinset u, ∑ w : V, (G.adjMatrix ℝ) v w := Finset.sum_comm
    _ = ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) :=
        Finset.sum_congr rfl fun v _ ↦ by
          simp [adjMatrix_apply, neighborFinset_eq_filter, ← card_neighborFinset_eq_degree]

/-- For a finite bipartite simple graph `G` and vertex `u`, the `u`-th row sum of
`G.adjMatrix ℝ ^ 2` equals `|N(u)| + e(N(u), N^2(u))`. -/
theorem sum_adjMatrix_sq_row_eq_of_isBipartite [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (u : V) :
    ∑ w : V, (G.adjMatrix ℝ ^ 2) u w =
      ((G.neighborFinset u).card : ℝ) +
        (crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) : ℝ) := by
  rw [sum_adjMatrix_sq_row_eq_sum_degree]
  have hdeg : ∀ v ∈ G.neighborFinset u,
      G.degree v = 1 + ((G.metricSphereFinset u 2).filter (G.Adj v)).card := by
    intro v hv; rw [mem_neighborFinset] at hv; rw [← card_neighborFinset_eq_degree]
    have hset : G.neighborFinset v = insert u ((G.metricSphereFinset u 2).filter (G.Adj v)) := by
      ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_filter]
      refine ⟨fun hvw ↦ ?_, ?_⟩
      · rcases eq_self_or_mem_metricSphereFinset_two_of_adj_of_isBipartite hbip hv hvw with
          rfl | hw2
        exacts [Or.inl rfl, Or.inr ⟨hw2, hvw⟩]
      · rintro (rfl | ⟨_, hvw⟩); exacts [hv.symm, hvw]
    have hu_notMem : u ∉ (G.metricSphereFinset u 2).filter (G.Adj v) := fun h ↦ by
      have hu2 := mem_metricSphereFinset_iff.mp (Finset.mem_filter.mp h).1; simp at hu2
    rw [hset, Finset.card_insert_of_notMem hu_notMem, add_comm]
  have hsum_nat : ∑ v ∈ G.neighborFinset u, G.degree v =
      (G.neighborFinset u).card +
        crossEdgeCount G (G.neighborFinset u) (G.metricSphereFinset u 2) := by
    have hdisj : Disjoint (G.neighborFinset u) (G.metricSphereFinset u 2) := by
      rw [← metricSphereFinset_one]; exact G.disjoint_metricSphereFinset (by decide)
    rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      crossEdgeCount_eq_sum_card_filter G hdisj]
  exact_mod_cast hsum_nat

/-- If `G.adjMatrix ℝ *ᵥ x = ρ • x` and `c : ℝ`, then
`(ρ ^ 2 - c) * (∑ u : V, x u) = ∑ u : V, ((∑ w : V, (G.adjMatrix ℝ ^ 2) u w) - c) * x u`. -/
theorem adjSpectralRadius_sq_sub_mul_sum_eq [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} {ρ : ℝ} (heig : G.adjMatrix ℝ *ᵥ x = ρ • x) (c : ℝ) :
    (ρ ^ 2 - c) * (∑ u : V, x u) =
      ∑ u : V, ((∑ w : V, (G.adjMatrix ℝ ^ 2) u w) - c) * x u := by
  have heig2 : (G.adjMatrix ℝ ^ 2) *ᵥ x = (ρ ^ 2) • x := by
    rw [sq, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
  have hsym2 : (G.adjMatrix ℝ ^ 2).IsSymm := by
    change (G.adjMatrix ℝ ^ 2)ᵀ = G.adjMatrix ℝ ^ 2
    rw [sq, Matrix.transpose_mul, G.transpose_adjMatrix]
  have hsum_sq : (ρ ^ 2) * (∑ u : V, x u) =
      ∑ u : V, (∑ w : V, (G.adjMatrix ℝ ^ 2) u w) * x u := by
    calc (ρ ^ 2) * (∑ u : V, x u) = ∑ u : V, ((ρ ^ 2) • x) u := by simp [Finset.mul_sum]
      _ = ∑ u : V, ((G.adjMatrix ℝ ^ 2) *ᵥ x) u := by rw [heig2]
      _ = ∑ u : V, ∑ w : V, (G.adjMatrix ℝ ^ 2) u w * x w := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ w : V, ∑ u : V, (G.adjMatrix ℝ ^ 2) w u * x w := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦
            Finset.sum_congr rfl fun u _ ↦ by rw [hsym2.apply u w]
      _ = ∑ w : V, (∑ u : V, (G.adjMatrix ℝ ^ 2) w u) * x w :=
          Finset.sum_congr rfl fun w _ ↦ (Finset.sum_mul _ _ _).symm
  calc (ρ ^ 2 - c) * (∑ u : V, x u) = (ρ ^ 2) * (∑ u : V, x u) - c * (∑ u : V, x u) := by ring
    _ = (∑ u : V, (∑ w : V, (G.adjMatrix ℝ ^ 2) u w) * x u) - ∑ u : V, c * x u := by
        rw [hsum_sq, Finset.mul_sum]
    _ = ∑ u : V, ((∑ w : V, (G.adjMatrix ℝ ^ 2) u w) - c) * x u := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ ↦ by ring
end AdjMatrixSq

/-! ### 4. Paths with Both Endpoints in `X` & Bipartite Path Alternation -/

section PathEndpointsAndAlternation
variable {V : Type*}

/-- `HasPathEndpointsIn G r X` asserts that `1 ≤ r` and `G` contains a copy of the `r`-vertex
path graph `pathGraph r` whose two endpoints `0` and `r - 1` both lie in `X`. -/
@[expose, nolint defsWithUnderscore]
def HasPathEndpointsIn (G : SimpleGraph V) (r : ℕ) (X : Set V) : Prop :=
  ∃ hr : 1 ≤ r, ∃ f : Copy (pathGraph r) G,
    f ⟨0, hr⟩ ∈ X ∧ f ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ∈ X

/-- Definitional expansion of `HasPathEndpointsIn`. -/
lemma hasPathEndpointsIn_def (G : SimpleGraph V) (r : ℕ) (X : Set V) :
    HasPathEndpointsIn G r X =
      (∃ hr : 1 ≤ r, ∃ f : Copy (pathGraph r) G,
        f ⟨0, hr⟩ ∈ X ∧ f ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ∈ X) := rfl

/-- Characterization of `HasPathEndpointsIn` when `1 ≤ r`. -/
lemma hasPathEndpointsIn_iff {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) {X : Set V} :
    HasPathEndpointsIn G r X ↔
      ∃ f : Copy (pathGraph r) G,
        f ⟨0, hr⟩ ∈ X ∧ f ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ∈ X :=
  ⟨fun ⟨_, f, hf⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨hr, f, hf⟩⟩

/-- No graph contains a `0`-vertex path with endpoints in `X`. -/
@[simp]
lemma hasPathEndpointsIn_zero (G : SimpleGraph V) (X : Set V) :
    ¬ HasPathEndpointsIn G 0 X := by rintro ⟨hr, _⟩; omega

private def pathGraphWalkFromZero (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k < r), (pathGraph r).Walk ⟨0, hr⟩ ⟨k, hk⟩
  | 0, _ => .nil
  | k + 1, hk =>
    (pathGraphWalkFromZero r hr k (Nat.lt_of_succ_lt hk)).concat (by simp [pathGraph_adj])

private lemma pathGraphWalkFromZero_length (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k < r), (pathGraphWalkFromZero r hr k hk).length = k
  | 0, _ => rfl
  | k + 1, _ => by simp [pathGraphWalkFromZero, pathGraphWalkFromZero_length r hr k]

private lemma pathGraphWalkFromZero_support_le (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k < r) {x : Fin r},
      x ∈ (pathGraphWalkFromZero r hr k hk).support → x.val ≤ k
  | 0, _, x, hx => by
    simp only [pathGraphWalkFromZero, Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact le_rfl
  | k + 1, hk, x, hx => by
    simp only [pathGraphWalkFromZero, Walk.support_concat, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    exacts [(pathGraphWalkFromZero_support_le r hr k (Nat.lt_of_succ_lt hk) hx).trans
      (Nat.le_succ k), le_rfl]

private lemma pathGraphWalkFromZero_isPath (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k < r), (pathGraphWalkFromZero r hr k hk).IsPath
  | 0, _ => .nil
  | k + 1, hk =>
    (pathGraphWalkFromZero_isPath r hr k (Nat.lt_of_succ_lt hk)).concat (fun hmem ↦ by
      have hle := pathGraphWalkFromZero_support_le r hr k (Nat.lt_of_succ_lt hk) hmem
      change k + 1 ≤ k at hle; omega) (by simp [pathGraph_adj])

/-- For `1 ≤ r`, `HasPathEndpointsIn G r X` holds if and only if there is a simple path walk of
length `r - 1` in `G` whose start and end vertices both lie in `X`. -/
theorem hasPathEndpointsIn_iff_exists_walk {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r) {X : Set V} :
    HasPathEndpointsIn G r X ↔
      ∃ u ∈ X, ∃ v ∈ X, ∃ p : G.Walk u v, p.IsPath ∧ p.length = r - 1 := by
  classical
  rw [hasPathEndpointsIn_iff hr]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf0, hfr⟩
    let q := pathGraphWalkFromZero r hr (r - 1) (Nat.sub_lt hr Nat.one_pos)
    exact ⟨f ⟨0, hr⟩, hf0, f ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, hfr,
      q.map f.toHom, (pathGraphWalkFromZero_isPath r hr _ _).map f.injective,
      by simp [q, pathGraphWalkFromZero_length]⟩
  · rintro ⟨u, hu, v, hv, p, hp, hlen⟩
    let e : pathGraph r ≃g pathGraph (p.length + 1) :=
      { toEquiv := finCongr (by omega), map_rel_iff' := by intro a b; simp [pathGraph_adj] }
    let f : Copy (pathGraph r) G := hp.pathGraphCopy.comp e.toCopy
    refine ⟨f, ?_, ?_⟩
    · have h0 : f ⟨0, hr⟩ = u := by change p.support[0] = u; simp
      rwa [h0]
    · have hid : ((e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin (p.length + 1)) : ℕ) = p.length := by
        simp [e]; omega
      have hlast : f ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = v := by
        change p.support[(e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin (p.length + 1)).val] = v
        simp only [Walk.support_getElem_eq_getVert, hid, Walk.getVert_length]
      rwa [hlast]

/-- Every path with endpoints in `X` gives a containment `pathGraph r ⊑ G`. -/
theorem HasPathEndpointsIn.isContained {G : SimpleGraph V} {r : ℕ} {X : Set V}
    (h : HasPathEndpointsIn G r X) : pathGraph r ⊑ G :=
  let ⟨_, f, _⟩ := h; ⟨f⟩

/-- `HasPathEndpointsIn` is monotone in both the graph and the endpoint set. -/
theorem HasPathEndpointsIn.mono {G H : SimpleGraph V} {r : ℕ} {X Y : Set V}
    (hGH : G ≤ H) (hXY : X ⊆ Y) (h : HasPathEndpointsIn G r X) :
    HasPathEndpointsIn H r Y :=
  let ⟨hr, f, hf0, hfr⟩ := h
  ⟨hr, (Copy.ofLE G H hGH).comp f, hXY hf0, hXY hfr⟩

/-- If `G` is `C_{2k+2}`-free (`1 ≤ k`) and `u ∉ S`, then the induced subgraph `G.induce S`
contains no copy of `P_{2k+1}` with both endpoints in `N_G(u) ∩ S`. -/
theorem not_hasPathEndpointsIn_induce_of_free_cycleGraph {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hfree : (cycleGraph (2 * k + 2)).Free G) {u : V} {S : Set V} (hu : u ∉ S) :
    ¬ HasPathEndpointsIn (G.induce S) (2 * k + 1) {x : S | G.Adj u x.1} := by
  intro hpath
  obtain ⟨x, hux, y, huy, p, hp, hlen⟩ :=
    (hasPathEndpointsIn_iff_exists_walk (by omega : 1 ≤ 2 * k + 1)).mp hpath
  let q : G.Walk x.1 y.1 := p.map (Embedding.induce S).toHom
  have hq_path : q.IsPath := hp.map Subtype.val_injective
  have hq_len : q.length = 2 * k := by
    have hml : q.length = p.length := Walk.length_map _ p; omega
  have huq : u ∉ q.support := fun hm ↦ by
    have hms : q.support = p.support.map (Embedding.induce S).toHom := Walk.support_map _ p
    rw [hms, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact hu (hz ▸ z.2)
  have hxy_ne : x.1 ≠ y.1 := fun heq ↦ by
    have h0 := (hq_path.nil_iff_eq.mpr heq).length_eq_zero; omega
  have hux' : G.Adj u x.1 := hux
  have huy' : G.Adj y.1 u := huy.symm
  let c : G.Walk u u := Walk.cons hux' (q.concat huy')
  have hqc_path : (q.concat huy').IsPath := hq_path.concat huq huy'
  have he_notMem : s(u, x.1) ∉ (q.concat huy').edges := by
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hm | heq)
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      have hd_pair : s(d.fst, d.snd) = s(u, x.1) := hde
      rcases Sym2.eq_iff.mp hd_pair with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hm1 := q.dart_fst_mem_support_of_mem_darts hd; rw [h1] at hm1; exact huq hm1
      · have hm2 := q.dart_snd_mem_support_of_mem_darts hd; rw [h2] at hm2; exact huq hm2
    · rcases Sym2.eq_iff.mp heq with ⟨huy_eq, _⟩ | ⟨_, hxy_eq⟩
      exacts [huy'.ne huy_eq.symm, hxy_ne hxy_eq]
  have hc_cyc : c.IsCycle := (Walk.cons_isCycle_iff (q.concat huy') hux').mpr ⟨hqc_path, he_notMem⟩
  have hc_len : c.length = 2 * k + 2 := by simp [c, Walk.length_cons, Walk.length_concat, hq_len]
  exact hfree ((cycleGraph_isContained_iff (by omega : 2 < 2 * k + 2)).mpr ⟨u, c, hc_cyc, hc_len⟩)

/-- Along any walk in a bipartite graph `G.IsBipartiteWith X Y`, vertex membership alternates
between `X` and `Y` according to walk-length parity. -/
theorem IsBipartiteWith.walk_mem_parts {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) {u v : V} (p : G.Walk u v) :
    (u ∈ X → (Even p.length → v ∈ X) ∧ (Odd p.length → v ∈ Y)) ∧
      (u ∈ Y → (Even p.length → v ∈ Y) ∧ (Odd p.length → v ∈ X)) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    constructor <;> intro ha
    · have hq := ih.2 (hXY.mem_of_mem_adj ha hadj); rw [Walk.length_cons]
      exact ⟨fun hev ↦ hq.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)),
        fun hodd ↦ hq.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))⟩
    · have hq := ih.1 (hXY.symm.mem_of_mem_adj ha hadj); rw [Walk.length_cons]
      exact ⟨fun hev ↦ hq.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)),
        fun hodd ↦ hq.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd))⟩

private lemma IsBipartiteWith.countP_support_left {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)] :
    ∀ {u v : V} (p : G.Walk u v), u ∈ X →
      (v ∈ X → p.support.countP (· ∈ X) = p.support.countP (· ∈ Y) + 1 ∧
        2 * p.support.countP (· ∈ Y) = p.length) ∧
      (v ∈ Y → p.support.countP (· ∈ X) = p.support.countP (· ∈ Y) ∧
        2 * p.support.countP (· ∈ X) = p.length + 1)
  | u, _, .nil, hu => by
    have hnu : u ∉ Y := Set.disjoint_left.mp hXY.disjoint hu
    exact ⟨fun _ ↦ by simp [Walk.support_nil, hu, hnu], fun hv ↦ False.elim (hnu hv)⟩
  | a, _, .cons hadj (.nil), ha => by
    have hna : a ∉ Y := Set.disjoint_left.mp hXY.disjoint ha
    have hb : _ ∈ Y := hXY.mem_of_mem_adj ha hadj
    have hnb : _ ∉ X := Set.disjoint_right.mp hXY.disjoint hb
    exact ⟨fun hv ↦ False.elim (hnb hv), fun _ ↦ by simp [Walk.support_cons, ha, hna, hb, hnb]⟩
  | a, v, .cons (v := b) hadj₁ (.cons (v := c) hadj₂ q), ha => by
    have hna : a ∉ Y := Set.disjoint_left.mp hXY.disjoint ha
    have hb : b ∈ Y := hXY.mem_of_mem_adj ha hadj₁
    have hnb : b ∉ X := Set.disjoint_right.mp hXY.disjoint hb
    have ih := IsBipartiteWith.countP_support_left hXY q (hXY.symm.mem_of_mem_adj hb hadj₂)
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h := ih.1 hv
      simp only [Walk.support_cons, List.countP_cons, ha, hna, hb, hnb, decide_true,
        decide_false, Bool.false_eq_true, ↓reduceIte, Walk.length_cons]; omega
    · have h := ih.2 hv
      simp only [Walk.support_cons, List.countP_cons, ha, hna, hb, hnb, decide_true,
        decide_false, Bool.false_eq_true, ↓reduceIte, Walk.length_cons]; omega

/-- In `G.IsBipartiteWith X Y`, a walk with both endpoints in `X` visits one more vertex in `X`
than in `Y` (counted along `p.support`). -/
theorem IsBipartiteWith.countP_support_eq_of_mem_left_left {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {u v : V} (p : G.Walk u v) (hu : u ∈ X) (hv : v ∈ X) :
    p.support.countP (· ∈ X) = p.support.countP (· ∈ Y) + 1 ∧
      2 * p.support.countP (· ∈ Y) = p.length :=
  (IsBipartiteWith.countP_support_left hXY p hu).1 hv

/-- In `G.IsBipartiteWith X Y`, a walk with both endpoints in `Y` visits one more vertex in `Y`
than in `X` (counted along `p.support`). -/
theorem IsBipartiteWith.countP_support_eq_of_mem_right_right {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {u v : V} (p : G.Walk u v) (hu : u ∈ Y) (hv : v ∈ Y) :
    p.support.countP (· ∈ Y) = p.support.countP (· ∈ X) + 1 ∧
      2 * p.support.countP (· ∈ X) = p.length :=
  (IsBipartiteWith.countP_support_left hXY.symm p hu).1 hv

/-- In `G.IsBipartiteWith X Y`, a walk from `X` to `Y` visits equally many vertices in `X` and `Y`
(counted along `p.support`). -/
theorem IsBipartiteWith.countP_support_eq_of_mem_left_right {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {u v : V} (p : G.Walk u v) (hu : u ∈ X) (hv : v ∈ Y) :
    p.support.countP (· ∈ X) = p.support.countP (· ∈ Y) ∧
      2 * p.support.countP (· ∈ X) = p.length + 1 :=
  (IsBipartiteWith.countP_support_left hXY p hu).2 hv

/-- In `G.IsBipartiteWith X Y`, along any walk starting in `X ∪ Y`, the `X`-count and `Y`-count
differ by at most `1` and sum to `p.length + 1`. -/
theorem IsBipartiteWith.countP_support_le {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {u v : V} (p : G.Walk u v) (hu : u ∈ X ∪ Y) :
    p.support.countP (· ∈ X) ≤ p.support.countP (· ∈ Y) + 1 ∧
      p.support.countP (· ∈ Y) ≤ p.support.countP (· ∈ X) + 1 ∧
      p.support.countP (· ∈ X) + p.support.countP (· ∈ Y) = p.length + 1 := by
  have hv : v ∈ X ∪ Y := by
    rcases Nat.even_or_odd p.length with hev | hodd <;> rcases hu with huX | huY
    exacts [Or.inl ((IsBipartiteWith.walk_mem_parts hXY p).1 huX |>.1 hev),
      Or.inr ((IsBipartiteWith.walk_mem_parts hXY p).2 huY |>.1 hev),
      Or.inr ((IsBipartiteWith.walk_mem_parts hXY p).1 huX |>.2 hodd),
      Or.inl ((IsBipartiteWith.walk_mem_parts hXY p).2 huY |>.2 hodd)]
  rcases hu with huX | huY <;> rcases hv with hvX | hvY
  · obtain ⟨h1, h2⟩ := IsBipartiteWith.countP_support_eq_of_mem_left_left hXY p huX hvX; omega
  · obtain ⟨h1, h2⟩ := IsBipartiteWith.countP_support_eq_of_mem_left_right hXY p huX hvY; omega
  · obtain ⟨h1, h2⟩ := (IsBipartiteWith.countP_support_left hXY.symm p huY).2 hvX; omega
  · obtain ⟨h1, h2⟩ := IsBipartiteWith.countP_support_eq_of_mem_right_right hXY p huY hvY; omega

/-- For a simple path `p` and a `Finset V` `S`,
`|{z ∈ S | z ∈ p.support}| = p.support.countP (· ∈ S)`. -/
theorem Walk.IsPath.card_filter_mem_support_eq_countP [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (S : Finset V) :
    (S.filter (· ∈ p.support)).card = p.support.countP (· ∈ (S : Set V)) := by
  rw [← hp.support_nodup.card_eq_countP]; congr 1; ext z; simp [List.mem_toFinset, and_comm]

/-- Along a simple path `p` in a bipartite graph `G.IsBipartiteWith X Y` with `X, Y : Finset V`
and `u ∈ X ∪ Y`, the intersection cardinalities with `X` and `Y` differ by at most `1` and sum to
`p.length + 1`. -/
theorem IsBipartiteWith.card_filter_mem_support_le [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V))
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hu : u ∈ X ∪ Y) :
    (X.filter (· ∈ p.support)).card ≤ (Y.filter (· ∈ p.support)).card + 1 ∧
      (Y.filter (· ∈ p.support)).card ≤ (X.filter (· ∈ p.support)).card + 1 ∧
      (X.filter (· ∈ p.support)).card + (Y.filter (· ∈ p.support)).card = p.length + 1 := by
  rw [Walk.IsPath.card_filter_mem_support_eq_countP hp X,
    Walk.IsPath.card_filter_mem_support_eq_countP hp Y]
  exact IsBipartiteWith.countP_support_le hXY p (by simpa using hu)
end PathEndpointsAndAlternation

/-! ### 5. Complete Bipartite Edge Count and Cycle/Path Freeness -/

section CompleteBipartiteFreeness

/-- The number of edges of `completeBipartiteGraph α β` on finite parts `α, β` is `|α| * |β|`. -/
theorem card_edgeFinset_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).edgeFinset.card = Fintype.card α * Fintype.card β := by
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := α) (W₂ := β)
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard,
    ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at h
  exact_mod_cast h

/-- The number of edges of `completeBipartiteGraph (Fin r) (Fin s)` is `r * s`. -/
@[simp]
theorem card_edgeFinset_completeBipartiteGraph_fin (r s : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin s)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin s)).edgeFinset.card = r * s := by
  rw [card_edgeFinset_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin]

/-- Every bipartite graph is `cycleGraph t`-free for every odd `t ≥ 3`. -/
theorem free_cycleGraph_odd_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {t : ℕ} (ht3 : 3 ≤ t) (ht : Odd t) : (cycleGraph t).Free G := by
  rintro ⟨f⟩; obtain ⟨c⟩ := hbip
  have hcol : (cycleGraph t).Colorable 2 := ⟨c.comp f.toHom⟩
  have hle := hcol.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd t (by omega) ht] at hle; norm_num at hle

private lemma completeBipartiteGraph_isLeft_alternates {α β : Type*} {r : ℕ}
    (f : Copy (pathGraph r) (completeBipartiteGraph α β)) (hr : 1 ≤ r) :
    ∀ (j : ℕ) (hj : j < r),
      (f ⟨j, hj⟩).isLeft = if j % 2 = 0 then (f ⟨0, hr⟩).isLeft else !(f ⟨0, hr⟩).isLeft
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := completeBipartiteGraph_isLeft_alternates f hr j (Nat.lt_of_succ_lt hj)
    have hmap := f.toHom.map_adj (by simp [pathGraph_adj] :
      (pathGraph r).Adj ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩)
    simp only [Copy.coe_toHom] at hmap
    have hstep : ∀ x y : α ⊕ β, (completeBipartiteGraph α β).Adj x y → y.isLeft = !x.isLeft := by
      rintro (a | a) (b | b) h <;> simp at h ⊢
    rw [hstep _ _ hmap, ih]
    by_cases hpar : j % 2 = 0
    · have h1 : (j + 1) % 2 ≠ 0 := by omega
      simp [hpar, h1]
    · have h1 : (j + 1) % 2 = 0 := by omega
      simp [hpar, h1]

private lemma card_le_of_isLeft_parity {α β : Type*} [Fintype α] {r m : ℕ}
    (f : Copy (pathGraph r) (completeBipartiteGraph α β)) (p : ℕ)
    (hbound : ∀ k : Fin m, 2 * k.val + p < r)
    (hleft : ∀ k : Fin m, (f ⟨2 * k.val + p, hbound k⟩).isLeft = true) :
    m ≤ Fintype.card α := by
  let g : Fin m ↪ α :=
    { toFun := fun k ↦ (f ⟨2 * k.val + p, hbound k⟩).getLeft (hleft k)
      inj' := fun k₁ k₂ heq ↦ by
        dsimp only at heq
        have hfin : (⟨2 * k₁.val + p, hbound k₁⟩ : Fin r) = ⟨2 * k₂.val + p, hbound k₂⟩ :=
          f.injective (by simp only [Copy.coe_toHom]; rw [← Sum.inl_getLeft _ (hleft k₁),
            ← Sum.inl_getLeft _ (hleft k₂), heq])
        exact Fin.ext (by simp only [Fin.mk.injEq] at hfin; omega) }
  simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g

/-- If `2 * |α| + 2 ≤ r`, then `completeBipartiteGraph α β` is `pathGraph r`-free. -/
theorem free_pathGraph_completeBipartiteGraph {α β : Type*} [Fintype α] {r : ℕ}
    (hr : 2 * Fintype.card α + 2 ≤ r) :
    (pathGraph r).Free (completeBipartiteGraph α β) := by
  rintro ⟨f⟩
  have hr1 : 1 ≤ r := by omega
  let m : ℕ := Fintype.card α + 1
  have hm2 : 2 * m ≤ r := by omega
  cases h0 : (f ⟨0, hr1⟩).isLeft
  · have hle := card_le_of_isLeft_parity f 1 (m := m) (fun k ↦ by omega) fun k ↦ by
      rw [completeBipartiteGraph_isLeft_alternates f hr1 _ (by omega), h0]; simp [Nat.add_mod]
    omega
  · have hle := card_le_of_isLeft_parity f 0 (m := m) (fun k ↦ by omega) fun k ↦ by
      rw [completeBipartiteGraph_isLeft_alternates f hr1 _ (by omega), h0]; simp
    omega

/-- If `2 * |α| < t` and `3 ≤ t`, then `completeBipartiteGraph α β` is `cycleGraph t`-free. -/
theorem free_cycleGraph_completeBipartiteGraph_of_lt {α β : Type*} [Fintype α] {t : ℕ}
    (ht : 3 ≤ t) (hα : 2 * Fintype.card α < t) :
    (cycleGraph t).Free (completeBipartiteGraph α β) := by
  by_cases hodd : Odd t
  · exact free_cycleGraph_odd_of_isBipartite (IsBipartite.completeBipartiteGraph α β) ht hodd
  · have hev : t % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
    exact fun hcyc ↦ free_pathGraph_completeBipartiteGraph (by omega)
      ((IsContained.of_le pathGraph_le_cycleGraph).trans hcyc)

/-- If `2 * a < t` and `3 ≤ t`, then `completeBipartiteGraph (Fin a) (Fin b)` is
`cycleGraph t`-free. -/
theorem free_cycleGraph_completeBipartiteGraph_fin_of_lt {a b t : ℕ}
    (ht : 3 ≤ t) (ha : 2 * a < t) :
    (cycleGraph t).Free (completeBipartiteGraph (Fin a) (Fin b)) :=
  free_cycleGraph_completeBipartiteGraph_of_lt ht (by simpa only [Fintype.card_fin] using ha)

/-- If `2 * a + 2 ≤ r`, then `completeBipartiteGraph (Fin a) (Fin b)` is `pathGraph r`-free. -/
theorem free_pathGraph_completeBipartiteGraph_fin {a b r : ℕ} (hr : 2 * a + 2 ≤ r) :
    (pathGraph r).Free (completeBipartiteGraph (Fin a) (Fin b)) :=
  free_pathGraph_completeBipartiteGraph (by simpa only [Fintype.card_fin] using hr)

/-- `completeBipartiteGraph (Fin k) (Fin m)` is `pathGraph (2 * k + 2)`-free. -/
theorem free_pathGraph_two_mul_add_two_completeBipartiteGraph_fin (k m : ℕ) :
    (pathGraph (2 * k + 2)).Free (completeBipartiteGraph (Fin k) (Fin m)) :=
  free_pathGraph_completeBipartiteGraph_fin le_rfl

/-- `completeBipartiteGraph (Fin k) (Fin m)` is `pathGraph (2 * k + 3)`-free. -/
theorem free_pathGraph_two_mul_add_three_completeBipartiteGraph_fin (k m : ℕ) :
    (pathGraph (2 * k + 3)).Free (completeBipartiteGraph (Fin k) (Fin m)) :=
  free_pathGraph_completeBipartiteGraph_fin (by omega)

/-- Any finite graph on fewer vertices than `W` is `H`-free. -/
theorem free_of_card_lt {V W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (hcard : Fintype.card V < Fintype.card W) : H.Free G := by
  rintro ⟨f⟩; have hle := Fintype.card_le_of_embedding f.toEmbedding; omega

private lemma free_sum_left_of_inl {V W U : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {K : SimpleGraph U} (hH : H.Connected) (hG : H.Free G) (f : Copy H (G ⊕g K))
    {w₀ : W} {u₀ : V} (h0 : f w₀ = Sum.inl u₀) : False := by
  have hall : ∀ w : W, ∃ u : V, f w = Sum.inl u := fun w ↦ by
    cases hw : f w with
    | inl u => exact ⟨u, rfl⟩
    | inr z =>
      have hr : (G ⊕g K).Reachable (f w₀) (f w) := (hH w₀ w).map f.toHom
      rw [h0, hw] at hr; exact False.elim (not_reachable_sum_inl_inr u₀ z hr)
  refine hG ⟨{ toHom := ⟨fun w ↦ (hall w).choose, fun {a b} hab ↦ ?_⟩, injective' := ?_ }⟩
  · have hm := f.toHom.map_adj hab; simp only [Copy.coe_toHom] at hm
    rw [(hall a).choose_spec, (hall b).choose_spec] at hm; simpa using hm
  · intro a b heq; refine f.injective ?_
    change (hall a).choose = (hall b).choose at heq; simp only [Copy.coe_toHom]
    rw [(hall a).choose_spec, (hall b).choose_spec, heq]

/-- If `H` is connected and both `G` and `K` are `H`-free, then `G ⊕g K` is `H`-free. -/
theorem free_sum_of_connected {V W U : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {K : SimpleGraph U} (hH : H.Connected) (hG : H.Free G) (hK : H.Free K) :
    H.Free (G ⊕g K) := by
  rintro ⟨f⟩; obtain ⟨w₀⟩ := hH.nonempty
  cases h0 : f w₀ with
  | inl u₀ => exact free_sum_left_of_inl hH hG f h0
  | inr z₀ =>
    have h0' : ((Iso.sumComm (G := G) (H := K)).toCopy.comp f) w₀ = Sum.inl z₀ := by
      change (f w₀).swap = Sum.inl z₀; rw [h0]; rfl
    exact free_sum_left_of_inl hH hK ((Iso.sumComm (G := G) (H := K)).toCopy.comp f) h0'

/-- `K_{2,2} ⊕ K_1` is `P_5`-free. -/
theorem free_pathGraph_five_completeBipartiteGraph_two_two_sum_bot_one :
    (pathGraph 5).Free (completeBipartiteGraph (Fin 2) (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1))) :=
  free_sum_of_connected (connected_pathGraph_add_one 4)
    (free_of_card_lt (by decide : Fintype.card (Fin 2 ⊕ Fin 2) < Fintype.card (Fin 5)))
    (free_of_card_lt (by decide : Fintype.card (Fin 1) < Fintype.card (Fin 5)))
end CompleteBipartiteFreeness

end Papers.arxiv_1309_6700
