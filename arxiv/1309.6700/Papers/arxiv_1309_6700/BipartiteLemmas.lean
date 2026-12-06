module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingqing Zhai, Huiqiu Lin, Shicai Gong, "Spectral conditions for the existence of specified paths
and cycles in graphs", arXiv:1309.6700 (v1, 2013-09-25), https://arxiv.org/abs/1309.6700.
Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1309_6700.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Bipartite Edge-Count Lemma (Lemma 1.1) for `arXiv:1309.6700`

This module formalizes Lemma 1.1 (`main.tex:173-178`) of Zhai--Lin--Gong (`arXiv:1309.6700v1`),
together with reusable structural helpers for vertex deletion, complete-bipartite isomorphism from
full cross-adjacency, alternating paths in complete bipartite subgraphs, and longest-path endpoint
rotation:

1. **Structural and path helpers**:
   `card_edgeFinset_induce_compl_add_degree`, `card_edgeFinset_le_mul_of_isBipartiteWith`,
   `forall_adj_of_card_edgeFinset_eq_mul`, `completeBipartiteGraph_iso_of_forall_adj`,
   `exists_walk_odd_completeBipartite_ending`, `longest_path_rotate_adj_mem_support`,
   `free_pathGraph_of_isPath_length_add_one`.
2. **Lemma 1.1 (under `namespace Papers.arxiv_1309_6700`)**:
   `IsBipartiteWith.card_edgeFinset_le_of_not_hasPathEndpointsIn`,
   `IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn`, and
   `IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn_one_of_connected`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1309.6700v1`), Section 1 and Section 2 (Lemma 1.1, lines
173--178 and 218--272).

## Formalization Notes

In Lemma 1.1 (`main.tex:173-178`), the inequality `e(G) ≤ |Y|` holds for `k = 1`, whereas the
equality characterization requires `2 ≤ k` (or connectedness of `G` at `k = 1`): for `k = 1`, the
disconnected bipartite graph `K_2 ⊔ K_2` has `|X| = 2 ≥ 1`, `|Y| = 2 ≥ 0`, no `P_3` with both
endpoints in `X`, and `e(G) = 2 = |Y|`, yet `G ≇ K_{2,2}` and `|X| ≠ 1`, `|Y| ≠ 0`.
-/

public section

namespace Papers.arxiv_1309_6700

open SimpleGraph Finset

/-! ### 1. Structural Helpers: Deletion, Isomorphism, Bipartite Paths, and Rotation -/

section Helpers

/-- A simple walk `p` of length `n - 1` cannot exist in a `pathGraph n`-free graph. -/
theorem free_pathGraph_of_isPath_length_add_one {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hfree : (pathGraph n).Free G) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hlen : p.length + 1 = n) : False := by
  classical
  let e : pathGraph n ≃g pathGraph (p.length + 1) :=
    { toEquiv := finCongr hlen.symm, map_rel_iff' := by intro a b; simp [pathGraph_adj] }
  exact hfree ⟨hp.pathGraphCopy.comp e.toCopy⟩

/-- Deleting a vertex `u` reduces `|E(G)|` by `G.degree u`. -/
theorem card_edgeFinset_induce_compl_add_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) [Fintype ({u}ᶜ : Set V)]
    [DecidableRel (G.induce ({u}ᶜ : Set V)).Adj] :
    (G.induce ({u}ᶜ : Set V)).edgeFinset.card + G.degree u = G.edgeFinset.card := by
  classical
  have h1 : (G.induce ({u}ᶜ : Set V)).edgeFinset.card =
      (G.deleteIncidenceSet u).edgeFinset.card := by
    convert card_edgeFinset_induce_compl_singleton G u
  rw [h1, edgeFinset_deleteIncidenceSet_eq_sdiff, ← card_incidenceFinset_eq_degree]
  exact Finset.card_sdiff_add_card_eq_card (G.incidenceFinset_subset u)

private lemma isBipartiteWith_induce_compl {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (u : V) [DecidableEq V]
    [Fintype ({u}ᶜ : Set V)] :
    (G.induce ({u}ᶜ : Set V)).IsBipartiteWith
      ((Finset.univ.filter fun x : ({u}ᶜ : Set V) ↦ x.1 ∈ X.erase u : Finset ({u}ᶜ : Set V)) :
        Set ({u}ᶜ : Set V))
      ((Finset.univ.filter fun x : ({u}ᶜ : Set V) ↦ x.1 ∈ Y.erase u : Finset ({u}ᶜ : Set V)) :
        Set ({u}ᶜ : Set V)) := by
  refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
      true_and] at hx hy
    exact Set.disjoint_left.mp hXY.disjoint hx.2 hy.2
  · have hxu : x.1 ≠ u := x.2
    have hyu : y.1 ≠ u := y.2
    rcases hXY.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨by simpa [Finset.mem_erase, hxu] using hx,
        by simpa [Finset.mem_erase, hyu] using hy⟩
    · exact Or.inr ⟨by simpa [Finset.mem_erase, hxu] using hx,
        by simpa [Finset.mem_erase, hyu] using hy⟩

private lemma cov_filter_induce_compl {V : Type*} [DecidableEq V]
    {X Y : Finset V} (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y) (u : V) [Fintype ({u}ᶜ : Set V)] :
    ∀ x : ({u}ᶜ : Set V),
      x ∈ Finset.univ.filter (fun z : ({u}ᶜ : Set V) ↦ z.1 ∈ X.erase u) ∨
        x ∈ Finset.univ.filter (fun z : ({u}ᶜ : Set V) ↦ z.1 ∈ Y.erase u) := by
  intro x
  rcases hcov x.1 with hx | hy
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨x.2, hx⟩⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨x.2, hy⟩⟩)

private lemma card_filter_subtype_compl_erase {V : Type*} [DecidableEq V]
    {u : V} (S : Finset V) [Fintype ({u}ᶜ : Set V)] :
    (Finset.univ.filter fun x : ({u}ᶜ : Set V) ↦ x.1 ∈ S.erase u).card = (S.erase u).card := by
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro v hv
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    exact ⟨⟨v, hvu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

private lemma not_hasPathEndpointsIn_induce_compl {V : Type*} {G : SimpleGraph V}
    {X : Finset V} (u : V) {r : ℕ} (hfree : ¬ HasPathEndpointsIn G r (X : Set V))
    [DecidableEq V] [Fintype ({u}ᶜ : Set V)] :
    ¬ HasPathEndpointsIn (G.induce ({u}ᶜ : Set V)) r
      ((Finset.univ.filter fun x : ({u}ᶜ : Set V) ↦ x.1 ∈ X.erase u : Finset ({u}ᶜ : Set V)) :
        Set ({u}ᶜ : Set V)) := by
  intro hp; apply hfree
  obtain ⟨hr, f, hf0, hfr⟩ := hp
  refine ⟨hr, (Embedding.induce ({u}ᶜ : Set V)).toCopy.comp f, ?_, ?_⟩
  · have h0 := hf0; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_erase, true_and] at h0; exact h0.2
  · have h1 := hfr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_erase, true_and] at h1; exact h1.2

/-- Every bipartite graph `G` with parts `X, Y` satisfies `|E(G)| ≤ |X| * |Y|`. -/
theorem card_edgeFinset_le_mul_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    G.edgeFinset.card ≤ X.card * Y.card := by
  rw [← crossEdgeCount_eq_card_edgeFinset_of_isBipartiteWith G hXY]
  exact crossEdgeCount_le_card_mul_card G X Y

/-- If a bipartite graph `G` with parts `X, Y` has `|E(G)| = |X| * |Y|`, then every `x ∈ X` is
adjacent to every `y ∈ Y`. -/
theorem forall_adj_of_card_edgeFinset_eq_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (heq : G.edgeFinset.card = X.card * Y.card) :
    ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
  classical
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hXY.disjoint
  rw [← crossEdgeCount_eq_card_edgeFinset_of_isBipartiteWith G hXY,
    crossEdgeCount_eq_sum_card_filter G hdisj] at heq
  have hle : ∀ x ∈ X, (Y.filter (G.Adj x)).card ≤ Y.card := fun x _ ↦ Finset.card_filter_le _ _
  have hsum_eq : ∑ _x ∈ X, Y.card = X.card * Y.card := by simp [smul_eq_mul]
  have heach : ∀ x ∈ X, (Y.filter (G.Adj x)).card = Y.card :=
    (Finset.sum_eq_sum_iff_of_le hle).mp (heq.trans hsum_eq.symm)
  intro x hx y hy
  have hsub : Y.filter (G.Adj x) = Y := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (heach x hx).ge
  exact (Finset.mem_filter.mp (hsub ▸ hy)).2

/-- A bipartite graph with covering parts `X, Y` and all cross-edges present is isomorphic to
`K_{|X|, |Y|}`. -/
theorem completeBipartiteGraph_iso_of_forall_adj {V : Type*}
    {G : SimpleGraph V} {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y)
    (hall : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    Nonempty (G ≃g completeBipartiteGraph (Fin X.card) (Fin Y.card)) := by
  classical
  let eX : X ≃ Fin X.card := Fintype.equivFinOfCardEq (Fintype.card_coe X)
  let eY : Y ≃ Fin Y.card := Fintype.equivFinOfCardEq (Fintype.card_coe Y)
  let equiv : V ≃ Fin X.card ⊕ Fin Y.card :=
    { toFun := fun v ↦ if hv : v ∈ X then Sum.inl (eX ⟨v, hv⟩)
        else Sum.inr (eY ⟨v, (hcov v).resolve_left hv⟩)
      invFun := Sum.elim (fun i ↦ (eX.symm i).1) (fun j ↦ (eY.symm j).1)
      left_inv := fun v ↦ by by_cases hv : v ∈ X <;> simp [hv]
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp [(eX.symm i).2]
        | inr j =>
          have hjX : (eY.symm j).1 ∉ X := Set.disjoint_right.mp hXY.disjoint (eY.symm j).2
          simp [hjX] }
  refine ⟨{ toEquiv := equiv, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change (completeBipartiteGraph (Fin X.card) (Fin Y.card)).Adj (equiv u) (equiv v) ↔ G.Adj u v
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · have hn1 : ¬ (completeBipartiteGraph (Fin X.card) (Fin Y.card)).Adj (equiv u) (equiv v) := by
      simp [equiv, hu, hv]
    have hn2 : ¬ G.Adj u v := fun hadj ↦
      Set.disjoint_left.mp hXY.disjoint hv (hXY.mem_of_mem_adj hu hadj)
    exact iff_of_false hn1 hn2
  · have hvY : v ∈ Y := (hcov v).resolve_left hv
    exact iff_of_true (by simp [equiv, hu, hv]) (hall u hu v hvY)
  · have huY : u ∈ Y := (hcov u).resolve_left hu
    exact iff_of_true (by simp [equiv, hu, hv]) (hall v hv u huY).symm
  · have huY : u ∈ Y := (hcov u).resolve_left hu
    have hn1 : ¬ (completeBipartiteGraph (Fin X.card) (Fin Y.card)).Adj (equiv u) (equiv v) := by
      simp [equiv, hu, hv]
    have hn2 : ¬ G.Adj u v := fun hadj ↦ hv (hXY.mem_of_mem_adj' huY hadj.symm)
    exact iff_of_false hn1 hn2

private lemma exists_walk_even_completeBipartite_aux {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B)
    (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∀ m : ℕ, m + 1 ≤ A.card → m ≤ B.card → ∀ a₁ ∈ A,
      ∃ S_A ⊆ A, ∃ S_B ⊆ B, S_A.card = m + 1 ∧ S_B.card = m ∧
        ∃ a₀ ∈ S_A, ∃ p : G.Walk a₀ a₁, p.IsPath ∧ p.length = 2 * m ∧
          ∀ z : V, z ∈ p.support ↔ z ∈ S_A ∪ S_B
  | 0, _, _, a₁, ha₁ =>
    ⟨{a₁}, Finset.singleton_subset_iff.mpr ha₁, ∅, Finset.empty_subset B,
      Finset.card_singleton a₁, Finset.card_empty, a₁, Finset.mem_singleton_self a₁,
      .nil, .nil, rfl, fun z ↦ by simp⟩
  | m + 1, hA, hB, a₁, ha₁ => by
    obtain ⟨S_A, hSA, S_B, hSB, hcA, hcB, a₀, ha₀S, p, hp, hlen, hsupp⟩ :=
      exists_walk_even_completeBipartite_aux hdisj hall m (by omega) (by omega) a₁ ha₁
    have hneA : (A \ S_A).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
      absurd (Finset.card_le_card hsub) (by omega)
    have hneB : (B \ S_B).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
      absurd (Finset.card_le_card hsub) (by omega)
    obtain ⟨a', ha'⟩ := hneA; obtain ⟨b', hb'⟩ := hneB
    rw [Finset.mem_sdiff] at ha' hb'
    have ha'B : a' ∉ S_B := fun h ↦ Finset.disjoint_left.mp hdisj ha'.1 (hSB h)
    have hb'A : b' ∉ S_A := fun h ↦ Finset.disjoint_right.mp hdisj hb'.1 (hSA h)
    have hab' : a' ≠ b' := fun h ↦ Finset.disjoint_left.mp hdisj ha'.1 (h ▸ hb'.1)
    have ha'p : a' ∉ p.support := fun h ↦ by
      rw [hsupp, Finset.mem_union] at h; exact h.elim ha'.2 ha'B
    have hb'p : b' ∉ p.support := fun h ↦ by
      rw [hsupp, Finset.mem_union] at h; exact h.elim hb'A hb'.2
    refine ⟨insert a' S_A, Finset.insert_subset ha'.1 hSA, insert b' S_B,
      Finset.insert_subset hb'.1 hSB, Finset.card_insert_of_notMem ha'.2 |>.trans (by omega),
      Finset.card_insert_of_notMem hb'.2 |>.trans (by omega),
      a', Finset.mem_insert_self a' S_A,
      Walk.cons (hall a' ha'.1 b' hb'.1) (Walk.cons (hall a₀ (hSA ha₀S) b' hb'.1).symm p),
      ?_, by simp [Walk.length_cons, hlen]; omega, fun z ↦ ?_⟩
    · exact ((hp.cons hb'p).cons (by
        simp only [Walk.support_cons, List.mem_cons]
        rintro (rfl | h); exacts [hab' rfl, ha'p h]))
    · simp only [Walk.support_cons, List.mem_cons, hsupp, Finset.mem_union, Finset.mem_insert]
      tauto

private lemma exists_walk_even_completeBipartite_ending {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B)
    (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) {m : ℕ} (hA : m + 1 ≤ A.card) (hB : m ≤ B.card)
    (a₁ : V) (ha₁ : a₁ ∈ A) :
    ∃ a₀ ∈ A, ∃ p : G.Walk a₀ a₁, p.IsPath ∧ p.length = 2 * m ∧ ∀ z ∈ p.support, z ∈ A ∪ B := by
  obtain ⟨S_A, hSA, S_B, hSB, _, _, a₀, ha₀S, p, hp, hlen, hsupp⟩ :=
    exists_walk_even_completeBipartite_aux hdisj hall m hA hB a₁ ha₁
  exact ⟨a₀, hSA ha₀S, p, hp, hlen, fun z hz ↦
    Finset.union_subset (Finset.Subset.trans hSA Finset.subset_union_left)
      (Finset.Subset.trans hSB Finset.subset_union_right) ((hsupp z).mp hz)⟩

/-- Given disjoint vertex sets `A, B` with every vertex in `A` adjacent to every vertex in `B`,
`1 ≤ m`, `m ≤ |A|`, `m ≤ |B|`, and `b₁ ∈ B`, there exists a simple path of length `2 * m - 1`
starting in `A`, ending at `b₁`, and supported in `A ∪ B`. -/
theorem exists_walk_odd_completeBipartite_ending {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B)
    (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) {m : ℕ} (hm : 1 ≤ m) (hA : m ≤ A.card)
    (hB : m ≤ B.card) {b₁ : V} (hb₁ : b₁ ∈ B) :
    ∃ a₀ ∈ A, ∃ p : G.Walk a₀ b₁, p.IsPath ∧ p.length = 2 * m - 1 ∧
      ∀ z ∈ p.support, z ∈ A ∪ B := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₁, ha₁⟩ := hAne
  let B' := B.erase b₁
  have hdisj' : Disjoint A B' := hdisj.mono_right (Finset.erase_subset b₁ B)
  have hB' : m - 1 ≤ B'.card := by rw [Finset.card_erase_of_mem hb₁]; omega
  obtain ⟨a₀, ha₀, q, hq, hqlen, hqsub⟩ := exists_walk_even_completeBipartite_ending hdisj'
    (fun a ha b hb ↦ hall a ha b (Finset.erase_subset b₁ B hb))
    (by omega : (m - 1) + 1 ≤ A.card) hB' a₁ ha₁
  have hb₁_notMem : b₁ ∉ q.support := fun hmem ↦ by
    have hu := hqsub b₁ hmem
    rcases Finset.mem_union.mp hu with hb₁A | hb₁B'
    · exact Finset.disjoint_left.mp hdisj hb₁A hb₁
    · exact (Finset.mem_erase.mp hb₁B').1 rfl
  refine ⟨a₀, ha₀, q.concat (hall a₁ ha₁ b₁ hb₁), hq.concat hb₁_notMem _, by simp [hqlen]; omega,
    fun z hz ↦ ?_⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hz | rfl
  · exact Finset.union_subset Finset.subset_union_left
      (Finset.Subset.trans (Finset.erase_subset b₁ B) Finset.subset_union_right) (hqsub z hz)
  · exact Finset.mem_union_right A hb₁

private lemma exists_path_avoiding_finset {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (S : Finset V) {z₀ vstar : V} (hz₀ : z₀ ∈ S) (hvstar : vstar ∉ S) :
    ∃ z ∈ S, ∃ r : G.Walk z vstar, r.IsPath ∧ 1 ≤ r.length ∧
      ∀ w ∈ r.support, w ∈ S → w = z := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_isPath vstar z₀
  have hne : (S.filter (· ∈ p.support)).Nonempty :=
    ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, p.end_mem_support⟩⟩
  obtain ⟨z, hzS, hz_mem, hz_uniq⟩ := p.exists_mem_support_forall_mem_support_imp_eq S hne
  let r : G.Walk z vstar := (p.takeUntil z hz_mem).reverse
  have hr_path : r.IsPath := (hp.takeUntil hz_mem).reverse
  have hne_zv : z ≠ vstar := fun h ↦ hvstar (h ▸ hzS)
  have hr_pos : 1 ≤ r.length := by
    by_contra! hlt
    have h0 : r.length = 0 := by omega
    exact hne_zv (Walk.eq_of_length_eq_zero h0)
  refine ⟨z, hzS, r, hr_path, hr_pos, fun w hw hwS ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hw
  exact hz_uniq w hwS hw

/-- Longest-path endpoint rotation in a bipartite graph: if `p : G.Walk w₁ w₂` is a longest path
in `G` starting in `A` and `w₁` is adjacent to every `b ∈ B ∩ p.support`, then every vertex
`a ∈ A ∩ p.support` has all its neighbors inside `p.support`. -/
theorem longest_path_rotate_adj_mem_support {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} (hAB : G.IsBipartiteWith (A : Set V) (B : Set V))
    {w₁ w₂ : V} (p : G.Walk w₁ w₂) (hp : p.IsPath)
    (hmax : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hw₁ : w₁ ∈ A) (hsub : ∀ b ∈ B, b ∈ p.support → G.Adj w₁ b) :
    ∀ a ∈ A, a ∈ p.support → ∀ y : V, G.Adj a y → y ∈ p.support := by
  classical
  intro a haA ha_mem y hay
  by_contra hyn
  by_cases haw₁ : a = w₁
  · subst haw₁
    have hle := hmax _ _ (Walk.cons hay.symm p) (hp.cons hyn)
    simp [Walk.length_cons] at hle
  by_cases haw₂ : a = w₂
  · subst haw₂
    have hyn' : y ∉ p.reverse.support := by simpa [Walk.support_reverse] using hyn
    have hle := hmax _ _ (Walk.cons hay.symm p.reverse) (hp.reverse.cons hyn')
    simp [Walk.length_cons] at hle
  let p₁ : G.Walk w₁ a := p.takeUntil a ha_mem
  let p₂ : G.Walk a w₂ := p.dropUntil a ha_mem
  have hp_eq : p₁.append p₂ = p := p.take_spec ha_mem
  cases hp₂_eq : p₂ with
  | nil => exact haw₂ rfl
  | @cons _ b _ hab r =>
    have hbB : b ∈ B := hAB.mem_of_mem_adj haA hab
    have hb_mem : b ∈ p.support := Walk.support_dropUntil_subset_support p ha_mem
      (by change b ∈ p₂.support; rw [hp₂_eq]; simp [Walk.support_cons])
    have hw₁b : G.Adj w₁ b := hsub b hbB hb_mem
    have hp_app : p₁.append (Walk.cons hab r) = p := hp₂_eq ▸ hp_eq
    have hp_isPath : (p₁.append (Walk.cons hab r)).IsPath := hp_app ▸ hp
    rw [Walk.isPath_append] at hp_isPath
    obtain ⟨hp₁, hr_cons, hdisj_p⟩ := hp_isPath
    have hr_path : r.IsPath := by simpa using hr_cons
    have hdisj_p' : p₁.support.Disjoint r.support := by simpa [Walk.support_cons] using hdisj_p
    have hb_not_p₁_rev : b ∉ p₁.reverse.support := by
      simpa [Walk.support_reverse] using List.disjoint_right.mp hdisj_p' r.start_mem_support
    let q₁ : G.Walk a b := p₁.reverse.concat hw₁b
    have hq₁ : q₁.IsPath := hp₁.reverse.concat hb_not_p₁_rev hw₁b
    have hdisj_q : q₁.support.Disjoint r.support.tail := by
      intro z hz1 hz2
      have hzr : z ∈ r.support := List.mem_of_mem_tail hz2
      have hzb : z ≠ b := fun heq ↦ by
        subst heq; have hnd := hr_path.support_nodup
        cases hr_eq : r with
        | nil => simp [hr_eq] at hz2
        | @cons _ c _ hbc r' =>
          rw [hr_eq, Walk.support_cons, List.tail_cons] at hz2
          rw [hr_eq, Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hz2
      simp only [q₁, Walk.support_concat, List.mem_append, Walk.support_reverse,
        List.mem_reverse, List.mem_singleton] at hz1
      rcases hz1 with hz1 | rfl
      exacts [List.disjoint_left.mp hdisj_p' hz1 hzr, hzb rfl]
    let q : G.Walk a w₂ := q₁.append r
    have hq_path : q.IsPath := (Walk.isPath_append q₁ r).mpr ⟨hq₁, hr_path.tail, hdisj_q⟩
    have hyq : y ∉ q.support := by
      intro hy; rw [Walk.mem_support_append_iff] at hy
      rcases hy with hy | hy
      · simp only [q₁, Walk.support_concat, List.mem_append, Walk.support_reverse,
          List.mem_reverse, List.mem_singleton] at hy
        rcases hy with hy | rfl
        exacts [hyn (Walk.support_takeUntil_subset_support p ha_mem hy), hyn hb_mem]
      · exact hyn (Walk.support_dropUntil_subset_support p ha_mem
          (by change y ∈ p₂.support; rw [hp₂_eq]; simp [Walk.support_cons, hy]))
    have hlen_p : p.length = p₁.length + (1 + r.length) := by
      rw [← hp_app, Walk.length_append, Walk.length_cons]; omega
    have hlen_q : q.length = p₁.length + 1 + r.length := by
      simp [q, q₁, Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have hle := hmax _ _ (Walk.cons hay.symm q) (hq_path.cons hyq)
    simp only [Walk.length_cons] at hle; omega

private lemma card_filter_connectedComponent_sum {V : Type*}
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (S : Finset V) :
    ∑ c : G.ConnectedComponent, (S.filter fun v ↦ G.connectedComponentMk v = c).card = S.card := by
  classical
  have hpart : (Finset.univ.biUnion fun c : G.ConnectedComponent ↦
      S.filter fun v ↦ G.connectedComponentMk v = c) = S := by ext v; simp
  conv_rhs => rw [← hpart]
  rw [Finset.card_biUnion]
  intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
  simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)

private lemma exists_ne_of_not_connected {V : Type*} {G : SimpleGraph V}
    [Nonempty V] (hnc : ¬ G.Connected) [Fintype G.ConnectedComponent] :
    2 ≤ Fintype.card G.ConnectedComponent := by
  by_contra! hlt
  have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos
  have h1 : Fintype.card G.ConnectedComponent = 1 := by omega
  have : Subsingleton G.ConnectedComponent := Fintype.card_le_one_iff_subsingleton.mp h1.le
  exact hnc ⟨fun u v ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩

end Helpers

/-! ### 2. Lemma 1.1 (`main.tex:173-178`): `P_{2k+1}`-Endpoint-in-`X` Edge Bound -/

section LemmaOneOne

private lemma lemma_one_one_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y)
    (hX : 1 ≤ X.card) (hfree : ¬ HasPathEndpointsIn G 3 (X : Set V)) :
    G.edgeFinset.card ≤ Y.card ∧
      (G.Connected → (G.edgeFinset.card = Y.card ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin X.card) (Fin Y.card)) ∧
          (X.card = 1 ∨ Y.card = 0))) := by
  classical
  have hdeg_le : ∀ y ∈ Y, G.degree y ≤ 1 := by
    intro y hy
    by_contra! hgt
    rw [← card_neighborFinset_eq_degree] at hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hgt
    rw [mem_neighborFinset] at hx₁ hx₂
    have hx₁X : x₁ ∈ X := hXY.mem_of_mem_adj' hy hx₁.symm
    have hx₂X : x₂ ∈ X := hXY.mem_of_mem_adj' hy hx₂.symm
    have hp : (Walk.cons hx₁.symm (Walk.cons hx₂ .nil)).IsPath := by
      simp [Walk.isPath_def, hx₁.ne.symm, hne, hx₂.ne]
    exact hfree ((hasPathEndpointsIn_iff_exists_walk (by omega : 1 ≤ 3)).mpr
      ⟨x₁, hx₁X, x₂, hx₂X, _, hp, rfl⟩)
  have hsum : G.edgeFinset.card = ∑ y ∈ Y, G.degree y :=
    (isBipartiteWith_sum_degrees_eq_card_edges' hXY).symm
  have hle : G.edgeFinset.card ≤ Y.card := by
    rw [hsum]
    calc ∑ y ∈ Y, G.degree y ≤ ∑ _y ∈ Y, 1 := Finset.sum_le_sum hdeg_le
      _ = Y.card := by simp
  refine ⟨hle, fun hconn ↦ ⟨fun heq ↦ ?_, fun ⟨⟨φ⟩, hsz⟩ ↦ ?_⟩⟩
  · have heach : ∀ y ∈ Y, G.degree y = 1 := fun y hy ↦ by
      have h1 : ∑ z ∈ Y, G.degree z = ∑ _z ∈ Y, 1 := by rw [← hsum, heq]; simp
      exact (Finset.sum_eq_sum_iff_of_le hdeg_le).mp h1 y hy
    by_cases hY0 : Y.card = 0
    · have hYempty : Y = ∅ := Finset.card_eq_zero.mp hY0
      have hXuniq : X.card = 1 := by
        refine Finset.card_eq_one.mpr ?_
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hX
        refine ⟨x₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x _ ↦ ?_⟩⟩
        obtain ⟨p⟩ := hconn x₀ x
        cases p with
        | nil => rfl
        | cons hadj _ =>
          have hy := hXY.mem_of_mem_adj hx₀ hadj
          rw [hYempty] at hy; simp at hy
      exact ⟨completeBipartiteGraph_iso_of_forall_adj hXY hcov fun _ _ y hy ↦ by
        rw [hYempty] at hy; simp at hy, Or.inr hY0⟩
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hY0)
      have hd0 : (G.neighborFinset y₀).card = 1 := by
        rw [card_neighborFinset_eq_degree, heach y₀ hy₀]
      obtain ⟨x₀, hx₀_uniq⟩ := Finset.card_eq_one.mp hd0
      have hx₀_adj : G.Adj y₀ x₀ :=
        (mem_neighborFinset G y₀ x₀).mp (hx₀_uniq ▸ Finset.mem_singleton_self x₀)
      have hx₀X : x₀ ∈ X := hXY.mem_of_mem_adj' hy₀ hx₀_adj.symm
      have hX_single : X = {x₀} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀X, fun x₁ hx₁ ↦ ?_⟩
        by_contra hne
        obtain ⟨p, hp⟩ := hconn.exists_isPath x₀ x₁
        cases p with
        | nil => exact hne rfl
        | @cons _ y₁ _ hadj₁ q =>
          have hy₁Y : y₁ ∈ Y := hXY.mem_of_mem_adj hx₀X hadj₁
          cases q with
          | nil => exact Set.disjoint_left.mp hXY.disjoint hx₁ hy₁Y
          | @cons _ x₂ _ hadj₂ r =>
            have hx₀₂ : x₀ ≠ x₂ := fun he ↦ by
              have hnd := hp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inr (he ▸ r.start_mem_support))
            have hdeg2 : 2 ≤ G.degree y₁ := by
              rw [← card_neighborFinset_eq_degree]
              exact Finset.one_lt_card.mpr ⟨x₀, (mem_neighborFinset G y₁ x₀).mpr hadj₁.symm,
                x₂, (mem_neighborFinset G y₁ x₂).mpr hadj₂, hx₀₂⟩
            have h1 := heach y₁ hy₁Y; omega
      have hX1 : X.card = 1 := by rw [hX_single, Finset.card_singleton]
      have hall : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
        intro x hx y hy
        have hx' : x = x₀ := by rw [hX_single, Finset.mem_singleton] at hx; exact hx
        subst hx'
        have hdeg_y : (G.neighborFinset y).card = 1 := by
          rw [card_neighborFinset_eq_degree, heach y hy]
        obtain ⟨x', hx'_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset y).card)
        have hadj' : G.Adj y x' := (mem_neighborFinset G y x').mp hx'_mem
        have hx'X : x' ∈ X := hXY.mem_of_mem_adj' hy hadj'.symm
        rw [hX_single, Finset.mem_singleton] at hx'X
        exact (hx'X ▸ hadj').symm
      exact ⟨completeBipartiteGraph_iso_of_forall_adj hXY hcov hall, Or.inl hX1⟩
  · rw [φ.card_edgeFinset_eq, card_edgeFinset_completeBipartiteGraph_fin]
    rcases hsz with h1 | h0
    · rw [h1, one_mul]
    · rw [h0, mul_zero]

private lemma lemma_one_one_connected_false {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y)
    {k : ℕ} (hk : 2 ≤ k) (hX : k + 1 ≤ X.card) (hY : k ≤ Y.card)
    (hfree : ¬ HasPathEndpointsIn G (2 * k + 1) (X : Set V))
    (hdegY : ∀ u ∈ Y, k ≤ G.degree u) (hdegX : ∀ v ∈ X, k - 1 ≤ G.degree v)
    (hconn : G.Connected) : False := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨w₁, w₂, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hmax_rev : ∀ {u₁ u₂ : V} (q : G.Walk u₁ u₂), q.IsPath →
      (∀ u v (r : G.Walk u v), r.IsPath → r.length ≤ q.length) → u₁ ∈ Y → False := by
    intro u₁ u₂ q hq hqmax hu₁Y
    have hX_q : (X.filter (· ∈ q.support)).card ≤ k := by
      by_contra! hgt
      cases q with
      | nil =>
        have hfilt : X.filter (· ∈ (Walk.nil : G.Walk u₁ u₁).support) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
            simp only [Walk.support_nil, List.mem_singleton]; rintro rfl
            exact Set.disjoint_left.mp hXY.disjoint hz hu₁Y
        rw [hfilt, Finset.card_empty] at hgt; omega
      | @cons _ x₀ _ h_u₁x₀ q' =>
        have hx₀X : x₀ ∈ X := hXY.mem_of_mem_adj' hu₁Y h_u₁x₀.symm
        have hq'_path : q'.IsPath := hq.of_cons
        have hfilt_eq : X.filter (· ∈ (Walk.cons h_u₁x₀ q').support) =
            X.filter (· ∈ q'.support) := by
          ext z; simp only [Finset.mem_filter, Walk.support_cons, List.mem_cons]
          refine ⟨fun ⟨hzX, hmem_z⟩ ↦ ⟨hzX, hmem_z.resolve_left ?_⟩,
            fun ⟨hzX, hmem_z⟩ ↦ ⟨hzX, Or.inr hmem_z⟩⟩
          rintro rfl; exact Set.disjoint_left.mp hXY.disjoint hzX hu₁Y
        have hq'_alt := IsBipartiteWith.card_filter_mem_support_le hXY hq'_path
          (Finset.mem_union_left Y hx₀X)
        rw [hfilt_eq] at hgt
        have hlen_ge : 2 * k ≤ q'.length := by omega
        let q'' := q'.take (2 * k)
        have hq''_len : q''.length = 2 * k := by simp [q'', Walk.take_length, hlen_ge]
        have hq''_endX : q'.getVert (2 * k) ∈ X :=
          ((IsBipartiteWith.walk_mem_parts hXY q'').1 hx₀X).1 ⟨k, by rw [hq''_len]; omega⟩
        exact hfree ((hasPathEndpointsIn_iff_exists_walk (by omega : 1 ≤ 2 * k + 1)).mpr
          ⟨x₀, hx₀X, _, hq''_endX, q'', hq'_path.take (2 * k), by rw [hq''_len]; omega⟩)
    have hnbr_sub : G.neighborFinset u₁ ⊆ X.filter (· ∈ q.support) := by
      intro x hx; rw [mem_neighborFinset] at hx
      refine Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj' hu₁Y hx.symm, ?_⟩
      by_contra hx_nmem
      have hle := hqmax _ _ (Walk.cons hx.symm q) (hq.cons hx_nmem)
      simp [Walk.length_cons] at hle
    have hdu₁ : k ≤ (G.neighborFinset u₁).card := by
      rw [card_neighborFinset_eq_degree]; exact hdegY u₁ hu₁Y
    have hX_q_eq : (X.filter (· ∈ q.support)).card = k :=
      le_antisymm hX_q (hdu₁.trans (Finset.card_le_card hnbr_sub))
    have hnbr_eq : G.neighborFinset u₁ = X.filter (· ∈ q.support) :=
      Finset.eq_of_subset_of_card_le hnbr_sub (by omega)
    have hY_rot := longest_path_rotate_adj_mem_support hXY.symm q hq hqmax hu₁Y
      (fun x hxX hx_mem ↦ (mem_neighborFinset G u₁ x).mp
        (hnbr_eq ▸ Finset.mem_filter.mpr ⟨hxX, hx_mem⟩))
    have hY_q_ge : k ≤ (Y.filter (· ∈ q.support)).card := by
      rcases hcov u₂ with hu₂X | hu₂Y
      · have heq := (IsBipartiteWith.countP_support_eq_of_mem_left_right hXY.symm q hu₁Y hu₂X).1
        rw [← Walk.IsPath.card_filter_mem_support_eq_countP hq Y,
          ← Walk.IsPath.card_filter_mem_support_eq_countP hq X] at heq
        omega
      · have heq := (IsBipartiteWith.countP_support_eq_of_mem_right_right hXY q hu₁Y hu₂Y).1
        rw [← Walk.IsPath.card_filter_mem_support_eq_countP hq Y,
          ← Walk.IsPath.card_filter_mem_support_eq_countP hq X] at heq
        omega
    have hall_q : ∀ x ∈ X.filter (· ∈ q.support), ∀ y ∈ Y.filter (· ∈ q.support), G.Adj x y := by
      intro x hx y hy
      have hyY := (Finset.mem_filter.mp hy).1
      have hsub_y : G.neighborFinset y ⊆ X.filter (· ∈ q.support) := by
        intro z hz; rw [mem_neighborFinset] at hz
        exact Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj' hyY hz.symm,
          hY_rot y hyY (Finset.mem_filter.mp hy).2 z hz⟩
      have hdy : k ≤ (G.neighborFinset y).card := by
        rw [card_neighborFinset_eq_degree]; exact hdegY y hyY
      have heq_y : G.neighborFinset y = X.filter (· ∈ q.support) :=
        Finset.eq_of_subset_of_card_le hsub_y (by omega)
      exact ((mem_neighborFinset G y x).mp (heq_y ▸ hx)).symm
    let S : Finset V := q.support.toFinset
    have hne_sdiff : (X \ (X.filter (· ∈ q.support))).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hsub ↦ absurd (Finset.card_le_card hsub) (by omega)
    obtain ⟨xstar, hxstar⟩ := hne_sdiff
    rw [Finset.mem_sdiff, Finset.mem_filter] at hxstar
    have hxstar_nS : xstar ∉ S := fun h ↦ hxstar.2 ⟨hxstar.1, List.mem_toFinset.mp h⟩
    obtain ⟨z, hzS, r, hr_path, hr_pos, hr_avoid⟩ := exists_path_avoiding_finset hconn S
      (List.mem_toFinset.mpr q.start_mem_support) hxstar_nS
    have hz_mem : z ∈ q.support := List.mem_toFinset.mp hzS
    have hzX : z ∈ X := by
      rcases hcov z with hzX | hzY
      · exact hzX
      · exfalso; cases r with
        | nil => simp at hr_pos
        | @cons _ w _ hzw _ =>
          have hw_mem := hY_rot z hzY hz_mem w hzw
          exact hzw.ne
            (hr_avoid w (by simp [Walk.support_cons]) (List.mem_toFinset.mpr hw_mem)).symm
    have hdisj_q : Disjoint (X.filter (· ∈ q.support)) (Y.filter (· ∈ q.support)) :=
      (Finset.disjoint_coe.mp hXY.disjoint).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    obtain ⟨a₀, ha₀, s, hs_path, hs_len, hs_sub⟩ :=
      exists_walk_even_completeBipartite_ending hdisj_q hall_q (m := k - 1) (by omega)
        (by omega) z (Finset.mem_filter.mpr ⟨hzX, hz_mem⟩)
    have ha₀X : a₀ ∈ X := (Finset.mem_filter.mp ha₀).1
    have hdisj_sr : s.support.Disjoint r.support.tail := by
      rw [List.disjoint_left]; intro w hw1 hw2
      have hw_mem : w ∈ q.support := by
        rcases Finset.mem_union.mp (hs_sub w hw1) with hw' | hw' <;>
          exact (Finset.mem_filter.mp hw').2
      have hw_eq := hr_avoid w (List.mem_of_mem_tail hw2) (List.mem_toFinset.mpr hw_mem)
      subst hw_eq; have hnd_r := hr_path.support_nodup
      cases r with
      | nil => simp at hr_pos
      | cons _ _ =>
        simp only [Walk.support_cons, List.nodup_cons] at hnd_r; exact hnd_r.1 hw2
    have hsr_path : (s.append r).IsPath :=
      (Walk.isPath_append s r).mpr ⟨hs_path, hr_path.tail, hdisj_sr⟩
    have hr_even : Even r.length := by
      by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
      exact Set.disjoint_left.mp hXY.disjoint hxstar.1
        (((IsBipartiteWith.walk_mem_parts hXY r).1 hzX).2 hodd)
    have hr_ge2 : 2 ≤ r.length := by obtain ⟨m', hm'⟩ := hr_even; omega
    have hsr_len : 2 * k ≤ (s.append r).length := by rw [Walk.length_append, hs_len]; omega
    let t := (s.append r).take (2 * k)
    have ht_len : t.length = 2 * k := by
      simp only [t, Walk.take_length]; rw [inf_of_le_left hsr_len]
    have ht_endX : (s.append r).getVert (2 * k) ∈ X :=
      ((IsBipartiteWith.walk_mem_parts hXY t).1 ha₀X).1 ⟨k, by rw [ht_len]; omega⟩
    exact hfree ((hasPathEndpointsIn_iff_exists_walk (by omega : 1 ≤ 2 * k + 1)).mpr
      ⟨a₀, ha₀X, _, ht_endX, t, hsr_path.take (2 * k), by rw [ht_len]; omega⟩)
  rcases hcov w₁ with hw₁X | hw₁Y
  · rcases hcov w₂ with hw₂X | hw₂Y
    · have hp_lt : p.length < 2 * k := by
        by_contra! hge
        let t := p.take (2 * k)
        have ht_len : t.length = 2 * k := by simp [t, Walk.take_length, hge]
        have ht_endX : p.getVert (2 * k) ∈ X :=
          ((IsBipartiteWith.walk_mem_parts hXY t).1 hw₁X).1 ⟨k, by rw [ht_len]; omega⟩
        exact hfree ((hasPathEndpointsIn_iff_exists_walk (by omega : 1 ≤ 2 * k + 1)).mpr
          ⟨w₁, hw₁X, _, ht_endX, t, hp.take (2 * k), by rw [ht_len]; omega⟩)
      have halt := IsBipartiteWith.countP_support_eq_of_mem_left_left hXY p hw₁X hw₂X
      rw [← Walk.IsPath.card_filter_mem_support_eq_countP hp X,
        ← Walk.IsPath.card_filter_mem_support_eq_countP hp Y] at halt
      have hY_p_le : (Y.filter (· ∈ p.support)).card ≤ k - 1 := by omega
      have hnbr_sub : G.neighborFinset w₁ ⊆ Y.filter (· ∈ p.support) := by
        intro y hy; rw [mem_neighborFinset] at hy
        refine Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj hw₁X hy, ?_⟩
        by_contra hy_nmem
        have hle := hmax _ _ (Walk.cons hy.symm p) (hp.cons hy_nmem)
        simp [Walk.length_cons] at hle
      have hdw₁ : k - 1 ≤ (G.neighborFinset w₁).card := by
        rw [card_neighborFinset_eq_degree]; exact hdegX w₁ hw₁X
      have hY_p_eq : (Y.filter (· ∈ p.support)).card = k - 1 :=
        le_antisymm hY_p_le (hdw₁.trans (Finset.card_le_card hnbr_sub))
      have hX_p_eq : (X.filter (· ∈ p.support)).card = k := by omega
      have hp_len_eq : p.length = 2 * k - 2 := by omega
      have hnbr_eq : G.neighborFinset w₁ = Y.filter (· ∈ p.support) :=
        Finset.eq_of_subset_of_card_le hnbr_sub (by omega)
      have hX_rot := longest_path_rotate_adj_mem_support hXY p hp hmax hw₁X
        (fun y hyY hy_mem ↦ (mem_neighborFinset G w₁ y).mp
          (hnbr_eq ▸ Finset.mem_filter.mpr ⟨hyY, hy_mem⟩))
      have hall_p : ∀ x ∈ X.filter (· ∈ p.support), ∀ y ∈ Y.filter (· ∈ p.support), G.Adj x y := by
        intro x hx y hy
        have hxX := (Finset.mem_filter.mp hx).1
        have hsub_x : G.neighborFinset x ⊆ Y.filter (· ∈ p.support) := by
          intro z hz; rw [mem_neighborFinset] at hz
          exact Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj hxX hz,
            hX_rot x hxX (Finset.mem_filter.mp hx).2 z hz⟩
        have hdx : k - 1 ≤ (G.neighborFinset x).card := by
          rw [card_neighborFinset_eq_degree]; exact hdegX x hxX
        have heq_x : G.neighborFinset x = Y.filter (· ∈ p.support) :=
          Finset.eq_of_subset_of_card_le hsub_x (by omega)
        exact (mem_neighborFinset G x y).mp (heq_x ▸ hy)
      let S : Finset V := p.support.toFinset
      have hne_sdiff : (Y \ (Y.filter (· ∈ p.support))).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub ↦ absurd (Finset.card_le_card hsub) (by omega)
      obtain ⟨ystar, hystar⟩ := hne_sdiff
      rw [Finset.mem_sdiff, Finset.mem_filter] at hystar
      have hystar_nS : ystar ∉ S := fun h ↦ hystar.2 ⟨hystar.1, List.mem_toFinset.mp h⟩
      obtain ⟨z, hzS, r, hr_path, hr_pos, hr_avoid⟩ := exists_path_avoiding_finset hconn S
        (List.mem_toFinset.mpr p.start_mem_support) hystar_nS
      have hz_mem : z ∈ p.support := List.mem_toFinset.mp hzS
      have hzY : z ∈ Y := by
        rcases hcov z with hzX | hzY
        · exfalso; cases r with
          | nil => simp at hr_pos
          | @cons _ w _ hzw _ =>
            have hw_mem := hX_rot z hzX hz_mem w hzw
            exact hzw.ne
              (hr_avoid w (by simp [Walk.support_cons]) (List.mem_toFinset.mpr hw_mem)).symm
        · exact hzY
      have hdisj_p : Disjoint (X.filter (· ∈ p.support)) (Y.filter (· ∈ p.support)) :=
        (Finset.disjoint_coe.mp hXY.disjoint).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)
      obtain ⟨_, _, s, hs_path, hs_len, hs_sub⟩ :=
        exists_walk_odd_completeBipartite_ending hdisj_p hall_p (m := k - 1) (by omega)
          (by omega) (by omega) (Finset.mem_filter.mpr ⟨hzY, hz_mem⟩)
      have hdisj_sr : s.support.Disjoint r.support.tail := by
        rw [List.disjoint_left]; intro w hw1 hw2
        have hw_mem : w ∈ p.support := by
          rcases Finset.mem_union.mp (hs_sub w hw1) with hw' | hw' <;>
            exact (Finset.mem_filter.mp hw').2
        have hw_eq := hr_avoid w (List.mem_of_mem_tail hw2) (List.mem_toFinset.mpr hw_mem)
        subst hw_eq; have hnd_r := hr_path.support_nodup
        cases r with
        | nil => simp at hr_pos
        | cons _ _ =>
          simp only [Walk.support_cons, List.nodup_cons] at hnd_r; exact hnd_r.1 hw2
      have hsr_path : (s.append r).IsPath :=
        (Walk.isPath_append s r).mpr ⟨hs_path, hr_path.tail, hdisj_sr⟩
      have hr_even : Even r.length := by
        by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
        exact Set.disjoint_right.mp hXY.disjoint hystar.1
          (((IsBipartiteWith.walk_mem_parts hXY r).2 hzY).2 hodd)
      have hr_ge2 : 2 ≤ r.length := by obtain ⟨m', hm'⟩ := hr_even; omega
      have hle := hmax _ _ (s.append r) hsr_path
      rw [Walk.length_append, hs_len] at hle; omega
    · exact hmax_rev p.reverse hp.reverse (fun u v r hr ↦ by
        simpa [Walk.length_reverse] using hmax u v r hr) hw₂Y
  · exact hmax_rev p hp hmax hw₁Y

private lemma lemma_one_one_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {X Y : Finset V}, G.IsBipartiteWith (X : Set V) (Y : Set V) → (∀ v : V, v ∈ X ∨ v ∈ Y) →
      ∀ {k : ℕ}, 2 ≤ k → k ≤ X.card → k - 1 ≤ Y.card →
      ¬ HasPathEndpointsIn G (2 * k + 1) (X : Set V) → Fintype.card V = n →
      G.edgeFinset.card ≤ (k - 1) * X.card + k * Y.card - k * (k - 1) ∧
        (G.edgeFinset.card = (k - 1) * X.card + k * Y.card - k * (k - 1) →
          Nonempty (G ≃g completeBipartiteGraph (Fin X.card) (Fin Y.card)) ∧
            (X.card = k ∨ Y.card = k - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ X Y hXY hcov k hk hX hY hfree hn
    classical
    have hrhs_ge : k * (k - 1) ≤ (k - 1) * X.card + k * Y.card := by nlinarith
    by_cases hYk : Y.card = k - 1
    · have hform : (k - 1) * X.card + k * Y.card - k * (k - 1) = X.card * Y.card := by
        rw [hYk, Nat.add_sub_cancel, Nat.mul_comm (k - 1) X.card]
      rw [hform]
      refine ⟨card_edgeFinset_le_mul_of_isBipartiteWith hXY, fun heq ↦ ?_⟩
      exact ⟨completeBipartiteGraph_iso_of_forall_adj hXY hcov
        (forall_adj_of_card_edgeFinset_eq_mul hXY heq), Or.inr hYk⟩
    by_cases hXk : X.card = k
    · have hform : (k - 1) * X.card + k * Y.card - k * (k - 1) = X.card * Y.card := by
        rw [hXk, Nat.mul_comm (k - 1) k, Nat.add_sub_cancel_left]
      rw [hform]
      refine ⟨card_edgeFinset_le_mul_of_isBipartiteWith hXY, fun heq ↦ ?_⟩
      exact ⟨completeBipartiteGraph_iso_of_forall_adj hXY hcov
        (forall_adj_of_card_edgeFinset_eq_mul hXY heq), Or.inl hXk⟩
    have hXgt : k + 1 ≤ X.card := by omega
    have hYgt : k ≤ Y.card := by omega
    by_cases hcase1 : ∃ u ∈ Y, G.degree u ≤ k - 1
    · obtain ⟨u, huY, hdu⟩ := hcase1
      let V' := ({u}ᶜ : Set V)
      let X' := Finset.univ.filter fun x : V' ↦ x.1 ∈ X.erase u
      let Y' := Finset.univ.filter fun x : V' ↦ x.1 ∈ Y.erase u
      have huX : u ∉ X := Set.disjoint_right.mp hXY.disjoint huY
      have hcX' : X'.card = X.card := by
        rw [card_filter_subtype_compl_erase, Finset.erase_eq_of_notMem huX]
      have hcY' : Y'.card = Y.card - 1 := by
        rw [card_filter_subtype_compl_erase, Finset.card_erase_of_mem huY]
      have hcV' : Fintype.card V' = n - 1 := by
        have h1 : Fintype.card ({u} : Set V) = 1 := Fintype.card_unique
        rw [Fintype.card_compl_set, h1, hn]
      have hn_pos : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos_iff.mpr ⟨u⟩
      have hih := (ih (n - 1) (by omega) (isBipartiteWith_induce_compl hXY u)
        (cov_filter_induce_compl hcov u) hk (by rw [hcX']; omega) (by rw [hcY']; omega)
        (not_hasPathEndpointsIn_induce_compl u hfree) hcV').1
      have hsplit := card_edgeFinset_induce_compl_add_degree G u
      have hbound : G.edgeFinset.card < (k - 1) * X.card + k * Y.card - k * (k - 1) := by
        rw [hcX', hcY'] at hih
        have hk_ge : k * (k - 1) ≤ (k - 1) * X.card + k * (Y.card - 1) := by nlinarith
        have hadd : (k - 1) * X.card + k * (Y.card - 1) + k = (k - 1) * X.card + k * Y.card := by
          rw [Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega : 1 ≤ Y.card)]
        omega
      exact ⟨hbound.le, fun heq ↦ absurd heq hbound.ne⟩
    push Not at hcase1
    by_cases hcase2 : ∃ v ∈ X, G.degree v ≤ k - 2
    · obtain ⟨v, hvX, hdv⟩ := hcase2
      let V' := ({v}ᶜ : Set V)
      let X' := Finset.univ.filter fun x : V' ↦ x.1 ∈ X.erase v
      let Y' := Finset.univ.filter fun x : V' ↦ x.1 ∈ Y.erase v
      have hvY : v ∉ Y := Set.disjoint_left.mp hXY.disjoint hvX
      have hcX' : X'.card = X.card - 1 := by
        rw [card_filter_subtype_compl_erase, Finset.card_erase_of_mem hvX]
      have hcY' : Y'.card = Y.card := by
        rw [card_filter_subtype_compl_erase, Finset.erase_eq_of_notMem hvY]
      have hcV' : Fintype.card V' = n - 1 := by
        have h1 : Fintype.card ({v} : Set V) = 1 := Fintype.card_unique
        rw [Fintype.card_compl_set, h1, hn]
      have hn_pos : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos_iff.mpr ⟨v⟩
      have hih := (ih (n - 1) (by omega) (isBipartiteWith_induce_compl hXY v)
        (cov_filter_induce_compl hcov v) hk (by rw [hcX']; omega) (by rw [hcY']; omega)
        (not_hasPathEndpointsIn_induce_compl v hfree) hcV').1
      have hsplit := card_edgeFinset_induce_compl_add_degree G v
      have hbound : G.edgeFinset.card < (k - 1) * X.card + k * Y.card - k * (k - 1) := by
        rw [hcX', hcY'] at hih
        have hk_ge : k * (k - 1) ≤ (k - 1) * (X.card - 1) + k * Y.card := by nlinarith
        have hadd : (k - 1) * (X.card - 1) + k * Y.card + (k - 1) =
            (k - 1) * X.card + k * Y.card := by
          rw [Nat.add_right_comm, ← Nat.mul_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega : 1 ≤ X.card)]
        omega
      exact ⟨hbound.le, fun heq ↦ absurd heq hbound.ne⟩
    push Not at hcase2
    have hdegY : ∀ u ∈ Y, k ≤ G.degree u := fun u hu ↦ by have := hcase1 u hu; omega
    have hdegX : ∀ v ∈ X, k - 1 ≤ G.degree v := fun v hv ↦ by have := hcase2 v hv; omega
    by_cases hconn : G.Connected
    · exact False.elim (lemma_one_one_connected_false hXY hcov hk hXgt hYgt hfree hdegY hdegX hconn)
    · have : Nonempty V := by
        obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < X.card); exact ⟨x⟩
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
      have hnum_c : 2 ≤ Fintype.card G.ConnectedComponent := exists_ne_of_not_connected hconn
      have : Nontrivial G.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp hnum_c
      have hc_bounds : ∀ c : G.ConnectedComponent,
          c.toSimpleGraph.edgeFinset.card ≤
            (k - 1) * (X.filter fun v ↦ G.connectedComponentMk v = c).card +
            k * (Y.filter fun v ↦ G.connectedComponentMk v = c).card - k * (k - 1) ∧
          k ≤ (X.filter fun v ↦ G.connectedComponentMk v = c).card ∧
          k - 1 ≤ (Y.filter fun v ↦ G.connectedComponentMk v = c).card := by
        intro c
        let Xc := Finset.univ.filter fun x : c.supp ↦ x.1 ∈ X
        let Yc := Finset.univ.filter fun x : c.supp ↦ x.1 ∈ Y
        have hXc_card : Xc.card = (X.filter fun v ↦ G.connectedComponentMk v = c).card := by
          refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩
          · intro v hv; obtain ⟨hvX, hvc⟩ := Finset.mem_filter.mp hv
            exact ⟨⟨v, hvc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX⟩, rfl⟩
        have hYc_card : Yc.card = (Y.filter fun v ↦ G.connectedComponentMk v = c).card := by
          refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩
          · intro v hv; obtain ⟨hvY, hvc⟩ := Finset.mem_filter.mp hv
            exact ⟨⟨v, hvc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩, rfl⟩
        have hne_c : (X.filter fun v ↦ G.connectedComponentMk v = c).Nonempty ∨
            (Y.filter fun v ↦ G.connectedComponentMk v = c).Nonempty := by
          obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
          rcases hcov v₀ with hv₀X | hv₀Y
          · exact Or.inl ⟨v₀, Finset.mem_filter.mpr ⟨hv₀X, hv₀⟩⟩
          · exact Or.inr ⟨v₀, Finset.mem_filter.mpr ⟨hv₀Y, hv₀⟩⟩
        have hXc_ge : k ≤ Xc.card ∧ k - 1 ≤ Yc.card := by
          have hsub_nx : ∀ v : V, G.connectedComponentMk v = c → v ∈ Y →
              G.neighborFinset v ⊆ X.filter fun w ↦ G.connectedComponentMk w = c := by
            intro v hvc hvY w hw; rw [mem_neighborFinset] at hw
            exact Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj' hvY hw.symm,
              (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans hvc⟩
          have hsub_ny : ∀ v : V, G.connectedComponentMk v = c → v ∈ X →
              G.neighborFinset v ⊆ Y.filter fun w ↦ G.connectedComponentMk w = c := by
            intro v hvc hvX w hw; rw [mem_neighborFinset] at hw
            exact Finset.mem_filter.mpr ⟨hXY.mem_of_mem_adj hvX hw,
              (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans hvc⟩
          rcases hne_c with ⟨x₀, hx₀⟩ | ⟨y₀, hy₀⟩
          · obtain ⟨hx₀X, hx₀c⟩ := Finset.mem_filter.mp hx₀
            have hdy₀ : 1 ≤ (G.neighborFinset x₀).card := by
              rw [card_neighborFinset_eq_degree]; have := hdegX x₀ hx₀X; omega
            have hYc_sub : k - 1 ≤ Yc.card := by
              rw [hYc_card]; have := hdegX x₀ hx₀X; rw [← card_neighborFinset_eq_degree] at this
              exact this.trans (Finset.card_le_card (hsub_ny x₀ hx₀c hx₀X))
            obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hdy₀
            obtain ⟨hy₀Y, hy₀c⟩ := Finset.mem_filter.mp (hsub_ny x₀ hx₀c hx₀X hy₀)
            have hXc_sub : k ≤ Xc.card := by
              rw [hXc_card]; have := hdegY y₀ hy₀Y; rw [← card_neighborFinset_eq_degree] at this
              exact this.trans (Finset.card_le_card (hsub_nx y₀ hy₀c hy₀Y))
            exact ⟨hXc_sub, hYc_sub⟩
          · obtain ⟨hy₀Y, hy₀c⟩ := Finset.mem_filter.mp hy₀
            have hdx₀ : 1 ≤ (G.neighborFinset y₀).card := by
              rw [card_neighborFinset_eq_degree]; have := hdegY y₀ hy₀Y; omega
            have hXc_sub : k ≤ Xc.card := by
              rw [hXc_card]; have := hdegY y₀ hy₀Y; rw [← card_neighborFinset_eq_degree] at this
              exact this.trans (Finset.card_le_card (hsub_nx y₀ hy₀c hy₀Y))
            obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hdx₀
            obtain ⟨hx₀X, hx₀c⟩ := Finset.mem_filter.mp (hsub_nx y₀ hy₀c hy₀Y hx₀)
            have hYc_sub : k - 1 ≤ Yc.card := by
              rw [hYc_card]; have := hdegX x₀ hx₀X; rw [← card_neighborFinset_eq_degree] at this
              exact this.trans (Finset.card_le_card (hsub_ny x₀ hx₀c hx₀X))
            exact ⟨hXc_sub, hYc_sub⟩
        have hlt_c : Fintype.card c.supp < n := by
          have hpos_other : ∀ c' : G.ConnectedComponent, 1 ≤ Fintype.card c'.supp := fun c' ↦
            Fintype.card_pos_iff.mpr c'.nonempty_supp.to_subtype
          have hsum_v : ∑ c' : G.ConnectedComponent, Fintype.card c'.supp = Fintype.card V := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr ⟨fun ⟨_, v, _⟩ ↦ v,
              fun v ↦ ⟨G.connectedComponentMk v, v, rfl⟩,
              fun ⟨_, _, hv⟩ ↦ by subst hv; rfl, fun _ ↦ rfl⟩
          have hle_sum : Fintype.card c.supp + 1 ≤ ∑ c' : G.ConnectedComponent,
              Fintype.card c'.supp := by
            obtain ⟨c', hc'⟩ := exists_ne c
            have h := Finset.add_le_sum (s := Finset.univ)
              (f := fun c'' : G.ConnectedComponent ↦ Fintype.card c''.supp)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c) (Finset.mem_univ c') hc'.symm
            linarith [hpos_other c']
          omega
        have hbip_c : c.toSimpleGraph.IsBipartiteWith (Xc : Set c.supp) (Yc : Set c.supp) := by
          refine ⟨Set.disjoint_left.mpr fun x hx hy ↦ ?_, fun x y hadj ↦ ?_⟩
          · simp only [Xc, Yc, Finset.mem_coe, Finset.mem_filter] at hx hy
            exact Set.disjoint_left.mp hXY.disjoint hx.2 hy.2
          · rcases hXY.mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
            · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
        have hcov_c : ∀ x : c.supp, x ∈ Xc ∨ x ∈ Yc := fun x ↦ by
          rcases hcov x.1 with hx | hy
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
        have hfree_c : ¬ HasPathEndpointsIn c.toSimpleGraph (2 * k + 1) (Xc : Set c.supp) := by
          intro hp; apply hfree
          obtain ⟨hr, f, hf0, hfr⟩ := hp
          let emb : Copy c.toSimpleGraph G :=
            { toHom := ⟨Subtype.val, fun h ↦ h⟩, injective' := Subtype.val_injective }
          refine ⟨hr, emb.comp f, ?_, ?_⟩
          · have := hf0; simp only [Xc, Finset.mem_coe, Finset.mem_filter] at this; exact this.2
          · have := hfr; simp only [Xc, Finset.mem_coe, Finset.mem_filter] at this; exact this.2
        have hih_c := (ih (Fintype.card c.supp) hlt_c hbip_c hcov_c hk hXc_ge.1 hXc_ge.2
          hfree_c rfl).1
        rw [hXc_card, hYc_card] at hih_c hXc_ge
        exact ⟨hih_c, hXc_ge.1, hXc_ge.2⟩
      have hsum_edges : G.edgeFinset.card = ∑ c : G.ConnectedComponent,
          c.toSimpleGraph.edgeFinset.card := card_edgeFinset_eq_sum_connectedComponent G
      have hsum_X := card_filter_connectedComponent_sum G X
      have hsum_Y := card_filter_connectedComponent_sum G Y
      have hle_z : (G.edgeFinset.card : ℤ) ≤
          ∑ c : G.ConnectedComponent,
            (((k - 1 : ℕ) : ℤ) * ((X.filter fun v ↦ G.connectedComponentMk v = c).card : ℤ) +
              (k : ℤ) * ((Y.filter fun v ↦ G.connectedComponentMk v = c).card : ℤ) -
              (k : ℤ) * ((k - 1 : ℕ) : ℤ)) := by
        rw [hsum_edges, Nat.cast_sum]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        obtain ⟨hc1, hcX, hcY⟩ := hc_bounds c
        have hge_c : k * (k - 1) ≤
            (k - 1) * (X.filter fun v ↦ G.connectedComponentMk v = c).card +
            k * (Y.filter fun v ↦ G.connectedComponentMk v = c).card := by nlinarith
        zify [hge_c] at hc1 ⊢; exact hc1
      have hsum_z :
          ∑ c : G.ConnectedComponent,
            (((k - 1 : ℕ) : ℤ) * ((X.filter fun v ↦ G.connectedComponentMk v = c).card : ℤ) +
              (k : ℤ) * ((Y.filter fun v ↦ G.connectedComponentMk v = c).card : ℤ) -
              (k : ℤ) * ((k - 1 : ℕ) : ℤ)) =
          ((k - 1 : ℕ) : ℤ) * (X.card : ℤ) + (k : ℤ) * (Y.card : ℤ) -
            (Fintype.card G.ConnectedComponent : ℤ) * ((k : ℤ) * ((k - 1 : ℕ) : ℤ)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hX_z : ∑ c : G.ConnectedComponent,
            ((X.filter fun v ↦ G.connectedComponentMk v = c).card : ℤ) = (X.card : ℤ) := by
          rw [← Nat.cast_sum, hsum_X]
        have hY_z : ∑ c : G.ConnectedComponent,
            ((Y.filter fun v ↦ G.connectedComponentMk v = c).card : ℤ) = (Y.card : ℤ) := by
          rw [← Nat.cast_sum, hsum_Y]
        rw [hX_z, hY_z]; ring
      have hstrict : G.edgeFinset.card < (k - 1) * X.card + k * Y.card - k * (k - 1) := by
        have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        have hk2 : (2 : ℤ) ≤ (k : ℤ) * ((k - 1 : ℕ) : ℤ) := by
          rw [hk1]; have : (2 : ℤ) ≤ k := by exact_mod_cast hk
          nlinarith [show (0 : ℤ) ≤ (k : ℤ) + 1 by omega]
        have hnum2 : (2 : ℤ) ≤ Fintype.card G.ConnectedComponent := by exact_mod_cast hnum_c
        zify [hrhs_ge] at hle_z ⊢; nlinarith
      exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne⟩

/-- **Lemma 1.1** (`main.tex:173-178`, source label `le1`, inequality): in a finite bipartite graph
`G = ⟨X, Y⟩` with `|X| ≥ k`, `|Y| ≥ k - 1`, and `1 ≤ k`, if `G` contains no `P_{2k+1}` with both
endpoints in `X`, then `e(G) ≤ (k - 1)|X| + k|Y| - k(k - 1)`. -/
theorem IsBipartiteWith.card_edgeFinset_le_of_not_hasPathEndpointsIn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y)
    {k : ℕ} (hk : 1 ≤ k) (hX : k ≤ X.card) (hY : k - 1 ≤ Y.card)
    (hfree : ¬ HasPathEndpointsIn G (2 * k + 1) (X : Set V)) :
    G.edgeFinset.card ≤ (k - 1) * X.card + k * Y.card - k * (k - 1) := by
  by_cases hk2 : 2 ≤ k
  · exact (lemma_one_one_aux (Fintype.card V) hXY hcov hk2 hX hY hfree rfl).1
  · have hk1 : k = 1 := by omega
    subst hk1; simpa using (lemma_one_one_one hXY hcov hX hfree).1

/-- **Lemma 1.1** (`main.tex:173-178`, source label `le1`, equality for `2 ≤ k`): in a finite
bipartite graph `G = ⟨X, Y⟩` with `2 ≤ k`, `|X| ≥ k`, `|Y| ≥ k - 1`, and no `P_{2k+1}` with both
endpoints in `X`, equality `e(G) = (k - 1)|X| + k|Y| - k(k - 1)` holds if and only if
`G ≃g K_{|X|, |Y|}` with `|X| = k` or `|Y| = k - 1`. -/
theorem IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y)
    {k : ℕ} (hk : 2 ≤ k) (hX : k ≤ X.card) (hY : k - 1 ≤ Y.card)
    (hfree : ¬ HasPathEndpointsIn G (2 * k + 1) (X : Set V)) :
    G.edgeFinset.card = (k - 1) * X.card + k * Y.card - k * (k - 1) ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin X.card) (Fin Y.card)) ∧
        (X.card = k ∨ Y.card = k - 1) := by
  refine ⟨(lemma_one_one_aux (Fintype.card V) hXY hcov hk hX hY hfree rfl).2, ?_⟩
  rintro ⟨⟨φ⟩, hsz⟩
  classical
  rw [φ.card_edgeFinset_eq, card_edgeFinset_completeBipartiteGraph_fin]
  rcases hsz with h1 | h2
  · rw [h1, Nat.mul_comm (k - 1) k, Nat.add_sub_cancel_left]
  · rw [h2, Nat.add_sub_cancel, Nat.mul_comm (k - 1) X.card]

/-- **Lemma 1.1** (`main.tex:173-178`, source label `le1`, connected `k = 1` equality): when
`G = ⟨X, Y⟩` is connected with `|X| ≥ 1` and no `P_3` with both endpoints in `X`, equality
`e(G) = |Y|` holds if and only if `G ≃g K_{|X|, |Y|}` with `|X| = 1` or `|Y| = 0`. -/
theorem IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn_one_of_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hXY : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hcov : ∀ v : V, v ∈ X ∨ v ∈ Y)
    (hconn : G.Connected) (hX : 1 ≤ X.card)
    (hfree : ¬ HasPathEndpointsIn G 3 (X : Set V)) :
    G.edgeFinset.card = Y.card ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin X.card) (Fin Y.card)) ∧
        (X.card = 1 ∨ Y.card = 0) :=
  (lemma_one_one_one hXY hcov hX hfree).2 hconn

end LemmaOneOne

end Papers.arxiv_1309_6700
