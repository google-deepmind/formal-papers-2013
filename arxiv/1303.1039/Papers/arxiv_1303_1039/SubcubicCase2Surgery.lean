module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.Defs

import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Case 2 Graph Surgery for Subcubic Outerplanar Graphs

Establishes the Case 2 `(3, 2, 3)`-triangle contraction surgery lemmas for Theorem 1 in Section
2 of Petros A. Petrosyan's *On interval edge-colorings of
outerplanar graphs* (`arXiv:1303.1039`, 2013-03-05):

- `case2_external_neighbors`: distinct external neighbors `x ≠ y` outside `{u, v, w}` for a
  `(3, 2, 3)`-triangle `{u, v, w}` in a `2`-vertex-connected graph of order at least `5`.
- `case2ContractGraph`: contracting `{u, v, w}` to a single vertex `none` (`v⋆`) preserves
  `2`-vertex-connectivity, outerplanarity, `maxDegree ≤ 3`, and reduces the edge count by `3`.

## Main declarations

- `case2_external_neighbors`, `case2ContractGraph`, `case2ContractGraph_degree_none`,
  `case2ContractGraph_degree_some`, `case2ContractGraph_maxDegree_le`,
  `case2ContractGraph_card_edges_lt`, `case2ContractGraph_isOuterplanar`,
  `case2ContractGraph_isVertexConnected_two`

## Source correspondence

- `article.tex` (Section 2, proof of Theorem 1 `\label{mytheorem1}`,
  Case 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### Case 2 Surgery: `(3, 2, 3)`-Triangle Contraction -/

section Case2Surgery

private lemma walk_triple_avoid_ne {V : Type*} {G : SimpleGraph V} {u v w x : V}
    (hnu : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x)
    (hnv : ∀ z, G.Adj v z → z = u ∨ z = w)
    (hnw : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = x) :
    ∀ {a r : V} (p : G.Walk a r), (a = u ∨ a = v ∨ a = w) → x ∉ p.support →
      r = u ∨ r = v ∨ r = w
  | _, _, .nil, ha, _ => ha
  | _, _, .cons (v := b) h q, ha, hx => by
    have hbx : b ≠ x := fun hEq ↦ hx <| by
      rw [Walk.support_cons, List.mem_cons]; right; rw [← hEq]; exact q.start_mem_support
    have hb : b = u ∨ b = v ∨ b = w := by
      rcases ha with rfl | rfl | rfl
      · rcases hnu b h with rfl | rfl | rfl <;> [exact Or.inr (Or.inl rfl);
          exact Or.inr (Or.inr rfl); exact absurd rfl hbx]
      · rcases hnv b h with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl)]
      · rcases hnw b h with rfl | rfl | rfl <;> [exact Or.inl rfl;
          exact Or.inr (Or.inl rfl); exact absurd rfl hbx]
    exact walk_triple_avoid_ne hnu hnv hnw q hb fun hm ↦ hx (by simp [hm])

private lemma neighborFinset_eq_triple_of_degree_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b : V} (hdeg : G.degree u = 3)
    (ha : G.Adj u a) (hb : G.Adj u b) (hab : a ≠ b) :
    ∃ x : V, x ≠ u ∧ x ≠ a ∧ x ≠ b ∧ G.neighborFinset u = {a, b, x} := by
  have hamem : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr ha
  have hbmem : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hb
  have hab_sub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard1 : (G.neighborFinset u \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hab_sub, Finset.card_pair hab,
      G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
  have hx_mem : x ∈ G.neighborFinset u \ {a, b} := hx ▸ Finset.mem_singleton_self x
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset] at hx_mem
  push Not at hx_mem
  have hne_u : x ≠ u := hx_mem.1.ne.symm
  have htriple : G.neighborFinset u = {a, b, x} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · by_cases hza : z = a
      · exact Or.inl hza
      · by_cases hzb : z = b
        · exact Or.inr (Or.inl hzb)
        · right; right
          have hm : z ∈ G.neighborFinset u \ {a, b} := Finset.mem_sdiff.mpr ⟨hz, by
            rw [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> contradiction⟩
          rw [hx, Finset.mem_singleton] at hm; exact hm
    · rintro (hz | hz | hz) <;> rw [hz]
      · exact hamem
      · exact hbmem
      · exact (G.mem_neighborFinset u x).mpr hx_mem.1
  exact ⟨x, hne_u, hx_mem.2.1, hx_mem.2.2, htriple⟩

/-- In a `2`-vertex-connected graph of order at least `5`, a `(3, 2, 3)`-triangle `{u, v, w}`
has distinct external neighbors `x ≠ y` outside `{u, v, w}`. -/
theorem case2_external_neighbors {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcard : 5 ≤ Fintype.card V)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hdu : G.degree u = 3) (hdv : G.degree v = 2) (hdw : G.degree w = 3) :
    ∃ x y : V, x ∉ ({u, v, w} : Finset V) ∧ y ∉ ({u, v, w} : Finset V) ∧ x ≠ y ∧
      G.neighborFinset v = {u, w} ∧
      G.neighborFinset u = {v, w, x} ∧
      G.neighborFinset w = {u, v, y} := by
  have hnv : G.neighborFinset v = {u, w} := by
    refine (Finset.eq_of_subset_of_card_le (s := {u, w}) (t := G.neighborFinset v) ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with rfl | rfl <;> [exact huv.symm; exact hvw]
    · rw [Finset.card_pair huw.ne, G.card_neighborFinset_eq_degree, hdv]
  obtain ⟨x, hxu, hxv, hxw, hnu⟩ :=
    neighborFinset_eq_triple_of_degree_three hdu huv huw hvw.ne
  obtain ⟨y, hyw, hyu, hyv, hnw⟩ :=
    neighborFinset_eq_triple_of_degree_three hdw huw.symm hvw.symm huv.ne
  have hx_not : x ∉ ({u, v, w} : Finset V) := by simp [hxu, hxv, hxw]
  have hy_not : y ∉ ({u, v, w} : Finset V) := by simp [hyu, hyv, hyw]
  refine ⟨x, y, hx_not, hy_not, ?_, hnv, hnu, hnw⟩
  intro hxy
  subst hxy
  have hsub_pos : 0 < (Finset.univ \ ({u, v, w, x} : Finset V)).card := by
    have hle : ({u, v, w, x} : Finset V).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hsub_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hr
  push Not at hr
  have hr_ne : r ≠ u ∧ r ≠ v ∧ r ≠ w ∧ r ≠ x := hr.2
  have hs_card : ({x} : Set V).encard < 2 := by simp
  obtain ⟨p, hp⟩ := (isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable v r))
    hs_card hxv.symm hr_ne.2.2.2
  have hnu' : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x := fun z hz ↦ by
    have hm : z ∈ ({v, w, x} : Finset V) := hnu ▸ (G.mem_neighborFinset u z).mpr hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnv' : ∀ z, G.Adj v z → z = u ∨ z = w := fun z hz ↦ by
    have hm : z ∈ ({u, w} : Finset V) := hnv ▸ (G.mem_neighborFinset v z).mpr hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnw' : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = x := fun z hz ↦ by
    have hm : z ∈ ({u, v, x} : Finset V) := hnw ▸ (G.mem_neighborFinset w z).mpr hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hruvw := walk_triple_avoid_ne hnu' hnv' hnw' p (Or.inr (Or.inl rfl))
    fun hm ↦ hp x hm rfl
  rcases hruvw with rfl | rfl | rfl <;> tauto

/-- The Case 2 contracted graph `G'` on `Option ({u, v, w}ᶜ : Set V)`, where `none` represents
the contracted vertex `v⋆`. -/
def case2ContractGraph {V : Type*} (G : SimpleGraph V) (u v w x y : V) :
    SimpleGraph (Option ({u, v, w}ᶜ : Set V)) where
  Adj a b := match a, b with
    | none, some q => q.1 = x ∨ q.1 = y
    | some p, none => p.1 = x ∨ p.1 = y
    | some p, some q => G.Adj p.1 q.1
    | none, none => False
  symm := ⟨by
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hab
    · exact hab
    · exact hab.symm⟩
  loopless := ⟨by
    intro a ha
    cases a with
    | none => exact ha
    | some p => exact G.loopless.irrefl p.1 ha⟩

/-- Definitional expansion of `(case2ContractGraph G u v w x y).Adj`. -/
lemma case2ContractGraph_def {V : Type*} (G : SimpleGraph V) (u v w x y : V)
    (a b : Option ({u, v, w}ᶜ : Set V)) :
    (case2ContractGraph G u v w x y).Adj a b ↔ match a, b with
      | none, some q => q.1 = x ∨ q.1 = y
      | some p, none => p.1 = x ∨ p.1 = y
      | some p, some q => G.Adj p.1 q.1
      | none, none => False :=
  Iff.rfl

/-- Adjacency characterization for `case2ContractGraph` between two `some` vertices. -/
@[simp]
theorem case2ContractGraph_adj_some_some {V : Type*} {G : SimpleGraph V} {u v w x y : V}
    {p q : ({u, v, w}ᶜ : Set V)} :
    (case2ContractGraph G u v w x y).Adj (some p) (some q) ↔ G.Adj p.1 q.1 :=
  Iff.rfl

/-- Adjacency characterization for `case2ContractGraph` between `none` (`v⋆`) and `some q`. -/
@[simp]
theorem case2ContractGraph_adj_none_some {V : Type*} {G : SimpleGraph V} {u v w x y : V}
    {q : ({u, v, w}ᶜ : Set V)} :
    (case2ContractGraph G u v w x y).Adj none (some q) ↔ q.1 = x ∨ q.1 = y :=
  Iff.rfl

/-- Adjacency characterization for `case2ContractGraph` between `some p` and `none` (`v⋆`). -/
@[simp]
theorem case2ContractGraph_adj_some_none {V : Type*} {G : SimpleGraph V} {u v w x y : V}
    {p : ({u, v, w}ᶜ : Set V)} :
    (case2ContractGraph G u v w x y).Adj (some p) none ↔ p.1 = x ∨ p.1 = y :=
  Iff.rfl

/-- `none` (`v⋆`) is never adjacent to itself in `case2ContractGraph`. -/
theorem case2ContractGraph_not_adj_none_none {V : Type*} {G : SimpleGraph V} {u v w x y : V} :
    ¬ (case2ContractGraph G u v w x y).Adj none none :=
  id

/-- Decidable adjacency instance for `case2ContractGraph`. -/
instance instDecidableRelCase2ContractGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v w x y : V) :
    DecidableRel (case2ContractGraph G u v w x y).Adj
  | none, none => isFalse case2ContractGraph_not_adj_none_none
  | none, some q => decidable_of_iff (q.1 = x ∨ q.1 = y) case2ContractGraph_adj_none_some.symm
  | some p, none => decidable_of_iff (p.1 = x ∨ p.1 = y) case2ContractGraph_adj_some_none.symm
  | some p, some q => decidable_of_iff (G.Adj p.1 q.1) case2ContractGraph_adj_some_some.symm

/-- The contracted vertex `none` (`v⋆`) in `case2ContractGraph` has degree `2`. -/
theorem case2ContractGraph_degree_none {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w x y : V}
    (hx_not : x ∉ ({u, v, w} : Finset V)) (hy_not : y ∉ ({u, v, w} : Finset V))
    (hxy_ne : x ≠ y) :
    (case2ContractGraph G u v w x y).degree none = 2 := by
  let H := case2ContractGraph G u v w x y
  have hx_mem : x ∈ ({u, v, w}ᶜ : Set V) := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx_not
  have hy_mem : y ∈ ({u, v, w}ᶜ : Set V) := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hy_not
  have hnb : H.neighborFinset none = {some ⟨x, hx_mem⟩, some ⟨y, hy_mem⟩} := by
    ext b
    rw [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases b with
    | none => simp [H]
    | some q =>
      simp only [H, case2ContractGraph_adj_none_some, Option.some.injEq]
      constructor
      · rintro (hq | hq)
        · exact Or.inl (Subtype.ext hq)
        · exact Or.inr (Subtype.ext hq)
      · rintro (hq | hq) <;> [exact Or.inl (congrArg Subtype.val hq);
          exact Or.inr (congrArg Subtype.val hq)]
  rw [← H.card_neighborFinset_eq_degree, hnb, Finset.card_pair]
  intro h; exact hxy_ne (congrArg Subtype.val (Option.some.inj h))

/-- Every uncontracted vertex `some p` in `case2ContractGraph` preserves `G.degree p.1`. -/
theorem case2ContractGraph_degree_some {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w x y : V}
    (hxy_ne : x ≠ y)
    (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x})
    (hnw : G.neighborFinset w = {u, v, y})
    (p : ({u, v, w}ᶜ : Set V)) :
    (case2ContractGraph G u v w x y).degree (some p) = G.degree p.1 := by
  let H := case2ContractGraph G u v w x y
  have hp_not : p.1 ≠ u ∧ p.1 ≠ v ∧ p.1 ≠ w := by
    have hp2 := p.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2
    exact hp2
  have hnot_v : ∀ z, G.Adj z v → z = u ∨ z = w := fun z hz ↦ by
    have hm : z ∈ ({u, w} : Finset V) := hnv ▸ (G.mem_neighborFinset v z).mpr hz.symm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnot_u : ∀ z, G.Adj z u → z = v ∨ z = w ∨ z = x := fun z hz ↦ by
    have hm : z ∈ ({v, w, x} : Finset V) := hnu ▸ (G.mem_neighborFinset u z).mpr hz.symm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnot_w : ∀ z, G.Adj z w → z = u ∨ z = v ∨ z = y := fun z hz ↦ by
    have hm : z ∈ ({u, v, y} : Finset V) := hnw ▸ (G.mem_neighborFinset w z).mpr hz.symm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hux : G.Adj x u := ((G.mem_neighborFinset u x).mp (by rw [hnu]; simp)).symm
  have hwy : G.Adj y w := ((G.mem_neighborFinset w y).mp (by rw [hnw]; simp)).symm
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun b _ ↦ match b with | none => if p.1 = x then u else w | some q => q.1)
    ?_ ?_ ?_
  · intro b hb
    rw [H.mem_neighborFinset] at hb
    rw [G.mem_neighborFinset]
    cases b with
    | none =>
      rw [case2ContractGraph_adj_some_none] at hb
      rcases hb with hpx | hpy
      · simp only [hpx, ↓reduceIte]; exact hux
      · have hne : p.1 ≠ x := fun h ↦ hxy_ne (h.symm.trans hpy)
        simp only [hne, ↓reduceIte]; rw [hpy]; exact hwy
    | some q => exact hb
  · intro b₁ hb₁ b₂ hb₂ heq
    rw [H.mem_neighborFinset] at hb₁ hb₂
    cases b₁ with
    | none =>
      cases b₂ with
      | none => rfl
      | some q =>
        have hq := q.2
        simp only at heq
        split_ifs at heq <;> simp_all
    | some q₁ =>
      cases b₂ with
      | none =>
        have hq := q₁.2
        simp only at heq
        split_ifs at heq <;> simp_all
      | some q₂ => exact congrArg some (Subtype.ext heq)
  · intro z hz
    rw [G.mem_neighborFinset] at hz
    by_cases hzu : z = u
    · subst hzu
      have hpx : p.1 = x := by
        rcases hnot_u p.1 hz with hpv | hpw | hpx
        · exact absurd hpv hp_not.2.1
        · exact absurd hpw hp_not.2.2
        · exact hpx
      refine ⟨none, ?_, by simp [hpx]⟩
      rw [H.mem_neighborFinset, case2ContractGraph_adj_some_none]; exact Or.inl hpx
    · by_cases hzv : z = v
      · subst hzv
        rcases hnot_v p.1 hz with hpu | hpw
        · exact absurd hpu hp_not.1
        · exact absurd hpw hp_not.2.2
      · by_cases hzw : z = w
        · subst hzw
          have hpy : p.1 = y := by
            rcases hnot_w p.1 hz with hpu | hpv | hpy
            · exact absurd hpu hp_not.1
            · exact absurd hpv hp_not.2.1
            · exact hpy
          refine ⟨none, ?_, by simp [hpy, hxy_ne.symm]⟩
          rw [H.mem_neighborFinset, case2ContractGraph_adj_some_none]; exact Or.inr hpy
        · have hz_mem : z ∈ ({u, v, w}ᶜ : Set V) := by simp [hzu, hzv, hzw]
          exact ⟨some ⟨z, hz_mem⟩, by rw [H.mem_neighborFinset]; exact hz, rfl⟩

/-- `case2ContractGraph` satisfies `maxDegree ≤ 3` whenever `G.maxDegree ≤ 3`. -/
theorem case2ContractGraph_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) {u v w x y : V}
    (hx_not : x ∉ ({u, v, w} : Finset V)) (hy_not : y ∉ ({u, v, w} : Finset V))
    (hxy_ne : x ≠ y) (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x}) (hnw : G.neighborFinset w = {u, v, y}) :
    (case2ContractGraph G u v w x y).maxDegree ≤ 3 := by
  refine (case2ContractGraph G u v w x y).maxDegree_le_of_forall_degree_le 3 fun a ↦ ?_
  cases a with
  | none =>
    rw [case2ContractGraph_degree_none hx_not hy_not hxy_ne]; omega
  | some p =>
    rw [case2ContractGraph_degree_some hxy_ne hnv hnu hnw p]
    exact (G.degree_le_maxDegree p.1).trans hΔ

/-- `case2ContractGraph` has strictly fewer edges than `G` (`|E'| + 3 = |E|`). -/
theorem case2ContractGraph_card_edges_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w x y : V}
    (huv_ne : u ≠ v) (hvw_ne : v ≠ w) (huw_ne : u ≠ w)
    (hdu : G.degree u = 3) (hdv : G.degree v = 2) (hdw : G.degree w = 3)
    (hx_not : x ∉ ({u, v, w} : Finset V)) (hy_not : y ∉ ({u, v, w} : Finset V))
    (hxy_ne : x ≠ y) (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x}) (hnw : G.neighborFinset w = {u, v, y}) :
    (case2ContractGraph G u v w x y).edgeFinset.card + 3 = G.edgeFinset.card := by
  let H := case2ContractGraph G u v w x y
  have hsumH : ∑ a : Option ({u, v, w}ᶜ : Set V), H.degree a = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hsum_opt : ∑ a : Option ({u, v, w}ᶜ : Set V), H.degree a =
      H.degree none + ∑ p : ({u, v, w}ᶜ : Set V), H.degree (some p) :=
    Fintype.sum_option _
  have hdeg_some : ∑ p : ({u, v, w}ᶜ : Set V), H.degree (some p) =
      ∑ p : ({u, v, w}ᶜ : Set V), G.degree p.1 :=
    Finset.sum_congr rfl fun p _ ↦
      case2ContractGraph_degree_some hxy_ne hnv hnu hnw p
  have hpart : (∑ p : ({u, v, w}ᶜ : Set V), G.degree p.1) +
      (G.degree u + G.degree v + G.degree w) = ∑ z : V, G.degree z := by
    have hsplit : ∑ z ∈ Finset.univ \ ({u, v, w} : Finset V), G.degree z +
        ∑ z ∈ ({u, v, w} : Finset V), G.degree z = ∑ z : V, G.degree z :=
      Finset.sum_sdiff (Finset.subset_univ ({u, v, w} : Finset V))
    have htriple : ∑ z ∈ ({u, v, w} : Finset V), G.degree z =
        G.degree u + G.degree v + G.degree w := by
      rw [Finset.sum_insert (by simp [huv_ne, huw_ne]), Finset.sum_pair hvw_ne]
      omega
    have hcompl : ∑ z ∈ Finset.univ \ ({u, v, w} : Finset V), G.degree z =
        ∑ p : ({u, v, w}ᶜ : Set V), G.degree p.1 := by
      refine Finset.sum_bij
        (fun z hz ↦ ⟨z, by simpa [Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] using hz⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ (fun _ _ ↦ rfl)
      intro p _
      have hp2 := p.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2
      exact ⟨p.1, by simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, hp2],
        Subtype.ext rfl⟩
    omega
  have hdeg_none : H.degree none = 2 := case2ContractGraph_degree_none hx_not hy_not hxy_ne
  have hsumG : ∑ z : V, G.degree z = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have h2 : 2 * H.edgeFinset.card + 6 = 2 * G.edgeFinset.card := by
    rw [← hsumH, hsum_opt, hdeg_none, hdeg_some, ← hsumG, ← hpart, hdu, hdv, hdw]
    omega
  change H.edgeFinset.card + 3 = G.edgeFinset.card
  omega

private lemma mem_support_cons_nil_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) {z : V} : z ∈ (Walk.cons h .nil).support ↔ z = u ∨ z = v := by
  rw [Walk.support_cons, Walk.support_nil]
  simp

private lemma mem_support_cons_two_iff {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h₁ : G.Adj a b) (h₂ : G.Adj b c) {z : V} :
    z ∈ (Walk.cons h₁ (Walk.cons h₂ .nil)).support ↔ z = a ∨ z = b ∨ z = c := by
  rw [Walk.support_cons, Walk.support_cons, Walk.support_nil]
  simp

private lemma join_adj_inl_inr {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    (u : U) (v : V) : (G₁.join G₂).Adj (.inl u) (.inr v) := trivial

private lemma join_adj_inr_inl {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    (v : V) (u : U) : (G₁.join G₂).Adj (.inr v) (.inl u) := trivial

private lemma join_adj_inr_inr {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {a b : V} (h : G₂.Adj a b) : (G₁.join G₂).Adj (.inr a) (.inr b) := h

private lemma join_adj_inr_inr_mp {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {a b : V} (h : (G₁.join G₂).Adj (.inr a) (.inr b)) : G₂.Adj a b := h

private lemma isPath_cons_nil {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Adj a b) : (Walk.cons h .nil).IsPath :=
  Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])

private lemma isPath_cons_two {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h₁ : G.Adj a b) (h₂ : G.Adj b c) (hac : a ≠ c) :
    (Walk.cons h₁ (Walk.cons h₂ .nil)).IsPath :=
  Walk.IsPath.cons (isPath_cons_nil h₂) (by simp [h₁.ne, hac])

/-- `case2ContractGraph` preserves outerplanarity by embedding `(⊤ : SimpleGraph Unit).join H`
as a topological minor of `(⊤ : SimpleGraph Unit).join G`. -/
theorem case2ContractGraph_isOuterplanar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hout : G.IsOuterplanar) {u v w x y : V}
    (huw : G.Adj u w) (hx_not : x ∉ ({u, v, w} : Finset V))
    (hy_not : y ∉ ({u, v, w} : Finset V))
    (hnu : G.neighborFinset u = {v, w, x}) (hnw : G.neighborFinset w = {u, v, y}) :
    (case2ContractGraph G u v w x y).IsOuterplanar := by
  rw [isOuterplanar_iff] at hout ⊢
  let H := case2ContractGraph G u v w x y
  let J' := (⊤ : SimpleGraph Unit).join H
  let f : Unit ⊕ Option ({u, v, w}ᶜ : Set V) → Unit ⊕ V :=
    Sum.map id (Option.elim · u Subtype.val)
  have hfinl : ∀ p : Unit, Sum.inl p = f (.inl p) := fun _ ↦ rfl
  have hfinr : ∀ o : Option ({u, v, w}ᶜ : Set V),
      Sum.inr (Option.elim o u Subtype.val) = f (.inr o) := fun _ ↦ rfl
  have hfnone : Sum.inr u = f (.inr none) := rfl
  have hfsome : ∀ q : ({u, v, w}ᶜ : Set V), Sum.inr q.1 = f (.inr (some q)) := fun _ ↦ rfl
  have hu_not_compl : ∀ p : ({u, v, w}ᶜ : Set V), u ≠ p.1 := fun p h ↦ by
    have hp2 := p.2; simp_all
  have hf : Function.Injective f := by
    refine Sum.map_injective.mpr ⟨Function.injective_id, fun a b h ↦ ?_⟩
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some q => exact absurd h (hu_not_compl q)
    | some p =>
      cases b with
      | none => exact absurd h.symm (hu_not_compl p)
      | some q => exact congrArg some (Subtype.ext h)
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (by rw [hnu]; simp)
  have hwy : G.Adj w y := (G.mem_neighborFinset w y).mp (by rw [hnw]; simp)
  have hy_mem : y ∈ ({u, v, w}ᶜ : Set V) := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hy_not
  let y' : ({u, v, w}ᶜ : Set V) := ⟨y, hy_mem⟩
  have hwx_ne : w ≠ x := fun h ↦ hx_not (by simp [h])
  have hwy_ne : w ≠ y := fun h ↦ hy_not (by simp [h])
  let P : ∀ ⦃a b : Unit ⊕ Option ({u, v, w}ᶜ : Set V)⦄,
      J'.Adj a b → ((⊤ : SimpleGraph Unit).join G).Walk (f a) (f b) := fun a b hab ↦
    match a, b with
    | .inl _, .inl _ => False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl _ hab)
    | .inl p, .inr b' =>
      (Walk.cons (join_adj_inl_inr (G₁ := ⊤) (G₂ := G) p (Option.elim b' u Subtype.val))
        .nil).copy (hfinl p) (hfinr b')
    | .inr a', .inl q =>
      (Walk.cons (join_adj_inr_inl (G₁ := ⊤) (G₂ := G) (Option.elim a' u Subtype.val) q)
        .nil).copy (hfinr a') (hfinl q)
    | .inr a', .inr b' =>
      match a', b' with
      | none, none =>
        False.elim ((case2ContractGraph_not_adj_none_none (G := G) (u := u) (v := v)
          (w := w) (x := x) (y := y)) (join_adj_inr_inr_mp (G₁ := ⊤) hab))
      | some p, some q =>
        have hpq : G.Adj p.1 q.1 :=
          case2ContractGraph_adj_some_some.mp (join_adj_inr_inr_mp (G₁ := ⊤) hab)
        (Walk.cons (join_adj_inr_inr (G₁ := ⊤) hpq) .nil).copy (hfsome p) (hfsome q)
      | none, some q =>
        if hqx : q.1 = x then
          (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj u q.1 from hqx ▸ hux))
            .nil).copy hfnone (hfsome q)
        else
          let hqy : q.1 = y := by
            have hab' : H.Adj none (some q) := join_adj_inr_inr_mp (G₁ := ⊤) hab
            rcases case2ContractGraph_adj_none_some.mp hab' with h | h
            · exact absurd h hqx
            · exact h
          (Walk.cons (join_adj_inr_inr (G₁ := ⊤) huw)
            (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj w q.1 from hqy ▸ hwy))
              .nil)).copy hfnone (hfsome q)
      | some p, none =>
        if hpx : p.1 = x then
          (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj p.1 u from hpx ▸ hux.symm))
            .nil).copy (hfsome p) hfnone
        else
          let hpy : p.1 = y := by
            have hab' : H.Adj (some p) none := join_adj_inr_inr_mp (G₁ := ⊤) hab
            rcases case2ContractGraph_adj_some_none.mp hab' with h | h
            · exact absurd h hpx
            · exact h
          (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj p.1 w from hpy ▸ hwy.symm))
            (Walk.cons (join_adj_inr_inr (G₁ := ⊤) huw.symm) .nil)).copy (hfsome p) hfnone
  have hP_path : ∀ ⦃a b : Unit ⊕ Option ({u, v, w}ᶜ : Set V)⦄ (h : J'.Adj a b),
      (P h).IsPath := by
    intro a b h
    match a, b with
    | .inl _, .inl _ => exact False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl _ h)
    | .inl _, .inr _ =>
      dsimp only [P]
      rw [Walk.isPath_copy]
      exact isPath_cons_nil _
    | .inr _, .inl _ =>
      dsimp only [P]
      rw [Walk.isPath_copy]
      exact isPath_cons_nil _
    | .inr a', .inr b' =>
      match a', b' with
      | none, none =>
        exact False.elim ((case2ContractGraph_not_adj_none_none (G := G) (u := u) (v := v)
          (w := w) (x := x) (y := y)) (join_adj_inr_inr_mp (G₁ := ⊤) h))
      | some _, some _ =>
        dsimp only [P]
        rw [Walk.isPath_copy]
        exact isPath_cons_nil _
      | none, some q =>
        dsimp only [P]
        split_ifs with hqx
        · rw [Walk.isPath_copy]
          exact isPath_cons_nil _
        · rw [Walk.isPath_copy]
          exact isPath_cons_two _ _ (by simp [hu_not_compl q])
      | some p, none =>
        dsimp only [P]
        split_ifs with hpx
        · rw [Walk.isPath_copy]
          exact isPath_cons_nil _
        · rw [Walk.isPath_copy]
          exact isPath_cons_two _ _ (by simp [(hu_not_compl p).symm])
  have hP_sub : ∀ ⦃a b : Unit ⊕ Option ({u, v, w}ᶜ : Set V)⦄ (h : J'.Adj a b) (z : Unit ⊕ V),
      z ∈ (P h).support → z = f a ∨ z = f b ∨ z = .inr w := by
    intro a b h z hz
    match a, b with
    | .inl _, .inl _ => exact False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl _ h)
    | .inl _, .inr _ =>
      dsimp only [P] at hz
      rw [Walk.support_copy, mem_support_cons_nil_iff] at hz
      rcases hz with rfl | rfl <;> simp [f]
    | .inr _, .inl _ =>
      dsimp only [P] at hz
      rw [Walk.support_copy, mem_support_cons_nil_iff] at hz
      rcases hz with rfl | rfl <;> simp [f]
    | .inr a', .inr b' =>
      match a', b' with
      | none, none =>
        exact False.elim ((case2ContractGraph_not_adj_none_none (G := G) (u := u) (v := v)
          (w := w) (x := x) (y := y)) (join_adj_inr_inr_mp (G₁ := ⊤) h))
      | some _, some _ =>
        dsimp only [P] at hz
        rw [Walk.support_copy, mem_support_cons_nil_iff] at hz
        rcases hz with rfl | rfl <;> simp [f]
      | none, some _ =>
        dsimp only [P] at hz
        split_ifs at hz with hqx
        · rw [Walk.support_copy, mem_support_cons_nil_iff] at hz
          rcases hz with rfl | rfl <;> simp [f]
        · rw [Walk.support_copy, mem_support_cons_two_iff] at hz
          rcases hz with rfl | rfl | rfl <;> simp [f]
      | some _, none =>
        dsimp only [P] at hz
        split_ifs at hz with hpx
        · rw [Walk.support_copy, mem_support_cons_nil_iff] at hz
          rcases hz with rfl | rfl <;> simp [f]
        · rw [Walk.support_copy, mem_support_cons_two_iff] at hz
          rcases hz with rfl | rfl | rfl <;> simp [f]
  have hf_not_w : ∀ z : Unit ⊕ Option ({u, v, w}ᶜ : Set V), f z ≠ .inr w := fun z hz ↦ by
    cases z with
    | inl => simp [f] at hz
    | inr o =>
      cases o with
      | none => exact huw.ne (Sum.inr.inj hz)
      | some p =>
        simp only [f, Sum.map_inr, Option.elim_some, Sum.inr.injEq] at hz
        have hp2 := p.2; simp_all
  have hP_w : ∀ ⦃a b : Unit ⊕ Option ({u, v, w}ᶜ : Set V)⦄ (h : J'.Adj a b),
      Sum.inr w ∈ (P h).support → s(a, b) = s(Sum.inr none, Sum.inr (some y')) := by
    intro a b h hw_mem
    have hcontra : ∀ z : Unit ⊕ Option ({u, v, w}ᶜ : Set V), Sum.inr w ≠ f z :=
      fun z hz ↦ hf_not_w z hz.symm
    match a, b with
    | .inl p, .inl q => exact False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl _ h)
    | .inl p, .inr b' =>
      dsimp only [P] at hw_mem
      rw [Walk.support_copy, mem_support_cons_nil_iff] at hw_mem
      exfalso
      rcases hw_mem with h1 | h1
      · exact hcontra (.inl p) (h1.trans (by simp [f]))
      · exact hcontra (.inr b') (h1.trans (by simp [f]))
    | .inr a', .inl q =>
      dsimp only [P] at hw_mem
      rw [Walk.support_copy, mem_support_cons_nil_iff] at hw_mem
      exfalso
      rcases hw_mem with h1 | h1
      · exact hcontra (.inr a') (h1.trans (by simp [f]))
      · exact hcontra (.inl q) (h1.trans (by simp [f]))
    | .inr a', .inr b' =>
      match a', b' with
      | none, none =>
        exact False.elim ((case2ContractGraph_not_adj_none_none (G := G) (u := u) (v := v)
          (w := w) (x := x) (y := y)) (join_adj_inr_inr_mp (G₁ := ⊤) h))
      | some p, some q =>
        dsimp only [P] at hw_mem
        rw [Walk.support_copy, mem_support_cons_nil_iff] at hw_mem
        exfalso
        rcases hw_mem with h1 | h1
        · exact hcontra (.inr (some p)) (h1.trans (by simp [f]))
        · exact hcontra (.inr (some q)) (h1.trans (by simp [f]))
      | none, some q =>
        dsimp only [P] at hw_mem
        split_ifs at hw_mem with hqx
        · rw [Walk.support_copy, mem_support_cons_nil_iff] at hw_mem
          exfalso
          rcases hw_mem with h1 | h1
          · exact hcontra (.inr none) (h1.trans (by simp [f]))
          · exact hcontra (.inr (some q)) (h1.trans (by simp [f]))
        · have hqy : q.1 = y := by
            have h' : H.Adj none (some q) := join_adj_inr_inr_mp (G₁ := ⊤) h
            rcases case2ContractGraph_adj_none_some.mp h' with hq | hq
            · exact absurd hq hqx
            · exact hq
          rw [show q = y' from Subtype.ext hqy]
      | some p, none =>
        dsimp only [P] at hw_mem
        split_ifs at hw_mem with hpx
        · rw [Walk.support_copy, mem_support_cons_nil_iff] at hw_mem
          exfalso
          rcases hw_mem with h1 | h1
          · exact hcontra (.inr (some p)) (h1.trans (by simp [f]))
          · exact hcontra (.inr none) (h1.trans (by simp [f]))
        · have hpy : p.1 = y := by
            have h' : H.Adj (some p) none := join_adj_inr_inr_mp (G₁ := ⊤) h
            rcases case2ContractGraph_adj_some_none.mp h' with hp | hp
            · exact absurd hp hpx
            · exact hp
          rw [show p = y' from Subtype.ext hpy, Sym2.eq_swap]
  refine (IsTopologicalMinorModel.of_unsymmetrized hf P hP_path ?_ ?_).isTopologicallyPlanar hout
  · intro a b h z hz
    rcases hP_sub h (f z) hz with hza | hzb | hzw
    · exact Or.inl (hf hza)
    · exact Or.inr (hf hzb)
    · exact absurd hzw (hf_not_w z)
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne z hz₁ hz₂
    have hnot_w : z ≠ .inr w := fun hzw ↦ hne <|
      (hP_w h₁ (hzw ▸ hz₁)).trans (hP_w h₂ (hzw ▸ hz₂)).symm
    refine ⟨?_, ?_⟩
    · rcases hP_sub h₁ z hz₁ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnot_w
    · rcases hP_sub h₂ z hz₂ with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnot_w

private lemma not_mem_support_of_adj_mem_eq {V : Type*} {G : SimpleGraph V} {s d : V} :
    ∀ {a b : V} {r : G.Walk a b}, a ≠ s → b ≠ s → r.IsPath →
      (∀ z : V, G.Adj s z → z ∈ r.support → z = d) → s ∉ r.support
  | _, _, .nil, ha, _, _, _ => by simp [ha.symm]
  | a, b, .cons (v := z) hadj r', ha, hb, hr, huniq => by
    simp only [Walk.support_cons, List.mem_cons, ha.symm, false_or]
    by_cases hzs : z = s
    · subst hzs
      cases r' with
      | nil => exact absurd rfl hb
      | @cons _ z' _ hadj' r'' =>
        have ha_eq : a = d := huniq a hadj.symm (by simp)
        have hz'_eq : z' = d := huniq z' hadj' (by simp)
        have haz' : a = z' := ha_eq.trans hz'_eq.symm
        have hnodup := hr.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnodup
        exact fun _ ↦ hnodup.1 (by rw [haz']; exact List.mem_cons_of_mem z r''.start_mem_support)
    · exact not_mem_support_of_adj_mem_eq hzs hb hr.of_cons fun w hw hwm ↦
        huniq w hw (by simp [hwm])

private lemma prefix_walk_avoid_uvw {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v w x y : V}
    (hnu : G.neighborFinset u = {v, w, x}) (hnv : G.neighborFinset v = {u, w})
    (hnw : G.neighborFinset w = {u, v, y}) :
    ∀ {a : V} (p : G.Walk a x), a ∉ ({u, v, w} : Finset V) → y ∉ p.support →
      ∃ q : G.Walk a x, ∀ z ∈ q.support, z ∉ ({u, v, w} : Finset V)
  | a, .nil, ha, _ => ⟨.nil, by simpa using ha⟩
  | a, .cons (v := b) hadj p', ha, hy => by
    have hay : a ≠ y := fun h ↦ hy (by simp [h])
    by_cases hbuvw : b ∈ ({u, v, w} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hbuvw
      rcases hbuvw with hbu | hbv | hbw
      · rw [hbu] at hadj
        have ha_nb : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hadj.symm
        rw [hnu, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha_nb
        rcases ha_nb with rfl | rfl | rfl
        · exact absurd (by simp) ha
        · exact absurd (by simp) ha
        · exact ⟨.nil, by simpa using ha⟩
      · rw [hbv] at hadj
        have ha_nb : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr hadj.symm
        rw [hnv, Finset.mem_insert, Finset.mem_singleton] at ha_nb
        rcases ha_nb with rfl | rfl <;> exact absurd (by simp) ha
      · rw [hbw] at hadj
        have ha_nb : a ∈ G.neighborFinset w := (G.mem_neighborFinset w a).mpr hadj.symm
        rw [hnw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha_nb
        rcases ha_nb with rfl | rfl | rfl
        · exact absurd (by simp) ha
        · exact absurd (by simp) ha
        · exact absurd rfl hay
    · obtain ⟨q', hq'⟩ := prefix_walk_avoid_uvw hnu hnv hnw p' hbuvw
        fun hm ↦ hy (by simp [hm])
      exact ⟨.cons hadj q', fun z hz ↦ by
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ha
        · exact hq' z hz'⟩

private lemma walk_lift_to_case2 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v w x y : V} (hnu : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x)
    (hnv : ∀ z, G.Adj v z → z = u ∨ z = w)
    (hnw : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = y) :
    let π : V → Option ({u, v, w}ᶜ : Set V) := fun z ↦
      if hz : z ∈ ({u, v, w}ᶜ : Set V) then some ⟨z, hz⟩ else none
    ∀ {a b : V} (p : G.Walk a b),
      ∃ r : (case2ContractGraph G u v w x y).Walk (π a) (π b),
        ∀ c ∈ r.support, ∃ z ∈ p.support, π z = c := by
  intro π a b p
  induction p with
  | nil => exact ⟨.nil, fun c hc ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hc
      exact ⟨_, Walk.start_mem_support _, hc.symm⟩⟩
  | @cons a d b hadj p' ih =>
    obtain ⟨r', hr'⟩ := ih
    by_cases hπ : π a = π d
    · refine ⟨r'.copy hπ.symm rfl, fun c hc ↦ ?_⟩
      rw [Walk.support_copy] at hc
      obtain ⟨z, hz_mem, hzc⟩ := hr' c hc
      exact ⟨z, by simp [hz_mem], hzc⟩
    · have hadj' : (case2ContractGraph G u v w x y).Adj (π a) (π d) := by
        dsimp only [π]
        by_cases ha_mem : a ∈ ({u, v, w}ᶜ : Set V) <;>
          by_cases hd_mem : d ∈ ({u, v, w}ᶜ : Set V)
        · simp only [ha_mem, ↓reduceDIte, hd_mem]
          exact hadj
        · simp only [ha_mem, ↓reduceDIte, hd_mem]
          have hd_uvw : d = u ∨ d = v ∨ d = w := by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              not_not] at hd_mem
            exact hd_mem
          rcases hd_uvw with rfl | rfl | rfl
          · rcases hnu a hadj.symm with hav | haw | hax
            · exact absurd hav (by simp_all)
            · exact absurd haw (by simp_all)
            · exact Or.inl hax
          · rcases hnv a hadj.symm with hau | haw <;> exact absurd (by assumption) (by simp_all)
          · rcases hnw a hadj.symm with hau | hav | hay
            · exact absurd hau (by simp_all)
            · exact absurd hav (by simp_all)
            · exact Or.inr hay
        · simp only [ha_mem, ↓reduceDIte, hd_mem]
          have ha_uvw : a = u ∨ a = v ∨ a = w := by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              not_not] at ha_mem
            exact ha_mem
          rcases ha_uvw with rfl | rfl | rfl
          · rcases hnu d hadj with hdv | hdw | hdx
            · exact absurd hdv (by simp_all)
            · exact absurd hdw (by simp_all)
            · exact Or.inl hdx
          · rcases hnv d hadj with hdu | hdw <;> exact absurd (by assumption) (by simp_all)
          · rcases hnw d hadj with hdu | hdv | hdy
            · exact absurd hdu (by simp_all)
            · exact absurd hdv (by simp_all)
            · exact Or.inr hdy
        · exfalso; apply hπ; dsimp only [π]; simp [ha_mem, hd_mem]
      refine ⟨.cons hadj' r', fun c hc ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact ⟨a, by simp, rfl⟩
      · obtain ⟨z, hz_mem, hzc⟩ := hr' c hc'
        exact ⟨z, by simp [hz_mem], hzc⟩

private lemma walk_avoid_to_case2 {V : Type*} {G : SimpleGraph V} {u v w x y : V} :
    ∀ {a₀ b₀ : V} (q : G.Walk a₀ b₀) (a b : ({u, v, w}ᶜ : Set V)),
      a.1 = a₀ → b.1 = b₀ →
      (∀ z ∈ q.support, z ≠ u ∧ z ≠ v ∧ z ≠ w) →
      ∃ r : (case2ContractGraph G u v w x y).Walk (some a) (some b),
        ∀ c ∈ r.support, c ≠ none
  | _, _, .nil, a, b, ha, hb, _ => by
    obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
    exact ⟨.nil, by simp⟩
  | _, b₀, .cons (v := z) hadj q', a, b, ha, hb, hq => by
    subst ha
    have hz_mem : z ∈ ({u, v, w}ᶜ : Set V) := by
      have hz := hq z (by simp)
      simp [hz.1, hz.2.1, hz.2.2]
    let z' : ({u, v, w}ᶜ : Set V) := ⟨z, hz_mem⟩
    have haz' : (case2ContractGraph G u v w x y).Adj (some a) (some z') := hadj
    obtain ⟨r', hr'⟩ := walk_avoid_to_case2 q' z' b rfl hb fun t ht ↦ hq t (by simp [ht])
    refine ⟨.cons haz' r', fun c hc ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · simp
    · exact hr' c hc'

/-- `case2ContractGraph` is `2`-vertex-connected under Case 2 hypotheses. -/
theorem case2ContractGraph_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2)
    (hcard : 5 ≤ Fintype.card V) {u v w x y : V}
    (hx_not : x ∉ ({u, v, w} : Finset V)) (hy_not : y ∉ ({u, v, w} : Finset V))
    (hxy_ne : x ≠ y) (hnv : G.neighborFinset v = {u, w})
    (hnu : G.neighborFinset u = {v, w, x}) (hnw : G.neighborFinset w = {u, v, y}) :
    (case2ContractGraph G u v w x y).IsVertexConnected 2 := by
  let H := case2ContractGraph G u v w x y
  have hcard_compl : 2 ≤ Fintype.card ({u, v, w}ᶜ : Set V) := by
    have hcompl : Fintype.card ({u, v, w}ᶜ : Set V) =
        (Finset.univ \ ({u, v, w} : Finset V)).card := by
      rw [Fintype.card_subtype]
      congr 1; ext z; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hle : ({u, v, w} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  have hcard3 : 3 ≤ Fintype.card (Option ({u, v, w}ᶜ : Set V)) := by
    rw [Fintype.card_option]; omega
  rw [isVertexConnected_two_iff_card]
  refine ⟨hcard3, fun d ↦ ?_⟩
  have hne_compl : Nonempty ({d}ᶜ : Set (Option ({u, v, w}ᶜ : Set V))) := by
    have hpos : 0 < Fintype.card ({d}ᶜ : Set (Option ({u, v, w}ᶜ : Set V))) := by
      have hc := Fintype.card_subtype_compl (fun z : Option ({u, v, w}ᶜ : Set V) ↦ z = d)
      have h1 : Fintype.card { z : Option ({u, v, w}ᶜ : Set V) // z = d } = 1 :=
        Fintype.card_unique
      have heq : Fintype.card ({d}ᶜ : Set (Option ({u, v, w}ᶜ : Set V))) =
          Fintype.card { z : Option ({u, v, w}ᶜ : Set V) // ¬ z = d } := rfl
      omega
    exact Fintype.card_pos_iff.mp hpos
  refine ⟨fun a b ↦ ?_⟩
  have hnu' : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = x := fun z hz ↦ by
    have hm : z ∈ ({v, w, x} : Finset V) := hnu ▸ (G.mem_neighborFinset u z).mpr hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnv' : ∀ z, G.Adj v z → z = u ∨ z = w := fun z hz ↦ by
    have hm : z ∈ ({u, w} : Finset V) := hnv ▸ (G.mem_neighborFinset v z).mpr hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnw' : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = y := fun z hz ↦ by
    have hm : z ∈ ({u, v, y} : Finset V) := hnw ▸ (G.mem_neighborFinset w z).mpr hz
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  cases d with
  | some d' =>
    let π : V → Option ({u, v, w}ᶜ : Set V) := fun z ↦
      if hz : z ∈ ({u, v, w}ᶜ : Set V) then some ⟨z, hz⟩ else none
    let a₀ : V := match a.1 with | none => u | some p => p.1
    let b₀ : V := match b.1 with | none => u | some p => p.1
    have hπa : π a₀ = a.1 := by
      cases ha1 : a.1 with
      | none => simp [π, a₀, ha1]
      | some p =>
        have hp2 := p.2
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2
        simp [π, a₀, ha1, hp2]
    have hπb : π b₀ = b.1 := by
      cases hb1 : b.1 with
      | none => simp [π, b₀, hb1]
      | some p =>
        have hp2 := p.2
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2
        simp [π, b₀, hb1, hp2]
    have ha_ne : a₀ ≠ d'.1 := by
      cases ha1 : a.1 with
      | none =>
        have hd2 := d'.2
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd2
        simpa [a₀, ha1] using Ne.symm hd2.1
      | some p =>
        intro heq; apply a.2; rw [ha1]
        have hp_eq : p.1 = d'.1 := by simpa [a₀, ha1] using heq
        exact congrArg some (Subtype.ext hp_eq)
    have hb_ne : b₀ ≠ d'.1 := by
      cases hb1 : b.1 with
      | none =>
        have hd2 := d'.2
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd2
        simpa [b₀, hb1] using Ne.symm hd2.1
      | some p =>
        intro heq; apply b.2; rw [hb1]
        have hp_eq : p.1 = d'.1 := by simpa [b₀, hb1] using heq
        exact congrArg some (Subtype.ext hp_eq)
    have hs_card : ({d'.1} : Set V).encard < 2 := by simp
    obtain ⟨p, hp⟩ := (isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable a₀ b₀))
      hs_card ha_ne hb_ne
    obtain ⟨r, hr⟩ := walk_lift_to_case2 hnu' hnv' hnw' p
    let r' : H.Walk a.1 b.1 := r.copy hπa hπb
    have hr'_avoid : ∀ c ∈ r'.support, c ∈ ({some d'}ᶜ : Set (Option ({u, v, w}ᶜ : Set V))) := by
      intro c hc hcd
      have hc' : c ∈ r.support := by simpa [r'] using hc
      obtain ⟨z, hz_mem, hzc⟩ := hr c hc'
      have hzd : π z = some d' := hzc.trans hcd
      have hz_eq : z = d'.1 := by
        dsimp only [π] at hzd
        split_ifs at hzd with hz2
        exact congrArg Subtype.val (Option.some.inj hzd)
      exact hp z hz_mem hz_eq
    exact ⟨(r'.induce ({some d'}ᶜ : Set (Option ({u, v, w}ᶜ : Set V))) hr'_avoid).copy rfl rfl⟩
  | none =>
    cases ha1 : a.1 with
    | none => exact absurd ha1 a.2
    | some a' =>
      cases hb1 : b.1 with
      | none => exact absurd hb1 b.2
      | some b' =>
        have hxu : x ≠ u := fun h ↦ hx_not (by simp [h])
        have hxv : x ≠ v := fun h ↦ hx_not (by simp [h])
        have hxw : x ≠ w := fun h ↦ hx_not (by simp [h])
        have hyu : y ≠ u := fun h ↦ hy_not (by simp [h])
        have hyv : y ≠ v := fun h ↦ hy_not (by simp [h])
        have hyw : y ≠ w := fun h ↦ hy_not (by simp [h])
        have hs_u : ({u} : Set V).encard < 2 := by simp
        obtain ⟨pxy, hpxy⟩ := (isVertexReachable_iff_exists_walk.mp
          (h2.isVertexReachable x y)) hs_u hxu hyu
        let rxy := pxy.toPath.1
        have hrxy_path : rxy.IsPath := pxy.toPath.2
        have hrxy_u : u ∉ rxy.support := fun hm ↦
          hpxy u (Walk.support_toPath_subset_support pxy hm) rfl
        have hrxy_v : v ∉ rxy.support :=
          not_mem_support_of_adj_mem_eq (d := w) hxv hyv hrxy_path fun z hz hzm ↦ by
            rcases hnv' z hz with rfl | rfl
            · exact absurd hzm hrxy_u
            · rfl
        have hrxy_w : w ∉ rxy.support :=
          not_mem_support_of_adj_mem_eq (d := y) hxw hyw hrxy_path fun z hz hzm ↦ by
            rcases hnw' z hz with rfl | rfl | rfl
            · exact absurd hzm hrxy_u
            · exact absurd hzm hrxy_v
            · rfl
        have hrxy_avoid : ∀ z ∈ rxy.support, z ≠ u ∧ z ≠ v ∧ z ≠ w := fun z hz ↦
          ⟨fun h ↦ hrxy_u (h ▸ hz), fun h ↦ hrxy_v (h ▸ hz), fun h ↦ hrxy_w (h ▸ hz)⟩
        have hto_y : ∀ p : ({u, v, w}ᶜ : Set V),
            ∃ q : G.Walk p.1 y, ∀ z ∈ q.support, z ≠ u ∧ z ≠ v ∧ z ≠ w := fun p ↦ by
          have hp_not : p.1 ∉ ({u, v, w} : Finset V) := by
            have hp2 := p.2
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2
            simp [Finset.mem_insert, Finset.mem_singleton, hp2]
          by_cases hpy : p.1 = y
          · subst hpy
            exact ⟨.nil, fun z hz ↦ by
              rw [Walk.support_nil, List.mem_singleton] at hz
              subst hz; exact ⟨hyu, hyv, hyw⟩⟩
          · have hs_y : ({y} : Set V).encard < 2 := by simp
            obtain ⟨q₁, hq₁⟩ := (isVertexReachable_iff_exists_walk.mp
              (h2.isVertexReachable p.1 x)) hs_y hpy hxy_ne
            obtain ⟨q₂, hq₂⟩ := prefix_walk_avoid_uvw hnu hnv hnw q₁ hp_not
              fun hm ↦ hq₁ y hm rfl
            refine ⟨q₂.append rxy, fun z hz ↦ ?_⟩
            rcases List.mem_append.mp (Walk.support_append _ _ ▸ hz) with hz₁ | hz₂
            · have hzm := hq₂ z hz₁
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzm
              exact hzm
            · exact hrxy_avoid z (List.mem_of_mem_tail hz₂)
        obtain ⟨qa, hqa⟩ := hto_y a'
        obtain ⟨qb, hqb⟩ := hto_y b'
        have hy_mem : y ∈ ({u, v, w}ᶜ : Set V) := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hy_not
        let y' : ({u, v, w}ᶜ : Set V) := ⟨y, hy_mem⟩
        obtain ⟨ra, hra⟩ := walk_avoid_to_case2 (G := G) (u := u) (v := v) (w := w) (x := x)
          (y := y) qa a' y' rfl rfl hqa
        obtain ⟨rb, hrb⟩ := walk_avoid_to_case2 (G := G) (u := u) (v := v) (w := w) (x := x)
          (y := y) qb b' y' rfl rfl hqb
        let r : H.Walk a.1 b.1 := (ra.append rb.reverse).copy (by rw [ha1]) (by rw [hb1])
        have hr_avoid : ∀ c ∈ r.support, c ∈ ({none}ᶜ : Set (Option ({u, v, w}ᶜ : Set V))) := by
          intro c hc
          have hc' : c ∈ (ra.append rb.reverse).support := by simpa [r] using hc
          rcases List.mem_append.mp (Walk.support_append _ _ ▸ hc') with hca | hcb
          · exact hra c hca
          · exact hrb c (List.mem_reverse.mp (Walk.support_reverse _ ▸ List.mem_of_mem_tail hcb))
        exact ⟨(r.induce ({none}ᶜ : Set (Option ({u, v, w}ᶜ : Set V))) hr_avoid).copy rfl rfl⟩

end Case2Surgery

end Papers.arxiv_1303_1039
