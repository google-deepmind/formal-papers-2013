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
# Case 1 Graph Surgery for Subcubic Outerplanar Graphs

Establishes odd-cycle exclusion from degree `3` and the Case 1 structural surgery lemmas for
Theorem 1 in Section 2 of Petros A. Petrosyan's *On interval edge-colorings
of outerplanar graphs* (`arXiv:1303.1039`, 2013-03-05):

- **Odd-cycle exclusion**: `not_isOddCycle_of_exists_degree_three`.
- **Case 1 surgery** (`case1_external_neighbors`, `case1SplitGraph`): deleting an adjacent
  degree-`2` pair `u, v` and either inserting the edge `xy` (`Case 1.1`) or passing to
  `G.induce ({u, v}ᶜ)` (`Case 1.2`) preserves `2`-vertex-connectivity, outerplanarity,
  `maxDegree ≤ 3`, and strictly reduces the edge count.

## Main declarations

- `not_isOddCycle_of_exists_degree_three`
- `case1_external_neighbors`, `case1SplitGraph`, `case1_contraction_isVertexConnected_two`,
  `case1SplitGraph_isVertexConnected_two`, `case1SplitGraph_degree`,
  `case1SplitGraph_maxDegree_le`, `case1SplitGraph_not_isOddCycle`,
  `case1SplitGraph_card_edges_lt`, `case1SplitGraph_isOuterplanar`, `case12_induce_props`

## Source correspondence

- `article.tex` (Section 2, proof of Theorem 1 `\label{mytheorem1}`,
  Cases 1.1 and 1.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Odd-Cycle Exclusion from Degree Three -/

section OddCycleExclusion

/-- Any finite graph with a vertex of degree `3` is not an odd cycle. -/
theorem not_isOddCycle_of_exists_degree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hz : ∃ z : V, G.degree z = 3) : ¬ IsOddCycle G := by
  rintro ⟨k, hk, ⟨e⟩⟩
  obtain ⟨z, hdegz⟩ := hz
  have hdeg_cyc : (cycleGraph (2 * k + 1)).degree (e z) = 2 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * k + 1 = m + 3 := ⟨2 * k + 1 - 3, by omega⟩
    have key : ∀ (n : ℕ) (_ : n = m + 3) (i : Fin n), (cycleGraph n).degree i = 2 := by
      rintro _ rfl i; exact cycleGraph_degree_three_le
    exact key (2 * k + 1) hm (e z)
  have heq_deg : (cycleGraph (2 * k + 1)).degree (e z) = G.degree z := e.degree_eq z
  omega

end OddCycleExclusion

/-! ### 2. Case 1 Surgery: Adjacent Degree-`2` Pair -/

section Case1Surgery

private lemma walk_pair_avoid_ne {V : Type*} {G : SimpleGraph V} {u v x : V}
    (hnu : ∀ w, G.Adj u w → w = v ∨ w = x) (hnv : ∀ w, G.Adj v w → w = u ∨ w = x) :
    ∀ {a z : V} (p : G.Walk a z), (a = u ∨ a = v) → x ∉ p.support → z = u ∨ z = v
  | _, _, .nil, ha, _ => ha
  | _, _, .cons (v := b) h q, ha, hx => by
    have hbx : b ≠ x := fun hEq ↦ hx <| by
      rw [Walk.support_cons, List.mem_cons]; right; rw [← hEq]; exact q.start_mem_support
    have hb : b = u ∨ b = v := by
      rcases ha with rfl | rfl
      · rcases hnu b h with rfl | rfl
        · exact Or.inr rfl
        · exact absurd rfl hbx
      · rcases hnv b h with rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hbx
    exact walk_pair_avoid_ne hnu hnv q hb fun hm ↦ hx (by simp [hm])

private lemma neighborFinset_eq_pair_of_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a : V} (hdeg : G.degree u = 2)
    (ha : G.Adj u a) :
    ∃ x : V, x ≠ u ∧ x ≠ a ∧ G.neighborFinset u = {a, x} := by
  have hamem : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr ha
  have hcard1 : (G.neighborFinset u \ {a}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hamem),
      Finset.card_singleton, G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
  have hx_mem : x ∈ G.neighborFinset u \ {a} := hx ▸ Finset.mem_singleton_self x
  rw [Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset] at hx_mem
  have hne : x ≠ u := hx_mem.1.ne.symm
  have hpair : G.neighborFinset u = {a, x} := by
    ext w
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · by_cases hwa : w = a
      · exact Or.inl hwa
      · right
        have hmem : w ∈ G.neighborFinset u \ {a} :=
          Finset.mem_sdiff.mpr ⟨hw, Finset.mem_singleton.not.mpr hwa⟩
        rw [hx, Finset.mem_singleton] at hmem; exact hmem
    · rintro (hw | hw) <;> rw [hw]
      · exact hamem
      · exact (G.mem_neighborFinset u x).mpr hx_mem.1
  exact ⟨x, hne, hx_mem.2, hpair⟩

/-- In a `2`-vertex-connected graph of order at least `5`, adjacent degree-`2` vertices `u, v`
have distinct external neighbors `x ≠ y` outside `{u, v}`. -/
theorem case1_external_neighbors {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcard : 5 ≤ Fintype.card V)
    {u v : V} (huv : G.Adj u v) (hdu : G.degree u = 2) (hdv : G.degree v = 2) :
    ∃ x y : V, x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y ∧
      G.neighborFinset u = {v, x} ∧ G.neighborFinset v = {u, y} := by
  obtain ⟨x, hxu, hxv, hnu⟩ := neighborFinset_eq_pair_of_degree_two hdu huv
  obtain ⟨y, hyv, hyu, hnv⟩ := neighborFinset_eq_pair_of_degree_two hdv huv.symm
  refine ⟨x, y, hxu, hxv, hyu, hyv, ?_, hnu, hnv⟩
  intro hxy
  subst hxy
  have hsub_pos : 0 < (Finset.univ \ ({u, v, x} : Finset V)).card := by
    have hle : ({u, v, x} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hsub_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz
  push Not at hz
  have hz_ne : z ≠ u ∧ z ≠ v ∧ z ≠ x := hz.2
  have hs_card : ({x} : Set V).encard < 2 := by simp
  obtain ⟨p, hp⟩ := (isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable u z))
    hs_card hxu.symm hz_ne.2.2
  have hnu' : ∀ w, G.Adj u w → w = v ∨ w = x := fun w hw ↦ by
    have hw' : w ∈ ({v, x} : Finset V) := hnu ▸ (G.mem_neighborFinset u w).mpr hw
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw'
  have hnv' : ∀ w, G.Adj v w → w = u ∨ w = x := fun w hw ↦ by
    have hw' : w ∈ ({u, x} : Finset V) := hnv ▸ (G.mem_neighborFinset v w).mpr hw
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw'
  have hzu : z = u ∨ z = v := walk_pair_avoid_ne hnu' hnv' p (Or.inl rfl)
    fun hm ↦ hp x hm rfl
  rcases hzu with rfl | rfl <;> tauto

/-- The Case 1.1 reduced graph `(G - u - v) + xy` on `({u, v}ᶜ : Set V)`. -/
def case1SplitGraph {V : Type*} (G : SimpleGraph V) (u v x y : V) :
    SimpleGraph ({u, v}ᶜ : Set V) where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rcases h with h | h | h <;> tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `(case1SplitGraph G u v x y).Adj`. -/
lemma case1SplitGraph_def {V : Type*} (G : SimpleGraph V) (u v x y : V)
    (a b : ({u, v}ᶜ : Set V)) :
    (case1SplitGraph G u v x y).Adj a b ↔
      a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) :=
  Iff.rfl

/-- Adjacency characterization for `case1SplitGraph`. -/
@[simp]
theorem case1SplitGraph_adj {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {a b : ({u, v}ᶜ : Set V)} :
    (case1SplitGraph G u v x y).Adj a b ↔
      a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) :=
  Iff.rfl

/-- Decidable adjacency instance for `case1SplitGraph`. -/
instance instDecidableRelCase1SplitGraphAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x y : V) :
    DecidableRel (case1SplitGraph G u v x y).Adj := fun a b ↦
  decidable_of_iff
    (a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)))
    case1SplitGraph_adj.symm

private lemma card_compl_pair_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 5 ≤ Fintype.card V) (u v : V) :
    3 ≤ Fintype.card ({u, v}ᶜ : Set V) := by
  have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  have hcompl : Fintype.card ({u, v}ᶜ : Set V) = (Finset.univ \ ({u, v} : Finset V)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext z
    simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  omega

private lemma walk_to_case1_avoid {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V}
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    {H : SimpleGraph ({u, v}ᶜ : Set V)} (hle : G.induce ({u, v}ᶜ : Set V) ≤ H)
    (hxy : H.Adj ⟨x, by simp [hxu, hxv]⟩ ⟨y, by simp [hyu, hyv]⟩)
    (w : ({u, v}ᶜ : Set V)) :
    ∀ (n : ℕ) (a₀ b₀ : V) (q : G.Walk a₀ b₀) (a b : ({u, v}ᶜ : Set V)),
      a.1 = a₀ → b.1 = b₀ → q.length ≤ n → q.IsPath → w.1 ∉ q.support →
      ∃ r : H.Walk a b, ∀ z ∈ r.support, z ≠ w := by
  intro n
  induction n with
  | zero =>
    intro a₀ b₀ q a b ha hb hlen _ hwq
    have hqnil : q.length = 0 := by omega
    obtain rfl : a₀ = b₀ := Walk.eq_of_length_eq_zero hqnil
    obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
    exact ⟨.nil, fun z hz hzw ↦ hwq <| by
      rw [Walk.support_nil, List.mem_singleton] at hz
      have haw : w.1 = a₀ := by rw [← hzw, hz, ha]
      rw [haw]; exact q.start_mem_support⟩
  | succ n ih =>
    intro a₀ b₀ q a b ha hb hlen hqpath hwq
    cases q with
    | nil =>
      obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
      exact ⟨.nil, fun z hz hzw ↦ hwq <| by
        rw [Walk.support_nil, List.mem_singleton] at hz
        have haw : w.1 = a₀ := by rw [← hzw, hz, ha]
        rw [haw]; exact Walk.start_mem_support _⟩
    | @cons _ c _ hadj q₁ =>
      have hadj_a : G.Adj a.1 c := ha ▸ hadj
      have ha_ne_w : a ≠ w := fun h ↦ hwq <| by
        rw [Walk.support_cons, List.mem_cons]; left; exact congrArg Subtype.val h.symm |>.trans ha
      have hq₁_path : q₁.IsPath := hqpath.of_cons
      have hwq₁ : w.1 ∉ q₁.support := fun hm ↦ hwq (by simp [hm])
      by_cases hcu : c = u
      · have hadj_u : G.Adj a.1 u := hcu ▸ hadj_a
        have hax : a.1 = x := by
          have ha_nb : a.1 ∈ G.neighborFinset u := (G.mem_neighborFinset u a.1).mpr hadj_u.symm
          rw [hnu, Finset.mem_insert, Finset.mem_singleton] at ha_nb
          rcases ha_nb with ha_v | ha_x
          · exact absurd ha_v (by have := a.2; simp_all)
          · exact ha_x
        cases q₁ with
        | nil => exact absurd (hcu.symm.trans hb.symm) (by have := b.2; simp_all)
        | @cons _ d _ hadj₁ q₂ =>
          have hadj₁_u : G.Adj u d := hcu ▸ hadj₁
          have hdn : d ≠ a.1 := by
            have hnodup := hqpath.support_nodup
            rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnodup
            exact fun h ↦ hnodup.1 (ha ▸ List.mem_cons_of_mem c (h ▸ q₂.start_mem_support))
          have hdv : d = v := by
            have hd_nb : d ∈ G.neighborFinset u := (G.mem_neighborFinset u d).mpr hadj₁_u
            rw [hnu, Finset.mem_insert, Finset.mem_singleton] at hd_nb
            rcases hd_nb with hd | hd
            · exact hd
            · exact absurd (hd.trans hax.symm) hdn
          cases q₂ with
          | nil => exact absurd (hdv.symm.trans hb.symm) (by have := b.2; simp_all)
          | @cons _ e _ hadj₂ q₃ =>
            have hadj₂_v : G.Adj v e := hdv ▸ hadj₂
            have heu : e ≠ u := by
              have hnodup := hq₁_path.support_nodup
              rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnodup
              exact fun h ↦ hnodup.1 (hcu ▸ List.mem_cons_of_mem d (h ▸ q₃.start_mem_support))
            have hey : e = y := by
              have he_nb : e ∈ G.neighborFinset v := (G.mem_neighborFinset v e).mpr hadj₂_v
              rw [hnv, Finset.mem_insert, Finset.mem_singleton] at he_nb
              rcases he_nb with he | he
              · exact absurd he heu
              · exact he
            let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
            let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
            have hax' : a = x' := Subtype.ext hax
            have hay' : H.Adj a y' := hax' ▸ hxy
            have hq₃_path : q₃.IsPath := hq₁_path.of_cons.of_cons
            have hwq₃ : w.1 ∉ q₃.support := fun hm ↦ hwq (by simp [hm])
            have hlen₃ : q₃.length ≤ n := by simp at hlen; omega
            obtain ⟨r, hr⟩ := ih e b₀ q₃ y' b hey.symm hb hlen₃ hq₃_path hwq₃
            exact ⟨.cons hay' r, fun z hz ↦ by
              simp only [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact ha_ne_w
              · exact hr z hz'⟩
      · by_cases hcv : c = v
        · have hadj_v : G.Adj a.1 v := hcv ▸ hadj_a
          have hay : a.1 = y := by
            have ha_nb : a.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v a.1).mpr hadj_v.symm
            rw [hnv, Finset.mem_insert, Finset.mem_singleton] at ha_nb
            rcases ha_nb with ha_u | ha_y
            · exact absurd ha_u (by have := a.2; simp_all)
            · exact ha_y
          cases q₁ with
          | nil => exact absurd (hcv.symm.trans hb.symm) (by have := b.2; simp_all)
          | @cons _ d _ hadj₁ q₂ =>
            have hadj₁_v : G.Adj v d := hcv ▸ hadj₁
            have hdn : d ≠ a.1 := by
              have hnodup := hqpath.support_nodup
              rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnodup
              exact fun h ↦ hnodup.1 (ha ▸ List.mem_cons_of_mem c (h ▸ q₂.start_mem_support))
            have hdu : d = u := by
              have hd_nb : d ∈ G.neighborFinset v := (G.mem_neighborFinset v d).mpr hadj₁_v
              rw [hnv, Finset.mem_insert, Finset.mem_singleton] at hd_nb
              rcases hd_nb with hd | hd
              · exact hd
              · exact absurd (hd.trans hay.symm) hdn
            cases q₂ with
            | nil => exact absurd (hdu.symm.trans hb.symm) (by have := b.2; simp_all)
            | @cons _ e _ hadj₂ q₃ =>
              have hadj₂_u : G.Adj u e := hdu ▸ hadj₂
              have hev : e ≠ v := by
                have hnodup := hq₁_path.support_nodup
                rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnodup
                exact fun h ↦ hnodup.1 (hcv ▸ List.mem_cons_of_mem d (h ▸ q₃.start_mem_support))
              have hex : e = x := by
                have he_nb : e ∈ G.neighborFinset u := (G.mem_neighborFinset u e).mpr hadj₂_u
                rw [hnu, Finset.mem_insert, Finset.mem_singleton] at he_nb
                rcases he_nb with he | he
                · exact absurd he hev
                · exact he
              let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
              let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
              have hay' : a = y' := Subtype.ext hay
              have hax' : H.Adj a x' := hay' ▸ hxy.symm
              have hq₃_path : q₃.IsPath := hq₁_path.of_cons.of_cons
              have hwq₃ : w.1 ∉ q₃.support := fun hm ↦ hwq (by simp [hm])
              have hlen₃ : q₃.length ≤ n := by simp at hlen; omega
              obtain ⟨r, hr⟩ := ih e b₀ q₃ x' b hex.symm hb hlen₃ hq₃_path hwq₃
              exact ⟨.cons hax' r, fun z hz ↦ by
                simp only [Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact ha_ne_w
                · exact hr z hz'⟩
        · have hc_mem : c ∈ ({u, v}ᶜ : Set V) := by simp [hcu, hcv]
          let c' : ({u, v}ᶜ : Set V) := ⟨c, hc_mem⟩
          have hac' : H.Adj a c' := hle hadj_a
          have hlen₁ : q₁.length ≤ n := by simp at hlen; omega
          obtain ⟨r, hr⟩ := ih c b₀ q₁ c' b rfl hb hlen₁ hq₁_path hwq₁
          exact ⟨.cons hac' r, fun z hz ↦ by
            simp only [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact ha_ne_w
            · exact hr z hz'⟩

/-- Shared `2`-vertex-connectivity preservation for Case 1 contractions (`Case 1.1` and
`Case 1.2`). -/
theorem case1_contraction_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2)
    (hcard : 5 ≤ Fintype.card V) {u v x y : V}
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    {H : SimpleGraph ({u, v}ᶜ : Set V)}
    (hle : G.induce ({u, v}ᶜ : Set V) ≤ H)
    (hxy : H.Adj ⟨x, by simp [hxu, hxv]⟩ ⟨y, by simp [hyu, hyv]⟩) :
    H.IsVertexConnected 2 := by
  have hcard3 : 3 ≤ Fintype.card ({u, v}ᶜ : Set V) := card_compl_pair_ge_three hcard u v
  rw [isVertexConnected_two_iff_card]
  refine ⟨hcard3, fun w ↦ ?_⟩
  have hne_compl : Nonempty ({w}ᶜ : Set ({u, v}ᶜ : Set V)) := by
    have hpos : 0 < Fintype.card ({w}ᶜ : Set ({u, v}ᶜ : Set V)) := by
      have hc := Fintype.card_subtype_compl (fun z : ({u, v}ᶜ : Set V) ↦ z = w)
      have h1 : Fintype.card { z : ({u, v}ᶜ : Set V) // z = w } = 1 :=
        Fintype.card_unique
      have heq : Fintype.card ({w}ᶜ : Set ({u, v}ᶜ : Set V)) =
          Fintype.card { z : ({u, v}ᶜ : Set V) // ¬ z = w } := rfl
      omega
    exact Fintype.card_pos_iff.mp hpos
  refine ⟨fun a b ↦ ?_⟩
  have ha_ne : a.1.1 ≠ w.1 := fun h ↦ a.2 (Subtype.ext h)
  have hb_ne : b.1.1 ≠ w.1 := fun h ↦ b.2 (Subtype.ext h)
  have hs_card : ({w.1} : Set V).encard < 2 := by simp
  obtain ⟨p, hp⟩ := (isVertexReachable_iff_exists_walk.mp
    (h2.isVertexReachable a.1.1 b.1.1)) hs_card ha_ne hb_ne
  let q := p.toPath.1
  have hqpath : q.IsPath := p.toPath.2
  have hwq : w.1 ∉ q.support := fun hm ↦
    hp w.1 (Walk.support_toPath_subset_support p hm) rfl
  obtain ⟨r, hr⟩ := walk_to_case1_avoid hnu hnv hxu hxv hyu hyv hle hxy w q.length
    a.1.1 b.1.1 q a.1 b.1 rfl rfl le_rfl hqpath hwq
  have hr' : ∀ z ∈ r.support, z ∈ ({w}ᶜ : Set ({u, v}ᶜ : Set V)) := fun z hz ↦ hr z hz
  exact ⟨(r.induce ({w}ᶜ : Set ({u, v}ᶜ : Set V)) hr').copy rfl rfl⟩

/-- `case1SplitGraph` is `2`-vertex-connected under Case 1.1 hypotheses. -/
theorem case1SplitGraph_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2)
    (hcard : 5 ≤ Fintype.card V) {u v x y : V}
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy_ne : x ≠ y) :
    (case1SplitGraph G u v x y).IsVertexConnected 2 :=
  case1_contraction_isVertexConnected_two h2 hcard hnu hnv hxu hxv hyu hyv
    (fun {_ _} h ↦ ⟨h.ne, Or.inl h⟩)
    ⟨fun h ↦ hxy_ne (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Every vertex `a` in `case1SplitGraph G u v x y` preserves its degree `G.degree a.1`. -/
theorem case1SplitGraph_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V}
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y) (a : ({u, v}ᶜ : Set V)) :
    (case1SplitGraph G u v x y).degree a = G.degree a.1 := by
  let H := case1SplitGraph G u v x y
  have huv_ne : u ≠ v := by
    intro h; subst h
    have hmem : u ∈ G.neighborFinset u := by rw [hnu]; simp
    exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp hmem)
  have hx_mem : x ∈ ({u, v}ᶜ : Set V) := by simp [hxu, hxv]
  have hy_mem : y ∈ ({u, v}ᶜ : Set V) := by simp [hyu, hyv]
  have hnot_u : ∀ w : V, G.Adj w u → w = v ∨ w = x := fun w hw ↦ by
    have hm : w ∈ ({v, x} : Finset V) := hnu ▸ (G.mem_neighborFinset u w).mpr hw.symm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnot_v : ∀ w : V, G.Adj w v → w = u ∨ w = y := fun w hw ↦ by
    have hm : w ∈ ({u, y} : Finset V) := hnv ▸ (G.mem_neighborFinset v w).mpr hw.symm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  let φ : ({u, v}ᶜ : Set V) → V := fun b ↦
    if a.1 = x ∧ b.1 = y then u else if a.1 = y ∧ b.1 = x then v else b.1
  have hφ_ne_u : ∀ b : ({u, v}ᶜ : Set V), b.1 ≠ u ∧ b.1 ≠ v := fun b ↦ by
    have hb2 := b.2
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb2
    exact hb2
  rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun b _ ↦ φ b) ?_ ?_ ?_
  · intro b hb
    rw [H.mem_neighborFinset, case1SplitGraph_adj] at hb
    rw [G.mem_neighborFinset]
    dsimp [φ]
    split_ifs with h1 h2
    · rw [h1.1]; exact ((G.mem_neighborFinset u x).mp (by rw [hnu]; simp)).symm
    · rw [h2.1]; exact ((G.mem_neighborFinset v y).mp (by rw [hnv]; simp)).symm
    · rcases hb.2 with hadj | hxy_eq | hyx_eq
      · exact hadj
      · exact absurd hxy_eq h1
      · exact absurd hyx_eq h2
  · intro b₁ _ b₂ _ heq
    dsimp [φ] at heq
    have h1n := hφ_ne_u b₁
    have h2n := hφ_ne_u b₂
    by_cases hax : a.1 = x
    · simp only [hax, hxy_ne, false_and, ↓reduceIte, true_and] at heq
      split_ifs at heq with hb1y hb2y
      · exact Subtype.ext (hb1y.trans hb2y.symm)
      · exact absurd heq.symm h2n.1
      · exact absurd heq h1n.1
      · exact Subtype.ext heq
    · by_cases hay : a.1 = y
      · simp only [hay, hxy_ne.symm, false_and, ↓reduceIte, true_and] at heq
        split_ifs at heq with hb1x hb2x
        · exact Subtype.ext (hb1x.trans hb2x.symm)
        · exact absurd heq.symm h2n.2
        · exact absurd heq h1n.2
        · exact Subtype.ext heq
      · simp only [hax, hay, false_and, ↓reduceIte] at heq
        exact Subtype.ext heq
  · intro z hz
    rw [G.mem_neighborFinset] at hz
    by_cases hzu : z = u
    · subst hzu
      have hax : a.1 = x := by
        rcases hnot_u a.1 hz with hav | hax
        · exact absurd hav (hφ_ne_u a).2
        · exact hax
      refine ⟨⟨y, hy_mem⟩, ?_, ?_⟩
      · rw [H.mem_neighborFinset, case1SplitGraph_adj]
        exact ⟨fun h ↦ hxy_ne (hax.symm.trans (congrArg Subtype.val h)), Or.inr (Or.inl ⟨hax, rfl⟩)⟩
      · simp [φ, hax]
    · by_cases hzv : z = v
      · subst hzv
        have hay : a.1 = y := by
          rcases hnot_v a.1 hz with hau' | hay
          · exact absurd hau' (hφ_ne_u a).1
          · exact hay
        refine ⟨⟨x, hx_mem⟩, ?_, ?_⟩
        · rw [H.mem_neighborFinset, case1SplitGraph_adj]
          exact ⟨fun h ↦ hxy_ne ((congrArg Subtype.val h).symm.trans hay),
            Or.inr (Or.inr ⟨hay, rfl⟩)⟩
        · simp [φ, hay, hxy_ne.symm]
      · have hz_mem : z ∈ ({u, v}ᶜ : Set V) := by simp [hzu, hzv]
        refine ⟨⟨z, hz_mem⟩, ?_, ?_⟩
        · rw [H.mem_neighborFinset, case1SplitGraph_adj]
          exact ⟨fun h ↦ hz.ne (congrArg Subtype.val h), Or.inl hz⟩
        · dsimp [φ]
          split_ifs with h1 h2
          · exact absurd (h1.1 ▸ h1.2 ▸ hz) hnadj
          · exact absurd (h2.1 ▸ h2.2 ▸ hz) (fun h ↦ hnadj h.symm)
          · rfl

/-- `case1SplitGraph` satisfies `maxDegree ≤ 3` whenever `G.maxDegree ≤ 3`. -/
theorem case1SplitGraph_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) {u v x y : V}
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (case1SplitGraph G u v x y).maxDegree ≤ 3 := by
  refine (case1SplitGraph G u v x y).maxDegree_le_of_forall_degree_le 3 fun a ↦ ?_
  rw [case1SplitGraph_degree hnu hnv hxu hxv hyu hyv hxy_ne hnadj a]
  exact (G.degree_le_maxDegree a.1).trans hΔ

/-- `case1SplitGraph` is not an odd cycle when `G.maxDegree = 3` and `deg u = deg v = 2`. -/
theorem case1SplitGraph_not_isOddCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree = 3)
    {u v x y : V} (hdu : G.degree u = 2) (hdv : G.degree v = 2)
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    ¬ IsOddCycle (case1SplitGraph G u v x y) := by
  have hne : Nonempty V := ⟨u⟩
  obtain ⟨z, hz⟩ := G.exists_maximal_degree_vertex
  have hdz3 : G.degree z = 3 := hz.symm.trans hΔ
  have hzu : z ≠ u := fun h ↦ by rw [h, hdu] at hdz3; omega
  have hzv : z ≠ v := fun h ↦ by rw [h, hdv] at hdz3; omega
  refine not_isOddCycle_of_exists_degree_three ⟨⟨z, by simp [hzu, hzv]⟩, ?_⟩
  rw [case1SplitGraph_degree hnu hnv hxu hxv hyu hyv hxy_ne hnadj ⟨z, by simp [hzu, hzv]⟩]
  exact hdz3

/-- `case1SplitGraph` has strictly fewer edges than `G` (`|E'| + 2 = |E|`). -/
theorem case1SplitGraph_card_edges_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x y : V}
    (huv_ne : u ≠ v) (hdu : G.degree u = 2) (hdv : G.degree v = 2)
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (case1SplitGraph G u v x y).edgeFinset.card + 2 = G.edgeFinset.card := by
  let H := case1SplitGraph G u v x y
  have hsumH : ∑ a : ({u, v}ᶜ : Set V), H.degree a = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hdeg_eq : ∑ a : ({u, v}ᶜ : Set V), H.degree a =
      ∑ a : ({u, v}ᶜ : Set V), G.degree a.1 :=
    Finset.sum_congr rfl fun a _ ↦
      case1SplitGraph_degree hnu hnv hxu hxv hyu hyv hxy_ne hnadj a
  have hpart : (∑ a : ({u, v}ᶜ : Set V), G.degree a.1) + (G.degree u + G.degree v) =
      ∑ z : V, G.degree z := by
    have hsplit : ∑ z ∈ Finset.univ \ ({u, v} : Finset V), G.degree z +
        ∑ z ∈ ({u, v} : Finset V), G.degree z = ∑ z : V, G.degree z :=
      Finset.sum_sdiff (Finset.subset_univ ({u, v} : Finset V))
    have hpair : ∑ z ∈ ({u, v} : Finset V), G.degree z = G.degree u + G.degree v :=
      Finset.sum_pair huv_ne
    have hcompl : ∑ z ∈ Finset.univ \ ({u, v} : Finset V), G.degree z =
        ∑ a : ({u, v}ᶜ : Set V), G.degree a.1 := by
      refine Finset.sum_bij
        (fun z hz ↦ ⟨z, by simpa [Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton] using hz⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ (fun _ _ ↦ rfl)
      intro a _
      have ha2 := a.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha2
      exact ⟨a.1, by simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, ha2],
        Subtype.ext rfl⟩
    omega
  have hsumG : ∑ z : V, G.degree z = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have h2 : 2 * H.edgeFinset.card + 4 = 2 * G.edgeFinset.card := by
    rw [← hsumH, hdeg_eq, ← hsumG, ← hpart, hdu, hdv]
  change H.edgeFinset.card + 2 = G.edgeFinset.card
  omega

private lemma mem_support_cons_nil_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) {z : V} : z ∈ (Walk.cons h .nil).support ↔ z = u ∨ z = v := by
  rw [Walk.support_cons, Walk.support_nil]
  simp

private lemma mem_support_cons_three_iff {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d) {z : V} :
    z ∈ (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ .nil))).support ↔
      z = a ∨ z = b ∨ z = c ∨ z = d := by
  rw [Walk.support_cons, Walk.support_cons, Walk.support_cons, Walk.support_nil]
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

private lemma isPath_cons_three {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ .nil))).IsPath :=
  Walk.IsPath.cons
    (Walk.IsPath.cons (isPath_cons_nil h₃) (by simp [h₂.ne, hbd]))
    (by simp [h₁.ne, hac, had])

/-- `case1SplitGraph` preserves outerplanarity by embedding `(⊤ : SimpleGraph Unit).join H`
as a topological minor of `(⊤ : SimpleGraph Unit).join G`. -/
theorem case1SplitGraph_isOuterplanar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hout : G.IsOuterplanar) {u v x y : V}
    (huv : G.Adj u v) (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy_ne : x ≠ y) :
    (case1SplitGraph G u v x y).IsOuterplanar := by
  rw [isOuterplanar_iff] at hout ⊢
  let H := case1SplitGraph G u v x y
  let J' := (⊤ : SimpleGraph Unit).join H
  let f : Unit ⊕ ({u, v}ᶜ : Set V) → Unit ⊕ V := Sum.map id Subtype.val
  have hfinl : ∀ p : Unit, Sum.inl p = f (.inl p) := fun _ ↦ rfl
  have hfinr : ∀ a : ({u, v}ᶜ : Set V), Sum.inr a.1 = f (.inr a) := fun _ ↦ rfl
  have hf : Function.Injective f :=
    Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  have hux : G.Adj x u := ((G.mem_neighborFinset u x).mp (by rw [hnu]; simp)).symm
  have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (by rw [hnv]; simp)
  let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
  let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
  let P : ∀ ⦃a b : Unit ⊕ ({u, v}ᶜ : Set V)⦄, J'.Adj a b →
      ((⊤ : SimpleGraph Unit).join G).Walk (f a) (f b) := fun a b hab ↦
    match a, b with
    | .inl _, .inl _ => False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl _ hab)
    | .inl p, .inr b' =>
      (Walk.cons (join_adj_inl_inr (G₁ := ⊤) (G₂ := G) p b'.1) .nil).copy (hfinl p) (hfinr b')
    | .inr a', .inl q =>
      (Walk.cons (join_adj_inr_inl (G₁ := ⊤) (G₂ := G) a'.1 q) .nil).copy (hfinr a') (hfinl q)
    | .inr a', .inr b' =>
      if hG : G.Adj a'.1 b'.1 then
        (Walk.cons (join_adj_inr_inr (G₁ := ⊤) hG) .nil).copy (hfinr a') (hfinr b')
      else if h1 : a'.1 = x ∧ b'.1 = y then
        (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj a'.1 u from h1.1 ▸ hux))
          (Walk.cons (join_adj_inr_inr (G₁ := ⊤) huv)
            (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj v b'.1 from h1.2 ▸ hvy))
              .nil))).copy (hfinr a') (hfinr b')
      else
        let h2 : a'.1 = y ∧ b'.1 = x := by
          rcases (case1SplitGraph_adj.mp (join_adj_inr_inr_mp (G₁ := ⊤) hab)).2 with h | h | h
          · exact absurd h hG
          · exact absurd h h1
          · exact h
        (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj a'.1 v from h2.1 ▸ hvy.symm))
          (Walk.cons (join_adj_inr_inr (G₁ := ⊤) huv.symm)
            (Walk.cons (join_adj_inr_inr (G₁ := ⊤) (show G.Adj u b'.1 from h2.2 ▸ hux.symm))
              .nil))).copy (hfinr a') (hfinr b')
  have hP_path : ∀ ⦃a b : Unit ⊕ ({u, v}ᶜ : Set V)⦄ (h : J'.Adj a b), (P h).IsPath := by
    intro a b h
    match a, b with
    | .inl _, .inl _ => exact False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl _ h)
    | .inl p, .inr b' =>
      dsimp only [P]
      rw [Walk.isPath_copy]
      exact isPath_cons_nil _
    | .inr a', .inl q =>
      dsimp only [P]
      rw [Walk.isPath_copy]
      exact isPath_cons_nil _
    | .inr a', .inr b' =>
      dsimp only [P]
      split_ifs with hG h1
      · rw [Walk.isPath_copy]
        exact isPath_cons_nil _
      · rw [Walk.isPath_copy]
        refine isPath_cons_three _ _ _ ?_ ?_ ?_
        · simp [h1.1, hxv]
        · simp [h1.1, h1.2, hxy_ne]
        · simp [h1.2, hyu.symm]
      · have h2 : a'.1 = y ∧ b'.1 = x := by
          rcases (case1SplitGraph_adj.mp (join_adj_inr_inr_mp (G₁ := ⊤) h)).2 with hh | hh | hh
          · exact absurd hh hG
          · exact absurd hh h1
          · exact hh
        rw [Walk.isPath_copy]
        refine isPath_cons_three _ _ _ ?_ ?_ ?_
        · simp [h2.1, hyu]
        · simp [h2.1, h2.2, hxy_ne.symm]
        · simp [h2.2, hxv.symm]
  have hP_sub : ∀ ⦃a b : Unit ⊕ ({u, v}ᶜ : Set V)⦄ (h : J'.Adj a b) (z : Unit ⊕ V),
      z ∈ (P h).support → z = f a ∨ z = f b ∨ z = .inr u ∨ z = .inr v := by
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
      dsimp only [P] at hz
      split_ifs at hz with hG h1
      · rw [Walk.support_copy, mem_support_cons_nil_iff] at hz
        rcases hz with rfl | rfl <;> simp [f]
      · rw [Walk.support_copy, mem_support_cons_three_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp [f]
      · rw [Walk.support_copy, mem_support_cons_three_iff] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp [f]
  have hf_not_uv : ∀ w : Unit ⊕ ({u, v}ᶜ : Set V), f w ≠ .inr u ∧ f w ≠ .inr v := fun w ↦ by
    cases w with
    | inl => simp [f]
    | inr w' =>
      have hw := w'.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      constructor <;> intro h
      · exact hw.1 (Sum.inr.inj h)
      · exact hw.2 (Sum.inr.inj h)
  have hP_uv : ∀ ⦃a b : Unit ⊕ ({u, v}ᶜ : Set V)⦄ (h : J'.Adj a b),
      (Sum.inr u ∈ (P h).support ∨ Sum.inr v ∈ (P h).support) →
        s(a, b) = s(Sum.inr x', Sum.inr y') := by
    intro a b h huv_mem
    have hcontra : ∀ w : Unit ⊕ ({u, v}ᶜ : Set V), ¬ (Sum.inr u = f w ∨ Sum.inr v = f w) :=
      fun w hw ↦ by rcases hw with h1 | h1 <;> [exact (hf_not_uv w).1 h1.symm;
        exact (hf_not_uv w).2 h1.symm]
    match a, b with
    | .inl p, .inl q => exact False.elim ((⊤ : SimpleGraph Unit).loopless.irrefl _ h)
    | .inl p, .inr b' =>
      dsimp only [P] at huv_mem
      rw [Walk.support_copy, mem_support_cons_nil_iff, mem_support_cons_nil_iff] at huv_mem
      exfalso
      rcases huv_mem with (h1 | h1) | (h1 | h1)
      · exact hcontra (.inl p) (Or.inl (h1.trans (by simp [f])))
      · exact hcontra (.inr b') (Or.inl (h1.trans (by simp [f])))
      · exact hcontra (.inl p) (Or.inr (h1.trans (by simp [f])))
      · exact hcontra (.inr b') (Or.inr (h1.trans (by simp [f])))
    | .inr a', .inl q =>
      dsimp only [P] at huv_mem
      rw [Walk.support_copy, mem_support_cons_nil_iff, mem_support_cons_nil_iff] at huv_mem
      exfalso
      rcases huv_mem with (h1 | h1) | (h1 | h1)
      · exact hcontra (.inr a') (Or.inl (h1.trans (by simp [f])))
      · exact hcontra (.inl q) (Or.inl (h1.trans (by simp [f])))
      · exact hcontra (.inr a') (Or.inr (h1.trans (by simp [f])))
      · exact hcontra (.inl q) (Or.inr (h1.trans (by simp [f])))
    | .inr a', .inr b' =>
      dsimp only [P] at huv_mem
      split_ifs at huv_mem with hG h1
      · rw [Walk.support_copy, mem_support_cons_nil_iff, mem_support_cons_nil_iff] at huv_mem
        exfalso
        rcases huv_mem with (h1 | h1) | (h1 | h1)
        · exact hcontra (.inr a') (Or.inl (h1.trans (by simp [f])))
        · exact hcontra (.inr b') (Or.inl (h1.trans (by simp [f])))
        · exact hcontra (.inr a') (Or.inr (h1.trans (by simp [f])))
        · exact hcontra (.inr b') (Or.inr (h1.trans (by simp [f])))
      · rw [show a' = x' from Subtype.ext h1.1, show b' = y' from Subtype.ext h1.2]
      · have h2 : a'.1 = y ∧ b'.1 = x := by
          rcases (case1SplitGraph_adj.mp (join_adj_inr_inr_mp (G₁ := ⊤) h)).2 with hh | hh | hh
          · exact absurd hh hG
          · exact absurd hh h1
          · exact hh
        rw [show a' = y' from Subtype.ext h2.1, show b' = x' from Subtype.ext h2.2, Sym2.eq_swap]
  refine (IsTopologicalMinorModel.of_unsymmetrized hf P hP_path ?_ ?_).isTopologicallyPlanar hout
  · intro a b h w hw
    rcases hP_sub h (f w) hw with hwa | hwb | hwu | hwv
    · exact Or.inl (hf hwa)
    · exact Or.inr (hf hwb)
    · exact absurd hwu (hf_not_uv w).1
    · exact absurd hwv (hf_not_uv w).2
  · intro a₁ b₁ a₂ b₂ h₁ h₂ hne z hz₁ hz₂
    have hnot_u : z ≠ .inr u := fun hzu ↦ hne <|
      (hP_uv h₁ (Or.inl (hzu ▸ hz₁))).trans (hP_uv h₂ (Or.inl (hzu ▸ hz₂))).symm
    have hnot_v : z ≠ .inr v := fun hzv ↦ hne <|
      (hP_uv h₁ (Or.inr (hzv ▸ hz₁))).trans (hP_uv h₂ (Or.inr (hzv ▸ hz₂))).symm
    refine ⟨?_, ?_⟩
    · rcases hP_sub h₁ z hz₁ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnot_u
      · exact absurd h hnot_v
    · rcases hP_sub h₂ z hz₂ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnot_u
      · exact absurd h hnot_v

/-- Case 1.2 structural properties of `G.induce ({u, v}ᶜ : Set V)` when `G.Adj x y`. -/
theorem case12_induce_props {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (houter : G.IsOuterplanar)
    (hΔ : G.maxDegree = 3) (hcard : 5 ≤ Fintype.card V)
    {u v x y : V} (_hdu : G.degree u = 2) (_hdv : G.degree v = 2)
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hxy : G.Adj x y) :
    let G' := G.induce ({u, v}ᶜ : Set V)
    let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
    let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
    G'.IsVertexConnected 2 ∧ G'.IsOuterplanar ∧ G'.maxDegree ≤ 3 ∧
      G'.edgeFinset.card < G.edgeFinset.card ∧ G'.degree x' = 2 ∧ G'.degree y' = 2 := by
  intro G' x' y'
  have h2' : G'.IsVertexConnected 2 :=
    case1_contraction_isVertexConnected_two h2 hcard hnu hnv hxu hxv hyu hyv
      (fun {_ _} h ↦ h) hxy
  have hout' : G'.IsOuterplanar := houter.induce ({u, v}ᶜ : Set V)
  have hdeg_le : ∀ a : ({u, v}ᶜ : Set V), G'.degree a ≤ G.degree a.1 := fun a ↦ by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (G'.neighborFinset a) Subtype.val_injective]
    refine Finset.card_le_card fun z hz ↦ ?_
    rw [Finset.mem_image] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    rw [G'.mem_neighborFinset] at hb
    rw [G.mem_neighborFinset]
    exact hb
  have hΔ' : G'.maxDegree ≤ 3 :=
    G'.maxDegree_le_of_forall_degree_le 3 fun a ↦
      (hdeg_le a).trans ((G.degree_le_maxDegree a.1).trans (by omega))
  have hux : G.Adj x u := ((G.mem_neighborFinset u x).mp (by rw [hnu]; simp)).symm
  have hvy : G.Adj y v := ((G.mem_neighborFinset v y).mp (by rw [hnv]; simp)).symm
  have hdegx_lt : G'.degree x' < G.degree x := by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (G'.neighborFinset x') Subtype.val_injective]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · rw [Finset.mem_image] at hz; obtain ⟨b, hb, rfl⟩ := hz
      rw [G'.mem_neighborFinset] at hb; rw [G.mem_neighborFinset]; exact hb
    · have hu_mem : u ∈ (G'.neighborFinset x').image Subtype.val := by
        rw [heq, G.mem_neighborFinset]; exact hux
      rw [Finset.mem_image] at hu_mem
      obtain ⟨b, _, hbu⟩ := hu_mem
      have hb2 := b.2; simp_all
  have hdegy_lt : G'.degree y' < G.degree y := by
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective (G'.neighborFinset y') Subtype.val_injective]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · rw [Finset.mem_image] at hz; obtain ⟨b, hb, rfl⟩ := hz
      rw [G'.mem_neighborFinset] at hb; rw [G.mem_neighborFinset]; exact hb
    · have hv_mem : v ∈ (G'.neighborFinset y').image Subtype.val := by
        rw [heq, G.mem_neighborFinset]; exact hvy
      rw [Finset.mem_image] at hv_mem
      obtain ⟨b, _, hbv⟩ := hv_mem
      have hb2 := b.2; simp_all
  have hdegx'_ge : 2 ≤ G'.degree x' := h2'.two_le_degree_of_two x'
  have hdegy'_ge : 2 ≤ G'.degree y' := h2'.two_le_degree_of_two y'
  have hdegx_le3 : G.degree x ≤ 3 := (G.degree_le_maxDegree x).trans (by omega)
  have hdegy_le3 : G.degree y ≤ 3 := (G.degree_le_maxDegree y).trans (by omega)
  have hdegx' : G'.degree x' = 2 := by omega
  have hdegy' : G'.degree y' = 2 := by omega
  have hedg_lt : G'.edgeFinset.card < G.edgeFinset.card := by
    have hsum' : ∑ a : ({u, v}ᶜ : Set V), G'.degree a = 2 * G'.edgeFinset.card :=
      G'.sum_degrees_eq_twice_card_edges
    have hsum : ∑ z : V, G.degree z = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hle_sum : ∑ a : ({u, v}ᶜ : Set V), G'.degree a ≤
        ∑ a : ({u, v}ᶜ : Set V), G.degree a.1 :=
      Finset.sum_le_sum fun a _ ↦ hdeg_le a
    have hpart : (∑ a : ({u, v}ᶜ : Set V), G.degree a.1) + G.degree u ≤ ∑ z : V, G.degree z := by
      have hsplit : ∑ z ∈ Finset.univ \ ({u} : Finset V), G.degree z +
          ∑ z ∈ ({u} : Finset V), G.degree z = ∑ z : V, G.degree z :=
        Finset.sum_sdiff (Finset.singleton_subset_iff.mpr (Finset.mem_univ u))
      rw [Finset.sum_singleton] at hsplit
      have himg_eq : ∑ a : ({u, v}ᶜ : Set V), G.degree a.1 =
          ∑ z ∈ Finset.univ.image (Subtype.val : ({u, v}ᶜ : Set V) → V), G.degree z := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      have himg_sub : Finset.univ.image (Subtype.val : ({u, v}ᶜ : Set V) → V) ⊆
          Finset.univ \ ({u} : Finset V) := fun z hz ↦ by
        rw [Finset.mem_image] at hz
        obtain ⟨a, _, rfl⟩ := hz
        have ha2 := a.2
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha2
        simp [Finset.mem_sdiff, Finset.mem_singleton, ha2.1]
      have hsub := Finset.sum_le_sum_of_subset himg_sub (f := fun z ↦ G.degree z)
      omega
    have hdu_pos : 0 < G.degree u := by
      have h2u : 2 ≤ G.degree u := h2.two_le_degree_of_two u
      omega
    omega
  exact ⟨h2', hout', hΔ', hedg_lt, hdegx', hdegy'⟩

end Case1Surgery

end Papers.arxiv_1303_1039
