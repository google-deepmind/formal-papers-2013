module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.SubcubicCase1Surgery

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Case 1 Coloring Extensions and Base Cases for Subcubic Outerplanar Graphs

Formalizes the small and `2`-regular base cases, odd-cycle vertex/edge alignment, and the Case 1
(`1.1`, `1.2a`, `1.2b`) interval edge-coloring extension constructions for Theorem 1 in Section
2 of Petros A. Petrosyan's *On interval edge-colorings of
outerplanar graphs* (`arXiv:1303.1039`, 2013-03-05), using standard Lean axioms:

- **Base cases**: `exists_isNormalizedIntervalEdgeColoring_le_two_of_maxDegree_le` (`2`-regular
  non-odd-cycle outerplanar graphs) and
  `exists_isNormalizedIntervalEdgeColoring_le_four_of_card_edges_le_five` (`|E(G)| ≤ 5`).
- **Odd-cycle alignment**: `iso_cycleGraph_odd_align` aligns any adjacent vertex pair `(a, b)` of
  an odd cycle onto `(0, 2k)` in `cycleGraph (2 * k + 1)`.
- **Case 1.1 extension**: `case11_extend_coloring` lifts a normalized interval `t`-coloring
  (`2 ≤ t ≤ 4`) of `case1SplitGraph G u v x y` back to `G`.
- **Case 1.2 coloring & extension**: `case12_oddCycle_coloring` constructs a normalized interval
  `4`-coloring when `G - {u, v}` is an odd cycle, and `case12_extend_coloring` extends a
  normalized interval `t`-coloring (`1 ≤ t ≤ 4`) of `G - {u, v}` to `G` with `t' ≤ 4` colors.

## Main declarations

- `exists_isNormalizedIntervalEdgeColoring_le_two_of_maxDegree_le`
- `exists_isNormalizedIntervalEdgeColoring_le_four_of_card_edges_le_five`
- `iso_cycleGraph_odd_align`
- `case11_extend_coloring`
- `case12_oddCycle_coloring`
- `case12_extend_coloring`

## Source correspondence

- `article.tex` (Section 2, proof of Theorem 1 `\label{mytheorem1}`,
  base cases `Δ(G) = 2`, `|E(G)| ≤ 5`, and Cases 1.1 and 1.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Base Cases (`Δ(G) ≤ 2` and `|E(G)| ≤ 5`) -/

section BaseCases

/-- Any finite `2`-vertex-connected outerplanar graph with `maxDegree ≤ 2` that is not an odd
cycle admits a normalized interval `2`-coloring. -/
theorem exists_isNormalizedIntervalEdgeColoring_le_two_of_maxDegree_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hout : G.IsOuterplanar) (hΔ : G.maxDegree ≤ 2)
    (hnot : ¬ IsOddCycle G) :
    ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring 2 c := by
  classical
  obtain ⟨e⟩ := iso_cycleGraph_of_isVertexConnected_two_of_maxDegree_le_two h2 hout hΔ
  have hcard3 : 3 ≤ Fintype.card V := ((isVertexConnected_two_iff_card G).mp h2).1
  rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : Fintype.card V = 2 * k := by omega
    have hk2 : 2 ≤ k := by omega
    have e' : G ≃g cycleGraph (2 * k) := by rw [← h2k]; exact e
    obtain ⟨c, hc⟩ := exists_isNormalizedIntervalEdgeColoring_cycleGraph_even hk2
    exact ⟨c.pullback e'.toHom, hc.pullback_iso e'⟩
  · exfalso
    apply hnot
    refine ⟨k, by omega, ⟨?_⟩⟩
    rw [← hk]
    exact e

private lemma maxDegree_le_two_of_sum_degrees_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg2 : ∀ v : V, 2 ≤ G.degree v)
    (hsum : ∑ v : V, G.degree v = 2 * Fintype.card V) : G.maxDegree ≤ 2 := by
  classical
  refine G.maxDegree_le_of_forall_degree_le 2 fun w ↦ ?_
  have hsplit :
      G.degree w + ∑ v ∈ Finset.univ.erase w, G.degree v = ∑ v : V, G.degree v :=
    Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ w)
  have hrest : 2 * (Fintype.card V - 1) ≤ ∑ v ∈ Finset.univ.erase w, G.degree v := by
    have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ.erase w) ↦ hdeg2 v
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
      smul_eq_mul, mul_comm] at hle
    exact hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  omega

/-- Any finite `2`-vertex-connected outerplanar graph with `maxDegree ≤ 3`, not an odd cycle, and
at most `5` edges admits a normalized interval `t`-coloring with `1 ≤ t ≤ 4`. -/
theorem exists_isNormalizedIntervalEdgeColoring_le_four_of_card_edges_le_five
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hout : G.IsOuterplanar) (hΔ : G.maxDegree ≤ 3)
    (hnot : ¬ IsOddCycle G) (hedge : G.edgeFinset.card ≤ 5) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧
      ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t c := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := ((isVertexConnected_two_iff_card G).mp h2).1
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := h2.two_le_degree_of_two
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hlb : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hdeg2 v
    simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] using hle
  have hcard_le5 : Fintype.card V ≤ 5 := by omega
  rcases (show Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 by omega) with
      h3 | h4 | h5
  · have hΔ2 : G.maxDegree ≤ 2 := G.maxDegree_le_of_forall_degree_le 2 fun v ↦ by
      have hlt := G.degree_lt_card_verts v
      omega
    obtain ⟨c, hc⟩ :=
      exists_isNormalizedIntervalEdgeColoring_le_two_of_maxDegree_le h2 hout hΔ2 hnot
    exact ⟨2, by omega, by omega, c, hc⟩
  · have hedge_ge4 : 4 ≤ G.edgeFinset.card := by omega
    rcases (show G.edgeFinset.card = 4 ∨ G.edgeFinset.card = 5 by omega) with he4 | he5
    · have hΔ2 : G.maxDegree ≤ 2 := maxDegree_le_two_of_sum_degrees_eq hdeg2 (by omega)
      obtain ⟨c, hc⟩ :=
        exists_isNormalizedIntervalEdgeColoring_le_two_of_maxDegree_le h2 hout hΔ2 hnot
      exact ⟨2, by omega, by omega, c, hc⟩
    · obtain ⟨c, hc⟩ := exists_isIntervalEdgeColoring_four_verts_five_edges h4 he5 hΔ
      obtain ⟨c', hc'⟩ := hc.exists_isNormalizedIntervalEdgeColoring (by omega)
      exact ⟨3, by omega, by omega, c', hc'⟩
  · have hΔ2 : G.maxDegree ≤ 2 := maxDegree_le_two_of_sum_degrees_eq hdeg2 (by omega)
    obtain ⟨c, hc⟩ :=
      exists_isNormalizedIntervalEdgeColoring_le_two_of_maxDegree_le h2 hout hΔ2 hnot
    exact ⟨2, by omega, by omega, c, hc⟩

end BaseCases

/-! ### 2. Odd-Cycle Automorphism Alignment -/

section OddCycleAlignment

private def cycleGraphShift (n : ℕ) [NeZero n] (a : Fin n) : cycleGraph n ≃g cycleGraph n where
  toFun i := i - a
  invFun i := i + a
  left_inv i := sub_add_cancel i a
  right_inv i := add_sub_cancel_right i a
  map_rel_iff' {i j} := by
    simp only [cycleGraph_adj', Equiv.coe_fn_mk, sub_sub_sub_cancel_right]

private def cycleGraphNeg (n : ℕ) [NeZero n] : cycleGraph n ≃g cycleGraph n where
  toFun i := -i
  invFun i := -i
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' {i j} := by
    simp only [cycleGraph_adj', Equiv.coe_fn_mk, neg_sub_neg]
    exact or_comm

private lemma fin_one_val_odd {k : ℕ} (hk : 1 ≤ k) : (1 : Fin (2 * k + 1)).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_neg_one_val_odd {k : ℕ} (hk : 1 ≤ k) :
    (-1 : Fin (2 * k + 1)).val = 2 * k := by
  rw [Fin.val_neg, fin_one_val_odd hk]
  split_ifs with h
  · have hv := congrArg Fin.val h
    rw [fin_one_val_odd hk, Fin.val_zero] at hv
    omega
  · omega

/-- Given an isomorphism `G ≃g cycleGraph (2 * k + 1)` (`1 ≤ k`) and an edge `G.Adj a b`, there
exists an isomorphism `φ : G ≃g cycleGraph (2 * k + 1)` sending `a ↦ 0` and `b ↦ 2 * k`. -/
theorem iso_cycleGraph_odd_align {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (e : G ≃g cycleGraph (2 * k + 1)) {a b : V} (hab : G.Adj a b) :
    ∃ φ : G ≃g cycleGraph (2 * k + 1),
      φ a = 0 ∧ φ b = ⟨2 * k, by omega⟩ := by
  let e₁ : G ≃g cycleGraph (2 * k + 1) := e.trans (cycleGraphShift (2 * k + 1) (e a))
  have ha₁ : e₁ a = 0 := sub_self (e a)
  have hadj₁ : (cycleGraph (2 * k + 1)).Adj 0 (e₁ b) := ha₁ ▸ e₁.map_adj_iff.mpr hab
  rw [cycleGraph_adj'] at hadj₁
  have h1val : (1 : Fin (2 * k + 1)).val = 1 := fin_one_val_odd hk
  have hneg1 : (-1 : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ :=
    Fin.ext (fin_neg_one_val_odd hk)
  rcases hadj₁ with hsub | hsub
  · refine ⟨e₁, ha₁, ?_⟩
    have hval : (-e₁ b).val = 1 := by simpa using hsub
    have heq1 : -e₁ b = 1 := Fin.ext (hval.trans h1val.symm)
    have hb1 : e₁ b = -1 := neg_eq_iff_eq_neg.mp heq1
    exact hb1.trans hneg1
  · refine ⟨e₁.trans (cycleGraphNeg (2 * k + 1)), ?_, ?_⟩
    · change -e₁ a = 0
      rw [ha₁, neg_zero]
    · change -e₁ b = ⟨2 * k, by omega⟩
      have hval : (e₁ b).val = 1 := by simpa using hsub
      have heq1 : e₁ b = 1 := Fin.ext (hval.trans h1val.symm)
      rw [heq1]
      exact hneg1

end OddCycleAlignment

/-! ### 3. Shared Case 1 Neighborhood Helpers -/

section Case1Helpers

private lemma pairEq_comm {V : Type*} (p q a b : V) :
    ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ↔ ((b = p ∧ a = q) ∨ (b = q ∧ a = p)) := by
  tauto

private lemma compl_pair_ne {V : Type*} {u v z : V} (hz : z ∈ ({u, v}ᶜ : Set V)) :
    z ≠ u ∧ z ≠ v := by
  simpa [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hz

private lemma adj_of_mem_neighborFinset_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x : V}
    (hnu : G.neighborFinset u = {v, x}) : G.Adj u x :=
  (G.mem_neighborFinset u x).mp (by rw [hnu]; simp)

private lemma eq_of_adj_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x w : V}
    (hnu : G.neighborFinset u = {v, x}) (h : G.Adj u w) : w = v ∨ w = x := by
  have hm : w ∈ ({v, x} : Finset V) := hnu ▸ (G.mem_neighborFinset u w).mpr h
  simpa [Finset.mem_insert, Finset.mem_singleton] using hm

private lemma not_adj_of_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v x w : V}
    (hnu : G.neighborFinset u = {v, x}) (hwv : w ≠ v) (hwx : w ≠ x) : ¬ G.Adj w u := by
  intro hadj
  rcases eq_of_adj_pair hnu hadj.symm with rfl | rfl <;> contradiction

private lemma ordConnected_pair_of_adj {a b : ℕ} (hab : a + 1 = b ∨ b + 1 = a) :
    ({a, b} : Set ℕ).OrdConnected := by
  have hIcc : ({a, b} : Set ℕ) = Set.Icc (min a b) (max a b) := by
    ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]; omega
  rw [hIcc]
  exact Set.ordConnected_Icc

private lemma ordConnected_triple_of_succ (a : ℕ) :
    ({a, a + 1, a + 2} : Set ℕ).OrdConnected := by
  rw [show ({a, a + 1, a + 2} : Set ℕ) = Set.Icc a (a + 2) by ext k; simp; omega]
  exact Set.ordConnected_Icc

end Case1Helpers

/-! ### 4. Case 1.1 Coloring Extension -/

section Case11Coloring

private noncomputable def case11Raw {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c₀ cuv : ℕ)
    (c' : (case1SplitGraph G u v x y).EdgeLabeling ℕ) (a b : V) : ℕ :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then cuv
  else if (a = u ∧ b = x) ∨ (a = x ∧ b = u) then c₀
  else if (a = v ∧ b = y) ∨ (a = y ∧ b = v) then c₀
  else if ha : a ∈ ({u, v}ᶜ : Set V) then
    if hb : b ∈ ({u, v}ᶜ : Set V) then
      if hadj : G.Adj a b then
        c'.get ⟨a, ha⟩ ⟨b, hb⟩
          (case1SplitGraph_adj.mpr ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), Or.inl hadj⟩)
      else 0
    else 0
  else 0

private lemma case11Raw_symm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c₀ cuv : ℕ)
    (c' : (case1SplitGraph G u v x y).EdgeLabeling ℕ) (a b : V) :
    case11Raw u v x y c₀ cuv c' a b = case11Raw u v x y c₀ cuv c' b a := by
  dsimp only [case11Raw]
  conv_lhs => simp only [pairEq_comm u v a b, pairEq_comm u x a b, pairEq_comm v y a b]
  split_ifs
  all_goals
    first
    | rfl
    | exact EdgeLabeling.get_comm _ _ _
    | exact absurd ‹G.Adj a b›.symm ‹¬ G.Adj b a›
    | exact absurd ‹G.Adj b a›.symm ‹¬ G.Adj a b›

private noncomputable def case11Sym2Color {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c₀ cuv : ℕ)
    (c' : (case1SplitGraph G u v x y).EdgeLabeling ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨case11Raw u v x y c₀ cuv c', case11Raw_symm u v x y c₀ cuv c'⟩

private lemma case11Sym2Color_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c₀ cuv : ℕ)
    (c' : (case1SplitGraph G u v x y).EdgeLabeling ℕ) (a b : V) :
    case11Sym2Color u v x y c₀ cuv c' s(a, b) = case11Raw u v x y c₀ cuv c' a b :=
  rfl

private lemma case11Sym2Color_compl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v x y : V} (c₀ cuv : ℕ)
    (c' : (case1SplitGraph G u v x y).EdgeLabeling ℕ)
    {p q : ({u, v}ᶜ : Set V)} (hpq : G.Adj p.1 q.1) :
    case11Sym2Color u v x y c₀ cuv c' s(p.1, q.1) =
      c'.get p q
        (case1SplitGraph_adj.mpr ⟨fun h ↦ hpq.ne (congrArg Subtype.val h), Or.inl hpq⟩) := by
  obtain ⟨hpu, hpv⟩ := compl_pair_ne p.2
  obtain ⟨hqu, hqv⟩ := compl_pair_ne q.2
  rw [case11Sym2Color_apply]
  dsimp only [case11Raw]
  simp [hpu, hpv, hqu, hqv, p.2, q.2, hpq]

/-- **Case 1.1 extension**: a normalized interval `t`-coloring (`2 ≤ t`) of
`case1SplitGraph G u v x y` extends to a normalized interval `t`-coloring of `G`. -/
theorem case11_extend_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v x y : V} (huv : G.Adj u v)
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy_ne : x ≠ y) (hnadj : ¬ G.Adj x y)
    {t : ℕ} (ht2 : 2 ≤ t)
    {c' : (case1SplitGraph G u v x y).EdgeLabeling ℕ}
    (hc' : (case1SplitGraph G u v x y).IsNormalizedIntervalEdgeColoring t c') :
    ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t c := by
  let H := case1SplitGraph G u v x y
  let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
  let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
  have hxy' : H.Adj x' y' :=
    case1SplitGraph_adj.mpr ⟨fun h ↦ hxy_ne (congrArg Subtype.val h), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let c₀ : ℕ := c'.get x' y' hxy'
  have hc₀_icc : c₀ ∈ Set.Icc 1 t := hc'.get_mem_Icc hxy'
  have hc₀_1 : 1 ≤ c₀ := hc₀_icc.1
  have hc₀_t : c₀ ≤ t := hc₀_icc.2
  let cuv : ℕ := if c₀ = 1 then 2 else c₀ - 1
  have hcuv_ne : cuv ≠ c₀ := by dsimp [cuv]; split_ifs <;> omega
  have hcuv_icc : cuv ∈ Set.Icc 1 t := by dsimp [cuv]; split_ifs <;> exact ⟨by omega, by omega⟩
  have hux : G.Adj u x := adj_of_mem_neighborFinset_pair hnu
  have hvy : G.Adj v y := adj_of_mem_neighborFinset_pair hnv
  have huv_ne : u ≠ v := huv.ne
  let f : Sym2 V → ℕ := case11Sym2Color u v x y c₀ cuv c'
  have hf_uv : f s(u, v) = cuv := by simp [f, case11Sym2Color_apply, case11Raw]
  have hf_ux : f s(u, x) = c₀ := by simp [f, case11Sym2Color_apply, case11Raw, huv_ne, hxv]
  have hf_vy : f s(v, y) = c₀ := by
    simp [f, case11Sym2Color_apply, case11Raw, huv_ne.symm, hyu]
  have hf_compl : ∀ {p q : ({u, v}ᶜ : Set V)} (hpq : G.Adj p.1 q.1),
      f s(p.1, q.1) = c'.get p q
        (case1SplitGraph_adj.mpr ⟨fun h ↦ hpq.ne (congrArg Subtype.val h), Or.inl hpq⟩) :=
    fun hpq ↦ case11Sym2Color_compl c₀ cuv c' hpq
  let φ : V → ({u, v}ᶜ : Set V) := fun w ↦
    if w = u then y' else if w = v then x' else if hw : w ∈ ({u, v}ᶜ : Set V) then ⟨w, hw⟩ else x'
  have hφ_prop : ∀ (a' : ({u, v}ᶜ : Set V)) {w : V} (hw : G.Adj a'.1 w),
      ∃ h : H.Adj a' (φ w), f s(a'.1, w) = c'.get a' (φ w) h := by
    intro a' w hw
    obtain ⟨hau, hav⟩ := compl_pair_ne a'.2
    by_cases hwu : w = u
    · have hax : a'.1 = x := (eq_of_adj_pair hnu (hwu ▸ hw).symm).resolve_left hav
      have ha'x : a' = x' := Subtype.ext hax
      have hφw : φ w = y' := by simp [φ, hwu]
      have hH : H.Adj a' (φ w) := by rw [hφw, ha'x]; exact hxy'
      refine ⟨hH, ?_⟩
      have hLHS : f s(a'.1, w) = c₀ := by rw [hax, hwu, Sym2.eq_swap, hf_ux]
      have hRHS : c'.get a' (φ w) hH = c₀ := by
        dsimp only [c₀]
        rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
        exact congrArg c' (Subtype.ext (by dsimp; rw [ha'x, hφw]))
      exact hLHS.trans hRHS.symm
    · by_cases hwv : w = v
      · have hay : a'.1 = y := (eq_of_adj_pair hnv (hwv ▸ hw).symm).resolve_left hau
        have ha'y : a' = y' := Subtype.ext hay
        have hφw : φ w = x' := by simp [φ, hwv, huv_ne.symm]
        have hH : H.Adj a' (φ w) := by rw [hφw, ha'y]; exact hxy'.symm
        refine ⟨hH, ?_⟩
        have hLHS : f s(a'.1, w) = c₀ := by rw [hay, hwv, Sym2.eq_swap, hf_vy]
        have hRHS : c'.get a' (φ w) hH = c₀ := by
          dsimp only [c₀]
          rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
          exact congrArg c' (Subtype.ext (by dsimp; rw [ha'y, hφw, Sym2.eq_swap]))
        exact hLHS.trans hRHS.symm
      · have hwc : w ∈ ({u, v}ᶜ : Set V) := by simp [hwu, hwv]
        have hφw : φ w = ⟨w, hwc⟩ := by simp [φ, hwu, hwv]
        have hH : H.Adj a' (φ w) := by
          rw [hφw]
          exact case1SplitGraph_adj.mpr ⟨fun h ↦ hw.ne (congrArg Subtype.val h), Or.inl hw⟩
        refine ⟨hH, ?_⟩
        rw [hf_compl (p := a') (q := ⟨w, hwc⟩) hw]
        congr 1; exact hφw.symm
  have hφ_inj : ∀ (a' : ({u, v}ᶜ : Set V)) {w₁ w₂ : V},
      G.Adj a'.1 w₁ → G.Adj a'.1 w₂ → φ w₁ = φ w₂ → w₁ = w₂ := by
    intro a' w₁ w₂ hw₁ hw₂ heq
    obtain ⟨hau, hav⟩ := compl_pair_ne a'.2
    by_cases h1u : w₁ = u
    · have hax : a'.1 = x := (eq_of_adj_pair hnu (h1u ▸ hw₁).symm).resolve_left hav
      have hφ1 : φ w₁ = y' := by simp [φ, h1u]
      by_cases h2u : w₂ = u
      · exact h1u.trans h2u.symm
      · by_cases h2v : w₂ = v
        · have hay : a'.1 = y := (eq_of_adj_pair hnv (h2v ▸ hw₂).symm).resolve_left hau
          exact absurd (hax.symm.trans hay) hxy_ne
        · have h2c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [h2u, h2v]
          have hφ2 : φ w₂ = ⟨w₂, h2c⟩ := by simp [φ, h2u, h2v]
          have hw2y : w₂ = y := (congrArg Subtype.val (hφ1.symm.trans (heq.trans hφ2))).symm
          exact absurd (hax ▸ hw2y ▸ hw₂) hnadj
    · by_cases h1v : w₁ = v
      · have hay : a'.1 = y := (eq_of_adj_pair hnv (h1v ▸ hw₁).symm).resolve_left hau
        have hφ1 : φ w₁ = x' := by simp [φ, h1v, huv_ne.symm]
        by_cases h2u : w₂ = u
        · have hax : a'.1 = x := (eq_of_adj_pair hnu (h2u ▸ hw₂).symm).resolve_left hav
          exact absurd (hax.symm.trans hay) hxy_ne
        · by_cases h2v : w₂ = v
          · exact h1v.trans h2v.symm
          · have h2c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [h2u, h2v]
            have hφ2 : φ w₂ = ⟨w₂, h2c⟩ := by simp [φ, h2u, h2v]
            have hw2x : w₂ = x := (congrArg Subtype.val (hφ1.symm.trans (heq.trans hφ2))).symm
            exact absurd (hay ▸ hw2x ▸ hw₂.symm) hnadj
      · have h1c : w₁ ∈ ({u, v}ᶜ : Set V) := by simp [h1u, h1v]
        have hφ1 : φ w₁ = ⟨w₁, h1c⟩ := by simp [φ, h1u, h1v]
        by_cases h2u : w₂ = u
        · have hax : a'.1 = x := (eq_of_adj_pair hnu (h2u ▸ hw₂).symm).resolve_left hav
          have hφ2 : φ w₂ = y' := by simp [φ, h2u]
          have hw1y : w₁ = y := congrArg Subtype.val (hφ1.symm.trans (heq.trans hφ2))
          exact absurd (hax ▸ hw1y ▸ hw₁) hnadj
        · by_cases h2v : w₂ = v
          · have hay : a'.1 = y := (eq_of_adj_pair hnv (h2v ▸ hw₂).symm).resolve_left hau
            have hφ2 : φ w₂ = x' := by simp [φ, h2v, huv_ne.symm]
            have hw1x : w₁ = x := congrArg Subtype.val (hφ1.symm.trans (heq.trans hφ2))
            exact absurd (hay ▸ hw1x ▸ hw₁.symm) hnadj
          · have h2c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [h2u, h2v]
            have hφ2 : φ w₂ = ⟨w₂, h2c⟩ := by simp [φ, h2u, h2v]
            exact congrArg Subtype.val (hφ1.symm.trans (heq.trans hφ2))
  refine ⟨EdgeLabeling.ofSym2 G f, IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_⟩
  · intro z w₁ w₂ h₁ h₂ heq
    by_cases hzu : z = u
    · rw [hzu] at h₁ h₂ heq
      rcases eq_of_adj_pair hnu h₁ with hw1 | hw1 <;>
        rcases eq_of_adj_pair hnu h₂ with hw2 | hw2
      · exact hw1.trans hw2.symm
      · rw [hw1, hw2, hf_uv, hf_ux] at heq; exact absurd heq hcuv_ne
      · rw [hw1, hw2, hf_ux, hf_uv] at heq; exact absurd heq.symm hcuv_ne
      · exact hw1.trans hw2.symm
    · by_cases hzv : z = v
      · rw [hzv] at h₁ h₂ heq
        have hf_vu : f s(v, u) = cuv := by rw [Sym2.eq_swap]; exact hf_uv
        rcases eq_of_adj_pair hnv h₁ with hw1 | hw1 <;>
          rcases eq_of_adj_pair hnv h₂ with hw2 | hw2
        · exact hw1.trans hw2.symm
        · rw [hw1, hw2, hf_vu, hf_vy] at heq; exact absurd heq hcuv_ne
        · rw [hw1, hw2, hf_vy, hf_vu] at heq; exact absurd heq.symm hcuv_ne
        · exact hw1.trans hw2.symm
      · have hzc : z ∈ ({u, v}ᶜ : Set V) := by simp [hzu, hzv]
        let z' : ({u, v}ᶜ : Set V) := ⟨z, hzc⟩
        obtain ⟨hH₁, hf₁⟩ := hφ_prop z' h₁
        obtain ⟨hH₂, hf₂⟩ := hφ_prop z' h₂
        have hc'_eq : c'.get z' (φ w₁) hH₁ = c'.get z' (φ w₂) hH₂ :=
          hf₁.symm.trans (heq.trans hf₂)
        have hφ_eq :=
          isProperEdgeColoring_iff_forall_adj.mp hc'.1 z' (φ w₁) (φ w₂) hH₁ hH₂ hc'_eq
        exact hφ_inj z' h₁ h₂ hφ_eq
  · intro a b hab
    by_cases hau : a = u
    · rw [hau] at hab ⊢
      rcases eq_of_adj_pair hnu hab with rfl | rfl
      · rwa [hf_uv]
      · rwa [hf_ux]
    · by_cases hav : a = v
      · rw [hav] at hab ⊢
        rcases eq_of_adj_pair hnv hab with rfl | rfl
        · rwa [Sym2.eq_swap, hf_uv]
        · rwa [hf_vy]
      · have hac : a ∈ ({u, v}ᶜ : Set V) := by simp [hau, hav]
        obtain ⟨hH, hf⟩ := hφ_prop ⟨a, hac⟩ hab
        rw [hf]
        exact hc'.get_mem_Icc hH
  · intro k hk
    by_cases hkc : k = c₀
    · subst hkc; exact ⟨u, x, hux, hf_ux⟩
    · obtain ⟨p, q, hpq, hc'_eq⟩ := hc'.exists_get_eq_of_mem_Icc hk
      rcases (case1SplitGraph_adj.mp hpq).2 with hadj | ⟨hpx, hqy⟩ | ⟨hpy, hqx⟩
      · exact ⟨p.1, q.1, hadj, (hf_compl hadj).trans hc'_eq⟩
      · have hp' : p = x' := Subtype.ext hpx
        have hq' : q = y' := Subtype.ext hqy
        exfalso; apply hkc; rw [← hc'_eq]; subst hp' hq'; rfl
      · have hp' : p = y' := Subtype.ext hpy
        have hq' : q = x' := Subtype.ext hqx
        exfalso; apply hkc; rw [← hc'_eq]; subst hp' hq'; exact EdgeLabeling.get_comm _ _ _
  · intro z
    by_cases hzu : z = u
    · rw [hzu]
      have hset : {k : ℕ | ∃ w : V, G.Adj u w ∧ f s(u, w) = k} = {cuv, c₀} := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, ?_⟩
        · rcases eq_of_adj_pair hnu hw with rfl | rfl
          · left; rw [← hfw, hf_uv]
          · right; rw [← hfw, hf_ux]
        · rintro (rfl | rfl)
          · exact ⟨v, huv, hf_uv⟩
          · exact ⟨x, hux, hf_ux⟩
      rw [hset]
      exact ordConnected_pair_of_adj (by dsimp [cuv]; split_ifs <;> omega)
    · by_cases hzv : z = v
      · rw [hzv]
        have hset : {k : ℕ | ∃ w : V, G.Adj v w ∧ f s(v, w) = k} = {cuv, c₀} := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, ?_⟩
          · rcases eq_of_adj_pair hnv hw with rfl | rfl
            · left; rw [← hfw, Sym2.eq_swap, hf_uv]
            · right; rw [← hfw, hf_vy]
          · rintro (rfl | rfl)
            · exact ⟨u, huv.symm, by rw [Sym2.eq_swap, hf_uv]⟩
            · exact ⟨y, hvy, hf_vy⟩
        rw [hset]
        exact ordConnected_pair_of_adj (by dsimp [cuv]; split_ifs <;> omega)
      · have hzc : z ∈ ({u, v}ᶜ : Set V) := by simp [hzu, hzv]
        let z' : ({u, v}ᶜ : Set V) := ⟨z, hzc⟩
        have hset : {k : ℕ | ∃ w : V, G.Adj z w ∧ f s(z, w) = k} = c'.incidentColorSet z' := by
          ext k; simp only [Set.mem_ofPred_eq, EdgeLabeling.mem_incidentColorSet_iff]
          refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, fun ⟨b', hb', hc'_eq⟩ ↦ ?_⟩
          · obtain ⟨hH, hf⟩ := hφ_prop z' hw
            exact ⟨φ w, hH, hf.symm.trans hfw⟩
          · rcases (case1SplitGraph_adj.mp hb').2 with hadj | ⟨hzx, hby⟩ | ⟨hzy, hbx⟩
            · exact ⟨b'.1, hadj, (hf_compl hadj).trans hc'_eq⟩
            · have hz' : z' = x' := Subtype.ext hzx
              have hb'' : b' = y' := Subtype.ext hby
              have hc0k : c₀ = k := by
                dsimp only [c₀]
                rw [← hc'_eq, EdgeLabeling.get_eq, EdgeLabeling.get_eq]
                exact congrArg c' (Subtype.ext (by dsimp; rw [hz', hb'']))
              have hzu_adj : G.Adj z u := by
                change G.Adj z'.1 u
                rw [hzx]; exact hux.symm
              exact ⟨u, hzu_adj, by change f s(z'.1, u) = k; rw [hzx, Sym2.eq_swap, hf_ux, hc0k]⟩
            · have hz' : z' = y' := Subtype.ext hzy
              have hb'' : b' = x' := Subtype.ext hbx
              have hc0k : c₀ = k := by
                dsimp only [c₀]
                rw [← hc'_eq, EdgeLabeling.get_eq, EdgeLabeling.get_eq]
                exact congrArg c' (Subtype.ext (by dsimp; rw [hz', hb'', Sym2.eq_swap]))
              have hzv_adj : G.Adj z v := by
                change G.Adj z'.1 v
                rw [hzy]; exact hvy.symm
              exact ⟨v, hzv_adj, by change f s(z'.1, v) = k; rw [hzy, Sym2.eq_swap, hf_vy, hc0k]⟩
        rw [hset]
        exact hc'.2.2 z'

end Case11Coloring

/-! ### 5. Case 1.2a Odd Cycle Coloring -/

section Case12OddCycleColoring

private def case12OddRaw {V : Type*} [DecidableEq V] {u v : V} {k : ℕ}
    (x y : V) (φ : ({u, v}ᶜ : Set V) → Fin (2 * k + 1)) (a b : V) : ℕ :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 3
  else if (a = u ∧ b = x) ∨ (a = x ∧ b = u) then 2
  else if (a = v ∧ b = y) ∨ (a = y ∧ b = v) then 4
  else if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 3
  else if ha : a ∈ ({u, v}ᶜ : Set V) then
    if hb : b ∈ ({u, v}ᶜ : Set V) then
      min (φ ⟨a, ha⟩).val (φ ⟨b, hb⟩).val % 2 + 1
    else 0
  else 0

private lemma case12OddRaw_symm {V : Type*} [DecidableEq V] {u v : V} {k : ℕ}
    (x y : V) (φ : ({u, v}ᶜ : Set V) → Fin (2 * k + 1)) (a b : V) :
    case12OddRaw x y φ a b = case12OddRaw x y φ b a := by
  dsimp only [case12OddRaw]
  conv_lhs => simp only [pairEq_comm u v a b, pairEq_comm u x a b,
    pairEq_comm v y a b, pairEq_comm x y a b]
  split_ifs <;> try rfl
  rw [Nat.min_comm]

private def case12OddSym2Color {V : Type*} [DecidableEq V] {u v : V} {k : ℕ}
    (x y : V) (φ : ({u, v}ᶜ : Set V) → Fin (2 * k + 1)) : Sym2 V → ℕ :=
  Sym2.lift ⟨case12OddRaw x y φ, case12OddRaw_symm x y φ⟩

private lemma case12OddSym2Color_apply {V : Type*} [DecidableEq V] {u v : V} {k : ℕ}
    (x y : V) (φ : ({u, v}ᶜ : Set V) → Fin (2 * k + 1)) (a b : V) :
    case12OddSym2Color x y φ s(a, b) = case12OddRaw x y φ a b :=
  rfl

private lemma case12OddSym2Color_compl {V : Type*} [DecidableEq V] {u v : V} {k : ℕ}
    {x y : V} (φ : ({u, v}ᶜ : Set V) → Fin (2 * k + 1))
    {p q : ({u, v}ᶜ : Set V)} (hne : ¬ ((p.1 = x ∧ q.1 = y) ∨ (p.1 = y ∧ q.1 = x))) :
    case12OddSym2Color x y φ s(p.1, q.1) = min (φ p).val (φ q).val % 2 + 1 := by
  obtain ⟨hpu, hpv⟩ := compl_pair_ne p.2
  obtain ⟨hqu, hqv⟩ := compl_pair_ne q.2
  rw [case12OddSym2Color_apply]
  dsimp only [case12OddRaw]
  simp [hpu, hpv, hqu, hqv, hne, p.2, q.2]

private lemma case12_odd_cycle_step {k : ℕ} (hk : 1 ≤ k) {i j : Fin (2 * k + 1)}
    (hadj : (cycleGraph (2 * k + 1)).Adj i j)
    (hne : ¬ ((i = 0 ∧ j = ⟨2 * k, by omega⟩) ∨ (i = ⟨2 * k, by omega⟩ ∧ j = 0))) :
    (j = i - 1 ∧ 1 ≤ i.val ∧ min i.val j.val = i.val - 1) ∨
      (j = i + 1 ∧ i.val < 2 * k ∧ min i.val j.val = i.val) := by
  have h1val : (1 : Fin (2 * k + 1)).val = 1 := fin_one_val_odd hk
  rw [cycleGraph_adj'] at hadj
  rcases hadj with hsub | hsub
  · left
    have heq1 : i - j = 1 := Fin.ext (hsub.trans h1val.symm)
    have hjeq : j = i - 1 := by rw [← heq1]; simp
    have hi_pos : 1 ≤ i.val := by
      by_contra h0
      have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      apply hne; left; refine ⟨hi0, ?_⟩
      rw [hjeq, hi0, zero_sub]
      exact Fin.ext (fin_neg_one_val_odd hk)
    have hle1 : (1 : Fin (2 * k + 1)) ≤ i := by rw [Fin.le_def, h1val]; exact hi_pos
    have hjval : j.val = i.val - 1 := by rw [hjeq, Fin.sub_val_of_le hle1, h1val]
    exact ⟨hjeq, hi_pos, by rw [hjval]; exact Nat.min_eq_right (by omega)⟩
  · right
    have heq1 : j - i = 1 := Fin.ext (hsub.trans h1val.symm)
    have hjeq : j = i + 1 := by rw [← heq1]; simp
    have hi_lt : i.val < 2 * k := by
      by_contra hge
      have hi2k : i.val = 2 * k := by have := i.isLt; omega
      apply hne; right; refine ⟨Fin.ext hi2k, ?_⟩
      rw [hjeq]
      ext
      rw [Fin.val_add, hi2k, h1val, Nat.mod_self]
      rfl
    have hjval : j.val = i.val + 1 := by
      rw [hjeq, Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hjeq, hi_lt, by rw [hjval]; exact Nat.min_eq_left (by omega)⟩

/-- **Case 1.2a odd-cycle coloring**: if `G.induce ({u, v}ᶜ)` is an odd cycle, then `G` admits a
normalized interval `4`-coloring. -/
theorem case12_oddCycle_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v x y : V} (huv : G.Adj u v)
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy : G.Adj x y)
    (hodd : IsOddCycle (G.induce ({u, v}ᶜ : Set V))) :
    ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring 4 c := by
  let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
  let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
  obtain ⟨k, hk, ⟨e⟩⟩ := hodd
  obtain ⟨φ, hφx, hφy⟩ := iso_cycleGraph_odd_align hk e
    (show (G.induce ({u, v}ᶜ : Set V)).Adj x' y' from hxy)
  have huv_ne : u ≠ v := huv.ne
  have hxy_ne : x ≠ y := hxy.ne
  have hux : G.Adj u x := adj_of_mem_neighborFinset_pair hnu
  have hvy : G.Adj v y := adj_of_mem_neighborFinset_pair hnv
  let f : Sym2 V → ℕ := case12OddSym2Color x y φ
  have hf_uv : f s(u, v) = 3 := by simp [f, case12OddSym2Color_apply, case12OddRaw]
  have hf_ux : f s(u, x) = 2 := by
    simp [f, case12OddSym2Color_apply, case12OddRaw, huv_ne, hxv]
  have hf_vy : f s(v, y) = 4 := by
    simp [f, case12OddSym2Color_apply, case12OddRaw, huv_ne.symm, hyu]
  have hf_xy : f s(x, y) = 3 := by
    simp [f, case12OddSym2Color_apply, case12OddRaw, hxu, hxv, hyu, hyv]
  have hf_compl : ∀ {p q : ({u, v}ᶜ : Set V)},
      ¬ ((p.1 = x ∧ q.1 = y) ∨ (p.1 = y ∧ q.1 = x)) →
      f s(p.1, q.1) = min (φ p).val (φ q).val % 2 + 1 :=
    fun hne ↦ case12OddSym2Color_compl φ hne
  have h1val : (1 : Fin (2 * k + 1)).val = 1 := fin_one_val_odd hk
  let p₁ : ({u, v}ᶜ : Set V) := φ.symm ⟨1, by omega⟩
  let p₂ : ({u, v}ᶜ : Set V) := φ.symm ⟨2 * k - 1, by omega⟩
  have hp₁_adj : G.Adj x p₁.1 := by
    change (G.induce ({u, v}ᶜ : Set V)).Adj x' p₁
    rw [← φ.map_adj_iff, hφx, φ.apply_symm_apply, cycleGraph_adj']
    right; simp
  have hp₂_adj : G.Adj y p₂.1 := by
    change (G.induce ({u, v}ᶜ : Set V)).Adj y' p₂
    rw [← φ.map_adj_iff, hφy, φ.apply_symm_apply, cycleGraph_adj']
    left
    have hle : (⟨2 * k - 1, by omega⟩ : Fin (2 * k + 1)) ≤ ⟨2 * k, by omega⟩ := by
      rw [Fin.le_def]; simp
    rw [Fin.sub_val_of_le hle]; simp; omega
  have hp₁_col : f s(x, p₁.1) = 1 := by
    have hne : ¬ ((x = x ∧ p₁.1 = y) ∨ (x = y ∧ p₁.1 = x)) := by
      rintro (⟨_, hb⟩ | ⟨ha, _⟩)
      · have hval := congrArg Fin.val ((φ.symm_apply_eq.mp (Subtype.ext hb)).trans hφy)
        simp at hval; omega
      · exact hxy_ne ha
    rw [hf_compl (p := x') (q := p₁) hne, hφx, φ.apply_symm_apply]
    simp
  have hp₂_col : f s(y, p₂.1) = 2 := by
    have hne : ¬ ((y = x ∧ p₂.1 = y) ∨ (y = y ∧ p₂.1 = x)) := by
      rintro (⟨ha, _⟩ | ⟨_, hb⟩)
      · exact hxy_ne ha.symm
      · have hval := congrArg Fin.val ((φ.symm_apply_eq.mp (Subtype.ext hb)).trans hφx)
        simp at hval; omega
    rw [hf_compl (p := y') (q := p₂) hne, hφy, φ.apply_symm_apply]
    have hmin : min (2 * k) (2 * k - 1) = 2 * k - 1 := Nat.min_eq_right (Nat.sub_le _ _)
    change min (2 * k) (2 * k - 1) % 2 + 1 = 2
    rw [hmin]
    omega
  have h_all : ∀ {a b : ({u, v}ᶜ : Set V)} (hab : G.Adj a.1 b.1),
      (a = x' ∧ b = y' ∧ f s(a.1, b.1) = 3) ∨
      (a = y' ∧ b = x' ∧ f s(a.1, b.1) = 3) ∨
      (φ b = φ a - 1 ∧ 1 ≤ (φ a).val ∧ f s(a.1, b.1) = ((φ a).val - 1) % 2 + 1) ∨
      (φ b = φ a + 1 ∧ (φ a).val < 2 * k ∧ f s(a.1, b.1) = (φ a).val % 2 + 1) := by
    intro a b hab
    by_cases hxy1 : a = x' ∧ b = y'
    · left; refine ⟨hxy1.1, hxy1.2, ?_⟩
      rw [show a.1 = x from congrArg Subtype.val hxy1.1,
        show b.1 = y from congrArg Subtype.val hxy1.2, hf_xy]
    · by_cases hxy2 : a = y' ∧ b = x'
      · right; left; refine ⟨hxy2.1, hxy2.2, ?_⟩
        rw [show a.1 = y from congrArg Subtype.val hxy2.1,
          show b.1 = x from congrArg Subtype.val hxy2.2, Sym2.eq_swap, hf_xy]
      · have hne : ¬ ((a.1 = x ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = x)) := by
          rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · exact hxy1 ⟨Subtype.ext ha, Subtype.ext hb⟩
          · exact hxy2 ⟨Subtype.ext ha, Subtype.ext hb⟩
        have hadj_cyc := φ.map_adj_iff.mpr (show (G.induce ({u, v}ᶜ : Set V)).Adj a b from hab)
        have hne_φ : ¬ ((φ a = 0 ∧ φ b = ⟨2 * k, by omega⟩) ∨
            (φ a = ⟨2 * k, by omega⟩ ∧ φ b = 0)) := by
          rintro (⟨ha0, hb2k⟩ | ⟨ha2k, hb0⟩)
          · exact hxy1 ⟨φ.injective (ha0.trans hφx.symm), φ.injective (hb2k.trans hφy.symm)⟩
          · exact hxy2 ⟨φ.injective (ha2k.trans hφy.symm), φ.injective (hb0.trans hφx.symm)⟩
        have hfval : f s(a.1, b.1) = min (φ a).val (φ b).val % 2 + 1 := hf_compl hne
        rcases case12_odd_cycle_step hk hadj_cyc hne_φ with
          ⟨hb, hpos, hmin⟩ | ⟨hb, hlt, hmin⟩
        · right; right; left; exact ⟨hb, hpos, by rw [hfval, hmin]⟩
        · right; right; right; exact ⟨hb, hlt, by rw [hfval, hmin]⟩
  have hx_nbr : ∀ {w : V}, G.Adj x w →
      (w = u ∧ f s(x, w) = 2) ∨ (w = y ∧ f s(x, w) = 3) ∨ (w = p₁.1 ∧ f s(x, w) = 1) := by
    intro w hw
    by_cases hwu : w = u
    · left; exact ⟨hwu, by rw [hwu, Sym2.eq_swap, hf_ux]⟩
    · by_cases hwv : w = v
      · exfalso; exact not_adj_of_ne_pair hnv hxu hxy_ne (hwv ▸ hw)
      · have hwc : w ∈ ({u, v}ᶜ : Set V) := by simp [hwu, hwv]
        rcases h_all (a := x') (b := ⟨w, hwc⟩) hw with
          ⟨_, hb, hf⟩ | ⟨hxy', _, _⟩ | ⟨_, hpos, _⟩ | ⟨hb, _, hf⟩
        · right; left; exact ⟨congrArg Subtype.val hb, hf⟩
        · have hval := congrArg Fin.val (hφx.symm.trans ((congrArg φ hxy').trans hφy))
          simp at hval; omega
        · rw [hφx, Fin.val_zero] at hpos; omega
        · right; right
          rw [hφx, zero_add] at hb
          have hbw : (⟨w, hwc⟩ : ({u, v}ᶜ : Set V)) = p₁ :=
            φ.eq_symm_apply.mpr (hb.trans (Fin.ext h1val))
          refine ⟨congrArg Subtype.val hbw, ?_⟩
          rw [hφx, Fin.val_zero] at hf; exact hf
  have hy_nbr : ∀ {w : V}, G.Adj y w →
      (w = v ∧ f s(y, w) = 4) ∨ (w = x ∧ f s(y, w) = 3) ∨ (w = p₂.1 ∧ f s(y, w) = 2) := by
    intro w hw
    by_cases hwu : w = u
    · exfalso; exact not_adj_of_ne_pair hnu hyv hxy_ne.symm (hwu ▸ hw)
    · by_cases hwv : w = v
      · left; exact ⟨hwv, by rw [hwv, Sym2.eq_swap, hf_vy]⟩
      · have hwc : w ∈ ({u, v}ᶜ : Set V) := by simp [hwu, hwv]
        rcases h_all (a := y') (b := ⟨w, hwc⟩) hw with
          ⟨hyx', _, _⟩ | ⟨_, hb, hf⟩ | ⟨hb, _, hf⟩ | ⟨_, hlt⟩
        · have hval := congrArg Fin.val (hφy.symm.trans ((congrArg φ hyx').trans hφx))
          simp at hval; omega
        · right; left; exact ⟨congrArg Subtype.val hb, hf⟩
        · right; right
          rw [hφy] at hb
          have hle : (1 : Fin (2 * k + 1)) ≤ ⟨2 * k, by omega⟩ := by
            rw [Fin.le_def, h1val]; simp; omega
          have hsub : (⟨2 * k, by omega⟩ - (1 : Fin (2 * k + 1))) = ⟨2 * k - 1, by omega⟩ := by
            ext; rw [Fin.sub_val_of_le hle, h1val]
          have hbw : (⟨w, hwc⟩ : ({u, v}ᶜ : Set V)) = p₂ :=
            φ.eq_symm_apply.mpr (hb.trans hsub)
          refine ⟨congrArg Subtype.val hbw, ?_⟩
          rw [hφy] at hf
          change f s(y, w) = (2 * k - 1) % 2 + 1 at hf
          omega
        · rw [hφy] at hlt; change 2 * k < 2 * k ∧ _ at hlt; omega
  have hz_nbr : ∀ (z' : ({u, v}ᶜ : Set V)), z' ≠ x' → z' ≠ y' →
      ∃ (q₁ q₂ : V) (_ : G.Adj z'.1 q₁) (_ : G.Adj z'.1 q₂),
        1 ≤ (φ z').val ∧
        f s(z'.1, q₁) = ((φ z').val - 1) % 2 + 1 ∧ f s(z'.1, q₂) = (φ z').val % 2 + 1 ∧
        ∀ {w : V}, G.Adj z'.1 w →
          (w = q₁ ∧ f s(z'.1, w) = ((φ z').val - 1) % 2 + 1) ∨
          (w = q₂ ∧ f s(z'.1, w) = (φ z').val % 2 + 1) := by
    intro z' hzx hzy
    have hzu_nadj : ¬ G.Adj z'.1 u :=
      not_adj_of_ne_pair hnu (compl_pair_ne z'.2).2 fun h ↦ hzx (Subtype.ext h)
    have hzv_nadj : ¬ G.Adj z'.1 v :=
      not_adj_of_ne_pair hnv (compl_pair_ne z'.2).1 fun h ↦ hzy (Subtype.ext h)
    have hne0 : (φ z').val ≠ 0 := fun h ↦
      hzx (φ.injective ((Fin.ext (h.trans (Fin.val_zero _).symm)).trans hφx.symm))
    have hpos : 1 ≤ (φ z').val := Nat.pos_of_ne_zero hne0
    have hne2k : (φ z').val ≠ 2 * k := fun h ↦
      hzy (φ.injective ((Fin.ext h).trans hφy.symm))
    have hlt : (φ z').val < 2 * k := lt_of_le_of_ne (by have := (φ z').isLt; omega) hne2k
    let q₁ : ({u, v}ᶜ : Set V) := φ.symm (φ z' - 1)
    let q₂ : ({u, v}ᶜ : Set V) := φ.symm (φ z' + 1)
    have hq₁ : G.Adj z'.1 q₁.1 := by
      change (G.induce ({u, v}ᶜ : Set V)).Adj z' q₁
      rw [← φ.map_adj_iff, φ.apply_symm_apply, cycleGraph_adj']
      left; rw [sub_sub_cancel, h1val]
    have hq₂ : G.Adj z'.1 q₂.1 := by
      change (G.induce ({u, v}ᶜ : Set V)).Adj z' q₂
      rw [← φ.map_adj_iff, φ.apply_symm_apply, cycleGraph_adj']
      right; rw [add_sub_cancel_left, h1val]
    have hne1 : ¬ ((z'.1 = x ∧ q₁.1 = y) ∨ (z'.1 = y ∧ q₁.1 = x)) := by
      rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> [exact hzx (Subtype.ext ha); exact hzy (Subtype.ext ha)]
    have hne2 : ¬ ((z'.1 = x ∧ q₂.1 = y) ∨ (z'.1 = y ∧ q₂.1 = x)) := by
      rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> [exact hzx (Subtype.ext ha); exact hzy (Subtype.ext ha)]
    have hf1 : f s(z'.1, q₁.1) = ((φ z').val - 1) % 2 + 1 := by
      rw [hf_compl hne1, φ.apply_symm_apply]
      have hle : (1 : Fin (2 * k + 1)) ≤ φ z' := by rw [Fin.le_def, h1val]; exact hpos
      rw [Fin.sub_val_of_le hle, h1val, Nat.min_eq_right (by omega)]
    have hf2 : f s(z'.1, q₂.1) = (φ z').val % 2 + 1 := by
      rw [hf_compl hne2, φ.apply_symm_apply]
      have hadd : (φ z' + 1).val = (φ z').val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      rw [hadd, Nat.min_eq_left (by omega)]
    refine ⟨q₁.1, q₂.1, hq₁, hq₂, hpos, hf1, hf2, fun {w} hw ↦ ?_⟩
    have hwu : w ≠ u := fun h ↦ hzu_nadj (h ▸ hw)
    have hwv : w ≠ v := fun h ↦ hzv_nadj (h ▸ hw)
    have hwc : w ∈ ({u, v}ᶜ : Set V) := by simp [hwu, hwv]
    rcases h_all (a := z') (b := ⟨w, hwc⟩) hw with
      ⟨hzx', _, _⟩ | ⟨hzy', _, _⟩ | ⟨hb, _, hf⟩ | ⟨hb, _, hf⟩
    · exact absurd hzx' hzx
    · exact absurd hzy' hzy
    · left; exact ⟨congrArg Subtype.val (φ.eq_symm_apply.mpr hb), hf⟩
    · right; exact ⟨congrArg Subtype.val (φ.eq_symm_apply.mpr hb), hf⟩
  refine ⟨EdgeLabeling.ofSym2 G f, IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_⟩
  · intro z w₁ w₂ h₁ h₂ heq
    by_cases hzu : z = u
    · rw [hzu] at h₁ h₂ heq
      rcases eq_of_adj_pair hnu h₁ with hw1 | hw1 <;>
        rcases eq_of_adj_pair hnu h₂ with hw2 | hw2
      · exact hw1.trans hw2.symm
      · rw [hw1, hw2, hf_uv, hf_ux] at heq; omega
      · rw [hw1, hw2, hf_ux, hf_uv] at heq; omega
      · exact hw1.trans hw2.symm
    · by_cases hzv : z = v
      · rw [hzv] at h₁ h₂ heq
        have hf_vu : f s(v, u) = 3 := by rw [Sym2.eq_swap]; exact hf_uv
        rcases eq_of_adj_pair hnv h₁ with hw1 | hw1 <;>
          rcases eq_of_adj_pair hnv h₂ with hw2 | hw2
        · exact hw1.trans hw2.symm
        · rw [hw1, hw2, hf_vu, hf_vy] at heq; omega
        · rw [hw1, hw2, hf_vy, hf_vu] at heq; omega
        · exact hw1.trans hw2.symm
      · have hzc : z ∈ ({u, v}ᶜ : Set V) := by simp [hzu, hzv]
        let z' : ({u, v}ᶜ : Set V) := ⟨z, hzc⟩
        by_cases hzx : z' = x'
        · have hzx' : z = x := congrArg Subtype.val hzx
          rw [hzx'] at h₁ h₂ heq
          rcases hx_nbr h₁ with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
            rcases hx_nbr h₂ with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ <;>
            first | rfl | omega
        · by_cases hzy : z' = y'
          · have hzy' : z = y := congrArg Subtype.val hzy
            rw [hzy'] at h₁ h₂ heq
            rcases hy_nbr h₁ with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
              rcases hy_nbr h₂ with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ <;>
              first | rfl | omega
          · obtain ⟨q₁, q₂, _, _, hpos, _, _, hnbr⟩ := hz_nbr z' hzx hzy
            change G.Adj z'.1 w₁ at h₁
            change G.Adj z'.1 w₂ at h₂
            change f s(z'.1, w₁) = f s(z'.1, w₂) at heq
            rcases hnbr h₁ with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
              rcases hnbr h₂ with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩
            · rfl
            · exfalso; rw [hf1, hf2] at heq; omega
            · exfalso; rw [hf1, hf2] at heq; omega
            · rfl
  · intro a b hab
    by_cases hau : a = u
    · rw [hau] at hab ⊢
      rcases eq_of_adj_pair hnu hab with rfl | rfl
      · rw [hf_uv, Set.mem_Icc]; omega
      · rw [hf_ux, Set.mem_Icc]; omega
    · by_cases hav : a = v
      · rw [hav] at hab ⊢
        rcases eq_of_adj_pair hnv hab with rfl | rfl
        · rw [Sym2.eq_swap, hf_uv, Set.mem_Icc]; omega
        · rw [hf_vy, Set.mem_Icc]; omega
      · have hac : a ∈ ({u, v}ᶜ : Set V) := by simp [hau, hav]
        by_cases hbu : b = u
        · have hax : a = x := (eq_of_adj_pair hnu (hbu ▸ hab).symm).resolve_left hav
          rw [hax, hbu, Sym2.eq_swap, hf_ux, Set.mem_Icc]; omega
        · by_cases hbv : b = v
          · have hay : a = y := (eq_of_adj_pair hnv (hbv ▸ hab).symm).resolve_left hau
            rw [hay, hbv, Sym2.eq_swap, hf_vy, Set.mem_Icc]; omega
          · have hbc : b ∈ ({u, v}ᶜ : Set V) := by simp [hbu, hbv]
            rcases h_all (a := ⟨a, hac⟩) (b := ⟨b, hbc⟩) hab with
              ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ <;>
              rw [hf, Set.mem_Icc] <;> omega
  · intro c hc
    rw [Set.mem_Icc] at hc
    rcases (show c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨x, p₁.1, hp₁_adj, hp₁_col⟩
    · exact ⟨u, x, hux, hf_ux⟩
    · exact ⟨u, v, huv, hf_uv⟩
    · exact ⟨v, y, hvy, hf_vy⟩
  · intro z
    by_cases hzu : z = u
    · rw [hzu]
      have hset : {c : ℕ | ∃ w : V, G.Adj u w ∧ f s(u, w) = c} = {2, 3} := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨w, hw, hfc⟩ ↦ ?_, ?_⟩
        · rcases eq_of_adj_pair hnu hw with rfl | rfl
          · right; rw [← hfc, hf_uv]
          · left; rw [← hfc, hf_ux]
        · rintro (rfl | rfl) <;> [exact ⟨x, hux, hf_ux⟩; exact ⟨v, huv, hf_uv⟩]
      rw [hset]; exact ordConnected_pair_of_adj (by omega)
    · by_cases hzv : z = v
      · rw [hzv]
        have hset : {c : ℕ | ∃ w : V, G.Adj v w ∧ f s(v, w) = c} = {3, 4} := by
          ext c; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨w, hw, hfc⟩ ↦ ?_, ?_⟩
          · rcases eq_of_adj_pair hnv hw with rfl | rfl
            · left; rw [← hfc, Sym2.eq_swap, hf_uv]
            · right; rw [← hfc, hf_vy]
          · rintro (rfl | rfl)
            · exact ⟨u, huv.symm, by rw [Sym2.eq_swap, hf_uv]⟩
            · exact ⟨y, hvy, hf_vy⟩
        rw [hset]; exact ordConnected_pair_of_adj (by omega)
      · have hzc : z ∈ ({u, v}ᶜ : Set V) := by simp [hzu, hzv]
        let z' : ({u, v}ᶜ : Set V) := ⟨z, hzc⟩
        by_cases hzx : z' = x'
        · have hzx' : z = x := congrArg Subtype.val hzx
          rw [hzx']
          have hset : {c : ℕ | ∃ w : V, G.Adj x w ∧ f s(x, w) = c} = {1, 2, 3} := by
            ext c; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨w, hw, hfc⟩ ↦ ?_, ?_⟩
            · rcases hx_nbr hw with ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩ <;> omega
            · rintro (rfl | rfl | rfl)
              · exact ⟨p₁.1, hp₁_adj, hp₁_col⟩
              · exact ⟨u, hux.symm, by rw [Sym2.eq_swap, hf_ux]⟩
              · exact ⟨y, hxy, hf_xy⟩
          rw [hset]; exact ordConnected_triple_of_succ 1
        · by_cases hzy : z' = y'
          · have hzy' : z = y := congrArg Subtype.val hzy
            rw [hzy']
            have hset : {c : ℕ | ∃ w : V, G.Adj y w ∧ f s(y, w) = c} = {2, 3, 4} := by
              ext c; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
              refine ⟨fun ⟨w, hw, hfc⟩ ↦ ?_, ?_⟩
              · rcases hy_nbr hw with ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨_, hf⟩ <;> omega
              · rintro (rfl | rfl | rfl)
                · exact ⟨p₂.1, hp₂_adj, hp₂_col⟩
                · exact ⟨x, hxy.symm, by rw [Sym2.eq_swap, hf_xy]⟩
                · exact ⟨v, hvy.symm, by rw [Sym2.eq_swap, hf_vy]⟩
            rw [hset]; exact ordConnected_triple_of_succ 2
          · obtain ⟨q₁, q₂, hq₁, hq₂, hpos, hf1, hf2, hnbr⟩ := hz_nbr z' hzx hzy
            have hset : {c : ℕ | ∃ w : V, G.Adj z w ∧ f s(z, w) = c} = {1, 2} := by
              ext c; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
              refine ⟨fun ⟨w, hw, hfc⟩ ↦ ?_, ?_⟩
              · change G.Adj z'.1 w at hw
                change f s(z'.1, w) = c at hfc
                rcases hnbr hw with ⟨_, hf⟩ | ⟨_, hf⟩ <;> omega
              · rintro (rfl | rfl)
                · rcases Nat.mod_two_eq_zero_or_one (φ z').val with hm | hm
                  · exact ⟨q₂, hq₂, by change f s(z'.1, q₂) = 1; rw [hf2, hm]⟩
                  · exact ⟨q₁, hq₁, by change f s(z'.1, q₁) = 1; rw [hf1]; omega⟩
                · rcases Nat.mod_two_eq_zero_or_one (φ z').val with hm | hm
                  · exact ⟨q₁, hq₁, by change f s(z'.1, q₁) = 2; rw [hf1]; omega⟩
                  · exact ⟨q₂, hq₂, by change f s(z'.1, q₂) = 2; rw [hf2, hm]⟩
            rw [hset]; exact ordConnected_pair_of_adj (by omega)

end Case12OddCycleColoring

/-! ### 6. Case 1.2b Extension -/

section Case12Extension

private noncomputable def case12ExtRaw {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c_ux c_uv c_vy : ℕ)
    (c' : (G.induce ({u, v}ᶜ : Set V)).EdgeLabeling ℕ) (a b : V) : ℕ :=
  if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then c_uv
  else if (a = u ∧ b = x) ∨ (a = x ∧ b = u) then c_ux
  else if (a = v ∧ b = y) ∨ (a = y ∧ b = v) then c_vy
  else if ha : a ∈ ({u, v}ᶜ : Set V) then
    if hb : b ∈ ({u, v}ᶜ : Set V) then
      if hadj : G.Adj a b then
        c'.get ⟨a, ha⟩ ⟨b, hb⟩
          (show (G.induce ({u, v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hadj)
      else 0
    else 0
  else 0

private lemma case12ExtRaw_symm {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c_ux c_uv c_vy : ℕ)
    (c' : (G.induce ({u, v}ᶜ : Set V)).EdgeLabeling ℕ) (a b : V) :
    case12ExtRaw u v x y c_ux c_uv c_vy c' a b =
      case12ExtRaw u v x y c_ux c_uv c_vy c' b a := by
  dsimp only [case12ExtRaw]
  conv_lhs => simp only [pairEq_comm u v a b, pairEq_comm u x a b, pairEq_comm v y a b]
  split_ifs
  all_goals
    first
    | rfl
    | exact EdgeLabeling.get_comm _ _ _
    | exact absurd ‹G.Adj a b›.symm ‹¬ G.Adj b a›
    | exact absurd ‹G.Adj b a›.symm ‹¬ G.Adj a b›

private noncomputable def case12ExtSym2Color {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c_ux c_uv c_vy : ℕ)
    (c' : (G.induce ({u, v}ᶜ : Set V)).EdgeLabeling ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨case12ExtRaw u v x y c_ux c_uv c_vy c', case12ExtRaw_symm u v x y c_ux c_uv c_vy c'⟩

private lemma case12ExtSym2Color_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (u v x y : V) (c_ux c_uv c_vy : ℕ)
    (c' : (G.induce ({u, v}ᶜ : Set V)).EdgeLabeling ℕ) (a b : V) :
    case12ExtSym2Color u v x y c_ux c_uv c_vy c' s(a, b) =
      case12ExtRaw u v x y c_ux c_uv c_vy c' a b :=
  rfl

private lemma case12ExtSym2Color_compl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v x y : V} (c_ux c_uv c_vy : ℕ)
    (c' : (G.induce ({u, v}ᶜ : Set V)).EdgeLabeling ℕ)
    {p q : ({u, v}ᶜ : Set V)} (hpq : G.Adj p.1 q.1) :
    case12ExtSym2Color u v x y c_ux c_uv c_vy c' s(p.1, q.1) = c'.get p q hpq := by
  obtain ⟨hpu, hpv⟩ := compl_pair_ne p.2
  obtain ⟨hqu, hqv⟩ := compl_pair_ne q.2
  rw [case12ExtSym2Color_apply]
  dsimp only [case12ExtRaw]
  simp [hpu, hpv, hqu, hqv, p.2, q.2, hpq]

private lemma case12_extend_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v x y : V} (huv : G.Adj u v)
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy : G.Adj x y)
    {t t' : ℕ} (ht_le : t ≤ t') (ht'_le : t' ≤ 4) (h1t' : 1 ≤ t')
    {c' : (G.induce ({u, v}ᶜ : Set V)).EdgeLabeling ℕ}
    (hc' : (G.induce ({u, v}ᶜ : Set V)).IsNormalizedIntervalEdgeColoring t c')
    (c_ux c_uv c_vy : ℕ)
    (hc_ux_mem : c_ux ∈ Set.Icc 1 t') (hc_uv_mem : c_uv ∈ Set.Icc 1 t')
    (hc_vy_mem : c_vy ∈ Set.Icc 1 t')
    (hsurj_extra : ∀ k ∈ Set.Icc 1 t', t < k → k = c_ux ∨ k = c_uv ∨ k = c_vy)
    (hne_ux : c_uv ≠ c_ux) (hne_vy : c_uv ≠ c_vy)
    (hord_u : ({c_uv, c_ux} : Set ℕ).OrdConnected)
    (hord_v : ({c_uv, c_vy} : Set ℕ).OrdConnected)
    (hx_not : c_ux ∉ c'.incidentColorSet ⟨x, by simp [hxu, hxv]⟩)
    (hx_ord : (insert c_ux (c'.incidentColorSet ⟨x, by simp [hxu, hxv]⟩)).OrdConnected)
    (hy_not : c_vy ∉ c'.incidentColorSet ⟨y, by simp [hyu, hyv]⟩)
    (hy_ord : (insert c_vy (c'.incidentColorSet ⟨y, by simp [hyu, hyv]⟩)).OrdConnected) :
    ∃ t'' : ℕ, 1 ≤ t'' ∧ t'' ≤ 4 ∧
      ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t'' c := by
  let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
  let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
  have hxy_ne : x ≠ y := hxy.ne
  have huv_ne : u ≠ v := huv.ne
  have hux : G.Adj u x := adj_of_mem_neighborFinset_pair hnu
  have hvy : G.Adj v y := adj_of_mem_neighborFinset_pair hnv
  let f : Sym2 V → ℕ := case12ExtSym2Color u v x y c_ux c_uv c_vy c'
  have hf_uv : f s(u, v) = c_uv := by simp [f, case12ExtSym2Color_apply, case12ExtRaw]
  have hf_ux : f s(u, x) = c_ux := by
    simp [f, case12ExtSym2Color_apply, case12ExtRaw, huv_ne, hxv]
  have hf_vy : f s(v, y) = c_vy := by
    simp [f, case12ExtSym2Color_apply, case12ExtRaw, huv_ne.symm, hyu]
  have hf_compl : ∀ {p q : ({u, v}ᶜ : Set V)} (hpq : G.Adj p.1 q.1),
      f s(p.1, q.1) = c'.get p q hpq :=
    fun hpq ↦ case12ExtSym2Color_compl c_ux c_uv c_vy c' hpq
  refine ⟨t', h1t', ht'_le, EdgeLabeling.ofSym2 G f,
    IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_⟩
  · intro z w₁ w₂ h₁ h₂ heq
    by_cases hzu : z = u
    · rw [hzu] at h₁ h₂ heq
      rcases eq_of_adj_pair hnu h₁ with hw1 | hw1 <;>
        rcases eq_of_adj_pair hnu h₂ with hw2 | hw2
      · exact hw1.trans hw2.symm
      · rw [hw1, hw2, hf_uv, hf_ux] at heq; exact absurd heq hne_ux
      · rw [hw1, hw2, hf_ux, hf_uv] at heq; exact absurd heq.symm hne_ux
      · exact hw1.trans hw2.symm
    · by_cases hzv : z = v
      · rw [hzv] at h₁ h₂ heq
        have hf_vu : f s(v, u) = c_uv := by rw [Sym2.eq_swap]; exact hf_uv
        rcases eq_of_adj_pair hnv h₁ with hw1 | hw1 <;>
          rcases eq_of_adj_pair hnv h₂ with hw2 | hw2
        · exact hw1.trans hw2.symm
        · rw [hw1, hw2, hf_vu, hf_vy] at heq; exact absurd heq hne_vy
        · rw [hw1, hw2, hf_vy, hf_vu] at heq; exact absurd heq.symm hne_vy
        · exact hw1.trans hw2.symm
      · have hzc : z ∈ ({u, v}ᶜ : Set V) := by simp [hzu, hzv]
        let z' : ({u, v}ᶜ : Set V) := ⟨z, hzc⟩
        by_cases hzx : z = x
        · rw [hzx] at h₁ h₂ heq
          have hnotv : ¬ G.Adj x v := not_adj_of_ne_pair hnv hxu hxy_ne
          by_cases hw₁u : w₁ = u <;> by_cases hw₂u : w₂ = u
          · exact hw₁u.trans hw₂u.symm
          · have hw₂v : w₂ ≠ v := fun h ↦ hnotv (h ▸ h₂)
            have hw₂c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [hw₂u, hw₂v]
            rw [hw₁u, Sym2.eq_swap, hf_ux, hf_compl (p := x') (q := ⟨w₂, hw₂c⟩) h₂] at heq
            exact absurd ⟨⟨w₂, hw₂c⟩, h₂, heq.symm⟩ hx_not
          · have hw₁v : w₁ ≠ v := fun h ↦ hnotv (h ▸ h₁)
            have hw₁c : w₁ ∈ ({u, v}ᶜ : Set V) := by simp [hw₁u, hw₁v]
            rw [hw₂u, hf_compl (p := x') (q := ⟨w₁, hw₁c⟩) h₁, Sym2.eq_swap, hf_ux] at heq
            exact absurd ⟨⟨w₁, hw₁c⟩, h₁, heq⟩ hx_not
          · have hw₁v : w₁ ≠ v := fun h ↦ hnotv (h ▸ h₁)
            have hw₂v : w₂ ≠ v := fun h ↦ hnotv (h ▸ h₂)
            have hw₁c : w₁ ∈ ({u, v}ᶜ : Set V) := by simp [hw₁u, hw₁v]
            have hw₂c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [hw₂u, hw₂v]
            rw [hf_compl (p := x') (q := ⟨w₁, hw₁c⟩) h₁,
              hf_compl (p := x') (q := ⟨w₂, hw₂c⟩) h₂] at heq
            exact congrArg Subtype.val
              (isProperEdgeColoring_iff_forall_adj.mp hc'.1 x' ⟨w₁, hw₁c⟩ ⟨w₂, hw₂c⟩ h₁ h₂ heq)
        · by_cases hzy : z = y
          · rw [hzy] at h₁ h₂ heq
            have hnotu : ¬ G.Adj y u := not_adj_of_ne_pair hnu hyv hxy_ne.symm
            by_cases hw₁v : w₁ = v <;> by_cases hw₂v : w₂ = v
            · exact hw₁v.trans hw₂v.symm
            · have hw₂u : w₂ ≠ u := fun h ↦ hnotu (h ▸ h₂)
              have hw₂c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [hw₂u, hw₂v]
              rw [hw₁v, Sym2.eq_swap, hf_vy, hf_compl (p := y') (q := ⟨w₂, hw₂c⟩) h₂] at heq
              exact absurd ⟨⟨w₂, hw₂c⟩, h₂, heq.symm⟩ hy_not
            · have hw₁u : w₁ ≠ u := fun h ↦ hnotu (h ▸ h₁)
              have hw₁c : w₁ ∈ ({u, v}ᶜ : Set V) := by simp [hw₁u, hw₁v]
              rw [hw₂v, hf_compl (p := y') (q := ⟨w₁, hw₁c⟩) h₁, Sym2.eq_swap, hf_vy] at heq
              exact absurd ⟨⟨w₁, hw₁c⟩, h₁, heq⟩ hy_not
            · have hw₁u : w₁ ≠ u := fun h ↦ hnotu (h ▸ h₁)
              have hw₂u : w₂ ≠ u := fun h ↦ hnotu (h ▸ h₂)
              have hw₁c : w₁ ∈ ({u, v}ᶜ : Set V) := by simp [hw₁u, hw₁v]
              have hw₂c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [hw₂u, hw₂v]
              rw [hf_compl (p := y') (q := ⟨w₁, hw₁c⟩) h₁,
                hf_compl (p := y') (q := ⟨w₂, hw₂c⟩) h₂] at heq
              exact congrArg Subtype.val
                (isProperEdgeColoring_iff_forall_adj.mp hc'.1 y' ⟨w₁, hw₁c⟩ ⟨w₂, hw₂c⟩ h₁ h₂ heq)
          · have hnotu : ¬ G.Adj z u := not_adj_of_ne_pair hnu hzv hzx
            have hnotv : ¬ G.Adj z v := not_adj_of_ne_pair hnv hzu hzy
            have hw₁u : w₁ ≠ u := fun h ↦ hnotu (h ▸ h₁)
            have hw₁v : w₁ ≠ v := fun h ↦ hnotv (h ▸ h₁)
            have hw₂u : w₂ ≠ u := fun h ↦ hnotu (h ▸ h₂)
            have hw₂v : w₂ ≠ v := fun h ↦ hnotv (h ▸ h₂)
            have hw₁c : w₁ ∈ ({u, v}ᶜ : Set V) := by simp [hw₁u, hw₁v]
            have hw₂c : w₂ ∈ ({u, v}ᶜ : Set V) := by simp [hw₂u, hw₂v]
            rw [hf_compl (p := z') (q := ⟨w₁, hw₁c⟩) h₁,
              hf_compl (p := z') (q := ⟨w₂, hw₂c⟩) h₂] at heq
            exact congrArg Subtype.val
              (isProperEdgeColoring_iff_forall_adj.mp hc'.1 z' ⟨w₁, hw₁c⟩ ⟨w₂, hw₂c⟩ h₁ h₂ heq)
  · intro a b hab
    by_cases hau : a = u
    · rw [hau] at hab ⊢
      rcases eq_of_adj_pair hnu hab with rfl | rfl
      · rwa [hf_uv]
      · rwa [hf_ux]
    · by_cases hav : a = v
      · rw [hav] at hab ⊢
        rcases eq_of_adj_pair hnv hab with rfl | rfl
        · rwa [Sym2.eq_swap, hf_uv]
        · rwa [hf_vy]
      · have hac : a ∈ ({u, v}ᶜ : Set V) := by simp [hau, hav]
        by_cases hbu : b = u
        · have hax : a = x := (eq_of_adj_pair hnu (hbu ▸ hab).symm).resolve_left hav
          rw [hax, hbu, Sym2.eq_swap, hf_ux]; exact hc_ux_mem
        · by_cases hbv : b = v
          · have hay : a = y := (eq_of_adj_pair hnv (hbv ▸ hab).symm).resolve_left hau
            rw [hay, hbv, Sym2.eq_swap, hf_vy]; exact hc_vy_mem
          · have hbc : b ∈ ({u, v}ᶜ : Set V) := by simp [hbu, hbv]
            rw [hf_compl (p := ⟨a, hac⟩) (q := ⟨b, hbc⟩) hab]
            have hmem := hc'.get_mem_Icc (u := ⟨a, hac⟩) (v := ⟨b, hbc⟩) hab
            exact ⟨hmem.1, hmem.2.trans ht_le⟩
  · intro k hk
    by_cases hkt : k ≤ t
    · obtain ⟨p, q, hpq, hc'_eq⟩ := hc'.exists_get_eq_of_mem_Icc ⟨hk.1, hkt⟩
      exact ⟨p.1, q.1, hpq, (hf_compl hpq).trans hc'_eq⟩
    · rcases hsurj_extra k hk (by omega) with rfl | rfl | rfl
      · exact ⟨u, x, hux, hf_ux⟩
      · exact ⟨u, v, huv, hf_uv⟩
      · exact ⟨v, y, hvy, hf_vy⟩
  · intro z
    by_cases hzu : z = u
    · rw [hzu]
      have hset : {k : ℕ | ∃ w : V, G.Adj u w ∧ f s(u, w) = k} = {c_uv, c_ux} := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, ?_⟩
        · rcases eq_of_adj_pair hnu hw with rfl | rfl
          · left; rw [← hfw, hf_uv]
          · right; rw [← hfw, hf_ux]
        · rintro (rfl | rfl)
          · exact ⟨v, huv, hf_uv⟩
          · exact ⟨x, hux, hf_ux⟩
      rw [hset]; exact hord_u
    · by_cases hzv : z = v
      · rw [hzv]
        have hset : {k : ℕ | ∃ w : V, G.Adj v w ∧ f s(v, w) = k} = {c_uv, c_vy} := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, ?_⟩
          · rcases eq_of_adj_pair hnv hw with rfl | rfl
            · left; rw [← hfw, Sym2.eq_swap, hf_uv]
            · right; rw [← hfw, hf_vy]
          · rintro (rfl | rfl)
            · exact ⟨u, huv.symm, by rw [Sym2.eq_swap, hf_uv]⟩
            · exact ⟨y, hvy, hf_vy⟩
        rw [hset]; exact hord_v
      · have hzc : z ∈ ({u, v}ᶜ : Set V) := by simp [hzu, hzv]
        by_cases hzx : z = x
        · rw [hzx]
          have hnotv : ¬ G.Adj x v := not_adj_of_ne_pair hnv hxu hxy_ne
          have hset : {k : ℕ | ∃ w : V, G.Adj x w ∧ f s(x, w) = k} =
              insert c_ux (c'.incidentColorSet x') := by
            ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
              EdgeLabeling.mem_incidentColorSet_iff]
            refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, ?_⟩
            · by_cases hwu : w = u
              · left; rw [← hfw, hwu, Sym2.eq_swap, hf_ux]
              · have hwv : w ≠ v := fun h ↦ hnotv (h ▸ hw)
                have hwc : w ∈ ({u, v}ᶜ : Set V) := by simp [hwu, hwv]
                right; exact ⟨⟨w, hwc⟩, hw,
                  (hf_compl (p := x') (q := ⟨w, hwc⟩) hw).symm.trans hfw⟩
            · rintro (rfl | ⟨b', hb', hc'_eq⟩)
              · exact ⟨u, hux.symm, by rw [Sym2.eq_swap, hf_ux]⟩
              · exact ⟨b'.1, hb', (hf_compl (p := x') hb').trans hc'_eq⟩
          rw [hset]; exact hx_ord
        · by_cases hzy : z = y
          · rw [hzy]
            have hnotu : ¬ G.Adj y u := not_adj_of_ne_pair hnu hyv hxy_ne.symm
            have hset : {k : ℕ | ∃ w : V, G.Adj y w ∧ f s(y, w) = k} =
                insert c_vy (c'.incidentColorSet y') := by
              ext k; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
                EdgeLabeling.mem_incidentColorSet_iff]
              refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, ?_⟩
              · by_cases hwv : w = v
                · left; rw [← hfw, hwv, Sym2.eq_swap, hf_vy]
                · have hwu : w ≠ u := fun h ↦ hnotu (h ▸ hw)
                  have hwc : w ∈ ({u, v}ᶜ : Set V) := by simp [hwu, hwv]
                  right; exact ⟨⟨w, hwc⟩, hw,
                    (hf_compl (p := y') (q := ⟨w, hwc⟩) hw).symm.trans hfw⟩
              · rintro (rfl | ⟨b', hb', hc'_eq⟩)
                · exact ⟨v, hvy.symm, by rw [Sym2.eq_swap, hf_vy]⟩
                · exact ⟨b'.1, hb', (hf_compl (p := y') hb').trans hc'_eq⟩
            rw [hset]; exact hy_ord
          · have hnotu : ¬ G.Adj z u := not_adj_of_ne_pair hnu hzv hzx
            have hnotv : ¬ G.Adj z v := not_adj_of_ne_pair hnv hzu hzy
            have hset : {k : ℕ | ∃ w : V, G.Adj z w ∧ f s(z, w) = k} =
                c'.incidentColorSet ⟨z, hzc⟩ := by
              ext k; simp only [Set.mem_ofPred_eq, EdgeLabeling.mem_incidentColorSet_iff]
              refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, fun ⟨b', hb', hc'_eq⟩ ↦ ?_⟩
              · have hwu : w ≠ u := fun h ↦ hnotu (h ▸ hw)
                have hwv : w ≠ v := fun h ↦ hnotv (h ▸ hw)
                have hwc : w ∈ ({u, v}ᶜ : Set V) := by simp [hwu, hwv]
                exact ⟨⟨w, hwc⟩, hw,
                  (hf_compl (p := ⟨z, hzc⟩) (q := ⟨w, hwc⟩) hw).symm.trans hfw⟩
              · exact ⟨b'.1, hb', (hf_compl (p := ⟨z, hzc⟩) hb').trans hc'_eq⟩
            rw [hset]; exact hc'.2.2 ⟨z, hzc⟩

/-- **Case 1.2b extension**: a normalized interval `t`-coloring (`1 ≤ t ≤ 4`) of
`G.induce ({u, v}ᶜ)` where `x, y` have degree `2` extends to a normalized interval `t'`-coloring
of `G` with `1 ≤ t' ≤ 4`. -/
theorem case12_extend_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v x y : V} (huv : G.Adj u v)
    (hnu : G.neighborFinset u = {v, x}) (hnv : G.neighborFinset v = {u, y})
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hxy : G.Adj x y)
    (hdx' : (G.induce ({u, v}ᶜ : Set V)).degree ⟨x, by simp [hxu, hxv]⟩ = 2)
    (hdy' : (G.induce ({u, v}ᶜ : Set V)).degree ⟨y, by simp [hyu, hyv]⟩ = 2)
    {t : ℕ} (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    {c' : (G.induce ({u, v}ᶜ : Set V)).EdgeLabeling ℕ}
    (hc' : (G.induce ({u, v}ᶜ : Set V)).IsNormalizedIntervalEdgeColoring t c') :
    ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ 4 ∧
      ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t' c := by
  let x' : ({u, v}ᶜ : Set V) := ⟨x, by simp [hxu, hxv]⟩
  let y' : ({u, v}ᶜ : Set V) := ⟨y, by simp [hyu, hyv]⟩
  obtain ⟨cx, hcx1, hcxt, hincx⟩ := hc'.exists_incidentColorSet_eq_pair_of_degree_eq_two hdx'
  obtain ⟨cy, hcy1, hcyt, hincy⟩ := hc'.exists_incidentColorSet_eq_pair_of_degree_eq_two hdy'
  have hxy' : (G.induce ({u, v}ᶜ : Set V)).Adj x' y' := hxy
  have hmx : c'.get x' y' hxy' ∈ ({cx, cx + 1} : Set ℕ) :=
    hincx ▸ EdgeLabeling.mem_incidentColorSet_of_adj hxy'
  have hmy : c'.get x' y' hxy' ∈ ({cy, cy + 1} : Set ℕ) :=
    hincy ▸ (EdgeLabeling.get_comm x' y' hxy'.symm ▸
      EdgeLabeling.mem_incidentColorSet_of_adj hxy'.symm)
  have hrel : cx = cy ∨ cy = cx + 1 ∨ cx = cy + 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmx hmy
    omega
  rcases hrel with rfl | rfl | rfl
  · by_cases hcx_eq1 : cx = 1
    · subst hcx_eq1
      have hIcc13 : insert 3 ({1, 2} : Set ℕ) = Set.Icc 1 3 := by ext z; simp; omega
      exact case12_extend_aux huv hnu hnv hxu hxv hyu hyv hxy (le_max_left t 3) (by omega)
        (by omega) hc' 3 2 3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (fun k hk hkt ↦ by left; simp only [Set.mem_Icc] at hk; omega)
        (by omega) (by omega) (ordConnected_pair_of_adj (by omega))
        (ordConnected_pair_of_adj (by omega))
        (by rw [hincx]; simp) (by rw [hincx, hIcc13]; exact Set.ordConnected_Icc)
        (by rw [hincy]; simp) (by rw [hincy, hIcc13]; exact Set.ordConnected_Icc)
    · have hcx2 : 2 ≤ cx := by omega
      have hIcc3 : insert (cx - 1) ({cx, cx + 1} : Set ℕ) = Set.Icc (cx - 1) (cx + 1) := by
        ext z; simp; omega
      exact case12_extend_aux huv hnu hnv hxu hxv hyu hyv hxy le_rfl ht4 ht1 hc'
        (cx - 1) cx (cx - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (fun k hk hkt ↦ by simp only [Set.mem_Icc] at hk; omega)
        (by omega) (by omega) (ordConnected_pair_of_adj (by omega))
        (ordConnected_pair_of_adj (by omega))
        (by rw [hincx]; simp; omega) (by rw [hincx, hIcc3]; exact Set.ordConnected_Icc)
        (by rw [hincy]; simp; omega) (by rw [hincy, hIcc3]; exact Set.ordConnected_Icc)
  · have hIcc3x : insert (cx + 2) ({cx, cx + 1} : Set ℕ) = Set.Icc cx (cx + 2) := by
      ext z; simp; omega
    have hIcc3y : insert cx ({cx + 1, cx + 1 + 1} : Set ℕ) = Set.Icc cx (cx + 2) := by
      ext z; simp; omega
    exact case12_extend_aux huv hnu hnv hxu hxv hyu hyv hxy le_rfl ht4 ht1 hc'
      (cx + 2) (cx + 1) cx ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun k hk hkt ↦ by simp only [Set.mem_Icc] at hk; omega)
      (by omega) (by omega) (ordConnected_pair_of_adj (by omega))
      (ordConnected_pair_of_adj (by omega))
      (by rw [hincx]; simp) (by rw [hincx, hIcc3x]; exact Set.ordConnected_Icc)
      (by rw [hincy]; simp; omega) (by rw [hincy, hIcc3y]; exact Set.ordConnected_Icc)
  · have hIcc3x : insert cy ({cy + 1, cy + 1 + 1} : Set ℕ) = Set.Icc cy (cy + 2) := by
      ext z; simp; omega
    have hIcc3y : insert (cy + 2) ({cy, cy + 1} : Set ℕ) = Set.Icc cy (cy + 2) := by
      ext z; simp; omega
    exact case12_extend_aux huv hnu hnv hxu hxv hyu hyv hxy le_rfl ht4 ht1 hc'
      cy (cy + 1) (cy + 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (fun k hk hkt ↦ by simp only [Set.mem_Icc] at hk; omega)
      (by omega) (by omega) (ordConnected_pair_of_adj (by omega))
      (ordConnected_pair_of_adj (by omega))
      (by rw [hincx]; simp; omega) (by rw [hincx, hIcc3x]; exact Set.ordConnected_Icc)
      (by rw [hincy]; simp) (by rw [hincy, hIcc3y]; exact Set.ordConnected_Icc)

end Case12Extension

end Papers.arxiv_1303_1039
