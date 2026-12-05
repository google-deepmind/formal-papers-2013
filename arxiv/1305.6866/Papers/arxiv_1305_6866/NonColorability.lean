module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. R. Kamalian, "Examples of
   cyclically-interval non-colorable bipartite graphs", arXiv:1305.6866,
   https://arxiv.org/abs/1305.6866v1. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1305_6866.CyclicIntervalColoring
public import Papers.arxiv_1305_6866.KamalianGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Colorability of Kamalian's Graphs $G(m)$ ($m \ge 8$) and $m = 2$ Sharpness

This module establishes the main theorem of R. R. Kamalian's "Examples of cyclically-interval
non-colorable bipartite graphs" (`arXiv:1305.6866v1`): for every integer $m \ge 8$, the finite
connected bipartite graph $G(m)$ admits no cyclically-interval edge coloring ($G(m) \notin
\mathfrak{M}$). It also derives paper-level existence statements for arbitrarily large connected
bipartite graphs outside $\mathfrak{M}$, checks the concrete $m = 8$ witness, and constructs an
explicit cyclically-interval $4$-coloring of $G(2)$ witnessing sharpness for small $m$, all in
standard Lean axioms.

## Main declarations

- **Main non-colorability theorems**: `not_isCyclicallyIntervalTColorable_kamalianGraph`,
  `not_isCyclicallyIntervalColorable_kamalianGraph`,
  `not_isCyclicallyIntervalColorable_kamalianGraph_int`, and
  `not_isIntervalColorable_kamalianGraph`.
- **Combined invariants and existence**: `kamalianGraph_properties_and_nonColorable`,
  `exists_bipartite_connected_not_isCyclicallyIntervalColorable`, and
  `exists_large_bipartite_connected_not_isCyclicallyIntervalColorable`.
- **Intended-domain witness ($m = 8$) and small-$m$ sharpness ($m = 2$)**:
  `kamalianGraph_eight_witness`, `kamalianGraphTwoColoring` (with `_def` and `_get` lemmas),
  `isCyclicallyIntervalColoring_kamalianGraphTwoColoring`,
  `isCyclicallyIntervalTColorable_kamalianGraph_two`, and
  `isCyclicallyIntervalColorable_kamalianGraph_two`.

## Source correspondence

- `Examples_Article.tex`, Abstract and Section 1: non-existence of
  cyclically-interval edge colorings for $G(m)$ ($m \ge 8$) and construction of connected bipartite
  graphs outside $\mathfrak{M}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1305_6866

/-! ### 1. Main non-colorability theorem for $G(m)$ ($m \ge 8$) -/

/-- For every `m ≥ 8` and `t : ℕ`, Kamalian's graph `G(m)` admits no cyclically-interval
`t`-coloring (`G(m) ∉ M_t`). -/
theorem not_isCyclicallyIntervalTColorable_kamalianGraph {m t : ℕ} (hm : 8 ≤ m) :
    ¬ IsCyclicallyIntervalTColorable (kamalianGraph m) t := by
  intro h
  obtain ⟨ht1, φ, hφ⟩ := isCyclicallyIntervalTColorable_iff.mp h
  have hdeg0 : (kamalianGraph m).degree .xZero = m ^ 2 := degree_kamalianGraph_xZero m
  have hm2_ge : 8 * m ≤ m ^ 2 := by nlinarith
  have hm2_64 : 64 ≤ m ^ 2 := by nlinarith
  have hdeg0_pos : 1 ≤ (kamalianGraph m).degree .xZero := by omega
  obtain ⟨φ₀, hφ₀, hinc0⟩ := hφ.exists_incidentColorSet_eq_Icc hdeg0_pos
  rw [hdeg0] at hinc0
  have hm2_mem : m ^ 2 ∈ φ₀.incidentColorSet .xZero := by
    rw [hinc0]
    exact ⟨by omega, le_rfl⟩
  obtain ⟨v₀, hv₀, hv₀_col⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hm2_mem
  have hm2_le_t : m ^ 2 ≤ t := by
    have hmem := hφ₀.isProperEdgeTColoring.mem_Icc_apply ⟨s(.xZero, v₀), hv₀⟩
    change φ₀.get .xZero v₀ hv₀ ∈ Set.Icc 1 t at hmem
    rw [hv₀_col] at hmem
    exact hmem.2
  have ht_le_m3 : t ≤ m ^ 3 := by
    simpa [ncard_edgeSet_kamalianGraph] using hφ₀.isProperEdgeTColoring.le_ncard_edgeSet
  have h1_mem : 1 ∈ φ₀.incidentColorSet .xZero := by
    rw [hinc0]
    exact ⟨le_rfl, by omega⟩
  have hhalf_mem : m ^ 2 / 2 ∈ φ₀.incidentColorSet .xZero := by
    rw [hinc0]
    exact ⟨by omega, Nat.div_le_self _ 2⟩
  obtain ⟨v₁, hv₁, hv₁_col⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp h1_mem
  obtain ⟨p₁, rfl⟩ := (kamalianGraph_adj_xZero_iff v₁).mp hv₁
  obtain ⟨v₂, hv₂, hv₂_col⟩ := SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff.mp hhalf_mem
  obtain ⟨p₂, rfl⟩ := (kamalianGraph_adj_xZero_iff v₂).mp hv₂
  obtain ⟨u, hu₁, hu₂⟩ := exists_xOne_adj_adj (by omega : 2 ≤ m) p₁ p₂
  let A : Set ℕ := φ₀.incidentColorSet (.y p₁)
  let B : Set ℕ := φ₀.incidentColorSet (.xOne u)
  let C : Set ℕ := φ₀.incidentColorSet (.y p₂)
  let U : Set ℕ := A ∪ B ∪ C
  have hA_int : IsTCyclicInterval t A :=
    hφ₀.isTCyclicInterval_incidentColorSet fun h_iso ↦ h_iso .xZero hv₁.symm
  have hB_int : IsTCyclicInterval t B :=
    hφ₀.isTCyclicInterval_incidentColorSet fun h_iso ↦ h_iso (.y p₁) hu₁
  have hC_int : IsTCyclicInterval t C :=
    hφ₀.isTCyclicInterval_incidentColorSet fun h_iso ↦ h_iso .xZero hv₂.symm
  have hAB_ne : (A ∩ B).Nonempty := by
    refine ⟨φ₀.get (.xOne u) (.y p₁) hu₁, ?_, ?_⟩
    · have hcomm : φ₀.get (.y p₁) (.xOne u) hu₁.symm = φ₀.get (.xOne u) (.y p₁) hu₁ :=
        SimpleGraph.EdgeLabeling.get_comm _ _ _
      rw [← hcomm]
      exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hu₁.symm
    · exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hu₁
  have hBC_ne : (B ∩ C).Nonempty := by
    refine ⟨φ₀.get (.xOne u) (.y p₂) hu₂, ?_, ?_⟩
    · exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hu₂
    · have hcomm : φ₀.get (.y p₂) (.xOne u) hu₂.symm = φ₀.get (.xOne u) (.y p₂) hu₂ :=
        SimpleGraph.EdgeLabeling.get_comm _ _ _
      rw [← hcomm]
      exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hu₂.symm
  have hU_int : IsTCyclicInterval t U := hA_int.union_three hB_int hC_int hAB_ne hBC_ne
  have hA_fin : A.Finite := hA_int.finite
  have hB_fin : B.Finite := hB_int.finite
  have hC_fin : C.Finite := hC_int.finite
  have hA_card : A.ncard = m := by
    simpa [A, degree_kamalianGraph_y] using
      hφ₀.isProperEdgeTColoring.isProperEdgeColoring.ncard_incidentColorSet_eq_degree (.y p₁)
  have hB_card : B.ncard = 2 * m := by
    simpa [B, degree_kamalianGraph_xOne] using
      hφ₀.isProperEdgeTColoring.isProperEdgeColoring.ncard_incidentColorSet_eq_degree (.xOne u)
  have hC_card : C.ncard = m := by
    simpa [C, degree_kamalianGraph_y] using
      hφ₀.isProperEdgeTColoring.isProperEdgeColoring.ncard_incidentColorSet_eq_degree (.y p₂)
  have hAB_eq := Set.ncard_union_add_ncard_inter A B hA_fin hB_fin
  have hAB_pos : 1 ≤ (A ∩ B).ncard := (Set.ncard_pos (hA_fin.inter_of_left B)).mpr hAB_ne
  have hAB_le : (A ∪ B).ncard ≤ 3 * m - 1 := by omega
  have hABC_ne : ((A ∪ B) ∩ C).Nonempty := by
    obtain ⟨c, hcB, hcC⟩ := hBC_ne
    exact ⟨c, Or.inr hcB, hcC⟩
  have hABC_eq := Set.ncard_union_add_ncard_inter (A ∪ B) C (hA_fin.union hB_fin) hC_fin
  have hABC_pos : 1 ≤ ((A ∪ B) ∩ C).ncard :=
    (Set.ncard_pos ((hA_fin.union hB_fin).inter_of_left C)).mpr hABC_ne
  have hU_le : U.ncard ≤ 4 * m - 2 := by
    change (A ∪ B ∪ C).ncard ≤ 4 * m - 2
    omega
  have h1_U : 1 ∈ U := by
    refine Or.inl (Or.inl ?_)
    have hcomm : φ₀.get (.y p₁) .xZero hv₁.symm = φ₀.get .xZero (.y p₁) hv₁ :=
      SimpleGraph.EdgeLabeling.get_comm _ _ _
    rw [← hv₁_col, ← hcomm]
    exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hv₁.symm
  have hhalf_U : m ^ 2 / 2 ∈ U := by
    refine Or.inr ?_
    have hcomm : φ₀.get (.y p₂) .xZero hv₂.symm = φ₀.get .xZero (.y p₂) hv₂ :=
      SimpleGraph.EdgeLabeling.get_comm _ _ _
    rw [← hv₂_col, ← hcomm]
    exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hv₂.symm
  have hU_sub : U ⊆ intcycClosedTwo (4 * m - 2) (t - (4 * m - 2) + 2) t :=
    hU_int.subset_intcycClosedTwo_of_one_mem_of_ncard_le h1_U hU_le (by omega)
  have hhalf_closed : m ^ 2 / 2 ∈ intcycClosedTwo (4 * m - 2) (t - (4 * m - 2) + 2) t :=
    hU_sub hhalf_U
  have hhalf_open : m ^ 2 / 2 ∈ intcycOpenOne (4 * m - 2) (t - (4 * m - 2) + 2) t := by
    rw [mem_intcycOpenOne_iff]
    omega
  exact (Set.disjoint_left.mp
    (disjoint_intcycOpenOne_intcycClosedTwo (4 * m - 2) (t - (4 * m - 2) + 2) t)
    hhalf_open) hhalf_closed

/-- For every integer `m ≥ 8`, Kamalian's bipartite graph `G(m)` admits no cyclically-interval
edge coloring (`G(m) ∉ M`). -/
theorem not_isCyclicallyIntervalColorable_kamalianGraph {m : ℕ} (hm : 8 ≤ m) :
    ¬ IsCyclicallyIntervalColorable (kamalianGraph m) := by
  intro h
  obtain ⟨t, ht⟩ := isCyclicallyIntervalColorable_iff.mp h
  exact not_isCyclicallyIntervalTColorable_kamalianGraph hm ht

/-- Integer-indexed form of non-colorability: for every `m : ℤ` with `8 ≤ m`, `G(m)` admits no
cyclically-interval edge coloring. -/
theorem not_isCyclicallyIntervalColorable_kamalianGraph_int {m : ℤ} (hm : 8 ≤ m) :
    ¬ IsCyclicallyIntervalColorable (kamalianGraph m.toNat) :=
  not_isCyclicallyIntervalColorable_kamalianGraph (by omega)

/-- For every integer `m ≥ 8`, Kamalian's bipartite graph `G(m)` admits no ordinary interval edge
coloring. -/
theorem not_isIntervalColorable_kamalianGraph {m : ℕ} (hm : 8 ≤ m) :
    ¬ (kamalianGraph m).IsIntervalColorable :=
  fun h ↦ not_isCyclicallyIntervalColorable_kamalianGraph hm
    (isCyclicallyIntervalColorable_of_isIntervalColorable h)

/-! ### 2. Combined structural invariants and existence theorems -/

/-- For every `m ≥ 8`, `kamalianGraph m` is connected, bipartite, has `Δ = χ' = m^2`,
`(3m^2 - m)/2 + 1` vertices, `m^3` edges, and is not cyclically-interval colorable. -/
theorem kamalianGraph_properties_and_nonColorable {m : ℕ} (hm : 8 ≤ m) :
    (kamalianGraph m).Connected ∧
      (kamalianGraph m).IsBipartite ∧
      (kamalianGraph m).maxDegree = m ^ 2 ∧
      (kamalianGraph m).lineGraph.chromaticNumber = m ^ 2 ∧
      Fintype.card (KamalianVertex m) = (3 * m ^ 2 - m) / 2 + 1 ∧
      (kamalianGraph m).edgeSet.ncard = m ^ 3 ∧
      ¬ IsCyclicallyIntervalColorable (kamalianGraph m) :=
  ⟨connected_kamalianGraph (by omega),
    isBipartite_kamalianGraph m,
    maxDegree_kamalianGraph (by omega),
    chromaticNumber_lineGraph_kamalianGraph (by omega),
    card_kamalianVertex m,
    ncard_edgeSet_kamalianGraph m,
    not_isCyclicallyIntervalColorable_kamalianGraph hm⟩

/-- Existence of a finite connected bipartite simple graph outside `M`. -/
theorem exists_bipartite_connected_not_isCyclicallyIntervalColorable :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ ¬ IsCyclicallyIntervalColorable G :=
  ⟨KamalianVertex 8, instFintypeKamalianVertex 8, kamalianGraph 8,
    connected_kamalianGraph (by decide),
    isBipartite_kamalianGraph 8,
    not_isCyclicallyIntervalColorable_kamalianGraph (by decide)⟩

/-- Existence of arbitrarily large finite connected bipartite simple graphs outside `M`. -/
theorem exists_large_bipartite_connected_not_isCyclicallyIntervalColorable (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      N ≤ Fintype.card V ∧ G.Connected ∧ G.IsBipartite ∧ ¬ IsCyclicallyIntervalColorable G := by
  let m : ℕ := max 8 N
  have hm8 : 8 ≤ m := le_max_left 8 N
  have hmN : N ≤ m := le_max_right 8 N
  have hcard_ge : m ≤ Fintype.card (KamalianVertex m) := by
    rw [card_kamalianVertex m]
    have hm2 : 8 * m ≤ m ^ 2 := by nlinarith
    omega
  exact ⟨KamalianVertex m, instFintypeKamalianVertex m, kamalianGraph m,
    le_trans hmN hcard_ge,
    connected_kamalianGraph (by omega),
    isBipartite_kamalianGraph m,
    not_isCyclicallyIntervalColorable_kamalianGraph hm8⟩

/-! ### 3. Intended-domain witness ($m = 8$) and small-$m$ sharpness ($m = 2$) -/

/-- Concrete intended-domain witness at `m = 8`: `G(8)` has `93` vertices, `512` edges,
`Δ = χ' = 64`, is connected and bipartite, and admits no cyclically-interval edge coloring. -/
theorem kamalianGraph_eight_witness :
    Fintype.card (KamalianVertex 8) = 93 ∧
      (kamalianGraph 8).edgeSet.ncard = 512 ∧
      (kamalianGraph 8).maxDegree = 64 ∧
      (kamalianGraph 8).lineGraph.chromaticNumber = 64 ∧
      (kamalianGraph 8).Connected ∧
      (kamalianGraph 8).IsBipartite ∧
      ¬ IsCyclicallyIntervalColorable (kamalianGraph 8) := by
  obtain ⟨hconn, hbip, hdeg, hchi, hV, hE, hnot⟩ :=
    kamalianGraph_properties_and_nonColorable (m := 8) (by decide)
  refine ⟨?_, ?_, ?_, ?_, hconn, hbip, hnot⟩
  · rw [hV]; decide
  · rw [hE]; decide
  · rw [hdeg]; decide
  · rw [hchi]; norm_num

/-- Explicit cyclically-interval `4`-coloring of `G(2)`:
- `{x_0, y_{p,q}} ↦ 2p + q + 1`,
- `{x_{0,1}, y_{p,q}} ↦ (2p + q + 1) mod 4 + 1`. -/
def kamalianGraphTwoColoring : (kamalianGraph 2).EdgeLabeling ℕ :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ match x, y with
      | .xZero, .y p => 2 * p.1.val + p.2.val + 1
      | .y p, .xZero => 2 * p.1.val + p.2.val + 1
      | .xOne _, .y p => (2 * p.1.val + p.2.val + 1) % 4 + 1
      | .y p, .xOne _ => (2 * p.1.val + p.2.val + 1) % 4 + 1
      | _, _ => 0)
    (fun x y _ ↦ by cases x <;> cases y <;> rfl)

/-- Definitional expansion of `kamalianGraphTwoColoring`. -/
lemma kamalianGraphTwoColoring_def :
    kamalianGraphTwoColoring =
      SimpleGraph.EdgeLabeling.mk
        (fun x y _ ↦ match x, y with
          | .xZero, .y p => 2 * p.1.val + p.2.val + 1
          | .y p, .xZero => 2 * p.1.val + p.2.val + 1
          | .xOne _, .y p => (2 * p.1.val + p.2.val + 1) % 4 + 1
          | .y p, .xOne _ => (2 * p.1.val + p.2.val + 1) % 4 + 1
          | _, _ => 0)
        (fun x y _ ↦ by cases x <;> cases y <;> rfl) := rfl

/-- Evaluation of `kamalianGraphTwoColoring` on `{xZero, y p}`. -/
@[simp, grind =]
theorem kamalianGraphTwoColoring_get_xZero_y (p : Fin 2 × Fin 2)
    (h : (kamalianGraph 2).Adj .xZero (.y p)) :
    kamalianGraphTwoColoring.get .xZero (.y p) h = 2 * p.1.val + p.2.val + 1 := rfl

/-- Evaluation of `kamalianGraphTwoColoring` on `{y p, xZero}`. -/
@[simp, grind =]
theorem kamalianGraphTwoColoring_get_y_xZero (p : Fin 2 × Fin 2)
    (h : (kamalianGraph 2).Adj (.y p) .xZero) :
    kamalianGraphTwoColoring.get (.y p) .xZero h = 2 * p.1.val + p.2.val + 1 := rfl

/-- Evaluation of `kamalianGraphTwoColoring` on `{xOne u, y p}`. -/
@[simp, grind =]
theorem kamalianGraphTwoColoring_get_xOne_y (u : {p : Fin 2 × Fin 2 // p.1 < p.2})
    (p : Fin 2 × Fin 2) (h : (kamalianGraph 2).Adj (.xOne u) (.y p)) :
    kamalianGraphTwoColoring.get (.xOne u) (.y p) h = (2 * p.1.val + p.2.val + 1) % 4 + 1 := rfl

/-- Evaluation of `kamalianGraphTwoColoring` on `{y p, xOne u}`. -/
@[simp, grind =]
theorem kamalianGraphTwoColoring_get_y_xOne (p : Fin 2 × Fin 2)
    (u : {p : Fin 2 × Fin 2 // p.1 < p.2}) (h : (kamalianGraph 2).Adj (.y p) (.xOne u)) :
    kamalianGraphTwoColoring.get (.y p) (.xOne u) h = (2 * p.1.val + p.2.val + 1) % 4 + 1 := rfl

/-- General pointwise evaluation of `kamalianGraphTwoColoring`. -/
theorem kamalianGraphTwoColoring_get (x y : KamalianVertex 2) (h : (kamalianGraph 2).Adj x y) :
    kamalianGraphTwoColoring.get x y h = match x, y with
      | .xZero, .y p => 2 * p.1.val + p.2.val + 1
      | .y p, .xZero => 2 * p.1.val + p.2.val + 1
      | .xOne _, .y p => (2 * p.1.val + p.2.val + 1) % 4 + 1
      | .y p, .xOne _ => (2 * p.1.val + p.2.val + 1) % 4 + 1
      | _, _ => 0 := rfl

private lemma kamalianGraphTwoColoring_proper :
    (kamalianGraph 2).IsProperEdgeColoring kamalianGraphTwoColoring := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  change kamalianGraphTwoColoring.get v w₁ h₁ =
    kamalianGraphTwoColoring.get v w₂ h₂ at hcol
  cases v with
  | xZero =>
    cases w₁ with
    | xZero => simp at h₁
    | xOne _ => simp at h₁
    | y p₁ =>
      cases w₂ with
      | xZero => simp at h₂
      | xOne _ => simp at h₂
      | y p₂ =>
        rw [kamalianGraphTwoColoring_get_xZero_y, kamalianGraphTwoColoring_get_xZero_y] at hcol
        have ha₁ := p₁.1.isLt; have hb₁ := p₁.2.isLt
        have ha₂ := p₂.1.isLt; have hb₂ := p₂.2.isLt
        exact congrArg KamalianVertex.y
          (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  | xOne u =>
    cases w₁ with
    | xZero => simp at h₁
    | xOne _ => simp at h₁
    | y p₁ =>
      cases w₂ with
      | xZero => simp at h₂
      | xOne _ => simp at h₂
      | y p₂ =>
        rw [kamalianGraphTwoColoring_get_xOne_y, kamalianGraphTwoColoring_get_xOne_y] at hcol
        have ha₁ := p₁.1.isLt; have hb₁ := p₁.2.isLt
        have ha₂ := p₂.1.isLt; have hb₂ := p₂.2.isLt
        exact congrArg KamalianVertex.y
          (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  | y p =>
    have ha := p.1.isLt; have hb := p.2.isLt
    cases w₁ with
    | y _ => simp at h₁
    | xZero =>
      cases w₂ with
      | y _ => simp at h₂
      | xZero => rfl
      | xOne u =>
        rw [kamalianGraphTwoColoring_get_y_xZero, kamalianGraphTwoColoring_get_y_xOne] at hcol
        omega
    | xOne u₁ =>
      cases w₂ with
      | y _ => simp at h₂
      | xZero =>
        rw [kamalianGraphTwoColoring_get_y_xOne, kamalianGraphTwoColoring_get_y_xZero] at hcol
        omega
      | xOne u₂ =>
        have h1₁ := u₁.2; have h1₂ := u₁.1.2.isLt
        have h2₁ := u₂.2; have h2₂ := u₂.1.2.isLt
        exact congrArg KamalianVertex.xOne
          (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

private lemma kamalianGraphTwoColoring_range :
    Set.range kamalianGraphTwoColoring = Set.Icc 1 4 := by
  ext c
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with | _ a b =>
    have hadj : (kamalianGraph 2).Adj a b := he
    change kamalianGraphTwoColoring.get a b hadj ∈ Set.Icc 1 4
    cases a with
    | xZero =>
      cases b with
      | xZero => simp at hadj
      | xOne _ => simp at hadj
      | y p =>
        rw [kamalianGraphTwoColoring_get_xZero_y]
        have h1 := p.1.isLt; have h2 := p.2.isLt
        exact ⟨by omega, by omega⟩
    | xOne u =>
      cases b with
      | xZero => simp at hadj
      | xOne _ => simp at hadj
      | y p =>
        rw [kamalianGraphTwoColoring_get_xOne_y]
        have h1 := p.1.isLt; have h2 := p.2.isLt
        exact ⟨by omega, by omega⟩
    | y p =>
      cases b with
      | y _ => simp at hadj
      | xZero =>
        rw [kamalianGraphTwoColoring_get_y_xZero]
        have h1 := p.1.isLt; have h2 := p.2.isLt
        exact ⟨by omega, by omega⟩
      | xOne u =>
        rw [kamalianGraphTwoColoring_get_y_xOne]
        have h1 := p.1.isLt; have h2 := p.2.isLt
        exact ⟨by omega, by omega⟩
  · rintro ⟨hc1, hc4⟩
    rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl
    · refine ⟨⟨s(.xZero, .y (0, 0)), kamalianGraph_adj_xZero_y (m := 2) (0, 0)⟩, rfl⟩
    · refine ⟨⟨s(.xZero, .y (0, 1)), kamalianGraph_adj_xZero_y (m := 2) (0, 1)⟩, rfl⟩
    · refine ⟨⟨s(.xZero, .y (1, 0)), kamalianGraph_adj_xZero_y (m := 2) (1, 0)⟩, rfl⟩
    · refine ⟨⟨s(.xZero, .y (1, 1)), kamalianGraph_adj_xZero_y (m := 2) (1, 1)⟩, rfl⟩

/-- `kamalianGraphTwoColoring` is a valid cyclically-interval `4`-coloring of `G(2)`. -/
theorem isCyclicallyIntervalColoring_kamalianGraphTwoColoring :
    IsCyclicallyIntervalColoring (kamalianGraph 2) 4 kamalianGraphTwoColoring := by
  refine ⟨⟨by decide, kamalianGraphTwoColoring_proper, kamalianGraphTwoColoring_range⟩, ?_⟩
  intro v
  cases v with
  | xZero =>
    refine Or.inl ⟨1, 4, by decide, ?_⟩
    ext c
    simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, rfl⟩ := (kamalianGraph_adj_xZero_iff w).mp hw
      rw [kamalianGraphTwoColoring_get_xZero_y]
      have h1 := p.1.isLt; have h2 := p.2.isLt
      omega
    · rintro ⟨hc1, hc4⟩
      rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl
      · exact ⟨.y (0, 0), kamalianGraph_adj_xZero_y _, rfl⟩
      · exact ⟨.y (0, 1), kamalianGraph_adj_xZero_y _, rfl⟩
      · exact ⟨.y (1, 0), kamalianGraph_adj_xZero_y _, rfl⟩
      · exact ⟨.y (1, 1), kamalianGraph_adj_xZero_y _, rfl⟩
  | xOne u =>
    refine Or.inl ⟨1, 4, by decide, ?_⟩
    have hu0 : u.1.1 = 0 := Fin.ext (by have := u.2; have := u.1.2.isLt; omega)
    have hu1 : u.1.2 = 1 := Fin.ext (by have := u.2; have := u.1.2.isLt; omega)
    ext c
    simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, rfl, _⟩ := (kamalianGraph_adj_xOne_iff u w).mp hw
      rw [kamalianGraphTwoColoring_get_xOne_y]
      have h1 := p.1.isLt; have h2 := p.2.isLt
      omega
    · rintro ⟨hc1, hc4⟩
      rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl
      · exact ⟨.y (1, 1), (kamalianGraph_adj_xOne_y u _).mpr (Or.inr hu1.symm), rfl⟩
      · exact ⟨.y (0, 0), (kamalianGraph_adj_xOne_y u _).mpr (Or.inl hu0.symm), rfl⟩
      · exact ⟨.y (0, 1), (kamalianGraph_adj_xOne_y u _).mpr (Or.inl hu0.symm), rfl⟩
      · exact ⟨.y (1, 0), (kamalianGraph_adj_xOne_y u _).mpr (Or.inr hu1.symm), rfl⟩
  | y p =>
    let u₀ : {q : Fin 2 × Fin 2 // q.1 < q.2} := ⟨(0, 1), by decide⟩
    have h01 : ∀ (q : Fin 2 × Fin 2), (kamalianGraph 2).Adj (.y q) (.xOne u₀) := by
      intro q
      rw [kamalianGraph_adj_y_xOne]
      rcases q with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · refine Or.inl ⟨1, 2, by decide, ?_⟩
      ext c
      simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases (kamalianGraph_adj_y_iff _ w).mp hw with rfl | ⟨u, rfl, _⟩ <;> simp
      · rintro ⟨hc1, hc2⟩
        rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
        · exact ⟨.xZero, kamalianGraph_adj_y_xZero _, rfl⟩
        · exact ⟨.xOne u₀, h01 _, rfl⟩
    · refine Or.inl ⟨2, 3, by decide, ?_⟩
      ext c
      simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases (kamalianGraph_adj_y_iff _ w).mp hw with rfl | ⟨u, rfl, _⟩ <;> simp
      · rintro ⟨hc2, hc3⟩
        rcases (by omega : c = 2 ∨ c = 3) with rfl | rfl
        · exact ⟨.xZero, kamalianGraph_adj_y_xZero _, rfl⟩
        · exact ⟨.xOne u₀, h01 _, rfl⟩
    · refine Or.inl ⟨3, 4, by decide, ?_⟩
      ext c
      simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases (kamalianGraph_adj_y_iff _ w).mp hw with rfl | ⟨u, rfl, _⟩ <;> simp
      · rintro ⟨hc3, hc4⟩
        rcases (by omega : c = 3 ∨ c = 4) with rfl | rfl
        · exact ⟨.xZero, kamalianGraph_adj_y_xZero _, rfl⟩
        · exact ⟨.xOne u₀, h01 _, rfl⟩
    · refine Or.inr ⟨2, 3, by decide, ?_⟩
      ext c
      simp only [Set.mem_sdiff, Set.mem_Icc, SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff]
      constructor
      · rintro ⟨⟨hc1, hc4⟩, hnot⟩
        have hne4 : c ≠ 4 := fun h ↦ hnot ⟨.xZero, kamalianGraph_adj_y_xZero _, by simp [h]⟩
        have hne1 : c ≠ 1 := fun h ↦ hnot ⟨.xOne u₀, h01 _, by simp [h]⟩
        omega
      · rintro ⟨hc2, hc3⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rintro ⟨w, hw, rfl⟩
        rcases (kamalianGraph_adj_y_iff _ w).mp hw with rfl | ⟨u, rfl, _⟩ <;> simp at hc2 hc3

/-- Sharpness witness: `G(2) ∈ M_4`. -/
theorem isCyclicallyIntervalTColorable_kamalianGraph_two :
    IsCyclicallyIntervalTColorable (kamalianGraph 2) 4 :=
  ⟨by decide, kamalianGraphTwoColoring, isCyclicallyIntervalColoring_kamalianGraphTwoColoring⟩

/-- Sharpness witness: `G(2) ∈ M`. -/
theorem isCyclicallyIntervalColorable_kamalianGraph_two :
    IsCyclicallyIntervalColorable (kamalianGraph 2) :=
  isCyclicallyIntervalTColorable_kamalianGraph_two.isCyclicallyIntervalColorable

end Papers.arxiv_1305_6866
