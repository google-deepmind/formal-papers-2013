module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, "An obstruction to
   subfactor principal graphs from the graph planar algebra embedding theorem", arXiv:1302.5148
   (v2), https://arxiv.org/abs/1302.5148. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_1302_5148.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1302_5148.OmegaMinusOne
import Papers.arxiv_1302_5148.OmegaPlusOne

/-!
# The obstruction in the graph planar algebra, and the Haagerup principal graph

The Main Theorem of arXiv:1302.5148v2 concerns a 3-supertransitive `II₁` subfactor whose
principal graph begins like `Γ`, with no vertex at depth 6 adjacent to both `P'` and `Q'`, and
concludes that the subfactor has the standard invariant of the Haagerup subfactor. The paper
derives it from three cited results, by a calculation in the graph planar algebra of the
principal graph. This module assembles Sections 1, 2 and 3 into that calculation; subfactors and
planar algebras themselves are not formalized.

## What the cited results provide, and how it appears here

* Jones's quadratic tangles: the planar algebra has a lowest weight rotational eigenvector `S` in
  its 4-box space, with eigenvalue `ω = ±1`, satisfying `S² = (1 - r) S + r f⁽⁴⁾` (Eq. (0.1)),
  where `r = dim P / dim Q` is `1` if `ω = -1` and `([5] + 1) / ([5] - 1)` if `ω = +1`.
* The graph planar algebra embedding theorem (Jones-Penneys; Morrison-Walker): `S` may be taken
  in the graph planar algebra of the principal graph.

  Together these appear as the hypotheses of the theorems below on a function `S : GPA4 G` on
  loops of length 8 in `G`: that it is a rotational eigenvector, that it is lowest weight, the
  two possibilities for `(ω, r)`, and Equation (0.1) on the six matrix blocks the paper uses.
* The classification of subfactors at index `(5 + √13) / 2` (Haagerup; Asaeda-Haagerup), which
  identifies the standard invariant once the index is known. This step is not formalized. In its
  place `haagerup_graph_unique` proves the remark from the introduction that the Haagerup
  principal graph is the only one beginning like `Γ` at this index.

## Main results

* `gpa_obstruction_theorem`, `gpa_obstruction_from_delta`: under the hypotheses above, `ω = -1`,
  `r = 1`, `q^8 - q^6 - q^4 - q^2 + 1 = 0`, and the index is `δ^2 = (5 + √13) / 2`.
* `haagerupGraph`, `haagerup_graph_unique`: a connected graph beginning like `Γ` that carries a
  positive eigenvector at this index with `dim 0 = 1`, `dim P = dim Q` and all dimensions at least
  `1` is isomorphic (`≃g`) to the 10-vertex Haagerup principal graph.
* `haagerup_main_theorem`: the combination of the two.
* `index_three_add_sqrt_five_obstructed`: the hypotheses cannot hold at index `3 + √5`, as used
  in the example application in the introduction.
* `haagerupGraphBeginsLikeGamma`, `haagerupGraph_connected`, `haagerupDim`, `haagerupEigen`,
  `haagerupGraph_nonvacuous`: the Haagerup principal graph begins like `Γ`, is connected, and
  carries such an eigenvector.
-/

public section

namespace Papers.arxiv_1302_5148

open scoped BigOperators

section MainGPAObstruction

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- **The obstruction in the graph planar algebra** (Sections 2 and 3 of arXiv:1302.5148v2
combined), in terms of `q > 1` with `δ = q + q⁻¹`.

Suppose `G` begins like `Γ` with no common neighbour of `P'` and `Q'`, `E` is a positive
`(q + q⁻¹)`-eigenvector with `dim 0 = 1` and `dim P = r * dim Q`, and `S` is a lowest weight
rotational eigenvector in `GPA(G)_{4,+}` with eigenvalue `ω`, where `(ω, r)` is one of the two
pairs of Lemma 1.2, satisfying Eq. (0.1) on the six matrix blocks of `𝒜`. Then `ω = -1`, `r = 1`,
`q^8 - q^6 - q^4 - q^2 + 1 = 0`, and `(q + q⁻¹)^2 = (5 + √13) / 2`.

The hypotheses on `S` are what the quadratic tangles relation and the graph planar algebra
embedding theorem provide for the principal graph of a subfactor; see the module docstring. -/
theorem gpa_obstruction_theorem (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ) {ω : ℂ}
    (hωr : (ω = -1 ∧ r = 1) ∨ (ω = 1 ∧ r = (qFive q + 1) / (qFive q - 1)))
    {S : GPA4 G} (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2_0P : SatisfiesS2Block E r S B.v0 B.vP)
    (hS2_0Q : SatisfiesS2Block E r S B.v0 B.vQ)
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP)
    (hS2_2Q : SatisfiesS2Block E r S B.v2 B.vQ)
    (hS2_PQ : SatisfiesS2Block E r S B.vP B.vQ) :
    ω = -1 ∧ r = 1 ∧
    q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0 ∧
    (q + q⁻¹) ^ 2 = (5 + Real.sqrt 13) / 2 := by
  rcases hωr with ⟨rfl, rfl⟩ | ⟨rfl, hr_eq⟩
  · have hPeqQ : E.dim B.vP = E.dim B.vQ := by simpa using hr
    have h2 := omega_neg_one_forces_haagerup B hq E hdim0 hPeqQ hrot hlw
      hS2_0P hS2_22 hS2_2P hS2_PQ
    exact ⟨rfl, rfl, h2.left, h2.right⟩
  · exfalso
    exact omega_pos_one_impossible B hq E hdim0 hr hr_eq hrot hlw
      hS2_0P hS2_0Q hS2_22 hS2_2P hS2_2Q hS2_PQ

/-- **The obstruction in the graph planar algebra**, in terms of the eigenvalue `δ`: the
statement of `gpa_obstruction_theorem`, with `[5]` the quantum integer `TauCeti.qInt ℝ δ 5`.
That `2 < δ`, and hence that `δ = q + q⁻¹` for a unique `q > 1`, follows from `BeginsLikeGamma`. -/
theorem gpa_obstruction_from_delta (B : BeginsLikeGamma G) {δ r : ℝ}
    (E : PositiveEigenvector G δ) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ) {ω : ℂ}
    (hωr : (ω = -1 ∧ r = 1) ∨
      (ω = 1 ∧ r = (TauCeti.qInt ℝ δ 5 + 1) / (TauCeti.qInt ℝ δ 5 - 1)))
    {S : GPA4 G} (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2_0P : SatisfiesS2Block E r S B.v0 B.vP)
    (hS2_0Q : SatisfiesS2Block E r S B.v0 B.vQ)
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP)
    (hS2_2Q : SatisfiesS2Block E r S B.v2 B.vQ)
    (hS2_PQ : SatisfiesS2Block E r S B.vP B.vQ) :
    ω = -1 ∧ r = 1 ∧
    (∃ q : ℝ, 1 < q ∧ δ = q + q⁻¹ ∧ q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0) ∧
    δ ^ 2 = (5 + Real.sqrt 13) / 2 := by
  have hδ : 2 < δ := B.two_lt_delta E
  rcases (existsUnique_q_gt_one hδ).exists with ⟨q, hq, rfl⟩
  rw [qInt_five_eq_qFive (zero_lt_one.trans hq).ne'] at hωr
  have hmain := gpa_obstruction_theorem B hq E hdim0 hr hωr hrot hlw
    hS2_0P hS2_0Q hS2_22 hS2_2P hS2_2Q hS2_PQ
  exact ⟨hmain.left, hmain.right.left, ⟨q, hq, rfl, hmain.right.right.left⟩,
    hmain.right.right.right⟩

/-- **The obstruction at index `3 + √5`** (the example application in the introduction of
arXiv:1302.5148v2): no graph beginning like `Γ`, with no common neighbour of `P'` and `Q'`, and
with index `δ^2 = 3 + √5` satisfies the hypotheses of `gpa_obstruction_from_delta`.

The introduction applies this to one particular pair of principal graphs at index `3 + √5`.
That pair is not encoded here; it begins like `Γ`, and its four vertices at depth 6 are each
adjacent to only one of `P'` and `Q'`. -/
theorem index_three_add_sqrt_five_obstructed (B : BeginsLikeGamma G) {δ r : ℝ}
    (hidx : δ ^ 2 = 3 + Real.sqrt 5)
    (E : PositiveEigenvector G δ) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ) {ω : ℂ}
    (hωr : (ω = -1 ∧ r = 1) ∨
      (ω = 1 ∧ r = (TauCeti.qInt ℝ δ 5 + 1) / (TauCeti.qInt ℝ δ 5 - 1)))
    {S : GPA4 G} (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2_0P : SatisfiesS2Block E r S B.v0 B.vP)
    (hS2_0Q : SatisfiesS2Block E r S B.v0 B.vQ)
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP)
    (hS2_2Q : SatisfiesS2Block E r S B.v2 B.vQ)
    (hS2_PQ : SatisfiesS2Block E r S B.vP B.vQ) : False := by
  have h := (gpa_obstruction_from_delta B E hdim0 hr hωr hrot hlw
    hS2_0P hS2_0Q hS2_22 hS2_2P hS2_2Q hS2_PQ).right.right.right
  have heq : 3 + Real.sqrt 5 = (5 + Real.sqrt 13) / 2 := hidx.symm.trans h
  have h1 : 1 + 2 * Real.sqrt 5 = Real.sqrt 13 := by linarith
  have hsq : (1 + 2 * Real.sqrt 5) ^ 2 = 13 := by
    rw [h1, Real.sq_sqrt (by norm_num)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

end MainGPAObstruction

section HaagerupGraph

/-- Adjacency predicate on `Fin 10` for the 10-vertex Haagerup principal graph (star with three
arms of length 3 from vertex `3`: `0-1-2-3`, `3-4-5-6`, `3-7-8-9`). -/
@[expose] def haagerupAdj (i j : Fin 10) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
  (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
  (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨
  (i = 3 ∧ j = 7) ∨ (i = 7 ∧ j = 3) ∨
  (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) ∨
  (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8)

instance : DecidableRel haagerupAdj := fun i j ↦ by
  unfold haagerupAdj; infer_instance

/-- The 10-vertex principal graph of the Haagerup subfactor: a star with three arms of length 3
emanating from the triple point vertex `3` (`0-1-2-3`, `3-4-5-6`, `3-7-8-9`). -/
@[expose] def haagerupGraph : SimpleGraph (Fin 10) where
  Adj := haagerupAdj
  symm := by
    have h : ∀ i j : Fin 10, haagerupAdj i j → haagerupAdj j i := by decide
    exact ⟨h⟩
  loopless := by
    have h : ∀ i : Fin 10, ¬haagerupAdj i i := by decide
    exact ⟨h⟩

instance : DecidableRel haagerupGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (haagerupAdj i j))

/-- If `x` has dimension `q + q⁻¹` and a neighbor `y` of dimension
`q^2 + 1 + q^(-2)`, and every vertex has dimension `≥ 1`, then `x` has a unique other neighbor
`z ≠ y`, with `dim(z) = 1` and unique neighbor `x`. -/
private lemma unique_leaf_neighbor {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim_ge : ∀ v, 1 ≤ E.dim v)
    {x y : V} (hxy : G.Adj x y)
    (hdx : E.dim x = q + q⁻¹) (hdy : E.dim y = q ^ 2 + 1 + q ^ (-2 : ℤ)) :
    ∃ z : V, z ≠ y ∧ G.Adj x z ∧ E.dim z = 1 ∧
      (∀ w, G.Adj x w ↔ w = y ∨ w = z) ∧ (∀ w, G.Adj z w ↔ w = x) := by
  classical
  have hq0 : q ≠ 0 := by linarith
  have hy_mem : y ∈ G.neighborSet x := (G.mem_neighborSet x y).mpr hxy
  let yS : G.neighborSet x := ⟨y, hy_mem⟩
  let S : Finset (G.neighborSet x) := Finset.univ.erase yS
  have hsum_S : ∑ u ∈ S, E.dim u.val = 1 := by
    have heig := E.eigen x
    have hsplit : ∑ u : G.neighborSet x, E.dim u.val = E.dim y + ∑ u ∈ S, E.dim u.val := by
      rw [← Finset.add_sum_erase Finset.univ (fun u : G.neighborSet x ↦ E.dim u.val)
        (Finset.mem_univ yS)]
    rw [hsplit, hdx, hdy] at heig
    have hcalc : (q + q⁻¹) * (q + q⁻¹) = (q ^ 2 + 1 + q ^ (-2 : ℤ)) + 1 := by
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      field_simp [hq0]; ring
    linarith
  have hcard_le : (S.card : ℝ) ≤ 1 := by
    have hle : ∑ _u ∈ S, (1 : ℝ) ≤ ∑ u ∈ S, E.dim u.val :=
      Finset.sum_le_sum fun u _ ↦ hdim_ge u.val
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hsum_S] at hle
    exact hle
  have hcard_pos : 0 < S.card := by
    by_contra h0
    have hcard0 : S.card = 0 := Nat.eq_zero_of_not_pos h0
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hSempty, Finset.sum_empty] at hsum_S
    norm_num at hsum_S
  have hcard_one : S.card = 1 := by
    have hleN : S.card ≤ 1 := by exact_mod_cast hcard_le
    omega
  rcases Finset.card_eq_one.mp hcard_one with ⟨⟨z, hz_mem⟩, hSeq⟩
  have hzx : G.Adj x z := (G.mem_neighborSet x z).mp hz_mem
  have hzy : z ≠ y := by
    intro h
    have hm : (⟨z, hz_mem⟩ : G.neighborSet x) ∈ S := by
      rw [hSeq]; exact Finset.mem_singleton_self _
    have hne : (⟨z, hz_mem⟩ : G.neighborSet x) ≠ yS := Finset.ne_of_mem_erase hm
    exact hne (Subtype.ext h)
  have hdz : E.dim z = 1 := by
    rw [hSeq, Finset.sum_singleton] at hsum_S
    exact hsum_S
  have hx_nb : ∀ w, G.Adj x w ↔ w = y ∨ w = z := by
    intro w
    constructor
    · intro hw
      by_cases hwy : w = y
      · exact Or.inl hwy
      · right
        have hwm : w ∈ G.neighborSet x := (G.mem_neighborSet x w).mpr hw
        have hmemS : (⟨w, hwm⟩ : G.neighborSet x) ∈ S :=
          Finset.mem_erase.mpr ⟨fun h ↦ hwy (congrArg Subtype.val h), Finset.mem_univ _⟩
        rw [hSeq, Finset.mem_singleton] at hmemS
        exact congrArg Subtype.val hmemS
    · rintro (rfl | rfl)
      · exact hxy
      · exact hzx
  have hz_nb : ∀ w, G.Adj z w ↔ w = x := by
    intro w
    constructor
    · intro hw
      by_contra hwx
      have hx_mem : x ∈ G.neighborSet z := (G.mem_neighborSet z x).mpr hzx.symm
      have hw_mem : w ∈ G.neighborSet z := (G.mem_neighborSet z w).mpr hw
      let xS : G.neighborSet z := ⟨x, hx_mem⟩
      let wS : G.neighborSet z := ⟨w, hw_mem⟩
      have heigz := E.eigen z
      have hsplit : ∑ u : G.neighborSet z, E.dim u.val =
          E.dim x + ∑ u ∈ Finset.univ.erase xS, E.dim u.val := by
        rw [← Finset.add_sum_erase Finset.univ (fun u : G.neighborSet z ↦ E.dim u.val)
          (Finset.mem_univ xS)]
      rw [hsplit, hdz, mul_one, hdx] at heigz
      have hrest0 : ∑ u ∈ Finset.univ.erase xS, E.dim u.val = 0 := by linarith
      have hwm : wS ∈ Finset.univ.erase xS :=
        Finset.mem_erase.mpr ⟨fun h ↦ hwx (congrArg Subtype.val h), Finset.mem_univ _⟩
      have hle : E.dim w ≤ ∑ u ∈ Finset.univ.erase xS, E.dim u.val :=
        Finset.single_le_sum (f := fun u : G.neighborSet z ↦ E.dim u.val)
          (fun u _ ↦ le_of_lt (E.pos u.val)) hwm
      linarith [E.pos w]
    · rintro rfl; exact hzx.symm
  exact ⟨z, hzy, hzx, hdz, hx_nb, hz_nb⟩

/-- At a root of `q^8 - q^6 - q^4 - q^2 + 1 = 0` with `dim P = dim Q`, Lemma 1.1 simplifies the
dimensions of `P`, `Q`, `P'`, `Q'` to `q^2 + 1 + q^(-2)` and `q + q⁻¹`. -/
private lemma haagerup_dims_at_root {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (B : BeginsLikeGamma G)
    {q : ℝ} (hq0 : q ≠ 0) (hpoly : q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) :
    E.dim B.vP = q ^ 2 + 1 + q ^ (-2 : ℤ) ∧
    E.dim B.vQ = q ^ 2 + 1 + q ^ (-2 : ℤ) ∧
    E.dim B.vP' = q + q⁻¹ ∧
    E.dim B.vQ' = q + q⁻¹ := by
  rcases lemma1_dimensions B hq0 E hdim0 (r := 1) (by simpa using hr) with
    ⟨_, _, _, _, hdP, _, hdP', hdQ'⟩
  have hP : E.dim B.vP = q ^ 2 + 1 + q ^ (-2 : ℤ) := by
    rw [hdP]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]
    linear_combination hpoly
  have hP' : E.dim B.vP' = q + q⁻¹ := by
    rw [hdP']
    simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]
    linear_combination (q ^ 2 + 1) * hpoly
  have hQ' : E.dim B.vQ' = q + q⁻¹ := by
    rw [hdQ']
    simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]
    linear_combination (q ^ 2 + 1) * hpoly
  exact ⟨hP, hr ▸ hP, hP', hQ'⟩

/-- Any leaf `z` whose unique neighbor `y` lies outside `[v0, v1, v2, v3, vP, vQ]` is distinct
from all eight initial vertices of `BeginsLikeGamma`, because each of those eight vertices has
at least one neighbor in `[v0, v1, v2, v3, vP, vQ]`. -/
private lemma leaf_not_mem_initial8 {V : Type*} {G : SimpleGraph V} (B : BeginsLikeGamma G)
    {z y : V} (hnb : ∀ w, G.Adj z w ↔ w = y)
    (hy : y ∉ [B.v0, B.v1, B.v2, B.v3, B.vP, B.vQ]) :
    z ∉ [B.v0, B.v1, B.v2, B.v3, B.vP, B.vQ, B.vP', B.vQ'] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy ⊢
  rcases hy with ⟨hy0, hy1, hy2, hy3, hyP, hyQ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact hy1 ((hnb B.v1).mp B.adj_01).symm
  · rintro rfl; exact hy0 ((hnb B.v0).mp B.adj_01.symm).symm
  · rintro rfl; exact hy1 ((hnb B.v1).mp B.adj_12.symm).symm
  · rintro rfl; exact hy2 ((hnb B.v2).mp B.adj_23.symm).symm
  · rintro rfl; exact hy3 ((hnb B.v3).mp B.adj_3P.symm).symm
  · rintro rfl; exact hy3 ((hnb B.v3).mp B.adj_3Q.symm).symm
  · rintro rfl; exact hyP ((hnb B.vP).mp B.adj_PP'.symm).symm
  · rintro rfl; exact hyQ ((hnb B.vQ).mp B.adj_QQ'.symm).symm

/-- An injective map `f : α → V` from a nonempty graph `H` into a connected graph `G` that
characterizes all `G`-neighbors of `f i` as the `f`-images of `H`-neighbors of `i` is a graph
isomorphism `H ≃g G`. -/
private lemma graphIso_of_adj_closed {α V : Type*} [Nonempty α] {H : SimpleGraph α}
    {G : SimpleGraph V} (hconn : G.Connected) (f : α → V) (hinj : Function.Injective f)
    (hnb : ∀ i w, G.Adj (f i) w ↔ ∃ j, H.Adj i j ∧ w = f j) :
    Nonempty (H ≃g G) := by
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have hwalk : ∀ {u v : V}, G.Walk u v → u ∈ Set.range f → v ∈ Set.range f := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | cons hadj _ ih =>
        rcases hu with ⟨i, rfl⟩
        rcases (hnb i _).mp hadj with ⟨j, _, rfl⟩
        exact ih ⟨j, rfl⟩
    exact hwalk (hconn (f a₀) w).some ⟨a₀, rfl⟩
  have hadj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j := by
    intro i j
    rw [hnb]
    constructor
    · rintro ⟨k, hk, hjk⟩
      exact hinj hjk ▸ hk
    · intro hij
      exact ⟨j, hij, rfl⟩
  exact ⟨{ Equiv.ofBijective f ⟨hinj, hsurj⟩ with map_rel_iff' := hadj _ _ }⟩

/-- **Uniqueness of the Haagerup principal graph** (introduction of arXiv:1302.5148v2: "the
only principal graph extending the one we have specified up to depth 5 that has this index is the
principal graph of the Haagerup subfactor").

If `G` is a connected locally finite graph beginning like `Γ`, with no common neighbour of `P'`
and `Q'`, and `E` is a positive `(q + q⁻¹)`-eigenvector, where `q > 1` and
`q^8 - q^6 - q^4 - q^2 + 1 = 0`, with `dim 0 = 1`, `dim P = dim Q` and `1 ≤ dim v` for all `v`,
then `G` is isomorphic to `haagerupGraph`.

The bound `1 ≤ dim v` holds for the dimension function of a principal graph. Some such
hypothesis is needed: an infinite locally finite graph can carry positive eigenvectors that are
not dimension functions. -/
theorem haagerup_graph_unique {V : Type*} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (hconn : G.Connected) (B : BeginsLikeGamma G)
    {q : ℝ} (hq : 1 < q) (hpoly : q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) (hdim_ge : ∀ v, 1 ≤ E.dim v) :
    Nonempty (haagerupGraph ≃g G) := by
  rcases haagerup_dims_at_root B (by linarith) hpoly E hdim0 hr with
    ⟨hP_eq, hQ_eq, hP'_eq, hQ'_eq⟩
  rcases unique_leaf_neighbor hq E hdim_ge B.adj_PP'.symm hP'_eq hP_eq with
    ⟨vP'', _, hadj_P'P'', _, hnb_P', hnb_P''⟩
  rcases unique_leaf_neighbor hq E hdim_ge B.adj_QQ'.symm hQ'_eq hQ_eq with
    ⟨vQ'', _, hadj_Q'Q'', _, hnb_Q', hnb_Q''⟩
  have hnodup8 := B.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup8
  rcases hnodup8 with ⟨⟨_, _, _, _, _, h0P', h0Q'⟩, ⟨_, _, _, _, h1P', h1Q'⟩,
    ⟨_, _, _, h2P', h2Q'⟩, ⟨_, _, h3P', h3Q'⟩, ⟨_, hPP', hPQ'⟩, ⟨hQP', hQQ'⟩, _, _⟩
  have hP'_not6 : B.vP' ∉ [B.v0, B.v1, B.v2, B.v3, B.vP, B.vQ] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm h0P', Ne.symm h1P', Ne.symm h2P', Ne.symm h3P', Ne.symm hPP', Ne.symm hQP'⟩
  have hQ'_not6 : B.vQ' ∉ [B.v0, B.v1, B.v2, B.v3, B.vP, B.vQ] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm h0Q', Ne.symm h1Q', Ne.symm h2Q', Ne.symm h3Q', Ne.symm hPQ', Ne.symm hQQ'⟩
  have hvP''_not8 := leaf_not_mem_initial8 B hnb_P'' hP'_not6
  have hvQ''_not8 := leaf_not_mem_initial8 B hnb_Q'' hQ'_not6
  have hvP''_ne_Q'' : vP'' ≠ vQ'' := fun h ↦ B.no_common_depth6 vP'' hadj_P'P'' (h ▸ hadj_Q'Q'')
  let L10 : List V := [B.v0, B.v1, B.v2, B.v3, B.vP, B.vP', vP'', B.vQ, B.vQ', vQ'']
  have hnodup10 : L10.Nodup := by
    have hperm : L10.Perm (vQ'' :: vP'' :: [B.v0, B.v1, B.v2, B.v3, B.vP, B.vQ, B.vP', B.vQ']) :=
      List.Perm.trans
        (List.perm_middle (l₁ := [B.v0, B.v1, B.v2, B.v3, B.vP, B.vP', vP'', B.vQ, B.vQ'])
          (l₂ := []) (a := vQ''))
        (List.Perm.cons vQ''
          (List.Perm.trans
            (List.perm_middle (l₁ := [B.v0, B.v1, B.v2, B.v3, B.vP, B.vP'])
              (l₂ := [B.vQ, B.vQ']) (a := vP''))
            (List.Perm.cons vP''
              (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
                (List.Perm.cons _ (List.Perm.swap B.vQ B.vP' [B.vQ'])))))))))
    rw [hperm.nodup_iff, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, hvP''_not8, B.distinct⟩
    rw [List.mem_cons, not_or]
    exact ⟨hvP''_ne_Q''.symm, hvQ''_not8⟩
  let f : Fin 10 → V := fun i ↦ L10.get (i.cast rfl)
  have hinj : Function.Injective f := fun _ _ hij ↦
    Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnodup10) hij))
  have h1 : ∀ (i a : Fin 10), (∀ j, haagerupAdj i j ↔ j = a) →
      (∀ w, G.Adj (f i) w ↔ w = f a) →
      ∀ w, G.Adj (f i) w ↔ ∃ j, haagerupGraph.Adj i j ∧ w = f j := by
    intro i a hH hG w
    rw [hG]; simp only [haagerupGraph, hH, exists_eq_left]
  have h2 : ∀ (i a b : Fin 10), (∀ j, haagerupAdj i j ↔ j = a ∨ j = b) →
      (∀ w, G.Adj (f i) w ↔ w = f a ∨ w = f b) →
      ∀ w, G.Adj (f i) w ↔ ∃ j, haagerupGraph.Adj i j ∧ w = f j := by
    intro i a b hH hG w
    rw [hG]; simp only [haagerupGraph, hH, or_and_right, exists_or, exists_eq_left]
  have h3 : ∀ (i a b c : Fin 10), (∀ j, haagerupAdj i j ↔ j = a ∨ j = b ∨ j = c) →
      (∀ w, G.Adj (f i) w ↔ w = f a ∨ w = f b ∨ w = f c) →
      ∀ w, G.Adj (f i) w ↔ ∃ j, haagerupGraph.Adj i j ∧ w = f j := by
    intro i a b c hH hG w
    rw [hG]; simp only [haagerupGraph, hH, or_and_right, exists_or, exists_eq_left]
  refine graphIso_of_adj_closed hconn f hinj fun i w ↦ ?_
  fin_cases i
  · exact h1 0 1 (by decide) B.adj_v0 w
  · exact h2 1 0 2 (by decide) B.adj_v1 w
  · exact h2 2 1 3 (by decide) B.adj_v2 w
  · exact h3 3 2 4 7 (by decide) B.adj_v3 w
  · exact h2 4 3 5 (by decide) B.adj_vP w
  · exact h2 5 4 6 (by decide) hnb_P' w
  · exact h1 6 5 (by decide) hnb_P'' w
  · exact h2 7 3 8 (by decide) B.adj_vQ w
  · exact h2 8 7 9 (by decide) hnb_Q' w
  · exact h1 9 8 (by decide) hnb_Q'' w

/-- **The Main Theorem of arXiv:1302.5148v2, in the graph planar algebra.**
Under the hypotheses of `gpa_obstruction_from_delta`, if moreover `G` is connected and
`1 ≤ dim v` for all `v`, then `ω = -1`, `r = 1`, the index is `δ^2 = (5 + √13) / 2`, and `G` is
isomorphic to the Haagerup principal graph.

The paper's Main Theorem is about subfactors, and concludes that the standard invariant is that
of the Haagerup subfactor. Passing from a subfactor to the hypotheses here, and from the
principal graph to the standard invariant, uses cited results that are not formalized; see the
module docstring. -/
theorem haagerup_main_theorem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (hconn : G.Connected) (B : BeginsLikeGamma G) {δ r : ℝ}
    (E : PositiveEigenvector G δ) (hdim0 : E.dim B.v0 = 1) (hdim_ge : ∀ v, 1 ≤ E.dim v)
    (hr : E.dim B.vP = r * E.dim B.vQ) {ω : ℂ}
    (hωr : (ω = -1 ∧ r = 1) ∨
      (ω = 1 ∧ r = (TauCeti.qInt ℝ δ 5 + 1) / (TauCeti.qInt ℝ δ 5 - 1)))
    {S : GPA4 G} (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim)
    (hS2_0P : SatisfiesS2Block E r S B.v0 B.vP)
    (hS2_0Q : SatisfiesS2Block E r S B.v0 B.vQ)
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP)
    (hS2_2Q : SatisfiesS2Block E r S B.v2 B.vQ)
    (hS2_PQ : SatisfiesS2Block E r S B.vP B.vQ) :
    ω = -1 ∧ r = 1 ∧ δ ^ 2 = (5 + Real.sqrt 13) / 2 ∧ Nonempty (haagerupGraph ≃g G) := by
  rcases gpa_obstruction_from_delta B E hdim0 hr hωr hrot hlw
      hS2_0P hS2_0Q hS2_22 hS2_2P hS2_2Q hS2_PQ with
    ⟨hω, hr1, ⟨q, hq, rfl, hpoly⟩, hidx⟩
  have hPeqQ : E.dim B.vP = E.dim B.vQ := by rw [hr, hr1, one_mul]
  exact ⟨hω, hr1, hidx, haagerup_graph_unique hconn B hq hpoly E hdim0 hPeqQ hdim_ge⟩

end HaagerupGraph

section NonVacuityWitnesses

/-- Non-vacuity witness: `haagerupGraph` satisfies `BeginsLikeGamma`. -/
@[expose] def haagerupGraphBeginsLikeGamma : BeginsLikeGamma haagerupGraph where
  v0 := 0
  v1 := 1
  v2 := 2
  v3 := 3
  vP := 4
  vQ := 7
  vP' := 5
  vQ' := 8
  distinct := by decide
  adj_v0 := by decide
  adj_v1 := by decide
  adj_v2 := by decide
  adj_v3 := by decide
  adj_vP := by decide
  adj_vQ := by decide
  no_common_depth6 := by decide

/-- Non-vacuity witness: `haagerupGraph` is connected. -/
theorem haagerupGraph_connected : haagerupGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach0 : ∀ w : Fin 10, haagerupGraph.Reachable 0 w := by
    intro w
    have e01 : haagerupGraph.Adj 0 1 := by decide
    have e12 : haagerupGraph.Adj 1 2 := by decide
    have e23 : haagerupGraph.Adj 2 3 := by decide
    have e34 : haagerupGraph.Adj 3 4 := by decide
    have e45 : haagerupGraph.Adj 4 5 := by decide
    have e56 : haagerupGraph.Adj 5 6 := by decide
    have e37 : haagerupGraph.Adj 3 7 := by decide
    have e78 : haagerupGraph.Adj 7 8 := by decide
    have e89 : haagerupGraph.Adj 8 9 := by decide
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact e01.reachable
    · exact e01.reachable.trans e12.reachable
    · exact (e01.reachable.trans e12.reachable).trans e23.reachable
    · exact ((e01.reachable.trans e12.reachable).trans e23.reachable).trans e34.reachable
    · exact (((e01.reachable.trans e12.reachable).trans e23.reachable).trans e34.reachable).trans
        e45.reachable
    · exact ((((e01.reachable.trans e12.reachable).trans e23.reachable).trans e34.reachable).trans
        e45.reachable).trans e56.reachable
    · exact ((e01.reachable.trans e12.reachable).trans e23.reachable).trans e37.reachable
    · exact (((e01.reachable.trans e12.reachable).trans e23.reachable).trans e37.reachable).trans
        e78.reachable
    · exact ((((e01.reachable.trans e12.reachable).trans e23.reachable).trans e37.reachable).trans
        e78.reachable).trans e89.reachable
  exact (hreach0 u).symm.trans (hreach0 v)

/-- Vertex dimensions of `haagerupGraph` as functions of `δ`:
`1` on leaves `{0, 6, 9}`, `δ` on `{1, 5, 8}`, `δ^2 - 1` on `{2, 4, 7}`,
and `δ * (δ^2 - 2)` on the triple point `3`. -/
@[expose] def haagerupDim (δ : ℝ) : Fin 10 → ℝ
  | 0 => 1
  | 1 => δ
  | 2 => δ ^ 2 - 1
  | 3 => δ * (δ ^ 2 - 2)
  | 4 => δ ^ 2 - 1
  | 5 => δ
  | 6 => 1
  | 7 => δ ^ 2 - 1
  | 8 => δ
  | 9 => 1

/-- At the Haagerup root `q₀ > 1`, `t = (q₀ + q₀⁻¹)^2` satisfies `t^2 = 5 * t - 3` and `4 < t`. -/
lemma haagerup_t_props {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0) :
    ((q₀ + q₀⁻¹) ^ 2) ^ 2 = 5 * (q₀ + q₀⁻¹) ^ 2 - 3 ∧ 4 < (q₀ + q₀⁻¹) ^ 2 := by
  have hidx : (q₀ + q₀⁻¹) ^ 2 = (5 + Real.sqrt 13) / 2 := (lemma9_index_eq hq₀ hpoly).right
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h3lt : (3 : ℝ) < Real.sqrt 13 := by
    nlinarith [Real.sqrt_nonneg 13]
  constructor
  · rw [hidx]; nlinarith [hsq13]
  · rw [hidx]; linarith

/-- Explicit sum over the neighbors of a vertex in `haagerupGraph`. -/
lemma sum_haagerup_neighbors {M : Type*} [AddCommMonoid M] (v : Fin 10)
    (f : Fin 10 → M) :
    ∑ u : haagerupGraph.neighborSet v, f u.val =
      ∑ w : Fin 10, if haagerupAdj v w then f w else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ ↦ u.val)
    (fun u _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (haagerupGraph.mem_neighborSet v u.val).mp u.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (haagerupGraph.mem_neighborSet v w).mpr (Finset.mem_filter.mp hw).right⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Expanding a sum over `Fin 10` into 10 explicit summands. -/
private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ w : Fin 10, f w =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- All vertex dimensions of `haagerupDim (q₀ + q₀⁻¹)` are at least `1`. -/
lemma haagerupDim_ge_one {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0) (v : Fin 10) :
    1 ≤ haagerupDim (q₀ + q₀⁻¹) v := by
  have hδgt2 : 2 < q₀ + q₀⁻¹ := by
    have hqpos : 0 < q₀ := by linarith
    have hqne : q₀ ≠ 0 := by linarith
    have hsq : 0 < (q₀ - 1) ^ 2 := by nlinarith
    have : (q₀ + q₀⁻¹ - 2) * q₀ = (q₀ - 1) ^ 2 := by field_simp [hqne]; ring
    nlinarith
  have htgt4 : 4 < (q₀ + q₀⁻¹) ^ 2 := (haagerup_t_props hq₀ hpoly).right
  fin_cases v <;> simp only [haagerupDim] <;> nlinarith

/-- The explicit positive `(q₀ + q₀⁻¹)`-eigenvector on `haagerupGraph` at the Haagerup root
`q₀ > 1`. -/
noncomputable def haagerupEigen {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0) :
    PositiveEigenvector haagerupGraph (q₀ + q₀⁻¹) where
  dim := haagerupDim (q₀ + q₀⁻¹)
  pos v := lt_of_lt_of_le one_pos (haagerupDim_ge_one hq₀ hpoly v)
  eigen v := by
    set δ : ℝ := q₀ + q₀⁻¹
    have ht : (δ ^ 2) ^ 2 = 5 * δ ^ 2 - 3 := (haagerup_t_props hq₀ hpoly).left
    rw [sum_haagerup_neighbors, sum_fin10]
    fin_cases v
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero, zero_add]; simp only [haagerupDim]
      linear_combination -ht
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring
    · simp +decide only [↓reduceIte, add_zero]; simp only [haagerupDim]; ring

@[simp]
lemma haagerupEigen_dim {q₀ : ℝ} (hq₀ : 1 < q₀)
    (hpoly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0) (v : Fin 10) :
    (haagerupEigen hq₀ hpoly).dim v = haagerupDim (q₀ + q₀⁻¹) v := by rfl

/-- Non-vacuity witness: `haagerupGraph` admits a positive `(q₀ + q₀⁻¹)`-eigenvector `E` at the
unique Haagerup root `q₀ > 1`, with `E.dim 0 = 1`, `E.dim 4 = E.dim 7`, and `∀ v, 1 ≤ E.dim v`. -/
theorem haagerupGraph_nonvacuous :
    ∃ (q₀ : ℝ) (E : PositiveEigenvector haagerupGraph (q₀ + q₀⁻¹)),
      1 < q₀ ∧ q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0 ∧
      E.dim haagerupGraphBeginsLikeGamma.v0 = 1 ∧
      E.dim haagerupGraphBeginsLikeGamma.vP = E.dim haagerupGraphBeginsLikeGamma.vQ ∧
      (∀ v, 1 ≤ E.dim v) := by
  rcases lemma9_four_real_roots.exists with ⟨q₀, hq₀_gt1, hpoly, _, _, _⟩
  exact ⟨q₀, haagerupEigen hq₀_gt1 hpoly, hq₀_gt1, hpoly, rfl, rfl,
    haagerupDim_ge_one hq₀_gt1 hpoly⟩

end NonVacuityWitnesses

end Papers.arxiv_1302_5148
