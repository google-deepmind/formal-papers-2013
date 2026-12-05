module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import Papers.arxiv_1312_0263.GraphSetup

/-!
# Network and Dual Distributed Optimization Applications (`arXiv:1312.0263v1`)

Network-structured and dual distributed optimization reformulations from Chapter 4 of João F. C.
Mota, *Communication-Efficient Algorithms For Distributed Optimization* (`arXiv:1312.0263v1`, Public
Domain), proved under standard Lean axioms: skew-symmetric and symmetric oriented-edge dual
identities, row-partitioned Reversed Lasso, Coupled Network Utility Maximization (NUM), standard
logarithmic NUM duality and bipartite star-shapedness, and directed network-flow problems (arc-sum
decomposition, `EReal` recast, star-shapedness, node-arc incidence conservation, and quadratic /
Kleinrock M/M/1 queueing-delay arc costs).

## Main declarations

- **Oriented-edge dual identities, Reversed Lasso, and Coupled NUM**:
  `orientedEdgeExt`, `orientedEdgeSymExt`, `sum_orientedEdge_inner_eq`,
  `sum_orientedEdge_inner_eq_symm`, `reversedLassoRowGeneralObj`, `reversedLassoRowManipObj`,
  `reversedLassoRow_primal_equiv`, `reversedLassoRowDualNodeObj`, `reversedLassoRow_weak_duality`,
  `coupledNum_primal_equiv`, `coupledNumDualNodeObj`, `coupledNum_weak_duality`,
  `edgeDual_doubleSign_counterexample`, `coupledNum_muSign_counterexample`.
- **Network Utility Maximization (NUM)**:
  `numDual_le`, `numDual_eq_iff`, `isGreatest_numDual`, `isUniqueMaxOn_numDual`,
  `num_weak_duality`, `numBipartiteGraph`, `numVarSets`, `isStarShapedVariable_numBipartite`,
  `numDualNodeObj`, `sum_numDualNodeObj_eq`.
- **Network Flow problems and concrete arc-cost scenarios**:
  `networkFlow_sum_decomp`, `networkFlow_recast`, `networkFlowGraph`, `networkFlowVarSets`,
  `varNodes_networkFlowVarSets`, `card_varNodes_networkFlowVarSets`,
  `isStarShapedVariable_networkFlow`, `arcIncidenceMatrix`, `arcIncidenceMatrix_mulVec_apply`,
  `sum_arcIncidenceMatrix_mulVec_eq_zero`, `networkFlowQuadCost`,
  `strictConvexOn_networkFlowQuadCost`, `convexOn_networkFlowQuadCost`,
  `convexOn_sum_networkFlowQuadCost`, `networkFlowDelayCost`,
  `strictConvexOn_networkFlowDelayCost`, `convexOn_networkFlowDelayCost`,
  `networkFlowNodeSubprobObj`, `convexOn_networkFlowNodeSubprobObj`.

## Source correspondence

- `02-MainMatter/partialClass.tex`: Section `Sec:PartialApplications` (`Eq:ReversedLassoGeneral`,
  `Eq:ReversedLassoGeneralManip`, `Eq:ReversedLassoGeneralManipFin`, `Eq:ReversedLassoGeneralMConj`,
  `SubFig:TCPBipartite`, `Eq:NUM`, `Eq:DualNUM`, `Eq:NUMCoupled`, `Eq:NUMCoupled2`,
  `Eq:DualCoupledNUM`, `Eq:NetworkFlow`) and Section `Sec:PartialExpResults`
  (`Eq:NetworkFlowScen1`, `Eq:NetworkFlowScen2`, `Eq:NetFlowEachNode`).

## Formalization notes

Two statement discrepancies in `02-MainMatter/partialClass.tex` (`arXiv:1312.0263v1`) are witnessed
on connected multi-node networks satisfying all standing assumptions and repaired:
1. **Oriented-edge double negation (Eq. (4.10), lines 321 & 323; Eq. (4.15), lines 481, 485 &
   487)**: Skew-symmetric extension `λ_{ij} = -λ_{ji}` (`i > j`) combined with an extra
   `sign(p - j)` or `sign(j - p)` factor yields `±λ_{01}(x_0 + x_1)` on `⊤ : SimpleGraph (Fin 2)`
   (`edgeDual_doubleSign_counterexample`). Repaired in `sum_orientedEdge_inner_eq`,
   `reversedLassoRow_weak_duality`, and `coupledNum_weak_duality`.
2. **Coupled-NUM `μ` sign (Eq. (4.15), line 481)**: Maximization subject to `∑_p g_p ≤ c` with
   `μ ≥ 0` requires `+ μᵀ(c / P - g_p)` rather than `+ μᵀ(g_p - c / P)`. On the connected
   positive-degree 2-node network `⊤ : SimpleGraph (Fin 2)` with `S _ = Finset.univ`,
   `U_p(y) = -y_p²`, `g_p(t) = t`, `c = 2`, Slater-feasible `xFeas = 0` (`0 + 0 < 2`), `μ = 1`,
   and `λ = 0` (`coupledNum_muSign_counterexample`), the written dual sum evaluates to `-3/2 < 0`
   (violating weak duality against primal objective `0`), whereas the repaired
   `coupledNumDualNodeObj` sum evaluates to `5/2 ≥ 0`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma sum_ne_bot_of_forall {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_add_indicator_eq_top {P E : Type*} [Fintype P] (h : P → EReal)
    (hne : ∀ p, h p ≠ ⊥) (S : P → Set E) (x : E) {p₀ : P} (hp₀ : x ∉ S p₀) :
    (∑ p : P, (h p + TauCeti.erealIndicator (S p) x)) = ⊤ := by
  classical
  have hp : h p₀ + TauCeti.erealIndicator (S p₀) x = ⊤ := by
    rw [TauCeti.erealIndicator_of_notMem hp₀, EReal.add_top_of_ne_bot (hne p₀)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀), hp, EReal.top_add_of_ne_bot]
  exact sum_ne_bot_of_forall _ _ fun p _ ↦
    EReal.add_ne_bot_iff.mpr ⟨hne p, TauCeti.erealIndicator_ne_bot _ _⟩

private lemma sq_combo_diff (x y α β : ℝ) (hαβ : α + β = 1) :
    α * x ^ 2 + β * y ^ 2 - (α * x + β * y) ^ 2 = α * β * (x - y) ^ 2 := by
  rw [show α = 1 - β by linarith]; ring

private lemma sum_neighborFinset_filter_eq_sum_ite {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → V → Prop) [∀ p j, Decidable (P p j)]
    (g : V → V → M) (p : V) :
    ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ P p j), g p j =
      ∑ j : V, if P p j ∧ G.Adj p j then g p j else 0 := by
  rw [Finset.sum_filter, ← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset, and_comm]) fun _ _ ↦ rfl

private lemma sum_orientedEdge_eq_sum_lt {V M : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → V → M) :
    ∑ e : OrientedEdge G, g e.1.1 e.1.2 =
      ∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ p < j), g p j := by
  have hprod : ∑ e : OrientedEdge G, g e.1.1 e.1.2 =
      ∑ p : V, ∑ j : V, if p < j ∧ G.Adj p j then g p j else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_bij (fun e _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.lt, e.adj⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  rw [hprod]
  exact Finset.sum_congr rfl fun p _ ↦
    (sum_neighborFinset_filter_eq_sum_ite G (· < ·) g p).symm

private lemma sum_orientedEdge_eq_sum_gt {V M : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → V → M) :
    ∑ e : OrientedEdge G, g e.1.1 e.1.2 =
      ∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), g j p := by
  rw [sum_orientedEdge_eq_sum_lt G g]
  simp_rw [sum_neighborFinset_filter_eq_sum_ite]
  have h2 : ∀ p : V, ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), g j p =
      ∑ j : V, if j < p ∧ G.Adj p j then g j p else 0 :=
    fun p ↦ sum_neighborFinset_filter_eq_sum_ite G (fun a b ↦ b < a) (fun _ j ↦ g j p) p
  simp_rw [h2]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ by simp [G.adj_comm]

/-! ### 1. Reversed Lasso with Row Partition and Coupled NUM -/

section OrientedEdgeDual

section ExtDefs
variable {V H : Type*} [LinearOrder V] [Zero H]

/-- Skew-symmetric extension of an oriented-edge multiplier `lam : OrientedEdge G → H` to all
vertex pairs `(p, j)` by setting `λ_{pj} = -λ_{jp}` when `j < p` and `0` on non-edges. -/
noncomputable def orientedEdgeExt [Neg H] (G : SimpleGraph V) (lam : OrientedEdge G → H)
    (p j : V) : H := by
  classical
  exact if hlt : p < j then (if hadj : G.Adj p j then lam ⟨(p, j), hlt, hadj⟩ else 0)
    else if hgt : j < p then (if hadj : G.Adj j p then -lam ⟨(j, p), hgt, hadj⟩ else 0) else 0

lemma orientedEdgeExt_of_lt [Neg H] (G : SimpleGraph V) (lam : OrientedEdge G → H)
    {p j : V} (hlt : p < j) (hadj : G.Adj p j) :
    orientedEdgeExt G lam p j = lam ⟨(p, j), hlt, hadj⟩ := by
  classical simp [orientedEdgeExt, hlt, hadj]

lemma orientedEdgeExt_of_gt [Neg H] (G : SimpleGraph V) (lam : OrientedEdge G → H)
    {p j : V} (hgt : j < p) (hadj : G.Adj j p) :
    orientedEdgeExt G lam p j = -lam ⟨(j, p), hgt, hadj⟩ := by
  classical simp [orientedEdgeExt, not_lt.mpr hgt.le, hgt, hadj]

/-- Symmetric extension of an oriented-edge multiplier `lam : OrientedEdge G → H` to all vertex
pairs `(p, j)` by setting `λ_{pj} = λ_{jp}` when `j < p` and `0` on non-edges. -/
noncomputable def orientedEdgeSymExt (G : SimpleGraph V) (lam : OrientedEdge G → H)
    (p j : V) : H := by
  classical
  exact if hlt : p < j then (if hadj : G.Adj p j then lam ⟨(p, j), hlt, hadj⟩ else 0)
    else if hgt : j < p then (if hadj : G.Adj j p then lam ⟨(j, p), hgt, hadj⟩ else 0) else 0

lemma orientedEdgeSymExt_of_lt (G : SimpleGraph V) (lam : OrientedEdge G → H)
    {p j : V} (hlt : p < j) (hadj : G.Adj p j) :
    orientedEdgeSymExt G lam p j = lam ⟨(p, j), hlt, hadj⟩ := by
  classical simp [orientedEdgeSymExt, hlt, hadj]

lemma orientedEdgeSymExt_of_gt (G : SimpleGraph V) (lam : OrientedEdge G → H)
    {p j : V} (hgt : j < p) (hadj : G.Adj j p) :
    orientedEdgeSymExt G lam p j = lam ⟨(j, p), hgt, hadj⟩ := by
  classical simp [orientedEdgeSymExt, not_lt.mpr hgt.le, hgt, hadj]

end ExtDefs

private lemma sum_neighborFinset_split_lt_gt {V M : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) (f : V → M) :
    ∑ j ∈ G.neighborFinset p, f j =
      (∑ j ∈ (G.neighborFinset p).filter (fun j ↦ p < j), f j) +
        (∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), f j) := by
  have hfilt : (G.neighborFinset p).filter (fun j ↦ ¬ p < j) =
      (G.neighborFinset p).filter (fun j ↦ j < p) := by
    ext j; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_lt]
    exact ⟨fun ⟨h, hle⟩ ↦ ⟨h, lt_of_le_of_ne hle h.ne.symm⟩, fun ⟨h, hlt⟩ ↦ ⟨h, le_of_lt hlt⟩⟩
  rw [← hfilt, Finset.sum_filter_add_sum_filter_not]

section InnerEq
variable {V H : Type*} [Fintype V] [LinearOrder V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact incidence-dual identity for skew-symmetric oriented-edge extensions (`λ_{ij} = -λ_{ji}`):
summing `⟪lam e, x_i - x_j⟫` over `OrientedEdge G` equals `∑ p, ⟪∑ j ∈ N_p, λ_{pj}, x_p⟫` with
no extra orientation sign factor. -/
theorem sum_orientedEdge_inner_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : OrientedEdge G → H) (x : V → H) :
    ∑ e : OrientedEdge G, ⟪lam e, x e.1.1 - x e.1.2⟫_ℝ =
      ∑ p : V, ⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, x p⟫_ℝ := by
  have hrhs : ∑ p : V, ⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, x p⟫_ℝ =
      (∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (p < ·), ⟪orientedEdgeExt G lam p j, x p⟫_ℝ) +
        ∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (· < p), ⟪orientedEdgeExt G lam p j, x p⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [sum_inner, sum_neighborFinset_split_lt_gt G p]
  have h1 : (∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (p < ·),
        ⟪orientedEdgeExt G lam p j, x p⟫_ℝ) = ∑ e : OrientedEdge G, ⟪lam e, x e.1.1⟫_ℝ := by
    let g1 : V → V → ℝ := fun i j ↦ if h : i < j ∧ G.Adj i j then ⟪lam ⟨(i, j), h⟩, x i⟫_ℝ else 0
    rw [show (∑ e : OrientedEdge G, ⟪lam e, x e.1.1⟫_ℝ) = ∑ e, g1 e.1.1 e.1.2 from
      Finset.sum_congr rfl fun e _ ↦ by simp [g1, e.lt, e.adj], sum_orientedEdge_eq_sum_lt G g1]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hadj, hlt⟩ := Finset.mem_filter.mp hj; rw [SimpleGraph.mem_neighborFinset] at hadj
    simp [g1, hlt, hadj, orientedEdgeExt_of_lt G lam hlt hadj]
  have h2 : (∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (· < p),
        ⟪orientedEdgeExt G lam p j, x p⟫_ℝ) = -∑ e : OrientedEdge G, ⟪lam e, x e.1.2⟫_ℝ := by
    let g2 : V → V → ℝ := fun i j ↦ if h : i < j ∧ G.Adj i j then -⟪lam ⟨(i, j), h⟩, x j⟫_ℝ else 0
    have hl : (-∑ e : OrientedEdge G, ⟪lam e, x e.1.2⟫_ℝ) =
        ∑ e : OrientedEdge G, g2 e.1.1 e.1.2 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by simp [g2, e.lt, e.adj]
    rw [hl, sum_orientedEdge_eq_sum_gt G g2]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hadj, hgt⟩ := Finset.mem_filter.mp hj; rw [SimpleGraph.mem_neighborFinset] at hadj
    simp [g2, hgt, hadj.symm, orientedEdgeExt_of_gt G lam hgt hadj.symm]
  rw [hrhs, h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ inner_sub_right _ _ _

/-- Equivalent incidence-dual identity pairing the symmetric extension `orientedEdgeSymExt` with
the orientation factor `if p < j then 1 else -1`. -/
theorem sum_orientedEdge_inner_eq_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : OrientedEdge G → H) (x : V → H) :
    ∑ e : OrientedEdge G, ⟪lam e, x e.1.1 - x e.1.2⟫_ℝ =
      ∑ p : V, ⟪∑ j ∈ G.neighborFinset p,
          (if p < j then (1 : ℝ) else -1) • orientedEdgeSymExt G lam p j, x p⟫_ℝ := by
  rw [sum_orientedEdge_inner_eq G lam x]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (⟪·, x p⟫_ℝ) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hadj : G.Adj p j := (SimpleGraph.mem_neighborFinset G p j).mp hj
  rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
  · simp [hlt, orientedEdgeExt_of_lt G lam hlt hadj, orientedEdgeSymExt_of_lt G lam hlt hadj]
  · simp [not_lt.mpr hgt.le, orientedEdgeExt_of_gt G lam hgt hadj.symm,
      orientedEdgeSymExt_of_gt G lam hgt hadj.symm]

end InnerEq

end OrientedEdgeDual

section ReversedLassoRow

/-- Centralized row-partitioned Reversed Lasso extended-real objective `∑ p, f_p(x)` subject to
the coupled scalar constraint `∑ p, h_p(x) ≤ r`. -/
noncomputable def reversedLassoRowGeneralObj {V H : Type*} [Fintype V] (f : V → H → ℝ)
    (h : V → H → ℝ) (r : ℝ) (x : H) : EReal :=
  ((∑ p : V, f p x : ℝ) : EReal) + TauCeti.erealIndicator {y : H | ∑ p : V, h p y ≤ r} x

lemma reversedLassoRowGeneralObj_def {V H : Type*} [Fintype V] (f h : V → H → ℝ) (r : ℝ) (x : H) :
    reversedLassoRowGeneralObj f h r x =
      ((∑ p : V, f p x : ℝ) : EReal) + TauCeti.erealIndicator {y : H | ∑ p : V, h p y ≤ r} x := rfl

section ManipAndDual
variable {V H : Type*} [LinearOrder V]

private lemma eq_const_of_orientedEdge_eq {G : SimpleGraph V} (hG : G.Connected)
    {y : V → H} (hy : ∀ e : OrientedEdge G, y e.1.1 = y e.1.2) : ∀ p q : V, y p = y q := by
  have hadj : ∀ u v : V, G.Adj u v → y u = y v := fun u v huv ↦
    (lt_or_gt_of_ne huv.ne).elim (fun hlt ↦ hy ⟨(u, v), hlt, huv⟩)
      fun hlt ↦ (hy ⟨(v, u), hlt, huv.symm⟩).symm
  intro p q; obtain ⟨w⟩ := hG p q
  induction w with
  | nil => rfl
  | cons hA _ ih => exact (hadj _ _ hA).trans ih

variable [Fintype V]

/-- Edge-cloned row-partitioned Reversed Lasso extended-real objective `∑ p, f_p(x_p)` subject to
`∑ p, h_p(x_p) ≤ r` and edge consensus `x_i = x_j` across `OrientedEdge G`. -/
noncomputable def reversedLassoRowManipObj (G : SimpleGraph V) (f h : V → H → ℝ) (r : ℝ)
    (x : V → H) : EReal :=
  ((∑ p : V, f p (x p) : ℝ) : EReal) + TauCeti.erealIndicator
    {y : V → H | ∑ p : V, h p (y p) ≤ r ∧ ∀ e : OrientedEdge G, y e.1.1 = y e.1.2} x

lemma reversedLassoRowManipObj_def (G : SimpleGraph V) (f h : V → H → ℝ) (r : ℝ) (x : V → H) :
    reversedLassoRowManipObj G f h r x = ((∑ p : V, f p (x p) : ℝ) : EReal) + TauCeti.erealIndicator
      {y : V → H | ∑ p : V, h p (y p) ≤ r ∧ ∀ e : OrientedEdge G, y e.1.1 = y e.1.2} x := rfl

/-- Primal equivalence between `reversedLassoRowGeneralObj` and `reversedLassoRowManipObj` on any
connected communication network `G`. -/
theorem reversedLassoRow_primal_equiv {G : SimpleGraph V} (hG : G.Connected)
    (f : V → H → ℝ) (h : V → H → ℝ) (r : ℝ) :
    (∀ x₀ : H, reversedLassoRowManipObj G f h r (fun _ ↦ x₀) =
        reversedLassoRowGeneralObj f h r x₀) ∧
      (⨅ x : V → H, reversedLassoRowManipObj G f h r x) =
        ⨅ x₀ : H, reversedLassoRowGeneralObj f h r x₀ := by
  have heval : ∀ x₀ : H, reversedLassoRowManipObj G f h r (fun _ ↦ x₀) =
      reversedLassoRowGeneralObj f h r x₀ := fun x₀ ↦ by
    rw [reversedLassoRowManipObj_def, reversedLassoRowGeneralObj_def]
    by_cases hr : ∑ p : V, h p x₀ ≤ r
    · rw [TauCeti.erealIndicator_of_mem (by exact ⟨hr, fun _ ↦ rfl⟩),
        TauCeti.erealIndicator_of_mem (by simpa using hr)]
    · rw [TauCeti.erealIndicator_of_notMem (by exact fun hm ↦ hr hm.1),
        TauCeti.erealIndicator_of_notMem (by simpa using hr)]
  refine ⟨heval, le_antisymm (le_iInf fun x₀ ↦ heval x₀ ▸ iInf_le _ (fun _ ↦ x₀)) ?_⟩
  refine le_iInf fun x ↦ ?_
  by_cases hfeas : ∑ p : V, h p (x p) ≤ r ∧ ∀ e : OrientedEdge G, x e.1.1 = x e.1.2
  · obtain ⟨p₀⟩ := hG.nonempty
    rw [show x = fun _ ↦ x p₀ from funext fun p ↦ eq_const_of_orientedEdge_eq hG hfeas.2 p p₀,
      heval (x p₀)]
    exact iInf_le _ (x p₀)
  · rw [reversedLassoRowManipObj_def, TauCeti.erealIndicator_of_notMem (by simpa using hfeas),
      EReal.coe_add_top]; exact le_top

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Repaired nodewise dual objective for row-partitioned Reversed Lasso using the skew-symmetric
edge-multiplier extension `orientedEdgeExt` without redundant sign factors. -/
noncomputable def reversedLassoRowDualNodeObj (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → H → ℝ) (h : V → H → ℝ) (r : ℝ) (p : V) (μ : ℝ) (lam : OrientedEdge G → H) : EReal :=
  (⨆ y : H, ((⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, y⟫_ℝ -
      (f p y + μ * (h p y - r / (Fintype.card V : ℝ))) : ℝ) : EReal)) +
    TauCeti.erealIndicator {m : ℝ | 0 ≤ m} μ

lemma reversedLassoRowDualNodeObj_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (f h : V → H → ℝ) (r : ℝ) (p : V) (μ : ℝ) (lam : OrientedEdge G → H) :
    reversedLassoRowDualNodeObj G f h r p μ lam =
      (⨆ y : H, ((⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, y⟫_ℝ -
          (f p y + μ * (h p y - r / (Fintype.card V : ℝ))) : ℝ) : EReal)) +
        TauCeti.erealIndicator {m : ℝ | 0 ≤ m} μ := rfl

/-- Weak duality for the repaired dual of row-partitioned Reversed Lasso over nonempty `V`:
for every consensus- and resource-feasible `x` and dual variables `(μ, lam)`,
`-∑ p, reversedLassoRowDualNodeObj G f h r p μ lam ≤ ∑ p, f p (x p)`. -/
theorem reversedLassoRow_weak_duality [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → H → ℝ) (h : V → H → ℝ) (r : ℝ)
    {x : V → H} (hcons : ∀ e : OrientedEdge G, x e.1.1 = x e.1.2)
    (hres : ∑ p : V, h p (x p) ≤ r) (μ : ℝ) (lam : OrientedEdge G → H) :
    -∑ p : V, reversedLassoRowDualNodeObj G f h r p μ lam ≤
      ((∑ p : V, f p (x p) : ℝ) : EReal) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let φ : V → H → EReal := fun p y ↦
    ((⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, y⟫_ℝ -
      (f p y + μ * (h p y - r / (Fintype.card V : ℝ))) : ℝ) : EReal)
  by_cases hμ : 0 ≤ μ
  · have hsum : ((∑ p : V, (⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, x p⟫_ℝ -
          (f p (x p) + μ * (h p (x p) - r / (Fintype.card V : ℝ)))) : ℝ) : EReal) ≤
        ∑ p : V, reversedLassoRowDualNodeObj G f h r p μ lam := by
      rw [← coe_finset_sum_ereal]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [reversedLassoRowDualNodeObj_def, TauCeti.erealIndicator_of_mem (by simpa using hμ),
        add_zero]
      exact le_iSup (φ p) (x p)
    have hedge : ∑ p : V, ⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, x p⟫_ℝ = 0 := by
      rw [← sum_orientedEdge_inner_eq G lam x]
      exact Finset.sum_eq_zero fun e _ ↦ by rw [hcons e, sub_self, inner_zero_right]
    have hmu_le : μ * ∑ p : V, (h p (x p) - r / (Fintype.card V : ℝ)) ≤ 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show (Fintype.card V : ℝ) * (r / (Fintype.card V : ℝ)) = r by field_simp [hcard]]
      exact mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hres)
    have hneg : -∑ p : V, reversedLassoRowDualNodeObj G f h r p μ lam ≤
        ((-(∑ p : V, (⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, x p⟫_ℝ -
          (f p (x p) + μ * (h p (x p) - r / (Fintype.card V : ℝ))))) : ℝ) : EReal) := by
      rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr hsum
    refine hneg.trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [Finset.sum_sub_distrib, hedge, zero_sub, neg_neg, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · obtain ⟨p₀⟩ := ‹Nonempty V›
    simp_rw [reversedLassoRowDualNodeObj_def]
    rw [sum_add_indicator_eq_top (fun p ↦ ⨆ y : H, φ p y)
      (fun p ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup (φ p) (0 : H)))
      (fun _ ↦ {m : ℝ | 0 ≤ m}) μ (by simpa using hμ) (p₀ := p₀)]
    simp

end ManipAndDual

end ReversedLassoRow

section CoupledNUM
variable {V q H : Type*} [Fintype V] [LinearOrder V]

/-- Primal supremum equivalence between centralized Coupled NUM and edge-cloned Coupled NUM
when `∀ p, p ∈ S p` and `S` induces connected component subgraphs (`IsConnectedVariable G S`). -/
theorem coupledNum_primal_equiv (G : SimpleGraph V) (S : V → Finset V)
    (hS : ∀ p : V, p ∈ S p) (hconn : IsConnectedVariable G S)
    (U : ∀ p : V, (S p → H) → ℝ) (g : V → H → q → ℝ) (c : q → ℝ) :
    (⨆ x : {x : V → H // ∀ k : q, ∑ p : V, g p (x p) k ≤ c k},
        ((∑ p : V, U p (fun l ↦ x.1 l.1) : ℝ) : EReal)) =
      ⨆ xLoc : {xLoc : ∀ p : V, S p → H //
          (∀ k : q, ∑ p : V, g p (xLoc p ⟨p, hS p⟩) k ≤ c k) ∧
          ∀ e : OrientedEdge G, ∀ l, ∀ hl1 : l ∈ S e.1.1, ∀ hl2 : l ∈ S e.1.2,
            xLoc e.1.1 ⟨l, hl1⟩ = xLoc e.1.2 ⟨l, hl2⟩},
        ((∑ p : V, U p (xLoc.1 p) : ℝ) : EReal) := by
  refine le_antisymm
    (iSup_le fun ⟨x, hx⟩ ↦ le_iSup_of_le ⟨fun p l ↦ x l.1, ⟨hx, fun _ _ _ _ ↦ rfl⟩⟩ le_rfl) ?_
  refine iSup_le fun ⟨xLoc, hx_cap, hx_cons⟩ ↦ ?_
  have hl_eq : ∀ l : V, ∀ u v : varNodes S l,
      xLoc u.1 ⟨l, mem_varNodes.mp u.2⟩ = xLoc v.1 ⟨l, mem_varNodes.mp v.2⟩ := fun l u v ↦ by
    have hadj : ∀ a b : varNodes S l, (varSubgraph G S l).Adj a b →
        xLoc a.1 ⟨l, mem_varNodes.mp a.2⟩ = xLoc b.1 ⟨l, mem_varNodes.mp b.2⟩ := fun a b hab ↦ by
      rw [varSubgraph_adj] at hab
      rcases lt_or_gt_of_ne hab.ne with hlt | hlt
      · exact hx_cons ⟨(a.1, b.1), hlt, hab⟩ l (mem_varNodes.mp a.2) (mem_varNodes.mp b.2)
      · exact (hx_cons ⟨(b.1, a.1), hlt, hab.symm⟩ l (mem_varNodes.mp b.2)
          (mem_varNodes.mp a.2)).symm
    obtain ⟨w⟩ := (isConnectedVariable_iff G S).mp hconn l u v
    induction w with
    | nil => rfl
    | cons hA _ ih => exact (hadj _ _ hA).trans ih
  refine le_iSup_of_le ⟨fun l ↦ xLoc l ⟨l, hS l⟩, hx_cap⟩ (le_of_eq ?_)
  exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ congrArg (U p) (funext fun l ↦
    hl_eq l.1 ⟨p, mem_varNodes.mpr l.2⟩ ⟨l.1, mem_varNodes.mpr (hS l.1)⟩))

variable [Fintype q] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Repaired nodewise dual objective for Coupled NUM with Lagrangian capacity term
`-μ ⬝ᵥ g_p + (1 / |V|) (μ ⬝ᵥ c)` and skew-symmetric edge multipliers `orientedEdgeExt`. -/
noncomputable def coupledNumDualNodeObj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Finset V) (hS : ∀ p : V, p ∈ S p)
    (U : ∀ p : V, (S p → H) → ℝ) (g : V → H → q → ℝ) (c : q → ℝ)
    (p : V) (μ : q → ℝ) (lam : V → OrientedEdge G → H) : EReal :=
  (⨆ y : S p → H, ((U p y - μ ⬝ᵥ g p (y ⟨p, hS p⟩) + (1 / (Fintype.card V : ℝ)) * (μ ⬝ᵥ c) +
      ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, y ⟨l, hl⟩⟫_ℝ else 0 : ℝ) : EReal)) +
    TauCeti.erealIndicator {m : q → ℝ | ∀ k, 0 ≤ m k} μ

lemma coupledNumDualNodeObj_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Finset V) (hS : ∀ p : V, p ∈ S p) (U : ∀ p : V, (S p → H) → ℝ)
    (g : V → H → q → ℝ) (c : q → ℝ) (p : V) (μ : q → ℝ) (lam : V → OrientedEdge G → H) :
    coupledNumDualNodeObj G S hS U g c p μ lam =
      (⨆ y : S p → H, ((U p y - μ ⬝ᵥ g p (y ⟨p, hS p⟩) + (1 / (Fintype.card V : ℝ)) * (μ ⬝ᵥ c) +
          ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
            if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, y ⟨l, hl⟩⟫_ℝ else 0 : ℝ) :
          EReal)) + TauCeti.erealIndicator {m : q → ℝ | ∀ k, 0 ≤ m k} μ := rfl

/-- Weak duality for Coupled NUM over nonempty `V`: for every capacity- and edge-consensus-feasible
local family `x` and dual variables `(μ, lam)`, `∑ p, U p (x p)` is bounded above by
`∑ p, coupledNumDualNodeObj G S hS U g c p μ lam`. -/
theorem coupledNum_weak_duality [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Finset V) (hS : ∀ p : V, p ∈ S p)
    (U : ∀ p : V, (S p → H) → ℝ) (g : V → H → q → ℝ) (c : q → ℝ)
    {x : ∀ p : V, S p → H} (hx_cap : ∀ k : q, ∑ p : V, g p (x p ⟨p, hS p⟩) k ≤ c k)
    (hx_cons : ∀ e : OrientedEdge G, ∀ l, ∀ hl1 : l ∈ S e.1.1, ∀ hl2 : l ∈ S e.1.2,
      x e.1.1 ⟨l, hl1⟩ = x e.1.2 ⟨l, hl2⟩)
    (μ : q → ℝ) (lam : V → OrientedEdge G → H) :
    ((∑ p : V, U p (x p) : ℝ) : EReal) ≤
      ∑ p : V, coupledNumDualNodeObj G S hS U g c p μ lam := by
  classical
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ψ : ∀ p : V, (S p → H) → EReal := fun p y ↦
    ((U p y - μ ⬝ᵥ g p (y ⟨p, hS p⟩) + (1 / (Fintype.card V : ℝ)) * (μ ⬝ᵥ c) +
      ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, y ⟨l, hl⟩⟫_ℝ else 0 : ℝ) : EReal)
  by_cases hμ : ∀ k : q, 0 ≤ μ k
  · have hsum : ((∑ p : V, (U p (x p) - μ ⬝ᵥ g p (x p ⟨p, hS p⟩) +
          (1 / (Fintype.card V : ℝ)) * (μ ⬝ᵥ c) + ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
            if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, x p ⟨l, hl⟩⟫_ℝ else 0) : ℝ) :
          EReal) ≤ ∑ p : V, coupledNumDualNodeObj G S hS U g c p μ lam := by
      rw [← coe_finset_sum_ereal]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [coupledNumDualNodeObj_def, TauCeti.erealIndicator_of_mem (by simpa using hμ), add_zero]
      exact le_iSup (ψ p) (x p)
    let xExt : V → V → H := fun l p ↦ if hl : l ∈ S p then x p ⟨l, hl⟩ else 0
    let lamMask : V → OrientedEdge G → H := fun l e ↦ if l ∈ S e.1.1 ∩ S e.1.2 then lam l e else 0
    have hedge : ∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
        (if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, x p ⟨l, hl⟩⟫_ℝ else 0) = 0 := by
      have hstep1 : ∀ p : V, ∀ j ∈ G.neighborFinset p, (∑ l ∈ S p ∩ S j,
          if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, x p ⟨l, hl⟩⟫_ℝ else 0) =
          ∑ l : V, ⟪orientedEdgeExt G (lamMask l) p j, xExt l p⟫_ℝ := fun p j hj ↦ by
        have hadj : G.Adj p j := (SimpleGraph.mem_neighborFinset G p j).mp hj
        symm; rw [← Finset.sum_subset (Finset.subset_univ (S p ∩ S j))]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          obtain ⟨hlp, hlj⟩ := Finset.mem_inter.mp hl; simp only [hlp, ↓reduceDIte, xExt]
          rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
          · rw [orientedEdgeExt_of_lt G (lamMask l) hlt hadj,
              orientedEdgeExt_of_lt G (lam l) hlt hadj]; simp [lamMask, hlp, hlj]
          · rw [orientedEdgeExt_of_gt G (lamMask l) hgt hadj.symm,
              orientedEdgeExt_of_gt G (lam l) hgt hadj.symm]; simp [lamMask, hlp, hlj]
        · intro l _ hl
          rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
          · rw [orientedEdgeExt_of_lt G (lamMask l) hlt hadj]
            simp [lamMask, Finset.mem_inter.not.mp hl]
          · rw [orientedEdgeExt_of_gt G (lamMask l) hgt hadj.symm]
            have hnot : l ∉ S j ∩ S p := by simpa [Finset.inter_comm] using hl
            simp [lamMask, Finset.mem_inter.not.mp hnot]
      have hrewrite : (∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
            if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, x p ⟨l, hl⟩⟫_ℝ else 0) =
          ∑ l : V, ∑ p : V,
            ⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G (lamMask l) p j, xExt l p⟫_ℝ := by
        calc (∑ p : V, ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
              if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, x p ⟨l, hl⟩⟫_ℝ else 0)
            = ∑ p : V, ∑ j ∈ G.neighborFinset p,
                ∑ l : V, ⟪orientedEdgeExt G (lamMask l) p j, xExt l p⟫_ℝ :=
              Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j hj ↦ hstep1 p j hj
          _ = ∑ l : V, ∑ p : V, ∑ j ∈ G.neighborFinset p,
                ⟪orientedEdgeExt G (lamMask l) p j, xExt l p⟫_ℝ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : V, ∑ p : V,
                ⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G (lamMask l) p j, xExt l p⟫_ℝ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sum_inner _ _ _).symm
      rw [hrewrite]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← sum_orientedEdge_inner_eq G (lamMask l) (xExt l)]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hl : l ∈ S e.1.1 ∩ S e.1.2
      · obtain ⟨hl1, hl2⟩ := Finset.mem_inter.mp hl
        have hxe : xExt l e.1.1 = xExt l e.1.2 := by
          simp only [xExt, hl1, hl2, ↓reduceDIte]; exact hx_cons e l hl1 hl2
        rw [hxe, sub_self, inner_zero_right]
      · simp [lamMask, Finset.mem_inter.not.mp hl]
    have hmu_nonneg : 0 ≤ μ ⬝ᵥ c - ∑ p : V, μ ⬝ᵥ g p (x p ⟨p, hS p⟩) := by
      have hdot : μ ⬝ᵥ c - ∑ p : V, μ ⬝ᵥ g p (x p ⟨p, hS p⟩) =
          ∑ k : q, μ k * (c k - ∑ p : V, g p (x p ⟨p, hS p⟩) k) := by
        simp only [dotProduct, Finset.sum_sub_distrib, mul_sub]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hdot]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hμ k) (sub_nonneg.mpr (hx_cap k))
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsum
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hedge, add_zero]
    rw [show (Fintype.card V : ℝ) * ((1 / (Fintype.card V : ℝ)) * (μ ⬝ᵥ c)) = μ ⬝ᵥ c by
      field_simp [hcard]]
    linarith
  · obtain ⟨p₀⟩ := ‹Nonempty V›
    simp_rw [coupledNumDualNodeObj_def]
    rw [sum_add_indicator_eq_top (fun p ↦ ⨆ y : S p → H, ψ p y)
      (fun p ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup (ψ p) (fun _ ↦ (0 : H))))
      (fun _ ↦ {m : q → ℝ | ∀ k, 0 ≤ m k}) μ (by simpa using hμ) (p₀ := p₀)]
    exact le_top

end CoupledNUM

section ErrataCounterexamples

/-- Counterexample on the connected 2-vertex graph `⊤ : SimpleGraph (Fin 2)` showing that combining
the skew-symmetric extension `orientedEdgeExt` with an extra `sign(j - p)` or `sign(p - j)` factor
evaluates to `±2 ≠ 0` on the consensus vector `x = (1, 1)` instead of `0`. -/
theorem edgeDual_doubleSign_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let signReal : ℤ → ℝ := fun a ↦ if 0 < a then 1 else if a < 0 then -1 else 0
    let lam : OrientedEdge G → ℝ := fun _ ↦ 1
    let x : Fin 2 → ℝ := fun _ ↦ 1
    G.Connected ∧
      (∀ i j : Fin 2, i ≠ j → orientedEdgeExt G lam i j = -orientedEdgeExt G lam j i) ∧
      (∑ e : OrientedEdge G, lam e * (x e.1.1 - x e.1.2)) = 0 ∧
      (∑ p : Fin 2, ⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, x p⟫_ℝ) = 0 ∧
      (∑ p : Fin 2, ∑ j ∈ G.neighborFinset p,
        signReal ((j : ℤ) - p) * orientedEdgeExt G lam p j * x p) = 2 ∧
      (∑ p : Fin 2, ∑ j ∈ G.neighborFinset p,
        signReal ((p : ℤ) - j) * orientedEdgeExt G lam p j * x p) = -2 := by
  intro G signReal lam x
  have h01 : orientedEdgeExt G lam 0 1 = 1 := orientedEdgeExt_of_lt G lam (by decide) (by decide)
  have h10 : orientedEdgeExt G lam 1 0 = -1 := orientedEdgeExt_of_gt G lam (by decide) (by decide)
  have hskew : ∀ i j : Fin 2, i ≠ j → orientedEdgeExt G lam i j = -orientedEdgeExt G lam j i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | contradiction | simp [h01, h10]
  have hedge0 : (∑ e : OrientedEdge G, lam e * (x e.1.1 - x e.1.2)) = 0 := by simp [x]
  have hrep0 : (∑ p : Fin 2, ⟪∑ j ∈ G.neighborFinset p, orientedEdgeExt G lam p j, x p⟫_ℝ) = 0 := by
    rw [← sum_orientedEdge_inner_eq G lam x]; simp [x]
  have hN0 : G.neighborFinset (0 : Fin 2) = {1} := by decide
  have hN1 : G.neighborFinset (1 : Fin 2) = {0} := by decide
  refine ⟨SimpleGraph.connected_top, hskew, hedge0, hrep0, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hN0, hN1, Finset.sum_singleton, Finset.sum_singleton, h01, h10]
    norm_num [signReal, x]
  · rw [Fin.sum_univ_two, hN0, hN1, Finset.sum_singleton, Finset.sum_singleton, h01, h10]
    norm_num [signReal, x]

/-- Counterexample on the connected positive-degree 2-node network `⊤ : SimpleGraph (Fin 2)` with
`S _ = Finset.univ`, `U_p(y) = -(y_p)²`, `g_p(t) = t`, `c = 2`, Slater-feasible `xFeas = 0`
(`0 + 0 < 2`), `μ = 1`, and `lam = 0`: adding `+ μᵀ g_p - (1 / P) μᵀ c` instead of
`- μᵀ g_p + (1 / P) μᵀ c` gives dual sum `-3 / 2 < 0` (violating weak duality against primal
objective `0`), whereas the repaired `coupledNumDualNodeObj` sum equals `5 / 2 ≥ 0`. -/
theorem coupledNum_muSign_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤; let S : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let hS : ∀ p : Fin 2, p ∈ S p := fun p ↦ Finset.mem_univ p
    let U : ∀ p : Fin 2, (S p → ℝ) → ℝ := fun p y ↦ -(y ⟨p, hS p⟩) ^ 2
    let g : Fin 2 → ℝ → Fin 1 → ℝ := fun _ t _ ↦ t; let c : Fin 1 → ℝ := fun _ ↦ 2
    let xFeas : ∀ p : Fin 2, S p → ℝ := fun _ _ ↦ 0; let μ : Fin 1 → ℝ := fun _ ↦ 1
    let lam : Fin 2 → OrientedEdge G → ℝ := fun _ _ ↦ 0
    let signReal : ℤ → ℝ := fun a ↦ if 0 < a then 1 else if a < 0 then -1 else 0
    let writtenDualNode : Fin 2 → EReal := fun p ↦
      (⨆ y : S p → ℝ, ((U p y + μ ⬝ᵥ g p (y ⟨p, hS p⟩) -
          (1 / (Fintype.card (Fin 2) : ℝ)) * (μ ⬝ᵥ c) + ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
            if hl : l ∈ S p then
              signReal ((j : ℤ) - p) * ⟪orientedEdgeExt G (lam l) p j, y ⟨l, hl⟩⟫_ℝ
            else 0 : ℝ) : EReal)) + TauCeti.erealIndicator {m : Fin 1 → ℝ | ∀ k, 0 ≤ m k} μ
    G.Connected ∧ (∀ p : Fin 2, 0 < G.degree p) ∧ IsConnectedVariable G S ∧
      (∀ p : Fin 2, ConcaveOn ℝ Set.univ (U p)) ∧ StrictConcaveOn ℝ Set.univ (fun t : ℝ ↦ -t ^ 2) ∧
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ t) ∧
      (∀ k : Fin 1, ∑ p : Fin 2, g p (xFeas p ⟨p, hS p⟩) k < c k) ∧
      (∀ e : OrientedEdge G, ∀ l, ∀ hl1 : l ∈ S e.1.1, ∀ hl2 : l ∈ S e.1.2,
        xFeas e.1.1 ⟨l, hl1⟩ = xFeas e.1.2 ⟨l, hl2⟩) ∧
      (∀ k : Fin 1, 0 ≤ μ k) ∧ (∑ p : Fin 2, U p (xFeas p)) = 0 ∧
      (∑ p : Fin 2, writtenDualNode p) = ((-3 / 2 : ℝ) : EReal) ∧
      (∑ p : Fin 2, writtenDualNode p) < ((∑ p : Fin 2, U p (xFeas p) : ℝ) : EReal) ∧
      (∑ p : Fin 2, coupledNumDualNodeObj G S hS U g c p μ lam) = ((5 / 2 : ℝ) : EReal) := by
  intro G S hS U g c xFeas μ lam signReal writtenDualNode
  have hdeg : ∀ p : Fin 2, 0 < G.degree p := by intro p; fin_cases p <;> decide
  have hvarConn : IsConnectedVariable G S := by
    rw [isConnectedVariable_iff]; intro l
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨l, mem_varNodes.mpr (hS l)⟩⟩ }
    exact if huv : u = v then huv ▸ SimpleGraph.Reachable.refl u
      else ((varSubgraph_adj _ _ _ _ _).mpr (Subtype.coe_ne_coe.mpr huv)).reachable
  have hconc : StrictConcaveOn ℝ Set.univ (fun t : ℝ ↦ -t ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith [sq_combo_diff x y a b hab,
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]
  have hUconc : ∀ p : Fin 2, ConcaveOn ℝ Set.univ (U p) := fun p ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [sq_combo_diff (x ⟨p, hS p⟩) (y ⟨p, hS p⟩) a b hab,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x ⟨p, hS p⟩ - y ⟨p, hS p⟩))]
  have hlam0 : ∀ l p j : Fin 2, orientedEdgeExt G (lam l) p j = 0 := fun l p j ↦ by
    by_cases hlt : p < j
    · by_cases hadj : G.Adj p j
      · exact orientedEdgeExt_of_lt G (lam l) hlt hadj
      · simp [orientedEdgeExt, hlt, hadj]
    · by_cases hgt : j < p
      · by_cases hadj : G.Adj j p
        · rw [orientedEdgeExt_of_gt G (lam l) hgt hadj]; simp [lam]
        · simp [orientedEdgeExt, hlt, hgt, hadj]
      · simp [orientedEdgeExt, hlt, hgt]
  have hquadSup : ∀ (p : Fin 2) (b d : ℝ),
      (⨆ y : S p → ℝ, ((-(y ⟨p, hS p⟩) ^ 2 + b * y ⟨p, hS p⟩ + d : ℝ) : EReal)) =
        ((b ^ 2 / 4 + d : ℝ) : EReal) := fun p b d ↦ by
    let φ : (S p → ℝ) → EReal := fun y ↦ ((-(y ⟨p, hS p⟩) ^ 2 + b * y ⟨p, hS p⟩ + d : ℝ) : EReal)
    have hmax : ∀ y : S p → ℝ, -(y ⟨p, hS p⟩) ^ 2 + b * y ⟨p, hS p⟩ + d ≤ b ^ 2 / 4 + d :=
      fun y ↦ by nlinarith [sq_nonneg (y ⟨p, hS p⟩ - b / 2)]
    have hyStar : φ (fun _ ↦ b / 2) = ((b ^ 2 / 4 + d : ℝ) : EReal) := by
      dsimp only [φ]; rw [EReal.coe_eq_coe_iff]; ring
    exact le_antisymm (iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr (hmax y))
      (hyStar ▸ le_iSup φ (fun _ ↦ b / 2))
  have hwrittenNode : ∀ p : Fin 2, writtenDualNode p = ((-3 / 4 : ℝ) : EReal) := fun p ↦ by
    dsimp only [writtenDualNode]
    rw [TauCeti.erealIndicator_of_mem (by intro k; norm_num [μ]), add_zero]
    have heq : ∀ y : S p → ℝ, U p y + μ ⬝ᵥ g p (y ⟨p, hS p⟩) -
        (1 / (Fintype.card (Fin 2) : ℝ)) * (μ ⬝ᵥ c) + ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
          (if hl : l ∈ S p then
            signReal ((j : ℤ) - p) * ⟪orientedEdgeExt G (lam l) p j, y ⟨l, hl⟩⟫_ℝ
          else 0) = -(y ⟨p, hS p⟩) ^ 2 + 1 * y ⟨p, hS p⟩ + (-1) := fun y ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hlam0], add_zero]
      simp only [U, g, c, μ, dotProduct, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_ofNat]; ring
    simp_rw [heq]; rw [hquadSup p 1 (-1), EReal.coe_eq_coe_iff]; norm_num
  have hrepNode : ∀ p : Fin 2,
      coupledNumDualNodeObj G S hS U g c p μ lam = ((5 / 4 : ℝ) : EReal) := fun p ↦ by
    rw [coupledNumDualNodeObj_def, TauCeti.erealIndicator_of_mem (by intro k; norm_num [μ]),
      add_zero]
    have heq : ∀ y : S p → ℝ, U p y - μ ⬝ᵥ g p (y ⟨p, hS p⟩) +
        (1 / (Fintype.card (Fin 2) : ℝ)) * (μ ⬝ᵥ c) + ∑ j ∈ G.neighborFinset p, ∑ l ∈ S p ∩ S j,
          (if hl : l ∈ S p then ⟪orientedEdgeExt G (lam l) p j, y ⟨l, hl⟩⟫_ℝ else 0) =
        -(y ⟨p, hS p⟩) ^ 2 + (-1) * y ⟨p, hS p⟩ + 1 := fun y ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hlam0], add_zero]
      simp only [U, g, c, μ, dotProduct, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_ofNat]; ring
    simp_rw [heq]; rw [hquadSup p (-1) 1, EReal.coe_eq_coe_iff]; norm_num
  have hwritten : (∑ p : Fin 2, writtenDualNode p) = ((-3 / 2 : ℝ) : EReal) := by
    rw [Fin.sum_univ_two, hwrittenNode 0, hwrittenNode 1, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    norm_num
  have hrep : (∑ p : Fin 2, coupledNumDualNodeObj G S hS U g c p μ lam) =
      ((5 / 2 : ℝ) : EReal) := by
    rw [Fin.sum_univ_two, hrepNode 0, hrepNode 1, ← EReal.coe_add, EReal.coe_eq_coe_iff]; norm_num
  have hprimal : (∑ p : Fin 2, U p (xFeas p)) = 0 := by simp [U, xFeas]
  refine ⟨SimpleGraph.connected_top, hdeg, hvarConn, hUconc, hconc, convexOn_id convex_univ,
    fun k ↦ by norm_num [g, xFeas, c], fun _ _ _ _ ↦ rfl, fun k ↦ by norm_num [μ],
    hprimal, hwritten, ?_, hrep⟩
  rw [hwritten, hprimal, EReal.coe_lt_coe_iff]; norm_num

end ErrataCounterexamples

/-! ### 2. Network Utility Maximization (NUM) -/

section NetworkUtilityMaximization

/-- Pointwise dual-conjugate upper bound `w * log x - t * x ≤ w * log w - w * log t - w` for
logarithmic network utility when `w, t, x > 0`. -/
theorem numDual_le {w t x : ℝ} (hw : 0 < w) (ht : 0 < t) (hx : 0 < x) :
    w * Real.log x - t * x ≤ w * Real.log w - w * Real.log t - w := by
  set u : ℝ := (t * x) / w; have hu : 0 < u := div_pos (mul_pos ht hx) hw
  have hlog_eq : Real.log u = Real.log t + Real.log x - Real.log w := by
    rw [show u = (t * x) / w from rfl, Real.log_div (mul_pos ht hx).ne' hw.ne',
      Real.log_mul ht.ne' hx.ne']
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu) hw.le
  rw [hlog_eq] at hmul
  have hwu : w * (u - 1) = t * x - w := by dsimp [u]; field_simp [hw.ne']
  linarith

/-- Equality holds in `numDual_le` for `w, t, x > 0` if and only if `x = w / t`. -/
theorem numDual_eq_iff {w t x : ℝ} (hw : 0 < w) (ht : 0 < t) (hx : 0 < x) :
    w * Real.log x - t * x = w * Real.log w - w * Real.log t - w ↔ x = w / t := by
  constructor
  · intro heq; set u : ℝ := (t * x) / w; have hu : 0 < u := div_pos (mul_pos ht hx) hw
    have hlog_eq : Real.log u = Real.log t + Real.log x - Real.log w := by
      rw [show u = (t * x) / w from rfl, Real.log_div (mul_pos ht hx).ne' hw.ne',
        Real.log_mul ht.ne' hx.ne']
    have hwu : w * (u - 1) = t * x - w := by dsimp [u]; field_simp [hw.ne']
    have hlog_u_eq : Real.log u = u - 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by rw [mul_sub, hlog_eq, hwu]; linarith)).resolve_left hw.ne')
    by_contra hne
    have hu_ne : u ≠ 1 := fun h1 ↦ hne ((eq_div_iff ht.ne').mpr (by
      have := congrArg (w * ·) h1; dsimp [u] at this; field_simp [hw.ne'] at this; linarith))
    have hlog_ne0 : Real.log u ≠ 0 := fun h0 ↦
      hu_ne (((Real.log_eq_zero.mp h0).resolve_left hu.ne').resolve_right (by linarith))
    have hexp_lt := Real.add_one_lt_exp hlog_ne0; rw [Real.exp_log hu] at hexp_lt; linarith
  · rintro rfl; rw [Real.log_div hw.ne' ht.ne']; field_simp [ht.ne']

/-- Exact closed form `w * log w - w * log t - w` for the logarithmic NUM conjugate maximum over
`x > 0` when `w > 0` and `t > 0`. -/
theorem isGreatest_numDual {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    IsGreatest {r : ℝ | ∃ x > 0, r = w * Real.log x - t * x}
      (w * Real.log w - w * Real.log t - w) :=
  ⟨⟨w / t, div_pos hw ht, ((numDual_eq_iff hw ht (div_pos hw ht)).mpr rfl).symm⟩,
    fun _ ⟨_, hx, heq⟩ ↦ heq ▸ numDual_le hw ht hx⟩

/-- Unique global attainment at `x = w / t` of `x ↦ w * log x - t * x` over `Set.Ioi 0` when
`w > 0` and `t > 0`. -/
theorem isUniqueMaxOn_numDual {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    IsMaxOn (fun x ↦ w * Real.log x - t * x) (Set.Ioi 0) (w / t) ∧
      ∀ x > 0, IsMaxOn (fun y ↦ w * Real.log y - t * y) (Set.Ioi 0) x → x = w / t := by
  have hmax : IsMaxOn (fun x ↦ w * Real.log x - t * x) (Set.Ioi 0) (w / t) := fun x hx ↦ by
    change w * Real.log x - t * x ≤ w * Real.log (w / t) - t * (w / t)
    rw [(numDual_eq_iff hw ht (div_pos hw ht)).mpr rfl]; exact numDual_le hw ht hx
  refine ⟨hmax, fun x hx hxmin ↦ ?_⟩
  have hle := hxmin (Set.mem_Ioi.mpr (div_pos hw ht))
  change w * Real.log (w / t) - t * (w / t) ≤ w * Real.log x - t * x at hle
  rw [(numDual_eq_iff hw ht (div_pos hw ht)).mpr rfl] at hle
  exact (numDual_eq_iff hw ht hx).mp (le_antisymm (numDual_le hw ht hx) hle)

/-- Weak duality between primal logarithmic Network Utility Maximization and its link-price dual
for positive source weights `w`, positive source rates `x` satisfying link capacities `c`, and
nonnegative link prices `lam` with positive route sums. -/
theorem num_weak_duality {S L : Type*} [Fintype S] [Fintype L] [DecidableEq L]
    (route : S → Finset L) (c : L → ℝ) (w : S → ℝ) (hw : ∀ s, 0 < w s)
    (x : S → ℝ) (hx_pos : ∀ s, 0 < x s)
    (hx_cap : ∀ l : L, (∑ s : S, if l ∈ route s then x s else 0) ≤ c l)
    (lam : L → ℝ) (hlam_nonneg : ∀ l, 0 ≤ lam l) (hlam_route : ∀ s, 0 < ∑ l ∈ route s, lam l) :
    ∑ s : S, w s * Real.log (x s) ≤ ∑ l : L, c l * lam l +
      ∑ s : S, (w s * Real.log (w s) - w s * Real.log (∑ l ∈ route s, lam l) - w s) := by
  have hlink : ∑ s : S, (∑ l ∈ route s, lam l) * x s ≤ ∑ l : L, c l * lam l := by
    calc ∑ s : S, (∑ l ∈ route s, lam l) * x s
          = ∑ s : S, ∑ l : L, (if l ∈ route s then lam l * x s else 0) :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [Finset.sum_mul, ← Finset.sum_filter (s := Finset.univ),
                Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ l : L, ∑ s : S, (if l ∈ route s then x s * lam l else 0) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      _ = ∑ l : L, (∑ s : S, if l ∈ route s then x s else 0) * lam l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
      _ ≤ ∑ l : L, c l * lam l := Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_right (hx_cap l) (hlam_nonneg l)
  have hutil := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦
    numDual_le (hw s) (hlam_route s) (hx_pos s)
  rw [Finset.sum_sub_distrib] at hutil; linarith

section BipartiteStarShape
variable {S L : Type*}

/-- Bipartite communication graph on `S ⊕ L` in which source `s` and link `l` are adjacent if and
only if `l ∈ route s`. -/
def numBipartiteGraph (route : S → Finset L) : SimpleGraph (S ⊕ L) where
  Adj u v := match u, v with
    | Sum.inl s, Sum.inr l => l ∈ route s
    | Sum.inr l, Sum.inl s => l ∈ route s
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp, grind =] lemma numBipartiteGraph_adj_inl_inr (route : S → Finset L) (s : S) (l : L) :
    (numBipartiteGraph route).Adj (Sum.inl s) (Sum.inr l) ↔ l ∈ route s := Iff.rfl

@[simp, grind =] lemma numBipartiteGraph_adj_inr_inl (route : S → Finset L) (l : L) (s : S) :
    (numBipartiteGraph route).Adj (Sum.inr l) (Sum.inl s) ↔ l ∈ route s := Iff.rfl

/-- Variable dependency sets on `S ⊕ L` for the NUM dual: `Sum.inl s ↦ route s` at source nodes
and `Sum.inr l ↦ {l}` at link nodes. -/
def numVarSets (route : S → Finset L) : (S ⊕ L) → Finset L
  | Sum.inl s => route s
  | Sum.inr l => {l}

@[simp, grind =] lemma numVarSets_inl (route : S → Finset L) (s : S) :
    numVarSets route (Sum.inl s) = route s := rfl
@[simp, grind =] lemma numVarSets_inr (route : S → Finset L) (l : L) :
    numVarSets route (Sum.inr l) = {l} := rfl

/-- Nodewise extended-real dual NUM objective on `S ⊕ L`, assigning `Ubar s (∑ l ∈ route s, λ_l)`
to source `Sum.inl s` and `c_l λ_l + i_{ℝ≥0}(λ_l)` to link `Sum.inr l`. -/
noncomputable def numDualNodeObj (route : S → Finset L) (c : L → ℝ) (Ubar : S → ℝ → ℝ) :
    ∀ p : S ⊕ L, (numVarSets route p → ℝ) → EReal
  | Sum.inl s, lamLoc => ((Ubar s (∑ l : route s, lamLoc l) : ℝ) : EReal)
  | Sum.inr l, lamLoc => ((c l * lamLoc ⟨l, Finset.mem_singleton_self l⟩ : ℝ) : EReal) +
      TauCeti.erealIndicator {t : ℝ | 0 ≤ t} (lamLoc ⟨l, Finset.mem_singleton_self l⟩)

lemma numDualNodeObj_inl (route : S → Finset L) (c : L → ℝ) (Ubar : S → ℝ → ℝ)
    (s : S) (lamLoc : numVarSets route (Sum.inl s) → ℝ) :
    numDualNodeObj route c Ubar (Sum.inl s) lamLoc =
      ((Ubar s (∑ l : route s, lamLoc l) : ℝ) : EReal) := rfl

lemma numDualNodeObj_inr (route : S → Finset L) (c : L → ℝ) (Ubar : S → ℝ → ℝ)
    (l : L) (lamLoc : numVarSets route (Sum.inr l) → ℝ) :
    numDualNodeObj route c Ubar (Sum.inr l) lamLoc =
      ((c l * lamLoc ⟨l, Finset.mem_singleton_self l⟩ : ℝ) : EReal) +
        TauCeti.erealIndicator {t : ℝ | 0 ≤ t} (lamLoc ⟨l, Finset.mem_singleton_self l⟩) := rfl

variable [Fintype S] [Fintype L]

/-- Every dual link-price variable `λ_l` is star-shaped on `numBipartiteGraph route` with center
`Sum.inr l`. -/
theorem isStarShapedVariable_numBipartite (route : S → Finset L) :
    IsStarShapedVariable (numBipartiteGraph route) (numVarSets route) := by
  rw [isStarShapedVariable_iff]
  intro l; refine ⟨Sum.inr l, by simp, fun v hv hne ↦ ?_⟩
  cases v with
  | inl s => simpa using hv
  | inr l' => exact False.elim (hne (congrArg Sum.inr (Finset.mem_singleton.mp hv).symm))

/-- `primalObjective` of `numDualNodeObj` across `S ⊕ L` equals the global dual NUM objective plus
the nonnegativity indicator `∀ l, 0 ≤ lam l`. -/
theorem sum_numDualNodeObj_eq
    (route : S → Finset L) (c : L → ℝ) (Ubar : S → ℝ → ℝ) (lam : L → ℝ) :
    primalObjective (numVarSets route) (numDualNodeObj route c Ubar) lam =
      ((∑ l : L, c l * lam l + ∑ s : S, Ubar s (∑ l ∈ route s, lam l) : ℝ) : EReal) +
        TauCeti.erealIndicator {y : L → ℝ | ∀ l : L, 0 ≤ y l} lam := by
  classical
  rw [primalObjective_def, Fintype.sum_sum_type]
  have hS : (∑ s : S, numDualNodeObj route c Ubar (Sum.inl s) (fun l ↦ lam l.1)) =
      ((∑ s : S, Ubar s (∑ l ∈ route s, lam l) : ℝ) : EReal) := by
    rw [← coe_finset_sum_ereal]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [numDualNodeObj_inl, EReal.coe_eq_coe_iff]
    exact congrArg (Ubar s) (Finset.sum_coe_sort (route s) lam)
  by_cases hlam : ∀ l : L, 0 ≤ lam l
  · have hL : (∑ l : L, numDualNodeObj route c Ubar (Sum.inr l) (fun j ↦ lam j.1)) =
        ((∑ l : L, c l * lam l : ℝ) : EReal) := by
      rw [← coe_finset_sum_ereal]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [numDualNodeObj_inr, TauCeti.erealIndicator_of_mem (by simpa using hlam l), add_zero]
    rw [hS, hL, TauCeti.erealIndicator_of_mem (by simpa using hlam), add_zero, ← EReal.coe_add,
      add_comm]
  · obtain ⟨l₀, hl₀⟩ : ∃ l₀ : L, ¬ 0 ≤ lam l₀ := by
      by_contra hall; push Not at hall; exact hlam hall
    have hL : (∑ l : L, numDualNodeObj route c Ubar (Sum.inr l) (fun j ↦ lam j.1)) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀), numDualNodeObj_inr,
        TauCeti.erealIndicator_of_notMem (by simpa using hl₀), EReal.coe_add_top,
        EReal.top_add_of_ne_bot]
      exact sum_ne_bot_of_forall _ _ fun l _ ↦ by
        rw [numDualNodeObj_inr]
        exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩
    rw [hS, hL, EReal.coe_add_top, TauCeti.erealIndicator_of_notMem (by simpa using hlam),
      EReal.coe_add_top]

end BipartiteStarShape

end NetworkUtilityMaximization

/-! ### 3. Network Flow Problems and Concrete Arc-Cost Scenarios -/

section NetworkFlow

/-- Exact directed-arc cost decomposition across vertices: splitting each arc cost equally between
its tail vertex `a.1` and head vertex `a.2` recovers `∑ a ∈ 𝒜, φ a`. -/
theorem networkFlow_sum_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : Finset (V × V)) (φ : V × V → ℝ) :
    ∑ a ∈ 𝒜, φ a = ∑ p : V, ((1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.1 = p, φ a +
        (1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.2 = p, φ a) := by
  have htail : (∑ p : V, ∑ a ∈ 𝒜 with a.1 = p, φ a) = ∑ a ∈ 𝒜, φ a := by
    simpa only [Finset.mem_univ, forall_true_left] using Finset.sum_fiberwise_of_maps_to
      (s := 𝒜) (t := (Finset.univ : Finset V)) (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _) φ
  have hhead : (∑ p : V, ∑ a ∈ 𝒜 with a.2 = p, φ a) = ∑ a ∈ 𝒜, φ a := by
    simpa only [Finset.mem_univ, forall_true_left] using Finset.sum_fiberwise_of_maps_to
      (s := 𝒜) (t := (Finset.univ : Finset V)) (g := Prod.snd) (fun _ _ ↦ Finset.mem_univ _) φ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htail, hhead]; ring

/-- Full extended-real reformulation of the network-flow problem: summing the half-weighted
incident arc costs plus nodewise flow-conservation indicators `(B *ᵥ y) p = d p` equals the total
arc cost plus the global indicator `B *ᵥ y = d`. -/
theorem networkFlow_recast {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : Finset (V × V)) (φ : V × V → (V × V → ℝ) → ℝ)
    (B : Matrix V (V × V) ℝ) (d : V → ℝ) (x : V × V → ℝ) :
    ∑ p : V, ((((1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.1 = p, φ a x +
          (1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.2 = p, φ a x : ℝ) : EReal) +
        TauCeti.erealIndicator {y : V × V → ℝ | (B *ᵥ y) p = d p} x) =
      ((∑ a ∈ 𝒜, φ a x : ℝ) : EReal) +
        TauCeti.erealIndicator {y : V × V → ℝ | B *ᵥ y = d} x := by
  by_cases hx : B *ᵥ x = d
  · have hLHS : (∑ p : V, ((((1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.1 = p, φ a x +
            (1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.2 = p, φ a x : ℝ) : EReal) +
          TauCeti.erealIndicator {y : V × V → ℝ | (B *ᵥ y) p = d p} x)) =
        ∑ p : V, (((1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.1 = p, φ a x +
          (1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.2 = p, φ a x : ℝ) : EReal) :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [TauCeti.erealIndicator_of_mem (by simpa using congrFun hx p), add_zero]
    rw [hLHS, TauCeti.erealIndicator_of_mem (by simpa using hx), add_zero, coe_finset_sum_ereal,
      EReal.coe_eq_coe_iff]
    exact (networkFlow_sum_decomp 𝒜 (fun a ↦ φ a x)).symm
  · obtain ⟨p₀, hp₀⟩ : ∃ p₀ : V, (B *ᵥ x) p₀ ≠ d p₀ := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rw [TauCeti.erealIndicator_of_notMem (by simpa using hx), EReal.coe_add_top]
    exact sum_add_indicator_eq_top (fun p ↦ (((1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.1 = p, φ a x +
      (1 / 2 : ℝ) * ∑ a ∈ 𝒜 with a.2 = p, φ a x : ℝ) : EReal))
      (fun _ ↦ EReal.coe_ne_bot _) _ x (by simpa using hp₀)

/-- Underlying undirected communication graph of directed arcs `𝒜 : Finset (V × V)`, connecting
distinct vertices `u ≠ v` whenever `(u, v) ∈ 𝒜` or `(v, u) ∈ 𝒜`. -/
def networkFlowGraph {V : Type*} (𝒜 : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ 𝒜 ∨ (v, u) ∈ 𝒜)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] lemma networkFlowGraph_adj {V : Type*} (𝒜 : Finset (V × V)) (u v : V) :
    (networkFlowGraph 𝒜).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ 𝒜 ∨ (v, u) ∈ 𝒜) := Iff.rfl

/-- Arc-variable dependency set at vertex `p`: all arcs `a ∈ 𝒜` with tail or head equal to `p`. -/
noncomputable def networkFlowVarSets {V : Type*} (𝒜 : Finset (V × V)) (p : V) : Finset ↥𝒜 := by
  classical exact Finset.univ.filter (fun a : ↥𝒜 ↦ a.1.1 = p ∨ a.1.2 = p)

@[simp, grind =] lemma mem_networkFlowVarSets {V : Type*} (𝒜 : Finset (V × V)) (p : V) (a : ↥𝒜) :
    a ∈ networkFlowVarSets 𝒜 p ↔ a.1.1 = p ∨ a.1.2 = p := by classical simp [networkFlowVarSets]

/-- Each arc variable `a = (i, j) ∈ 𝒜` is shared exclusively by its endpoint set `{i, j}`. -/
theorem varNodes_networkFlowVarSets {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : Finset (V × V)) (a : ↥𝒜) : varNodes (networkFlowVarSets 𝒜) a = {a.1.1, a.1.2} := by
  ext p; rw [mem_varNodes, mem_networkFlowVarSets, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm),
    fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩

/-- Every non-loop arc variable `(i, j) ∈ 𝒜` induces a 2-vertex set. -/
theorem card_varNodes_networkFlowVarSets {V : Type*} [Fintype V]
    (𝒜 : Finset (V × V)) (a : ↥𝒜) (ha : a.1.1 ≠ a.1.2) :
    (varNodes (networkFlowVarSets 𝒜) a).card = 2 := by
  classical rw [varNodes_networkFlowVarSets, Finset.card_pair ha]

/-- Every arc-flow variable `a ∈ 𝒜` is star-shaped on `networkFlowGraph 𝒜`. -/
theorem isStarShapedVariable_networkFlow {V : Type*} [Fintype V] (𝒜 : Finset (V × V)) :
    IsStarShapedVariable (networkFlowGraph 𝒜) (networkFlowVarSets 𝒜) := by
  rw [isStarShapedVariable_iff]; intro a
  refine ⟨a.1.1, (mem_networkFlowVarSets 𝒜 a.1.1 a).mpr (Or.inl rfl), fun v hv hne ↦ ?_⟩
  have hv2 : a.1.2 = v := ((mem_networkFlowVarSets 𝒜 v a).mp hv).resolve_left (Ne.symm hne)
  rw [networkFlowGraph_adj]; exact ⟨hne.symm, Or.inl (by rw [← hv2]; exact a.2)⟩

/-- Directed node-arc incidence matrix on `𝒜 : Finset (V × V)`, whose `(p, e)`-entry equals
`(if e.1.2 = p then 1 else 0) - (if e.1.1 = p then 1 else 0)` (`-1` at tail `e.1.1`, `+1` at head
`e.1.2`, and `0` elsewhere for non-loop arcs). -/
def arcIncidenceMatrix {V : Type*} [DecidableEq V] (𝒜 : Finset (V × V)) : Matrix V ↥𝒜 ℝ :=
  Matrix.of fun p e ↦ (if e.1.2 = p then (1 : ℝ) else 0) - (if e.1.1 = p then (1 : ℝ) else 0)

@[simp, grind =] lemma arcIncidenceMatrix_apply {V : Type*} [DecidableEq V]
    (𝒜 : Finset (V × V)) (p : V) (e : ↥𝒜) :
    arcIncidenceMatrix 𝒜 p e =
      (if e.1.2 = p then (1 : ℝ) else 0) - (if e.1.1 = p then (1 : ℝ) else 0) := rfl

/-- At each vertex `p`, `(arcIncidenceMatrix 𝒜 *ᵥ x) p` equals total inflow minus total outflow
and reduces to the local inner product `b_p ⬝ᵥ y` over incident arcs `networkFlowVarSets 𝒜 p`. -/
theorem arcIncidenceMatrix_mulVec_apply {V : Type*} [DecidableEq V]
    (𝒜 : Finset (V × V)) (x : ↥𝒜 → ℝ) (p : V) :
    (arcIncidenceMatrix 𝒜 *ᵥ x) p =
        (∑ e : ↥𝒜 with e.1.2 = p, x e) - (∑ e : ↥𝒜 with e.1.1 = p, x e) ∧
      (arcIncidenceMatrix 𝒜 *ᵥ x) p =
        (fun e : networkFlowVarSets 𝒜 p ↦ arcIncidenceMatrix 𝒜 p e.1) ⬝ᵥ
          (fun e : networkFlowVarSets 𝒜 p ↦ x e.1) := by
  constructor
  · simp only [Matrix.mulVec, dotProduct, arcIncidenceMatrix_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  · simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_coe_sort (networkFlowVarSets 𝒜 p) (fun e ↦ arcIncidenceMatrix 𝒜 p e * x e)]
    symm
    refine Finset.sum_subset (Finset.subset_univ (networkFlowVarSets 𝒜 p)) fun e _ he ↦ ?_
    rw [mem_networkFlowVarSets, not_or] at he
    simp [arcIncidenceMatrix_apply, he.1, he.2]

/-- Nodewise flow-divergence conservation: summing `(arcIncidenceMatrix 𝒜 *ᵥ x) p` across all
vertices `p : V` vanishes identically, so any external demand vector `d = arcIncidenceMatrix 𝒜 *ᵥ x`
satisfies `∑ p, d p = 0`. -/
theorem sum_arcIncidenceMatrix_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (𝒜 : Finset (V × V)) (x : ↥𝒜 → ℝ) :
    (∑ p : V, (arcIncidenceMatrix 𝒜 *ᵥ x) p) = 0 ∧
      ∀ d : V → ℝ, arcIncidenceMatrix 𝒜 *ᵥ x = d → ∑ p : V, d p = 0 := by
  have hzero : (∑ p : V, (arcIncidenceMatrix 𝒜 *ᵥ x) p) = 0 := by
    simp only [Matrix.mulVec, dotProduct, arcIncidenceMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  exact ⟨hzero, fun d hd ↦ hd ▸ hzero⟩

/-- Quadratic arc-flow cost `(1 / 2) * (x - a) ^ 2` around target flow parameter `a`. -/
noncomputable def networkFlowQuadCost (a x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - a) ^ 2

lemma networkFlowQuadCost_def (a x : ℝ) :
    networkFlowQuadCost a x = (1 / 2 : ℝ) * (x - a) ^ 2 := rfl

/-- Strict convexity of the quadratic arc-flow cost `x ↦ (1 / 2) * (x - a) ^ 2` on `ℝ`. -/
theorem strictConvexOn_networkFlowQuadCost (a : ℝ) :
    StrictConvexOn ℝ Set.univ (networkFlowQuadCost a) := by
  refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hαβ ↦ ?_⟩
  simp only [networkFlowQuadCost_def, smul_eq_mul]
  have hsub : α * x + β * y - a = α * (x - a) + β * (y - a) := by linear_combination a * hαβ
  have hId := sq_combo_diff (x - a) (y - a) α β hαβ
  rw [show (x - a) - (y - a) = x - y by ring] at hId
  rw [hsub]
  linarith [hId, mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]

/-- Convexity of the quadratic arc-flow cost `x ↦ (1 / 2) * (x - a) ^ 2` on `ℝ`. -/
theorem convexOn_networkFlowQuadCost (a : ℝ) :
    ConvexOn ℝ Set.univ (networkFlowQuadCost a) :=
  (strictConvexOn_networkFlowQuadCost a).convexOn

/-- Convexity of the aggregate quadratic network-flow objective
`x ↦ ∑ e : ↥𝒜, (1 / 2) * (x e - a e) ^ 2`. -/
theorem convexOn_sum_networkFlowQuadCost {V : Type*} (𝒜 : Finset (V × V)) (a : ↥𝒜 → ℝ) :
    ConvexOn ℝ Set.univ (fun x : ↥𝒜 → ℝ ↦ ∑ e : ↥𝒜, networkFlowQuadCost (a e) (x e)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ (convexOn_networkFlowQuadCost (a e)).2
    (Set.mem_univ (x e)) (Set.mem_univ (y e)) hα hβ hαβ

/-- Kleinrock M/M/1 queueing-delay arc cost `x / (c - x)` for arc capacity `c`. -/
noncomputable def networkFlowDelayCost (c x : ℝ) : ℝ := x / (c - x)

lemma networkFlowDelayCost_def (c x : ℝ) : networkFlowDelayCost c x = x / (c - x) := rfl

/-- Strict convexity of the Kleinrock queueing-delay arc cost `x ↦ x / (c - x)` on `Set.Ico 0 c`
for positive arc capacity `0 < c`. -/
theorem strictConvexOn_networkFlowDelayCost {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ (Set.Ico 0 c) (networkFlowDelayCost c) := by
  refine ⟨convex_Ico 0 c, fun x hx_mem y hy_mem hxy α β hα hβ hαβ ↦ ?_⟩
  simp only [networkFlowDelayCost_def, smul_eq_mul]
  have hx : 0 < c - x := sub_pos.mpr hx_mem.2
  have hy : 0 < c - y := sub_pos.mpr hy_mem.2
  have hcxy : c - (α * x + β * y) = α * (c - x) + β * (c - y) := by linear_combination -c * hαβ
  have hw : 0 < c - (α * x + β * y) := by rw [hcxy]; positivity
  have hdiff : α * (x / (c - x)) + β * (y / (c - y)) -
        (α * x + β * y) / (c - (α * x + β * y)) =
      (c * α * β * (x - y) ^ 2) / ((c - x) * (c - y) * (c - (α * x + β * y))) := by
    field_simp [hx.ne', hy.ne', hw.ne']; rw [show α = 1 - β by linarith]; ring
  linarith [div_pos (mul_pos (mul_pos (mul_pos hc hα) hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)))
    (mul_pos (mul_pos hx hy) hw)]

/-- Convexity of the Kleinrock queueing-delay arc cost `x ↦ x / (c - x)` on `Set.Ico 0 c` for
positive arc capacity `0 < c`. -/
theorem convexOn_networkFlowDelayCost {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.Ico 0 c) (networkFlowDelayCost c) :=
  (strictConvexOn_networkFlowDelayCost hc).convexOn

/-- Nodewise augmented-Lagrangian objective `∑ i, (y_i / (c_i - y_i) + v_i y_i + a_i y_i ^ 2)`
for the queueing-delay network-flow subproblem over incident arcs `i : ι`. -/
noncomputable def networkFlowNodeSubprobObj {ι : Type*} [Fintype ι] (c v a y : ι → ℝ) : ℝ :=
  ∑ i : ι, (networkFlowDelayCost (c i) (y i) + v i * y i + a i * (y i) ^ 2)

lemma networkFlowNodeSubprobObj_def {ι : Type*} [Fintype ι] (c v a y : ι → ℝ) :
    networkFlowNodeSubprobObj c v a y =
      ∑ i : ι, (networkFlowDelayCost (c i) (y i) + v i * y i + a i * (y i) ^ 2) := rfl

/-- Convexity of the nodewise queueing-delay subproblem objective `networkFlowNodeSubprobObj` on
`{y | ∀ i, y i ∈ Set.Ico 0 (c i)}` when `∀ i, 0 < c i` and `∀ i, 0 ≤ a i`. -/
theorem convexOn_networkFlowNodeSubprobObj {ι : Type*} [Fintype ι]
    {c v a : ι → ℝ} (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) :
    ConvexOn ℝ {y : ι → ℝ | ∀ i, y i ∈ Set.Ico 0 (c i)}
      (networkFlowNodeSubprobObj c v a) := by
  refine ⟨fun x hx y hy α β hα hβ hαβ i ↦ (convex_Ico 0 (c i)) (hx i) (hy i) hα hβ hαβ,
    fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  simp only [networkFlowNodeSubprobObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdelay : networkFlowDelayCost (c i) (α * x i + β * y i) ≤
      α * networkFlowDelayCost (c i) (x i) + β * networkFlowDelayCost (c i) (y i) :=
    (convexOn_networkFlowDelayCost (hc i)).2 (hx i) (hy i) hα hβ hαβ
  have hsq : (α * x i + β * y i) ^ 2 ≤ α * x i ^ 2 + β * y i ^ 2 := by
    linarith [sq_combo_diff (x i) (y i) α β hαβ,
      mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (x i - y i))]
  linarith [mul_le_mul_of_nonneg_left hsq (ha i)]

end NetworkFlow

end Papers.arxiv_1312_0263
