module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglei Song, "On the Independent Set and
   Common Subgraph Problems in Random Graphs", arXiv:1308.1556, https://arxiv.org/abs/1308.1556.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.Product
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Card

import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for `arXiv:1308.1556`

Defines the Erdős–Rényi random graph distribution $G(V, p)$ as a discrete `PMF (SimpleGraph V)`
over finite simple graphs via `Cslib.Probability.PMF.pi` and a Bernoulli coin `PMF Bool`,
establishes its induced-subgraph marginal law and expectation interface, defines common induced
subgraphs and their executable witnesses, and provides computable `Cslib.Algorithms.Lean.TimeM ℕ`
graph primitives (adjacency queries, degree computation, subset/permutation enumeration, and
brute-force maximum independent set) with exact correctness and step-count guarantees.

Reference: Yinglei Song, *On the Independent Set and Common Subgraph Problems in Random Graphs*,
`arXiv:1308.1556` (2013), Sections 2–5.
-/

public section

namespace Papers.arxiv_1308_1556

open Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### 1. Erdős–Rényi Random Graph Distribution -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `p` and `false` with
probability `1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hp))

/-- Point mass of `bernoulliPMF` at `true`. -/
@[simp]
theorem bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = (p : ℝ≥0∞) := by
  simp [bernoulliPMF]

/-- Point mass of `bernoulliPMF` at `false`. -/
@[simp]
theorem bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = 1 - (p : ℝ≥0∞) := by
  simp [bernoulliPMF]

/-- Real-valued probability of `true` under `bernoulliPMF`. -/
theorem bernoulliPMF_true_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp true).toReal = (p : ℝ) := by
  simp [bernoulliPMF]

/-- Real-valued probability of `false` under `bernoulliPMF`. -/
theorem bernoulliPMF_false_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp false).toReal = 1 - (p : ℝ) := by
  rw [bernoulliPMF_false, ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr hp)
    ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal]

/-- Canonical bijection between Boolean assignments on non-diagonal unordered vertex pairs and
simple graphs on `V`. -/
noncomputable def edgeBoolEquiv (V : Type*) :
    ({e : Sym2 V // ¬ e.IsDiag} → Bool) ≃ SimpleGraph V where
  toFun ω :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  invFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      cases hval : ω ⟨s(u, v), he⟩ <;> simp [huv, hval]
  right_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [SimpleGraph.irrefl]
    · classical
      simp [huv]

/-- Adjacency characterization for `edgeBoolEquiv`. -/
@[simp]
theorem edgeBoolEquiv_adj (V : Type*) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (u v : V) :
    (edgeBoolEquiv V ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true := by
  rfl

/-- Edge-set membership characterization for `edgeBoolEquiv`. -/
@[simp]
theorem edgeBoolEquiv_mem_edgeSet (V : Type*) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e.1 ∈ (edgeBoolEquiv V ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp [edgeBoolEquiv, Sym2.mk_isDiag_iff.not.mp he]

/-- The number of edges of `edgeBoolEquiv V ω` equals the count of `true` coordinates of `ω`. -/
theorem card_edgeFinset_edgeBoolEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool)
    [DecidableRel (edgeBoolEquiv V ω).Adj] :
    ((edgeBoolEquiv V ω).edgeFinset.card : ℝ) =
      ∑ e : {e : Sym2 V // ¬ e.IsDiag}, if ω e = true then (1 : ℝ) else 0 := by
  have hcard : (edgeBoolEquiv V ω).edgeFinset.card =
      (Finset.univ.filter fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ ω e = true).card := by
    refine Finset.card_bij (fun e he ↦ ⟨e, (edgeBoolEquiv V ω).not_isDiag_of_mem_edgeSet
      (SimpleGraph.mem_edgeFinset.mp he)⟩) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (edgeBoolEquiv_mem_edgeSet V ω _).mp
        (SimpleGraph.mem_edgeFinset.mp he)⟩
    · intro e₁ _ e₂ _ h
      exact congrArg Subtype.val h
    · rintro ⟨e, hnd⟩ he
      rw [Finset.mem_filter] at he
      exact ⟨e, SimpleGraph.mem_edgeFinset.mpr ((edgeBoolEquiv_mem_edgeSet V ω ⟨e, hnd⟩).mpr he.2),
        rfl⟩
  rw [hcard, Finset.sum_boole]

/-- Independent homogeneous Bernoulli product distribution on non-diagonal pairs of `V`. -/
noncomputable def edgePMF (V : Type*) [Fintype V] [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1) :
    PMF ({e : Sym2 V // ¬ e.IsDiag} → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : {e : Sym2 V // ¬ e.IsDiag} ↦ bernoulliPMF p hp)

/-- Product characterization of `edgePMF`. -/
theorem edgePMF_eq_pi (V : Type*) [Fintype V] [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1) :
    edgePMF V p hp =
      Cslib.Probability.PMF.pi (fun _ : {e : Sym2 V // ¬ e.IsDiag} ↦ bernoulliPMF p hp) := by
  rfl

/-- Vertex degree of `v` in `G` without requiring a decidability instance, equal to `G.degree v`
whenever `G.neighborSet v` is a `Fintype`. -/
noncomputable def graphDeg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card (G.neighborSet v)

/-- `graphDeg G v` coincides with Mathlib's `G.degree v`. -/
theorem graphDeg_eq_degree {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    graphDeg G v = G.degree v := by
  rw [graphDeg, Nat.card_eq_fintype_card, SimpleGraph.degree, SimpleGraph.neighborFinset,
    Set.toFinset_card]

/-- The Erdős–Rényi random graph distribution $G(V, p)$ on `SimpleGraph V`, where each unordered
pair of distinct vertices is independently included as an edge with probability `p`. -/
noncomputable def erdosRenyiPMF (V : Type*) [Fintype V] [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1) :
    PMF (SimpleGraph V) :=
  (edgePMF V p hp).map (edgeBoolEquiv V)

/-- Joint distribution of two independent Erdős–Rényi random graphs $G(V, p)$ and $H(U, q)$. -/
noncomputable def erdosRenyiProdPMF (V U : Type*) [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1) :
    PMF (SimpleGraph V × SimpleGraph U) :=
  (erdosRenyiPMF V p hp).bind fun G ↦ (erdosRenyiPMF U q hq).map fun H ↦ (G, H)

/-- Event probability under `erdosRenyiPMF` pulls back along `edgeBoolEquiv` to `edgePMF`. -/
theorem erdosRenyiPMF_toOuterMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ≥0) (hp : p ≤ 1) (A : Set (SimpleGraph V)) :
    (erdosRenyiPMF V p hp).toOuterMeasure A =
      (edgePMF V p hp).toOuterMeasure ((edgeBoolEquiv V) ⁻¹' A) := by
  classical
  rw [erdosRenyiPMF, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  rw [← (edgeBoolEquiv V).tsum_eq]
  refine tsum_congr fun ω ↦ ?_
  by_cases h : edgeBoolEquiv V ω ∈ A
  · simp [h]
  · simp [h]

/-- Point mass of `edgeBoolEquiv V ω` under `erdosRenyiPMF` equals `edgePMF V p hp ω`. -/
theorem erdosRenyiPMF_apply_edgeBoolEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ≥0) (hp : p ≤ 1) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    erdosRenyiPMF V p hp (edgeBoolEquiv V ω) = edgePMF V p hp ω := by
  classical
  rw [erdosRenyiPMF, PMF.map_apply, tsum_eq_single ω]
  · simp
  · intro ω' hne
    have : edgeBoolEquiv V ω ≠ edgeBoolEquiv V ω' :=
      fun h ↦ hne ((edgeBoolEquiv V).injective h).symm
    simp [this]

/-- Point mass of a pair `(G, H)` under `erdosRenyiProdPMF` is the product of marginals. -/
theorem erdosRenyiProdPMF_apply {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1)
    (GH : SimpleGraph V × SimpleGraph U) :
    erdosRenyiProdPMF V U p q hp hq GH =
      erdosRenyiPMF V p hp GH.1 * erdosRenyiPMF U q hq GH.2 :=
  bind_map_prodMk_apply (erdosRenyiPMF V p hp) (fun _ ↦ erdosRenyiPMF U q hq) GH

private theorem erdosRenyiProdPMF_eq_map_edge {V U : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1) :
    erdosRenyiProdPMF V U p q hp hq =
      ((edgePMF V p hp).bind fun ω₁ ↦ (edgePMF U q hq).map fun ω₂ ↦ (ω₁, ω₂)).map
        (Equiv.prodCongr (edgeBoolEquiv V) (edgeBoolEquiv U)) := by
  rw [erdosRenyiProdPMF, erdosRenyiPMF, erdosRenyiPMF, PMF.map_bind, PMF.bind_map]
  congr 1
  funext ω₁
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- Real-valued expectation of a non-negative `ℕ`-valued cost function on `G(V, p)`. -/
noncomputable def expectedNat {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1)
    (cost : SimpleGraph V → ℕ) : ℝ :=
  ∑' G : SimpleGraph V, (erdosRenyiPMF V p hp G).toReal * (cost G : ℝ)

/-- Real-valued expected computation time of a `TimeM ℕ` algorithm on `G(Fin n, p)`. -/
noncomputable def expectedTime {n : ℕ} {α : Type*} (p : ℝ≥0) (hp : p ≤ 1)
    (alg : (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] → TimeM ℕ α) : ℝ :=
  expectedNat p hp (fun G ↦ (@alg G (Classical.decRel G.Adj)).time)

/-- Semantic unfolding of `expectedTime` in terms of `expectedNat`. -/
theorem expectedTime_eq_expectedNat {n : ℕ} {α : Type*} (p : ℝ≥0) (hp : p ≤ 1)
    (alg : (G : SimpleGraph (Fin n)) → [DecidableRel G.Adj] → TimeM ℕ α) :
    expectedTime p hp alg = expectedNat p hp (fun G ↦ (@alg G (Classical.decRel G.Adj)).time) := by
  rfl

/-- Real-valued expected computation time of a two-graph `TimeM ℕ` algorithm on independent random
graphs `(G(Fin n, p), H(Fin m, q))`. -/
noncomputable def expectedTimeProd {n m : ℕ} {α : Type*}
    (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1)
    (alg : (G : SimpleGraph (Fin n)) → (H : SimpleGraph (Fin m)) →
      [DecidableRel G.Adj] → [DecidableRel H.Adj] → TimeM ℕ α) : ℝ :=
  ∑' GH : SimpleGraph (Fin n) × SimpleGraph (Fin m),
    (erdosRenyiProdPMF (Fin n) (Fin m) p q hp hq GH).toReal *
      ((@alg GH.1 GH.2 (Classical.decRel GH.1.Adj) (Classical.decRel GH.2.Adj)).time : ℝ)

/-- Pointwise real upper bound on two-graph algorithm time yields the same bound on
`expectedTimeProd`. -/
theorem expectedTimeProd_le_const {n m : ℕ} {α : Type*} (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1)
    (alg : (G : SimpleGraph (Fin n)) → (H : SimpleGraph (Fin m)) →
      [DecidableRel G.Adj] → [DecidableRel H.Adj] → TimeM ℕ α)
    (B : ℝ)
    (h : ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      [DecidableRel G.Adj] [DecidableRel H.Adj], ((alg G H).time : ℝ) ≤ B) :
    expectedTimeProd p q hp hq alg ≤ B := by
  classical
  let μ := (edgePMF (Fin n) p hp).bind fun ω₁ ↦ (edgePMF (Fin m) q hq).map fun ω₂ ↦ (ω₁, ω₂)
  let e := Equiv.prodCongr (edgeBoolEquiv (Fin n)) (edgeBoolEquiv (Fin m))
  let cost : SimpleGraph (Fin n) × SimpleGraph (Fin m) → ℕ :=
    fun GH ↦ (@alg GH.1 GH.2 (Classical.decRel GH.1.Adj) (Classical.decRel GH.2.Adj)).time
  have htsum : expectedTimeProd p q hp hq alg =
      ∑ ω, (μ ω).toReal * (cost (e ω) : ℝ) := by
    rw [expectedTimeProd, erdosRenyiProdPMF_eq_map_edge]
    exact tsum_toReal_map_mul_natCast μ e cost
  rw [htsum]
  exact sum_mul_le μ (fun ω ↦ (cost (e ω) : ℝ)) B (fun ω ↦ h _ _)

/-- Indicator-split upper bound for `expectedTimeProd`: if `time ≤ A` outside `bad` and
`time ≤ B` everywhere, then `expectedTimeProd ≤ A + B * P(bad)` (for `0 ≤ A`). -/
theorem expectedTimeProd_le_add_mul_prob {n m : ℕ} {α : Type*}
    (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1)
    (alg : (G : SimpleGraph (Fin n)) → (H : SimpleGraph (Fin m)) →
      [DecidableRel G.Adj] → [DecidableRel H.Adj] → TimeM ℕ α)
    (bad : Set (SimpleGraph (Fin n) × SimpleGraph (Fin m))) {A B : ℝ}
    (hA : 0 ≤ A)
    (hgood : ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      [DecidableRel G.Adj] [DecidableRel H.Adj], (G, H) ∉ bad → ((alg G H).time : ℝ) ≤ A)
    (hall : ∀ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
      [DecidableRel G.Adj] [DecidableRel H.Adj], ((alg G H).time : ℝ) ≤ B) :
    expectedTimeProd p q hp hq alg ≤
      A + B * ((erdosRenyiProdPMF (Fin n) (Fin m) p q hp hq).toOuterMeasure bad).toReal := by
  classical
  let μ := (edgePMF (Fin n) p hp).bind fun ω₁ ↦ (edgePMF (Fin m) q hq).map fun ω₂ ↦ (ω₁, ω₂)
  let e := Equiv.prodCongr (edgeBoolEquiv (Fin n)) (edgeBoolEquiv (Fin m))
  let cost : SimpleGraph (Fin n) × SimpleGraph (Fin m) → ℕ :=
    fun GH ↦ (@alg GH.1 GH.2 (Classical.decRel GH.1.Adj) (Classical.decRel GH.2.Adj)).time
  have htsum : expectedTimeProd p q hp hq alg =
      ∑ ω, (μ ω).toReal * (cost (e ω) : ℝ) := by
    rw [expectedTimeProd, erdosRenyiProdPMF_eq_map_edge]
    exact tsum_toReal_map_mul_natCast μ e cost
  have hprob : (erdosRenyiProdPMF (Fin n) (Fin m) p q hp hq).toOuterMeasure bad =
      μ.toOuterMeasure (e ⁻¹' bad) := by
    rw [erdosRenyiProdPMF_eq_map_edge, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← e.tsum_eq]
    refine tsum_congr fun ω ↦ ?_
    have hmap : μ.map e (e ω) = μ ω := by
      rw [PMF.map_apply, tsum_eq_single ω]
      · simp
      · intro ω' hne
        have : e ω ≠ e ω' := fun h ↦ hne (e.injective h).symm
        simp [this]
    by_cases hmem : e ω ∈ bad
    · simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]
      exact hmap
    · simp only [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem (show ω ∉ e ⁻¹' bad from hmem)]
  rw [htsum, hprob, toOuterMeasure_apply_toReal]
  have hterm : ∀ ω, (μ ω).toReal * (cost (e ω) : ℝ) ≤
      (μ ω).toReal * A + B * (if ω ∈ e ⁻¹' bad then (μ ω).toReal else 0) := by
    intro ω
    have hμ : 0 ≤ (μ ω).toReal := ENNReal.toReal_nonneg
    by_cases hω : e ω ∈ bad
    · simp only [Set.mem_preimage, hω, ↓reduceIte]
      have hc : (cost (e ω) : ℝ) ≤ B := hall _ _
      nlinarith
    · simp only [Set.mem_preimage, hω, ↓reduceIte, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hgood _ _ hω) hμ
  calc
    ∑ ω, (μ ω).toReal * (cost (e ω) : ℝ)
        ≤ ∑ ω, ((μ ω).toReal * A + B * (if ω ∈ e ⁻¹' bad then (μ ω).toReal else 0)) :=
          Finset.sum_le_sum fun ω _ ↦ hterm ω
    _ = (∑ ω, (μ ω).toReal) * A +
          B * ∑ ω, (if ω ∈ e ⁻¹' bad then (μ ω).toReal else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = A + B * ∑ ω, (if ω ∈ e ⁻¹' bad then (μ ω).toReal else 0) := by
          rw [sum_toReal, one_mul]

/-- `expectedNat` pushed back to the finite space of edge-indicator functions. -/
theorem expectedNat_eq_sum_edgePMF {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ≥0) (hp : p ≤ 1) (cost : SimpleGraph V → ℕ) :
    expectedNat p hp cost =
      ∑ ω : {e : Sym2 V // ¬ e.IsDiag} → Bool,
        (edgePMF V p hp ω).toReal * (cost (edgeBoolEquiv V ω) : ℝ) :=
  tsum_toReal_map_mul_natCast (edgePMF V p hp) (edgeBoolEquiv V) cost

/-- `expectedNat` is monotone in pointwise cost bounds. -/
theorem expectedNat_le_of_le {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1)
    {c₁ c₂ : SimpleGraph V → ℕ} (h : ∀ G, (c₁ G : ℝ) ≤ (c₂ G : ℝ)) :
    expectedNat p hp c₁ ≤ expectedNat p hp c₂ := by
  rw [expectedNat_eq_sum_edgePMF, expectedNat_eq_sum_edgePMF]
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h _) ENNReal.toReal_nonneg

/-- Pointwise real upper bound on `cost` gives the same bound on `expectedNat`. -/
theorem expectedNat_le_const {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1)
    (cost : SimpleGraph V → ℕ) (B : ℝ) (h : ∀ G, (cost G : ℝ) ≤ B) :
    expectedNat p hp cost ≤ B := by
  rw [expectedNat_eq_sum_edgePMF]
  exact sum_mul_le (edgePMF V p hp) (fun ω ↦ (cost (edgeBoolEquiv V ω) : ℝ)) B (fun ω ↦ h _)

/-- Pointwise real upper bound `cost G ≤ f G` transferred to a finite sum over `edgePMF`. -/
theorem expectedNat_le_sum_real {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1)
    (cost : SimpleGraph V → ℕ) (f : SimpleGraph V → ℝ) (h : ∀ G, (cost G : ℝ) ≤ f G) :
    expectedNat p hp cost ≤
      ∑ ω : {e : Sym2 V // ¬ e.IsDiag} → Bool,
        (edgePMF V p hp ω).toReal * f (edgeBoolEquiv V ω) := by
  rw [expectedNat_eq_sum_edgePMF]
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h _) ENNReal.toReal_nonneg

/-- Indicator-split upper bound: if `cost G ≤ A` outside `bad` and `cost G ≤ B` everywhere,
then `expectedNat p hp cost ≤ A + B * P(bad)` (for `0 ≤ A`). -/
theorem expectedNat_le_add_mul_prob {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ≥0) (hp : p ≤ 1) (cost : SimpleGraph V → ℕ) (bad : Set (SimpleGraph V)) {A B : ℝ}
    (hA : 0 ≤ A) (hgood : ∀ G, G ∉ bad → (cost G : ℝ) ≤ A) (hall : ∀ G, (cost G : ℝ) ≤ B) :
    expectedNat p hp cost ≤ A + B * ((erdosRenyiPMF V p hp).toOuterMeasure bad).toReal := by
  classical
  rw [expectedNat_eq_sum_edgePMF, erdosRenyiPMF_toOuterMeasure, toOuterMeasure_apply_toReal]
  have hterm : ∀ ω : {e : Sym2 V // ¬ e.IsDiag} → Bool,
      (edgePMF V p hp ω).toReal * (cost (edgeBoolEquiv V ω) : ℝ) ≤
        (edgePMF V p hp ω).toReal * A +
          B * (if ω ∈ (edgeBoolEquiv V) ⁻¹' bad then (edgePMF V p hp ω).toReal else 0) := by
    intro ω
    have hμ : 0 ≤ (edgePMF V p hp ω).toReal := ENNReal.toReal_nonneg
    by_cases hω : edgeBoolEquiv V ω ∈ bad
    · simp only [Set.mem_preimage, hω, ↓reduceIte]
      have hc : (cost (edgeBoolEquiv V ω) : ℝ) ≤ B := hall _
      nlinarith
    · simp only [Set.mem_preimage, hω, ↓reduceIte, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hgood _ hω) hμ
  calc
    ∑ ω, (edgePMF V p hp ω).toReal * (cost (edgeBoolEquiv V ω) : ℝ)
        ≤ ∑ ω, ((edgePMF V p hp ω).toReal * A +
            B * (if ω ∈ (edgeBoolEquiv V) ⁻¹' bad then (edgePMF V p hp ω).toReal else 0)) :=
          Finset.sum_le_sum fun ω _ ↦ hterm ω
    _ = (∑ ω, (edgePMF V p hp ω).toReal) * A +
          B * ∑ ω, (if ω ∈ (edgeBoolEquiv V) ⁻¹' bad then (edgePMF V p hp ω).toReal else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = A + B * ∑ ω, (if ω ∈ (edgeBoolEquiv V) ⁻¹' bad then (edgePMF V p hp ω).toReal else 0) := by
          rw [sum_toReal, one_mul]

/-- Restriction of a product PMF along an injection of index sets recovers the restricted product
PMF. -/
theorem pi_map_comp_embedding {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {α : Type*} [Finite α]
    (q : ι₂ → PMF α) (g : ι₁ ↪ ι₂) :
    (Cslib.Probability.PMF.pi q).map (fun ω i ↦ ω (g i)) =
      Cslib.Probability.PMF.pi (fun i ↦ q (g i)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext ω₁
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  let S : Finset ι₂ := Finset.univ.map g
  let e : (ι₂ → α) ≃ (S → α) × (↥(Sᶜ : Finset ι₂) → α) :=
    { toFun := fun ω ↦ (fun x ↦ ω x.1, fun x ↦ ω x.1)
      invFun := fun p j ↦ if hj : j ∈ S then p.1 ⟨j, hj⟩ else p.2 ⟨j, Finset.mem_compl.mpr hj⟩
      left_inv := fun ω ↦ by
        funext j
        by_cases hj : j ∈ S <;> simp [hj]
      right_inv := fun ⟨a, b⟩ ↦ by
        ext ⟨j, hj⟩
        · simp [hj]
        · have hns : j ∉ S := Finset.mem_compl.mp hj
          simp [hns] }
  have hex : ∀ x : S, ∃ i : ι₁, g i = x.1 := fun x ↦ by
    rcases Finset.mem_map.mp x.2 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let a₀ : S → α := fun x ↦ ω₁ (Classical.choose (hex x))
  have ha₀ : ∀ i : ι₁, a₀ ⟨g i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ = ω₁ i := by
    intro i
    dsimp only [a₀]
    exact congrArg ω₁ (g.injective (Classical.choose_spec
      (hex ⟨g i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)))
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type]
  have hcond : ∀ (a : S → α) (b : ↥(Sᶜ : Finset ι₂) → α),
      (ω₁ = fun i ↦ e.symm (a, b) (g i)) ↔ a = a₀ := by
    intro a b
    constructor
    · intro h
      funext ⟨j, hj⟩
      rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
      have hi := congrFun h i
      have hmem : g i ∈ S := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [e, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte] at hi
      rw [ha₀ i, hi]
    · intro h
      subst h
      funext i
      have hmem : g i ∈ S := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [e, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte, ha₀]
  have hsum : (∑ x : S → α, ∑ y : ↥(Sᶜ : Finset ι₂) → α,
      if ω₁ = fun i ↦ e.symm (x, y) (g i) then Cslib.Probability.PMF.pi q (e.symm (x, y)) else 0) =
      ∑ y : ↥(Sᶜ : Finset ι₂) → α, Cslib.Probability.PMF.pi q (e.symm (a₀, y)) := by
    rw [Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact ite_eq_left ((hcond a₀ b).mpr rfl)
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      exact ite_eq_right (fun h ↦ ha ((hcond a b).mp h))
    · intro h; exact absurd (Finset.mem_univ a₀) h
  trans (∑ y : ↥(Sᶜ : Finset ι₂) → α, Cslib.Probability.PMF.pi q (e.symm (a₀, y)))
  · exact (Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ by congr 1).trans hsum
  have hsplit : ∀ b : ↥(Sᶜ : Finset ι₂) → α,
      Cslib.Probability.PMF.pi q (e.symm (a₀, b)) =
        (∏ i : ι₁, q (g i) (ω₁ i)) * ∏ x : ↥(Sᶜ : Finset ι₂), q x.1 (b x) := by
    intro b
    rw [pi_apply, ← Finset.prod_mul_prod_compl S (fun j ↦ q j (e.symm (a₀, b) j))]
    congr 1
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmem : g i ∈ S := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
      simp only [e, Equiv.coe_fn_symm_mk, hmem, ↓reduceDIte, ha₀]
    · rw [← Finset.prod_coe_sort (Sᶜ : Finset ι₂)]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hns : x.1 ∉ S := Finset.mem_compl.mp x.2
      simp only [e, Equiv.coe_fn_symm_mk, hns, ↓reduceDIte]
  simp_rw [hsplit, ← Finset.mul_sum]
  have h1 : ∑ b : ↥(Sᶜ : Finset ι₂) → α, ∏ x : ↥(Sᶜ : Finset ι₂), q x.1 (b x) = 1 := by
    rw [← Fintype.prod_sum (fun (x : ↥(Sᶜ : Finset ι₂)) (v : α) ↦ q x.1 v)]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    simpa only [tsum_fintype] using (q x.1).tsum_coe
  rw [h1, mul_one]

/-- Induced-subgraph marginal law: pulling back $G(V, p)$ along any vertex embedding
$f : W \hookrightarrow V$ yields the Erdős–Rényi distribution $G(W, p)$. -/
theorem erdosRenyiPMF_map_comap {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (p : ℝ≥0) (hp : p ≤ 1) (f : W ↪ V) :
    (erdosRenyiPMF V p hp).map (fun G ↦ G.comap f) = erdosRenyiPMF W p hp := by
  let g : {e : Sym2 W // ¬ e.IsDiag} ↪ {e : Sym2 V // ¬ e.IsDiag} :=
    { toFun := fun ⟨e, hnd⟩ ↦ ⟨e.map f, by
        induction e using Sym2.ind with
        | _ u v =>
          simpa [Sym2.mk_isDiag_iff, f.injective.eq_iff] using hnd⟩
      inj' := by
        rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
        exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h)) }
  have hcomm : (fun G : SimpleGraph V ↦ G.comap f) ∘ edgeBoolEquiv V =
      edgeBoolEquiv W ∘ (fun ω i ↦ ω (g i)) := by
    funext ω
    ext u v
    simp only [Function.comp_apply, SimpleGraph.comap_adj, edgeBoolEquiv_adj]
    constructor
    · rintro ⟨h, hω⟩
      exact ⟨fun huv ↦ h (congrArg f huv), hω⟩
    · rintro ⟨h, hω⟩
      exact ⟨f.injective.ne h, hω⟩
  rw [erdosRenyiPMF, PMF.map_comp, hcomm, ← PMF.map_comp, erdosRenyiPMF]
  congr 1
  exact pi_map_comp_embedding (fun _ ↦ bernoulliPMF p hp) g

/-- Joint induced-subgraph marginal law: pulling back two independent Erdős–Rényi random graphs
along vertex embeddings `f : W₁ ↪ V` and `g : W₂ ↪ U` yields independent Erdős–Rényi random graphs
on `W₁` and `W₂`. -/
theorem erdosRenyiProdPMF_map_comap {V U W₁ W₂ : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (p q : ℝ≥0) (hp : p ≤ 1) (hq : q ≤ 1) (f : W₁ ↪ V) (g : W₂ ↪ U) :
    (erdosRenyiProdPMF V U p q hp hq).map (fun GH ↦ (GH.1.comap f, GH.2.comap g)) =
      erdosRenyiProdPMF W₁ W₂ p q hp hq := by
  rw [erdosRenyiProdPMF, PMF.map_bind]
  have hinner : ∀ G : SimpleGraph V,
      ((erdosRenyiPMF U q hq).map (fun H ↦ (G, H))).map
          (fun GH : SimpleGraph V × SimpleGraph U ↦ (GH.1.comap f, GH.2.comap g)) =
        (erdosRenyiPMF W₂ q hq).map (fun H' ↦ (G.comap f, H')) := by
    intro G
    rw [PMF.map_comp, ← erdosRenyiPMF_map_comap q hq g, PMF.map_comp]
    rfl
  simp_rw [hinner]
  rw [erdosRenyiProdPMF, ← erdosRenyiPMF_map_comap p hp f, PMF.bind_map]
  rfl

/-- Expectation of a cost evaluated on an induced subgraph `G.comap f` equals the expectation on
the smaller Erdős–Rényi random graph `G(W, p)`. -/
theorem expectedNat_comap {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (p : ℝ≥0) (hp : p ≤ 1)
    (f : W ↪ V) (cost : SimpleGraph W → ℕ) :
    expectedNat p hp (fun G : SimpleGraph V ↦ cost (G.comap f)) = expectedNat p hp cost := by
  let g : {e : Sym2 W // ¬ e.IsDiag} ↪ {e : Sym2 V // ¬ e.IsDiag} :=
    { toFun := fun ⟨e, hnd⟩ ↦ ⟨e.map f, by
        induction e using Sym2.ind with
        | _ u v =>
          simpa [Sym2.mk_isDiag_iff, f.injective.eq_iff] using hnd⟩
      inj' := by
        rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
        exact Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h)) }
  have hcomm : ∀ ω : {e : Sym2 V // ¬ e.IsDiag} → Bool,
      (edgeBoolEquiv V ω).comap f = edgeBoolEquiv W (fun i ↦ ω (g i)) := by
    intro ω
    ext u v
    simp only [SimpleGraph.comap_adj, edgeBoolEquiv_adj]
    constructor
    · rintro ⟨h, hω⟩
      exact ⟨fun huv ↦ h (congrArg f huv), hω⟩
    · rintro ⟨h, hω⟩
      exact ⟨f.injective.ne h, hω⟩
  rw [expectedNat_eq_sum_edgePMF, expectedNat_eq_sum_edgePMF]
  have hmap : (edgePMF V p hp).map (fun ω i ↦ ω (g i)) = edgePMF W p hp :=
    pi_map_comp_embedding (fun _ ↦ bernoulliPMF p hp) g
  have htsum := tsum_toReal_map_mul_natCast (edgePMF V p hp) (fun ω i ↦ ω (g i))
    (fun ω₁ ↦ cost (edgeBoolEquiv W ω₁))
  rw [hmap, tsum_fintype] at htsum
  calc
    ∑ ω, (edgePMF V p hp ω).toReal * (cost ((edgeBoolEquiv V ω).comap f) : ℝ)
        = ∑ ω, (edgePMF V p hp ω).toReal * (cost (edgeBoolEquiv W (fun i ↦ ω (g i))) : ℝ) := by
          refine Finset.sum_congr rfl fun ω _ ↦ by rw [hcomm ω]
    _ = ∑ ω₁, (edgePMF W p hp ω₁).toReal * (cost (edgeBoolEquiv W ω₁) : ℝ) := htsum.symm

/-! ### 2. Common Induced Subgraphs and Executable Witnesses -/

/-- Two graphs `G` and `H` share a common induced subgraph of size `k` if there exist vertex
subsets `S₁` of `G` and `S₂` of `H`, each of cardinality `k`, whose induced subgraphs are
isomorphic. -/
@[expose]
def HasCommonSubgraph {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) (k : ℕ) : Prop :=
  ∃ (S₁ : Finset V) (S₂ : Finset U),
    S₁.card = k ∧ S₂.card = k ∧ Nonempty ((G.induce (S₁ : Set V)) ≃g (H.induce (S₂ : Set U)))

/-- Equivalence with the paper's formulation (Section 4): there exists a graph `K` on `Fin k`
isomorphic to an induced subgraph of both `G` and `H`. -/
theorem hasCommonSubgraph_iff_exists_graph {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U)
    (k : ℕ) :
    HasCommonSubgraph G H k ↔
      ∃ (K : SimpleGraph (Fin k)) (S₁ : Finset V) (S₂ : Finset U),
        Nonempty ((G.induce (S₁ : Set V)) ≃g K) ∧ Nonempty ((H.induce (S₂ : Set U)) ≃g K) := by
  constructor
  · rintro ⟨S₁, S₂, h₁, _, ⟨φ⟩⟩
    classical
    let e₁ : S₁ ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using h₁)
    let K : SimpleGraph (Fin k) := (G.induce (S₁ : Set V)).comap e₁.symm
    let ψ₁ : G.induce (S₁ : Set V) ≃g K :=
      { toEquiv := e₁
        map_rel_iff' := by
          intro a b
          simp [K] }
    exact ⟨K, S₁, S₂, ⟨ψ₁⟩, ⟨φ.symm.trans ψ₁⟩⟩
  · rintro ⟨K, S₁, S₂, ⟨ψ₁⟩, ⟨ψ₂⟩⟩
    have h₁ : S₁.card = k := by
      have := Fintype.card_congr ψ₁.toEquiv
      simpa using this
    have h₂ : S₂.card = k := by
      have := Fintype.card_congr ψ₂.toEquiv
      simpa using this
    exact ⟨S₁, S₂, h₁, h₂, ⟨ψ₁.trans ψ₂.symm⟩⟩

/-- Hereditariness: a common induced subgraph of size `l` yields one of any smaller size `k ≤ l`. -/
theorem HasCommonSubgraph.of_le {V U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    {k l : ℕ} (hkl : k ≤ l) (h : HasCommonSubgraph G H l) : HasCommonSubgraph G H k := by
  classical
  rcases h with ⟨S₁, S₂, h₁, _, ⟨φ⟩⟩
  obtain ⟨T₁, hT₁sub, hT₁card⟩ := Finset.exists_subset_card_eq (h₁ ▸ hkl)
  let T₁' : Finset S₁ := Finset.univ.filter fun x : S₁ ↦ x.1 ∈ T₁
  let T₂ : Finset U := T₁'.image (fun x ↦ (φ x).1)
  have hT₁'_card : T₁'.card = k := by
    rw [← hT₁card]
    refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro v hv
      exact ⟨⟨v, hT₁sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hT₂_card : T₂.card = k := by
    rw [← hT₁'_card]
    refine Finset.card_image_of_injective _ ?_
    intro a b hab
    exact φ.injective (Subtype.ext hab)
  refine ⟨T₁, T₂, hT₁card, hT₂_card, ⟨?_⟩⟩
  refine
    { toFun := fun x ↦ ⟨(φ ⟨x.1, hT₁sub x.2⟩).1, Finset.mem_image.mpr
        ⟨⟨x.1, hT₁sub x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨(φ.symm ⟨y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨z, _, hz⟩
        exact hz ▸ (φ z).2⟩).1, by
        rcases Finset.mem_image.mp y.2 with ⟨z, hz, hzy⟩
        have hEq : (⟨y.1, hzy ▸ (φ z).2⟩ : S₂) = φ z := Subtype.ext hzy.symm
        rw [hEq, φ.symm_apply_apply]
        exact (Finset.mem_filter.mp hz).2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        simp
      right_inv := fun y ↦ by
        apply Subtype.ext
        rcases Finset.mem_image.mp y.2 with ⟨z, _, hzy⟩
        have hEq : (⟨y.1, hzy ▸ (φ z).2⟩ : S₂) = φ z := Subtype.ext hzy.symm
        simp [hEq, hzy]
      map_rel_iff' := by
        intro a b
        exact φ.map_rel_iff' (a := ⟨a.1, hT₁sub a.2⟩) (b := ⟨b.1, hT₁sub b.2⟩) }

/-- Executable list witness for a common induced subgraph isomorphism: a list of paired vertices
`(u, v)` whose left and right projections are duplicate-free and preserve adjacency. -/
@[expose]
def IsCommonSubgraphIso {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U)
    (pairs : List (V × U)) : Prop :=
  (pairs.map Prod.fst).Nodup ∧ (pairs.map Prod.snd).Nodup ∧
    ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, G.Adj p₁.1 p₂.1 ↔ H.Adj p₁.2 p₂.2

/-- The empty pairing is trivially a common induced subgraph isomorphism witness of size `0`. -/
theorem isCommonSubgraphIso_nil {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) :
    IsCommonSubgraphIso G H [] := by
  simp [IsCommonSubgraphIso]

/-- A list witness `pairs` represents a largest common induced subgraph of `G` and `H` if it is a
valid common induced subgraph isomorphism of maximum possible size. -/
@[expose]
def IsLargestCommonSubgraph {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U)
    (pairs : List (V × U)) : Prop :=
  IsCommonSubgraphIso G H pairs ∧ ∀ k, HasCommonSubgraph G H k → k ≤ pairs.length

/-- An executable isomorphism witness of length `k` implies `HasCommonSubgraph G H k`. -/
theorem IsCommonSubgraphIso.hasCommonSubgraph {V U : Type*} {G : SimpleGraph V}
    {H : SimpleGraph U} {pairs : List (V × U)} (h : IsCommonSubgraphIso G H pairs) :
    HasCommonSubgraph G H pairs.length := by
  classical
  rcases h with ⟨hnd1, hnd2, hadj⟩
  let S₁ : Finset V := (pairs.map Prod.fst).toFinset
  let S₂ : Finset U := (pairs.map Prod.snd).toFinset
  have hS₁ : S₁.card = pairs.length := by
    rw [List.toFinset_card_of_nodup hnd1, List.length_map]
  have hS₂ : S₂.card = pairs.length := by
    rw [List.toFinset_card_of_nodup hnd2, List.length_map]
  have uniq1 : ∀ {u v₁ v₂}, (u, v₁) ∈ pairs → (u, v₂) ∈ pairs → v₁ = v₂ := by
    intro u v₁ v₂ h₁ h₂
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp h₂
    have hij : i = j := by
      have hi' : i < (pairs.map Prod.fst).length := by simpa using hi
      have hj' : j < (pairs.map Prod.fst).length := by simpa using hj
      have heq : (pairs.map Prod.fst)[(⟨i, hi'⟩ : Fin _).1] =
          (pairs.map Prod.fst)[(⟨j, hj'⟩ : Fin _).1] := by
        simp [hpi, hpj]
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd1) heq)
    subst hij
    rw [hpi] at hpj
    exact congrArg Prod.snd hpj
  have uniq2 : ∀ {u₁ u₂ v}, (u₁, v) ∈ pairs → (u₂, v) ∈ pairs → u₁ = u₂ := by
    intro u₁ u₂ v h₁ h₂
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp h₂
    have hij : i = j := by
      have hi' : i < (pairs.map Prod.snd).length := by simpa using hi
      have hj' : j < (pairs.map Prod.snd).length := by simpa using hj
      have heq : (pairs.map Prod.snd)[(⟨i, hi'⟩ : Fin _).1] =
          (pairs.map Prod.snd)[(⟨j, hj'⟩ : Fin _).1] := by
        simp [hpi, hpj]
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd2) heq)
    subst hij
    rw [hpi] at hpj
    exact congrArg Prod.fst hpj
  have ex2 : ∀ x : S₁, ∃ v : U, (x.1, v) ∈ pairs := by
    intro ⟨u, hu⟩
    rw [List.mem_toFinset, List.mem_map] at hu
    rcases hu with ⟨⟨u', v⟩, hp, rfl⟩
    exact ⟨v, hp⟩
  have ex1 : ∀ y : S₂, ∃ u : V, (u, y.1) ∈ pairs := by
    intro ⟨v, hv⟩
    rw [List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨⟨u, v'⟩, hp, rfl⟩
    exact ⟨u, hp⟩
  refine ⟨S₁, S₂, hS₁, hS₂, ⟨?_⟩⟩
  refine
    { toFun := fun x ↦ ⟨Classical.choose (ex2 x),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x.1, Classical.choose (ex2 x)),
          Classical.choose_spec (ex2 x), rfl⟩)⟩
      invFun := fun y ↦ ⟨Classical.choose (ex1 y),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(Classical.choose (ex1 y), y.1),
          Classical.choose_spec (ex1 y), rfl⟩)⟩
      left_inv := fun x ↦ Subtype.ext (uniq2 (Classical.choose_spec (ex1 _))
        (Classical.choose_spec (ex2 x)))
      right_inv := fun y ↦ Subtype.ext (uniq1 (Classical.choose_spec (ex2 _))
        (Classical.choose_spec (ex1 y)))
      map_rel_iff' := by
        intro a b
        exact (hadj _ (Classical.choose_spec (ex2 a)) _ (Classical.choose_spec (ex2 b))).symm }

/-- `HasCommonSubgraph G H k` yields a zipped witness from `l`-sublists and a permutation. -/
theorem hasCommonSubgraph_iff_exists_iso_list {V U : Type*} (G : SimpleGraph V)
    (H : SimpleGraph U) (k : ℕ) :
    HasCommonSubgraph G H k ↔
      ∃ pairs : List (V × U), pairs.length = k ∧ IsCommonSubgraphIso G H pairs := by
  constructor
  · rintro ⟨S₁, S₂, h₁, _, ⟨φ⟩⟩
    let L₁ : List S₁ := S₁.attach.toList
    let pairs : List (V × U) := L₁.map fun x ↦ (x.1, (φ x).1)
    have hlen : pairs.length = k := by
      simp [pairs, L₁, h₁]
    refine ⟨pairs, hlen, ?_, ?_, ?_⟩
    · have hndL : L₁.Nodup := Finset.nodup_toList _
      rw [List.map_map]
      exact hndL.map (fun a b hab ↦ Subtype.ext hab)
    · have hndL : L₁.Nodup := Finset.nodup_toList _
      rw [List.map_map]
      exact hndL.map (fun a b hab ↦ φ.injective (Subtype.ext hab))
    · intro p₁ hp₁ p₂ hp₂
      rcases List.mem_map.mp hp₁ with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨b, _, rfl⟩
      exact (φ.map_rel_iff' (a := a) (b := b)).symm
  · rintro ⟨pairs, rfl, h⟩
    exact h.hasCommonSubgraph

/-! ### 3. Computable `TimeM ℕ` Graph Algorithm Primitives -/

/-- Query adjacency between two vertices in `G`, charging `1` tick. -/
def queryAdjM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    TimeM ℕ Bool := do
  ✓ return decide (G.Adj u v)

/-- Result of `queryAdjM`. -/
@[simp]
theorem ret_queryAdjM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (queryAdjM G u v).ret = decide (G.Adj u v) := by
  simp [queryAdjM]

/-- Time cost of `queryAdjM`. -/
@[simp]
theorem time_queryAdjM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    (queryAdjM G u v).time = 1 := by
  simp [queryAdjM]

/-- Count neighbors of `v` in a vertex list `S`, charging `1` tick per adjacency query. -/
def degInListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : List (Fin n) → TimeM ℕ ℕ
  | [] => pure 0
  | w :: ws => do
    let b ← queryAdjM G v w
    let rest ← degInListM G v ws
    return (if b then rest + 1 else rest)

/-- `degInListM` returns the exact number of elements of `S` adjacent to `v`. -/
@[simp]
theorem ret_degInListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (S : List (Fin n)) :
    (degInListM G v S).ret = (S.filter fun w ↦ decide (G.Adj v w)).length := by
  induction S with
  | nil => simp [degInListM]
  | cons w ws ih =>
    simp only [degInListM, TimeM.ret_bind, ret_queryAdjM, TimeM.ret_pure, ih, List.filter_cons]
    cases decide (G.Adj v w) <;> simp

/-- `degInListM` charges exactly `S.length` ticks. -/
@[simp]
theorem time_degInListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (S : List (Fin n)) :
    (degInListM G v S).time = S.length := by
  induction S with
  | nil => simp [degInListM]
  | cons w ws ih =>
    simp [degInListM, ih]
    omega

/-- Check whether `v` has no neighbor in `T`, charging `1` tick per element of `T`. -/
def noAdjInListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : List (Fin n) → TimeM ℕ Bool
  | [] => pure true
  | w :: ws => do
    let b ← queryAdjM G v w
    let rest ← noAdjInListM G v ws
    return ((!b) && rest)

/-- Result of `noAdjInListM`. -/
@[simp]
theorem ret_noAdjInListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (T : List (Fin n)) :
    (noAdjInListM G v T).ret = true ↔ ∀ w ∈ T, ¬ G.Adj v w := by
  induction T with
  | nil => simp [noAdjInListM]
  | cons w ws ih =>
    simp [noAdjInListM, ih]

/-- Time cost of `noAdjInListM`. -/
@[simp]
theorem time_noAdjInListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (T : List (Fin n)) :
    (noAdjInListM G v T).time = T.length := by
  induction T with
  | nil => simp [noAdjInListM]
  | cons w ws ih =>
    simp [noAdjInListM, ih]
    omega

/-- Check whether a list `T` is an independent set in `G`, testing all pairs `(u, w)` with
`u, w ∈ T` and charging `|T| * |T|` adjacency ticks (plus `1` base tick). -/
def isIndepListAuxM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all : List (Fin n)) : List (Fin n) → TimeM ℕ Bool
  | [] => pure true
  | v :: vs => do
    let ok ← noAdjInListM G v all
    let rest ← isIndepListAuxM G all vs
    return (ok && rest)

/-- Result of `isIndepListAuxM`. -/
theorem ret_isIndepListAuxM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all cur : List (Fin n)) :
    (isIndepListAuxM G all cur).ret = true ↔ ∀ v ∈ cur, ∀ w ∈ all, ¬ G.Adj v w := by
  induction cur with
  | nil => simp [isIndepListAuxM]
  | cons v vs ih =>
    simp [isIndepListAuxM, ih]

/-- Time cost of `isIndepListAuxM`. -/
theorem time_isIndepListAuxM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (all cur : List (Fin n)) :
    (isIndepListAuxM G all cur).time = cur.length * all.length := by
  induction cur with
  | nil => simp [isIndepListAuxM]
  | cons v vs ih =>
    simp [isIndepListAuxM, ih, Nat.succ_mul]
    omega

/-- Check whether `T : List (Fin n)` forms an independent set in `G`. -/
def isIndepListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : List (Fin n)) : TimeM ℕ Bool := do
  ✓ isIndepListAuxM G T T

/-- `isIndepListM` returns `true` iff `T.toFinset` is an independent set in `G`. -/
theorem ret_isIndepListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : List (Fin n)) :
    (isIndepListM G T).ret = true ↔ G.IsIndepSet (T.toFinset : Set (Fin n)) := by
  simp only [isIndepListM, TimeM.ret_bind, ret_isIndepListAuxM,
    SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe, List.mem_toFinset]
  constructor
  · intro h u hu v hv _; exact h u hu v hv
  · intro h u hu v hv
    by_cases huv : u = v
    · subst huv; exact G.loopless.irrefl u
    · exact h hu hv huv

/-- Exact time cost of `isIndepListM`. -/
@[simp]
theorem time_isIndepListM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : List (Fin n)) :
    (isIndepListM G T).time = 1 + T.length * T.length := by
  simp [isIndepListM, time_isIndepListAuxM]

/-- Helper that branches on each element of `S` to enumerate all subsets and keep the largest
independent set in `G`, testing each complete subset with `isIndepListM`. -/
def bruteForceIndepAuxM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc : List (Fin n)) : List (Fin n) → TimeM ℕ (Finset (Fin n))
  | [] => do
    let ok ← isIndepListM G acc
    if ok then return acc.toFinset else return ∅
  | v :: vs => do
    ✓
    let i1 ← bruteForceIndepAuxM G (v :: acc) vs
    let i2 ← bruteForceIndepAuxM G acc vs
    return (if i1.card ≥ i2.card then i1 else i2)

/-- Correctness of `bruteForceIndepAuxM`: returns an independent set in `G`. -/
theorem bruteForceIndepAuxM_isIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc rem : List (Fin n)) :
    G.IsIndepSet ((bruteForceIndepAuxM G acc rem).ret : Set (Fin n)) := by
  induction rem generalizing acc with
  | nil =>
    simp only [bruteForceIndepAuxM, TimeM.ret_bind]
    split_ifs with h
    · exact (ret_isIndepListM G acc).mp h
    · simp [SimpleGraph.isIndepSet_iff]
  | cons v vs ih =>
    simp only [bruteForceIndepAuxM, TimeM.ret_bind, TimeM.ret_pure]
    split_ifs
    · exact ih (v :: acc)
    · exact ih acc

/-- Subset property of `bruteForceIndepAuxM`. -/
theorem bruteForceIndepAuxM_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc rem : List (Fin n)) :
    (bruteForceIndepAuxM G acc rem).ret ⊆ acc.toFinset ∪ rem.toFinset := by
  induction rem generalizing acc with
  | nil =>
    simp only [bruteForceIndepAuxM, TimeM.ret_bind, List.toFinset_nil, Finset.union_empty]
    split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  | cons v vs ih =>
    simp only [bruteForceIndepAuxM, TimeM.ret_bind, TimeM.ret_pure]
    split_ifs
    · refine (ih (v :: acc)).trans ?_
      intro x hx
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto
    · refine (ih acc).trans ?_
      intro x hx
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto

/-- Optimality of `bruteForceIndepAuxM`: for every independent set `T` with
`acc.toFinset ⊆ T ⊆ acc.toFinset ∪ rem.toFinset`,
`T.card ≤ (bruteForceIndepAuxM G acc rem).ret.card`. -/
theorem bruteForceIndepAuxM_optimal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc rem : List (Fin n)) {T : Finset (Fin n)} (hT : G.IsIndepSet (T : Set (Fin n)))
    (hsub1 : acc.toFinset ⊆ T) (hsub2 : T ⊆ acc.toFinset ∪ rem.toFinset) :
    T.card ≤ (bruteForceIndepAuxM G acc rem).ret.card := by
  induction rem generalizing acc with
  | nil =>
    simp only [List.toFinset_nil, Finset.union_empty] at hsub2
    have hEq : acc.toFinset = T := Finset.Subset.antisymm hsub1 hsub2
    have hok : (isIndepListM G acc).ret = true :=
      (ret_isIndepListM G acc).mpr (hEq.symm ▸ hT)
    simp [bruteForceIndepAuxM, hok, hEq]
  | cons v vs ih =>
    simp only [bruteForceIndepAuxM, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hv : v ∈ T
    · have h1 := ih (v :: acc)
        (by
          intro x hx
          simp only [List.toFinset_cons, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact hsub1 hx)
        (by
          intro x hx
          have := hsub2 hx
          simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
          tauto)
      split_ifs with hge
      · exact h1
      · omega
    · have h2 := ih acc hsub1
        (by intro x hx
            have hmem := hsub2 hx
            simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hmem ⊢
            rcases hmem with hacc | rfl | hvs
            · exact Or.inl hacc
            · exact absurd hx hv
            · exact Or.inr hvs)
      split_ifs with hge
      · omega
      · exact h2

/-- Time bound for `bruteForceIndepAuxM`. -/
theorem time_bruteForceIndepAuxM_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc rem : List (Fin n)) :
    (bruteForceIndepAuxM G acc rem).time + 1 ≤
      ((acc.length + rem.length) ^ 2 + 2) * 2 ^ rem.length := by
  induction rem generalizing acc with
  | nil =>
    simp only [bruteForceIndepAuxM, TimeM.time_bind, time_isIndepListM, List.length_nil, add_zero,
      pow_zero, mul_one, pow_two]
    split_ifs <;> simp <;> omega
  | cons v vs ih =>
    simp only [bruteForceIndepAuxM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      List.length_cons, add_zero]
    have h1 := ih (v :: acc)
    have h2 := ih acc
    simp only [List.length_cons] at h1
    have hsum1 : acc.length + 1 + vs.length = acc.length + (vs.length + 1) := by omega
    rw [hsum1] at h1
    have hsum2 : (acc.length + vs.length) ^ 2 + 2 ≤ (acc.length + (vs.length + 1)) ^ 2 + 2 := by
      nlinarith
    have h2' : (bruteForceIndepAuxM G acc vs).time + 1 ≤
        ((acc.length + (vs.length + 1)) ^ 2 + 2) * 2 ^ vs.length :=
      h2.trans (Nat.mul_le_mul_right _ hsum2)
    have hmul : ((acc.length + (vs.length + 1)) ^ 2 + 2) * 2 ^ (vs.length + 1) =
        2 * (((acc.length + (vs.length + 1)) ^ 2 + 2) * 2 ^ vs.length) := by
      ring
    omega

/-- Brute-force maximum independent set on a vertex list `S`. -/
def bruteForceIndepSetM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : List (Fin n)) : TimeM ℕ (Finset (Fin n)) :=
  bruteForceIndepAuxM G [] S

/-- Correctness of `bruteForceIndepSetM` on `S`: returns an independent subset of `S` of maximum
cardinality among all independent subsets of `S`. -/
theorem bruteForceIndepSetM_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : List (Fin n)) :
    G.IsIndepSet ((bruteForceIndepSetM G S).ret : Set (Fin n)) ∧
      (bruteForceIndepSetM G S).ret ⊆ S.toFinset ∧
      ∀ T : Finset (Fin n), G.IsIndepSet (T : Set (Fin n)) → T ⊆ S.toFinset →
        T.card ≤ (bruteForceIndepSetM G S).ret.card := by
  refine ⟨bruteForceIndepAuxM_isIndepSet G [] S, ?_, ?_⟩
  · simpa [bruteForceIndepSetM] using bruteForceIndepAuxM_subset G [] S
  · intro T hT hsub
    exact bruteForceIndepAuxM_optimal G [] S hT (by simp) (by simpa using hsub)

/-- Time bound for `bruteForceIndepSetM`. -/
theorem time_bruteForceIndepSetM_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : List (Fin n)) :
    (bruteForceIndepSetM G S).time ≤ (S.length ^ 2 + 2) * 2 ^ S.length := by
  have h := time_bruteForceIndepAuxM_le G [] S
  simp only [List.length_nil, zero_add] at h
  change (bruteForceIndepAuxM G [] S).time ≤ _
  omega

/-- Generate all `k`-element sublists of `S` in `TimeM ℕ`, splitting only when `0 < k < S.length`
so the recursion tree has at most `2 * S.length.choose k` nodes. -/
def chooseListsM {α : Type*} (k : ℕ) (S : List α) : TimeM ℕ (List (List α)) :=
  if k = 0 then
    do ✓ return [[]]
  else if S.length < k then
    do ✓ return []
  else if S.length = k then
    do ✓[S.length + 1] return [S]
  else
    match S with
    | [] => do ✓ return []
    | x :: xs => do
      ✓
      let withX ← chooseListsM (k - 1) xs
      let withoutX ← chooseListsM k xs
      return (withX.map (x :: ·) ++ withoutX)
termination_by S.length

/-- Every list returned by `chooseListsM k S` has length `k`. -/
theorem length_mem_chooseListsM {α : Type*} (k : ℕ) (S : List α) :
    ∀ L ∈ (chooseListsM k S).ret, L.length = k := by
  induction S generalizing k with
  | nil =>
    unfold chooseListsM
    split_ifs <;> simp_all
  | cons x xs ih =>
    unfold chooseListsM
    split_ifs with h0 hlt heq
    · subst h0; simp
    · simp
    · intro L hL
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at hL
      subst hL
      exact heq
    · intro L hL
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append, List.mem_map] at hL
      rcases hL with ⟨L', hL', rfl⟩ | hL
      · have := ih (k - 1) L' hL'
        simp only [List.length_cons]
        omega
      · exact ih k L hL

/-- Every list returned by `chooseListsM k S` is a sublist of `S`. -/
theorem sublist_mem_chooseListsM {α : Type*} (k : ℕ) (S : List α) :
    ∀ L ∈ (chooseListsM k S).ret, L.Sublist S := by
  induction S generalizing k with
  | nil =>
    unfold chooseListsM
    split_ifs <;> simp_all
  | cons x xs ih =>
    unfold chooseListsM
    split_ifs with h0 hlt heq
    · simp
    · simp
    · intro L hL
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at hL
      subst hL
      exact List.Sublist.refl _
    · intro L hL
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append, List.mem_map] at hL
      rcases hL with ⟨L', hL', rfl⟩ | hL
      · exact (ih (k - 1) L' hL').cons_cons x
      · exact (ih k L hL).cons x

/-- Completeness of `chooseListsM`: every `k`-element sublist of `S` appears in the output. -/
theorem mem_chooseListsM_of_sublist {α : Type*} {k : ℕ} {S L : List α}
    (hsub : L.Sublist S) (hlen : L.length = k) :
    L ∈ (chooseListsM k S).ret := by
  induction hsub generalizing k with
  | slnil =>
    subst hlen
    unfold chooseListsM
    simp
  | @cons l₁ l₂ a h ih =>
    unfold chooseListsM
    split_ifs with h0 hlt heq
    · subst h0
      cases l₁ with
      | nil => simp
      | cons _ _ => simp at hlen
    · have := h.length_le
      simp only [List.length_cons] at hlt
      omega
    · have := h.length_le
      simp only [List.length_cons] at heq
      omega
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append, List.mem_map]
      exact Or.inr (ih hlen)
  | @cons_cons l₁ l₂ a h ih =>
    unfold chooseListsM
    split_ifs with h0 hlt heq
    · subst h0; simp at hlen
    · have := h.length_le
      simp only [List.length_cons] at hlt hlen
      omega
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton]
      have hlen_eq : l₁.length = l₂.length := by simp at heq hlen; omega
      exact congrArg (a :: ·) (h.eq_of_length hlen_eq)
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_append, List.mem_map]
      left
      exact ⟨l₁, ih (by simp at hlen; omega), rfl⟩

/-- Exact output length of `chooseListsM k S`: equals `S.length.choose k`. -/
theorem length_chooseListsM {α : Type*} (k : ℕ) (S : List α) :
    (chooseListsM k S).ret.length = S.length.choose k := by
  induction S generalizing k with
  | nil =>
    unfold chooseListsM
    split_ifs with h0 hlt heq
    · subst h0; simp
    · simpa using (Nat.choose_eq_zero_of_lt hlt).symm
    · simp only [List.length_nil] at heq
      subst heq
      simp
    · simp only [List.length_nil] at hlt heq
      omega
  | cons x xs ih =>
    unfold chooseListsM
    split_ifs with h0 hlt heq
    · subst h0; simp
    · simpa using (Nat.choose_eq_zero_of_lt hlt).symm
    · simp [heq]
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_append, List.length_map, ih,
        List.length_cons]
      cases k with
      | zero => exact absurd rfl h0
      | succ k' => simp [Nat.choose_succ_succ]

/-- Exact time upper bound for `chooseListsM k S` when `k ≤ S.length`. -/
theorem time_chooseListsM_le_of_le {α : Type*} {k : ℕ} {S : List α} (hk : k ≤ S.length) :
    (chooseListsM k S).time + 1 ≤ (k + 3) * S.length.choose k := by
  induction S generalizing k with
  | nil =>
    have hk0 : k = 0 := by simp only [List.length_nil, Nat.le_zero] at hk; exact hk
    subst hk0
    unfold chooseListsM
    simp
  | cons x xs ih =>
    unfold chooseListsM
    split_ifs with h0 hlt heq
    · subst h0; simp
    · omega
    · simp [heq]
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
      cases k with
      | zero => exact absurd rfl h0
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        have hk1 : k' ≤ xs.length := by simp only [List.length_cons] at hk; omega
        have hk2 : k' + 1 ≤ xs.length := by simp only [List.length_cons] at hk heq; omega
        have h1 := ih hk1
        have h2 := ih hk2
        have hle : (k' + 3) * xs.length.choose k' ≤ (k' + 1 + 3) * xs.length.choose k' :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, mul_add]
        omega

/-- Uniform time upper bound for `chooseListsM k S`. -/
theorem time_chooseListsM_le {α : Type*} (k : ℕ) (S : List α) :
    (chooseListsM k S).time ≤ (k + 3) * S.length.choose k + 1 := by
  by_cases hk : k ≤ S.length
  · have h := time_chooseListsM_le_of_le hk
    omega
  · unfold chooseListsM
    have hk0 : k ≠ 0 := by omega
    have hlt : S.length < k := by omega
    simp [hk0, hlt]

/-- Insert an element `x` at every position in a list `L`, charging `L.length + 1` ticks. -/
def insertEverywhereM {α : Type*} (x : α) : List α → TimeM ℕ (List (List α))
  | [] => do ✓ return [[x]]
  | y :: ys => do
    ✓
    let rest ← insertEverywhereM x ys
    return ((x :: y :: ys) :: rest.map (y :: ·))

/-- Length of `insertEverywhereM`. -/
@[simp]
theorem length_insertEverywhereM {α : Type*} (x : α) (L : List α) :
    (insertEverywhereM x L).ret.length = L.length + 1 := by
  induction L with
  | nil => simp [insertEverywhereM]
  | cons y ys ih => simp [insertEverywhereM, ih]

/-- Time of `insertEverywhereM`. -/
@[simp]
theorem time_insertEverywhereM {α : Type*} (x : α) (L : List α) :
    (insertEverywhereM x L).time = L.length + 1 := by
  induction L with
  | nil => simp [insertEverywhereM]
  | cons y ys ih =>
    simp [insertEverywhereM, ih]
    omega

/-- Every output of `insertEverywhereM x L` is a permutation of `x :: L`. -/
theorem perm_of_mem_insertEverywhereM {α : Type*} {x : α} {L P : List α}
    (h : P ∈ (insertEverywhereM x L).ret) : P.Perm (x :: L) := by
  induction L generalizing P with
  | nil =>
    simp only [insertEverywhereM, TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at h
    subst h
    exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertEverywhereM, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons,
      List.mem_map] at h
    rcases h with rfl | ⟨Q, hQ, rfl⟩
    · exact List.Perm.refl _
    · exact ((ih hQ).cons y).trans (List.Perm.swap x y ys)

/-- Completeness of `insertEverywhereM`: every permutation of `x :: L` is obtained by inserting
`x` into some permutation of `L`. -/
theorem exists_mem_insertEverywhereM {α : Type*} {x : α} {L P : List α}
    (hP : P.Perm (x :: L)) : ∃ Q : List α, Q.Perm L ∧ P ∈ (insertEverywhereM x Q).ret := by
  induction P generalizing L with
  | nil =>
    have := hP.length_eq
    simp at this
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      exact ⟨ys, hP.cons_inv, by cases ys <;> simp [insertEverywhereM]⟩
    · have hymem : y ∈ L := by
        have := hP.subset List.mem_cons_self
        simp only [List.mem_cons] at this
        exact this.resolve_left hxy
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hymem
      have hP' : ys.Perm (x :: (L₁ ++ L₂)) := by
        have hmid : (x :: (L₁ ++ y :: L₂)).Perm (y :: x :: (L₁ ++ L₂)) :=
          ((List.perm_middle (a := y) (l₁ := L₁) (l₂ := L₂)).cons x).trans (List.Perm.swap y x _)
        exact (hP.trans hmid).cons_inv
      obtain ⟨Q, hQ, hmem⟩ := ih hP'
      refine ⟨y :: Q, (hQ.cons y).trans (List.perm_middle (a := y) (l₁ := L₁) (l₂ := L₂)).symm, ?_⟩
      simp only [insertEverywhereM, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_map]
      exact Or.inr ⟨ys, hmem, rfl⟩

/-- Map a timed function over a list and concatenate outputs. -/
def flatMapM {α β : Type*} (f : α → TimeM ℕ (List β)) : List α → TimeM ℕ (List β)
  | [] => pure []
  | a :: as => do
    let bs ← f a
    let rest ← flatMapM f as
    return (bs ++ rest)

/-- Membership in `flatMapM`. -/
theorem mem_flatMapM {α β : Type*} (f : α → TimeM ℕ (List β)) (xs : List α) (b : β) :
    b ∈ (flatMapM f xs).ret ↔ ∃ a ∈ xs, b ∈ (f a).ret := by
  induction xs with
  | nil => simp [flatMapM]
  | cons a as ih => simp [flatMapM, ih]

/-- Length of `flatMapM`. -/
theorem length_flatMapM {α β : Type*} (f : α → TimeM ℕ (List β)) (xs : List α) :
    (flatMapM f xs).ret.length = (xs.map fun a ↦ (f a).ret.length).sum := by
  induction xs with
  | nil => simp [flatMapM]
  | cons a as ih => simp [flatMapM, ih]

/-- Time of `flatMapM`. -/
theorem time_flatMapM {α β : Type*} (f : α → TimeM ℕ (List β)) (xs : List α) :
    (flatMapM f xs).time = (xs.map fun a ↦ (f a).time).sum := by
  induction xs with
  | nil => simp [flatMapM]
  | cons a as ih => simp [flatMapM, ih]

/-- Generate all `L.length!` permutations of a list `L` in `TimeM ℕ`. -/
def permsM {α : Type*} : List α → TimeM ℕ (List (List α))
  | [] => do ✓ return [[]]
  | x :: xs => do
    ✓
    let ps ← permsM xs
    flatMapM (insertEverywhereM x) ps

/-- Every element of `permsM L` is a permutation of `L`. -/
theorem perm_of_mem_permsM {α : Type*} {L P : List α} (h : P ∈ (permsM L).ret) : P.Perm L := by
  induction L generalizing P with
  | nil =>
    simp only [permsM, TimeM.ret_bind, TimeM.ret_pure, List.mem_singleton] at h
    subst h
    exact List.Perm.refl _
  | cons x xs ih =>
    simp only [permsM, TimeM.ret_bind, mem_flatMapM] at h
    rcases h with ⟨Q, hQ, hP⟩
    exact (perm_of_mem_insertEverywhereM hP).trans ((ih hQ).cons x)

/-- Every permutation of `L` appears in `permsM L`. -/
theorem mem_permsM_of_perm {α : Type*} {L P : List α} (h : P.Perm L) : P ∈ (permsM L).ret := by
  induction L generalizing P with
  | nil =>
    have hnil : P = [] := (List.Perm.nil_eq h.symm).symm
    subst hnil
    simp [permsM]
  | cons x xs ih =>
    obtain ⟨Q, hQ, hmem⟩ := exists_mem_insertEverywhereM h
    simp only [permsM, TimeM.ret_bind, mem_flatMapM]
    exact ⟨Q, ih hQ, hmem⟩

/-- Exact length of `permsM L`: equals `L.length!`. -/
theorem length_permsM {α : Type*} (L : List α) :
    (permsM L).ret.length = L.length.factorial := by
  induction L with
  | nil => simp [permsM]
  | cons x xs ih =>
    simp only [permsM, TimeM.ret_bind, length_flatMapM, List.length_cons, Nat.factorial_succ]
    have hconst : ∀ Q ∈ (permsM xs).ret, (insertEverywhereM x Q).ret.length = xs.length + 1 := by
      intro Q hQ
      rw [length_insertEverywhereM, (perm_of_mem_permsM hQ).length_eq]
    have hmap : ((permsM xs).ret.map fun Q ↦ (insertEverywhereM x Q).ret.length) =
        List.replicate (permsM xs).ret.length (xs.length + 1) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hconst _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul, ih, mul_comm]

/-- Time upper bound for `permsM L`: `≤ 2 * (L.length + 1) * L.length!`. -/
theorem time_permsM_le {α : Type*} (L : List α) :
    (permsM L).time ≤ 2 * (L.length + 1) * L.length.factorial := by
  induction L with
  | nil => simp [permsM]
  | cons x xs ih =>
    simp only [permsM, TimeM.time_bind, TimeM.time_tick, time_flatMapM, List.length_cons,
      Nat.factorial_succ]
    have hconst : ∀ Q ∈ (permsM xs).ret, (insertEverywhereM x Q).time = xs.length + 1 := by
      intro Q hQ
      rw [time_insertEverywhereM, (perm_of_mem_permsM hQ).length_eq]
    have hmap : ((permsM xs).ret.map fun Q ↦ (insertEverywhereM x Q).time) =
        List.replicate (permsM xs).ret.length (xs.length + 1) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.getElem_map, List.getElem_replicate]
      exact hconst _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul, length_permsM]
    have hfac : 1 ≤ xs.length.factorial := Nat.factorial_pos _
    nlinarith

end Papers.arxiv_1308_1556
