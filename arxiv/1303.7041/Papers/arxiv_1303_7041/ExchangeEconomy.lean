module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "The core of the games
   with fractional linear utility functions", arXiv:1303.7041v1,
   https://arxiv.org/abs/1303.7041. Original paper copyright (c) 2013 Monica Patriche,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_1303_7041.CooperativeCore
public import Papers.arxiv_1303_7041.MultiobjectiveDuality
public import Papers.arxiv_1303_7041.SingleObjective

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Linear Exchange Economies, Balancedness, and Stable Outcomes

This module formalizes Section 4 of Monica Patriche, *"The core of the games with fractional
linear utility functions"* (`arXiv:1303.7041v1`, CC BY 3.0), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), building on `CooperativeCore`, `SingleObjective`,
and `MultiobjectiveDuality`:

1. **Pure exchange economy model and flattened LP formulation**: `IsFeasibleExchangeAlloc`,
   `exchangeCoalitionMatrix`, the explicit `Fin (n * m)` reindexing isomorphism via
   `finProdFinEquiv`, `agentVec`, `exchangeAgentUtility`, `exchangeStackedMatrix`,
   `exchangeStackedRes`, `exchangeFeasibleSet` (with automatic nonemptiness, boundedness, and
   compactness under nonnegative endowments), `exchangeTransformedLPSet`,
   `exchangeTransformedObj`, and `exchangeObjImage`.
2. **Exchange-economy cooperative game and balancedness**: `exchangeGame` and
   `exchangeGame_isBalancedSetGame`.
3. **Dual problem, stable outcome, and first-column erratum**: `exchangePrimalBlockMatrix`,
   `exchangePrimalObjMatrix`, `exchangePrimalRhs`, `exists_exchange_dualParetoOpt`,
   `exchangeEqualDualAlloc`, `exchangeEqualDualAlloc_mem_stableOutcomeSet`,
   `exchangeEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg`, and the counterexample
   `exists_exchange_dualParetoOpt_first_col_not_mem_stableOutcomeSet`.
4. **Joint benchmark**: `exists_joint_exchange_benchmark_fin2` on two agents and two commodities.

## Source correspondence (`main.tex`, `arXiv:1303.7041v1`)

- Section 4 (lines 815–914): `IsFeasibleExchangeAlloc`, `exchangeCoalitionMatrix`,
  `exchangeCoalitionMatrixFin`, `agentVec`, `exchangeAgentUtility`, `exchangeStackedMatrix`,
  `exchangeStackedRes`, `exchangeFeasibleSet`, `exchangeTransformedLPSet`,
  `exchangeTransformedObj`, `exchangeObjImage`.
- Section 4 (lines 915–990): `exchangeGame`, `exchangeGame_isBalancedSetGame`.
- Section 4 (lines 992–1078): `exchangePrimalBlockMatrix`, `exchangePrimalObjMatrix`,
  `exchangePrimalRhs`, `exists_exchange_dualParetoOpt`, `exchangeEqualDualAlloc`,
  `exchangeEqualDualAlloc_mem_stableOutcomeSet`,
  `exists_exchange_dualParetoOpt_first_col_not_mem_stableOutcomeSet`.

## Formalization notes

- **First-column dual payoff formula** (Section 4, lines 999–1006, 1059–1077): writing
  `u_{ik} = (1 / n) * ω*_{k, 0}` takes only the first column of row `k` of the dual matrix `ω*`
  instead of `(1 / n) * (ω* *ᵥ b') k = (1 / n) * ∑ j ∈ N, ω*_{k, j}` (since `b' = (1_N, 0, 0)`).
  On `Fin 2` agents and `Fin 1` commodity, a genuine dual Pareto optimal matrix can have zero
  first column (`ω* k (.inl 0) = 0`) and positive second column, causing the literal first-column
  formula to evaluate to `0` and fail membership in both `stableOutcomeSet` and `imputationSet`
  (`exists_exchange_dualParetoOpt_first_col_not_mem_stableOutcomeSet`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1303_7041

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

/-! ### 1. Pure exchange economy model, flattened allocations, and coalitional matrix -/

section PureExchangeModel

/-- Grand-coalition feasibility of an allocation `x : N → m → ℝ` relative to endowments
`e : N → m → ℝ`: nonnegative bundles summing to at most total endowments per commodity. -/
def IsFeasibleExchangeAlloc {N m : Type*} [Fintype N] (e x : N → m → ℝ) : Prop :=
  (∀ i : N, 0 ≤ x i) ∧ ∀ g : m, (∑ i : N, x i g) ≤ ∑ i : N, e i g

/-- Definitional equality for `IsFeasibleExchangeAlloc`. -/
theorem isFeasibleExchangeAlloc_def {N m : Type*} [Fintype N] (e x : N → m → ℝ) :
    IsFeasibleExchangeAlloc e x =
      ((∀ i : N, 0 ≤ x i) ∧ ∀ g : m, (∑ i : N, x i g) ≤ ∑ i : N, e i g) := rfl

/-- Characterization of `IsFeasibleExchangeAlloc`. -/
@[simp, grind =]
theorem isFeasibleExchangeAlloc_iff {N m : Type*} [Fintype N] {e x : N → m → ℝ} :
    IsFeasibleExchangeAlloc e x ↔
      (∀ i : N, 0 ≤ x i) ∧ ∀ g : m, (∑ i : N, x i g) ≤ ∑ i : N, e i g := .rfl

/-- Coalitional allocation constraint matrix `A(S)` indexed by commodity `g : m` and flattened
agent-commodity pair `kg : N × m`. -/
def exchangeCoalitionMatrix {N m : Type*} [DecidableEq N] [DecidableEq m]
    (S : Finset N) : Matrix m (N × m) ℝ :=
  Matrix.of fun g kg ↦ if kg.1 ∈ S ∧ kg.2 = g then 1 else 0

/-- Definitional equality for `exchangeCoalitionMatrix`. -/
theorem exchangeCoalitionMatrix_def {N m : Type*} [DecidableEq N] [DecidableEq m]
    (S : Finset N) :
    exchangeCoalitionMatrix S =
      Matrix.of (fun (g : m) (kg : N × m) ↦ if kg.1 ∈ S ∧ kg.2 = g then 1 else 0) := rfl

/-- Entry evaluation for `exchangeCoalitionMatrix`. -/
@[simp, grind =]
theorem exchangeCoalitionMatrix_apply {N m : Type*} [DecidableEq N] [DecidableEq m]
    (S : Finset N) (g : m) (kg : N × m) :
    exchangeCoalitionMatrix S g kg = if kg.1 ∈ S ∧ kg.2 = g then 1 else 0 := rfl

/-- Action of `exchangeCoalitionMatrix S` on any flattened vector `z : N × m → ℝ`. -/
theorem exchangeCoalitionMatrix_mulVec {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (S : Finset N) (z : N × m → ℝ) (g : m) :
    (exchangeCoalitionMatrix S *ᵥ z) g = ∑ k ∈ S, z (k, g) := by
  simp only [Matrix.mulVec, dotProduct, exchangeCoalitionMatrix_apply, Fintype.sum_prod_type]
  calc ∑ k : N, ∑ g' : m, (if k ∈ S ∧ g' = g then (1 : ℝ) else 0) * z (k, g')
      = ∑ k : N, if k ∈ S then z (k, g) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ S <;> simp [hk]
    _ = ∑ k ∈ S, z (k, g) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Action of `exchangeCoalitionMatrix S` on an uncurried allocation `Function.uncurry x`. -/
theorem exchangeCoalitionMatrix_mulVec_uncurry {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] (S : Finset N) (x : N → m → ℝ) (g : m) :
    (exchangeCoalitionMatrix S *ᵥ Function.uncurry x) g = ∑ k ∈ S, x k g :=
  exchangeCoalitionMatrix_mulVec S (Function.uncurry x) g

private lemma finProdFinEquiv_val {n m : ℕ} (k : Fin n) (g : Fin m) :
    (finProdFinEquiv (k, g) : ℕ) = (k : ℕ) * m + (g : ℕ) := by
  change (g : ℕ) + m * (k : ℕ) = (k : ℕ) * m + (g : ℕ)
  ring

/-- Coalitional constraint matrix on `Fin (n * m)` obtained by reindexing
`exchangeCoalitionMatrix S` along `finProdFinEquiv`. -/
def exchangeCoalitionMatrixFin {n m : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin m) (Fin (n * m)) ℝ :=
  (exchangeCoalitionMatrix S).reindex (Equiv.refl (Fin m)) finProdFinEquiv

/-- Definitional equality for `exchangeCoalitionMatrixFin`. -/
theorem exchangeCoalitionMatrixFin_def {n m : ℕ} (S : Finset (Fin n)) :
    exchangeCoalitionMatrixFin S =
      (exchangeCoalitionMatrix S).reindex (Equiv.refl (Fin m)) finProdFinEquiv := rfl

/-- Entry characterization of `exchangeCoalitionMatrixFin` via quotient/remainder coordinates. -/
theorem exchangeCoalitionMatrixFin_apply {n m : ℕ} (S : Finset (Fin n)) (g : Fin m)
    (j : Fin (n * m)) :
    exchangeCoalitionMatrixFin S g j = if j.divNat ∈ S ∧ j.modNat = g then 1 else 0 := rfl

/-- Entry characterization of `exchangeCoalitionMatrixFin` via `j = k * m + g`. -/
theorem exchangeCoalitionMatrixFin_apply_iff {n m : ℕ} (S : Finset (Fin n)) (g : Fin m)
    (j : Fin (n * m)) :
    exchangeCoalitionMatrixFin S g j =
      if ∃ k ∈ S, (j : ℕ) = (k : ℕ) * m + (g : ℕ) then 1 else 0 := by
  rw [exchangeCoalitionMatrixFin_apply]
  have hequiv : (j.divNat ∈ S ∧ j.modNat = g) ↔ ∃ k ∈ S, (j : ℕ) = (k : ℕ) * m + (g : ℕ) := by
    constructor
    · rintro ⟨hdiv, hmod⟩
      refine ⟨j.divNat, hdiv, ?_⟩
      have hj := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
      change (finProdFinEquiv (j.divNat, j.modNat) : ℕ) = (j : ℕ) at hj
      rw [finProdFinEquiv_val, hmod] at hj
      exact hj.symm
    · rintro ⟨k, hk, hval⟩
      have hj : j = finProdFinEquiv (k, g) := Fin.ext (by rw [finProdFinEquiv_val]; exact hval)
      have hsymm := congrArg finProdFinEquiv.symm hj
      rw [finProdFinEquiv.symm_apply_apply] at hsymm
      change (j.divNat, j.modNat) = (k, g) at hsymm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hsymm
      exact ⟨hk, rfl⟩
  simp only [hequiv]

/-- Matrix-vector multiplication compatibility between `exchangeCoalitionMatrixFin` on
`Fin (n * m) → ℝ` and `exchangeCoalitionMatrix` on `Fin n × Fin m → ℝ`. -/
theorem exchangeCoalitionMatrixFin_mulVec {n m : ℕ} (S : Finset (Fin n))
    (z : Fin n × Fin m → ℝ) :
    exchangeCoalitionMatrixFin S *ᵥ (z ∘ finProdFinEquiv.symm) =
      exchangeCoalitionMatrix S *ᵥ z := by
  change (exchangeCoalitionMatrix S).submatrix id finProdFinEquiv.symm *ᵥ
    (z ∘ finProdFinEquiv.symm) = exchangeCoalitionMatrix S *ᵥ z
  rw [Matrix.submatrix_mulVec_equiv (exchangeCoalitionMatrix S) (z ∘ finProdFinEquiv.symm)
    id finProdFinEquiv.symm]
  have hcomp : (z ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv.symm.symm = z := by
    ext kg
    simp only [Function.comp_apply, Equiv.symm_symm, finProdFinEquiv.symm_apply_apply]
  rw [hcomp]
  rfl

/-- Action of `exchangeCoalitionMatrixFin` on a flattened `Fin (n * m)` allocation vector. -/
theorem exchangeCoalitionMatrixFin_mulVec_uncurry {n m : ℕ} (S : Finset (Fin n))
    (x : Fin n → Fin m → ℝ) (g : Fin m) :
    (exchangeCoalitionMatrixFin S *ᵥ (Function.uncurry x ∘ finProdFinEquiv.symm)) g =
      ∑ k ∈ S, x k g := by
  rw [exchangeCoalitionMatrixFin_mulVec, exchangeCoalitionMatrix_mulVec_uncurry]

/-- Embedding of an agent commodity coefficient vector `v : m → ℝ` into `N × m → ℝ`. -/
def agentVec {N m : Type*} [DecidableEq N] (i : N) (v : m → ℝ) : N × m → ℝ :=
  fun kg ↦ if kg.1 = i then v kg.2 else 0

/-- Definitional equality for `agentVec`. -/
theorem agentVec_def {N m : Type*} [DecidableEq N] (i : N) (v : m → ℝ) :
    agentVec i v = fun kg ↦ if kg.1 = i then v kg.2 else 0 := rfl

/-- Coordinatewise evaluation of `agentVec`. -/
@[simp, grind =]
theorem agentVec_apply {N m : Type*} [DecidableEq N] (i : N) (v : m → ℝ) (kg : N × m) :
    agentVec i v kg = if kg.1 = i then v kg.2 else 0 := rfl

/-- Dot product of `agentVec i v` with a flattened vector `z : N × m → ℝ`. -/
theorem agentVec_dotProduct {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (i : N) (v : m → ℝ) (z : N × m → ℝ) :
    agentVec i v ⬝ᵥ z = ∑ g : m, v g * z (i, g) := by
  simp only [dotProduct, Fintype.sum_prod_type, agentVec_apply]
  calc ∑ k : N, ∑ g : m, (if k = i then v g else 0) * z (k, g)
      = ∑ k : N, if k = i then ∑ g : m, v g * z (k, g) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk]
    _ = ∑ g : m, v g * z (i, g) := by simp

/-- Dot product of `agentVec i v` with an uncurried allocation `Function.uncurry x`. -/
theorem agentVec_dotProduct_uncurry {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (i : N) (v : m → ℝ) (x : N → m → ℝ) :
    agentVec i v ⬝ᵥ Function.uncurry x = v ⬝ᵥ x i :=
  agentVec_dotProduct i v (Function.uncurry x)

/-- Fractional linear utility `U_i(z)` of agent `i` on the flattened vector `z : N × m → ℝ`. -/
noncomputable def exchangeAgentUtility {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ)
    (i : N) (z : N × m → ℝ) : ℝ :=
  fracObj (agentVec i (c i)) (c₀ i) (agentVec i (d i)) (d₀ i) z

/-- Definitional equality for `exchangeAgentUtility`. -/
theorem exchangeAgentUtility_def {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (i : N) (z : N × m → ℝ) :
    exchangeAgentUtility c c₀ d d₀ i z =
      fracObj (agentVec i (c i)) (c₀ i) (agentVec i (d i)) (d₀ i) z := rfl

/-- Evaluation formula for `exchangeAgentUtility`. -/
@[simp, grind =]
theorem exchangeAgentUtility_apply {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (i : N) (z : N × m → ℝ) :
    exchangeAgentUtility c c₀ d d₀ i z =
      fracObj (agentVec i (c i)) (c₀ i) (agentVec i (d i)) (d₀ i) z := rfl

/-- On `Function.uncurry x`, `exchangeAgentUtility` depends only on agent `i`'s bundle `x i`. -/
theorem exchangeAgentUtility_uncurry {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (i : N) (x : N → m → ℝ) :
    exchangeAgentUtility c c₀ d d₀ i (Function.uncurry x) =
      fracObj (c i) (c₀ i) (d i) (d₀ i) (x i) := by
  simp only [exchangeAgentUtility_apply, fracObj_apply, fracNum_apply, fracDen_apply,
    agentVec_dotProduct_uncurry]

/-- Stacked coalitional matrix `[A(S); A(N)]` combining coalition `S` and grand-coalition
resource constraints. -/
def exchangeStackedMatrix {N m : Type*} [Fintype N] [DecidableEq N] [DecidableEq m]
    (S : Finset N) : Matrix (m ⊕ m) (N × m) ℝ :=
  Matrix.fromRows (exchangeCoalitionMatrix S) (exchangeCoalitionMatrix Finset.univ)

/-- Definitional equality for `exchangeStackedMatrix`. -/
theorem exchangeStackedMatrix_def {N m : Type*} [Fintype N] [DecidableEq N] [DecidableEq m]
    (S : Finset N) :
    (exchangeStackedMatrix S : Matrix (m ⊕ m) (N × m) ℝ) =
      Matrix.fromRows (exchangeCoalitionMatrix S) (exchangeCoalitionMatrix Finset.univ) := rfl

/-- Left-block row evaluation for `exchangeStackedMatrix`. -/
@[simp, grind =]
theorem exchangeStackedMatrix_apply_inl {N m : Type*} [Fintype N] [DecidableEq N] [DecidableEq m]
    (S : Finset N) (g : m) (kg : N × m) :
    exchangeStackedMatrix S (.inl g) kg = exchangeCoalitionMatrix S g kg := rfl

/-- Right-block row evaluation for `exchangeStackedMatrix`. -/
@[simp, grind =]
theorem exchangeStackedMatrix_apply_inr {N m : Type*} [Fintype N] [DecidableEq N] [DecidableEq m]
    (S : Finset N) (g : m) (kg : N × m) :
    exchangeStackedMatrix S (.inr g) kg = exchangeCoalitionMatrix Finset.univ g kg := rfl

/-- Stacked coalitional endowment vector `(b(S), b(N))` matching `exchangeStackedMatrix S`. -/
def exchangeStackedRes {N m : Type*} [Fintype N] (e : N → m → ℝ) (S : Finset N) : m ⊕ m → ℝ :=
  Sum.elim (coalitionRes e S) (coalitionRes e Finset.univ)

/-- Definitional equality for `exchangeStackedRes`. -/
theorem exchangeStackedRes_def {N m : Type*} [Fintype N] (e : N → m → ℝ) (S : Finset N) :
    exchangeStackedRes e S = Sum.elim (coalitionRes e S) (coalitionRes e Finset.univ) := rfl

/-- Evaluation formula for `exchangeStackedRes`. -/
@[simp, grind =]
theorem exchangeStackedRes_apply {N m : Type*} [Fintype N] (e : N → m → ℝ) (S : Finset N)
    (r : m ⊕ m) :
    exchangeStackedRes e S r =
      Sum.elim (coalitionRes e S) (coalitionRes e Finset.univ) r := rfl

/-- Coalitional feasible allocation set `D_S = {z ≥ 0 : A(S) z ≤ b(S) ∧ A(N) z ≤ b(N)}`. -/
def exchangeFeasibleSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    (e : N → m → ℝ) (S : Finset N) : Set (N × m → ℝ) :=
  prodFeasibleSet (exchangeStackedMatrix S) (exchangeStackedRes e S)

/-- Definitional equality for `exchangeFeasibleSet`. -/
theorem exchangeFeasibleSet_def {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e : N → m → ℝ) (S : Finset N) :
    exchangeFeasibleSet e S =
      prodFeasibleSet (exchangeStackedMatrix S) (exchangeStackedRes e S) := rfl

/-- Explicit membership characterization for `exchangeFeasibleSet`. -/
@[simp, grind =]
theorem mem_exchangeFeasibleSet_iff {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] {e : N → m → ℝ} {S : Finset N} {z : N × m → ℝ} :
    z ∈ exchangeFeasibleSet e S ↔
      (∀ g : m, ∑ k ∈ S, z (k, g) ≤ ∑ k ∈ S, e k g) ∧
        (∀ g : m, ∑ k : N, z (k, g) ≤ ∑ k : N, e k g) ∧ 0 ≤ z := by
  rw [exchangeFeasibleSet_def, mem_prodFeasibleSet_iff, exchangeStackedMatrix_def,
    exchangeStackedRes_def, Pi.le_def, Sum.forall]
  simp only [Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr,
    exchangeCoalitionMatrix_mulVec, coalitionRes_apply]
  exact and_assoc

/-- Bridge equating `exchangeFeasibleSet e Finset.univ` with `IsFeasibleExchangeAlloc e`. -/
theorem uncurry_mem_exchangeFeasibleSet_univ_iff {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] {e x : N → m → ℝ} :
    Function.uncurry x ∈ exchangeFeasibleSet e Finset.univ ↔ IsFeasibleExchangeAlloc e x := by
  rw [mem_exchangeFeasibleSet_iff, isFeasibleExchangeAlloc_iff]
  exact ⟨fun ⟨_, hN, hx0⟩ ↦ ⟨fun i g ↦ hx0 (i, g), hN⟩,
    fun ⟨hx0, hN⟩ ↦ ⟨hN, hN, fun ⟨i, g⟩ ↦ hx0 i g⟩⟩

/-- Isomorphism between `exchangeFeasibleSet e S` and the reindexed `Fin (n * m)` polyhedron. -/
theorem mem_exchangeFeasibleSet_iff_fin {n m : ℕ} {e : Fin n → Fin m → ℝ} {S : Finset (Fin n)}
    {z : Fin n × Fin m → ℝ} :
    z ∈ exchangeFeasibleSet e S ↔
      z ∘ finProdFinEquiv.symm ∈ prodFeasibleSet
        (Matrix.fromRows (exchangeCoalitionMatrixFin S) (exchangeCoalitionMatrixFin Finset.univ))
        (exchangeStackedRes e S) := by
  rw [exchangeFeasibleSet_def, mem_prodFeasibleSet_iff, mem_prodFeasibleSet_iff,
    exchangeStackedMatrix_def]
  simp only [Matrix.fromRows_mulVec, exchangeCoalitionMatrixFin_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun hz j ↦ hz _, fun hz kg ↦ ?_⟩
  have h := hz (finProdFinEquiv kg)
  simp only [Function.comp_apply, finProdFinEquiv.symm_apply_apply, Pi.zero_apply] at h ⊢
  exact h

/-- Every coalition feasible set `D_S` is contained in the grand-coalition feasible set `D_N`. -/
theorem exchangeFeasibleSet_subset_univ {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e : N → m → ℝ) (S : Finset N) :
    exchangeFeasibleSet e S ⊆ exchangeFeasibleSet e Finset.univ := by
  intro z hz
  rw [mem_exchangeFeasibleSet_iff] at hz ⊢
  exact ⟨hz.2.1, hz.2.1, hz.2.2⟩

/-- Under nonnegative endowments, `0` belongs to `exchangeFeasibleSet e S`. -/
theorem zero_mem_exchangeFeasibleSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] {e : N → m → ℝ} (he : ∀ i : N, 0 ≤ e i) (S : Finset N) :
    (0 : N × m → ℝ) ∈ exchangeFeasibleSet e S := by
  rw [mem_exchangeFeasibleSet_iff]
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, le_rfl⟩
  · simpa only [Pi.zero_apply, Finset.sum_const_zero] using Finset.sum_nonneg fun k _ ↦ he k g
  · simpa only [Pi.zero_apply, Finset.sum_const_zero] using Finset.sum_nonneg fun k _ ↦ he k g

/-- Automatic nonemptiness of `exchangeFeasibleSet e S` under nonnegative endowments. -/
theorem nonempty_exchangeFeasibleSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] {e : N → m → ℝ} (he : ∀ i : N, 0 ≤ e i) (S : Finset N) :
    (exchangeFeasibleSet e S).Nonempty :=
  ⟨0, zero_mem_exchangeFeasibleSet he S⟩

/-- Coordinatewise interval bound on `exchangeFeasibleSet e S`. -/
theorem exchangeFeasibleSet_subset_Icc {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e : N → m → ℝ) (S : Finset N) :
    exchangeFeasibleSet e S ⊆
      Set.Icc (0 : N × m → ℝ) (fun kg ↦ coalitionRes e Finset.univ kg.2) := by
  intro z hz
  rw [mem_exchangeFeasibleSet_iff] at hz
  exact ⟨hz.2.2, fun kg ↦
    (Finset.single_le_sum (fun k _ ↦ hz.2.2 (k, kg.2)) (Finset.mem_univ kg.1)).trans
      (hz.2.1 kg.2)⟩

private lemma isClosed_exchangeFeasibleSet {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] (e : N → m → ℝ) (S : Finset N) :
    IsClosed (exchangeFeasibleSet e S) := by
  have h1 : IsClosed {z : N × m → ℝ | exchangeStackedMatrix S *ᵥ z ≤ exchangeStackedRes e S} := by
    rw [show {z : N × m → ℝ | exchangeStackedMatrix S *ᵥ z ≤ exchangeStackedRes e S} =
        ⋂ r : m ⊕ m, {z : N × m → ℝ | (exchangeStackedMatrix S *ᵥ z) r ≤
          exchangeStackedRes e S r} by ext z; simp [Pi.le_def]]
    exact isClosed_iInter fun r ↦ isClosed_le
      (continuous_sum_finset Finset.univ _ fun kg _ ↦ continuous_const.mul (continuous_apply kg))
      continuous_const
  have h2 : IsClosed {z : N × m → ℝ | (0 : N × m → ℝ) ≤ z} := by
    rw [show {z : N × m → ℝ | (0 : N × m → ℝ) ≤ z} =
        ⋂ kg : N × m, {z : N × m → ℝ | 0 ≤ z kg} by ext z; simp [Pi.le_def]]
    exact isClosed_iInter fun kg ↦ isClosed_le continuous_const (continuous_apply kg)
  exact h1.inter h2

/-- Automatic compactness of `exchangeFeasibleSet e S`. -/
theorem isCompact_exchangeFeasibleSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e : N → m → ℝ) (S : Finset N) :
    IsCompact (exchangeFeasibleSet e S) := by
  have hpi : IsCompact (Set.pi Set.univ
      fun kg : N × m ↦ Set.Icc (0 : ℝ) (coalitionRes e Finset.univ kg.2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hpi.of_isClosed_subset (isClosed_exchangeFeasibleSet e S) fun z hz kg _ ↦ ?_
  have hIcc := exchangeFeasibleSet_subset_Icc e S hz
  exact ⟨hIcc.1 kg, hIcc.2 kg⟩

/-- Automatic boundedness of `exchangeFeasibleSet e S`. -/
theorem isBounded_exchangeFeasibleSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e : N → m → ℝ) (S : Finset N) :
    Bornology.IsBounded (exchangeFeasibleSet e S) :=
  (isCompact_exchangeFeasibleSet e S).isBounded

/-- Homogenized LP feasible set `T_S` for coalition `S` in the exchange economy. -/
def exchangeTransformedLPSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) : Set (ℝ × (N × m → ℝ)) :=
  multiTransformedLPSet (exchangeStackedMatrix S) (exchangeStackedRes e S)
    (fun i ↦ agentVec i (d i)) d₀

/-- Definitional equality for `exchangeTransformedLPSet`. -/
theorem exchangeTransformedLPSet_def {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    exchangeTransformedLPSet e d d₀ S =
      multiTransformedLPSet (exchangeStackedMatrix S) (exchangeStackedRes e S)
        (fun i ↦ agentVec i (d i)) d₀ := rfl

/-- Membership characterization for `exchangeTransformedLPSet`. -/
@[simp, grind =]
theorem mem_exchangeTransformedLPSet_iff {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] {e d : N → m → ℝ} {d₀ : N → ℝ} {S : Finset N}
    {ty : ℝ × (N × m → ℝ)} :
    ty ∈ exchangeTransformedLPSet e d d₀ S ↔
      0 ≤ ty.1 ∧ 0 ≤ ty.2 ∧ (∀ i : N, agentVec i (d i) ⬝ᵥ ty.2 + d₀ i * ty.1 ≤ 1) ∧
        exchangeStackedMatrix S *ᵥ ty.2 - ty.1 • exchangeStackedRes e S ≤ 0 := .rfl

/-- The origin `(0, 0)` always belongs to `exchangeTransformedLPSet e d d₀ S`. -/
theorem zero_mem_exchangeTransformedLPSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    ((0 : ℝ), (0 : N × m → ℝ)) ∈ exchangeTransformedLPSet e d d₀ S :=
  zero_mem_multiTransformedLPSet _ _ _ _

/-- Inclusion `T_S ⊆ T_N` for every coalition `S : Finset N`. -/
theorem exchangeTransformedLPSet_subset_univ {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    exchangeTransformedLPSet e d d₀ S ⊆ exchangeTransformedLPSet e d d₀ Finset.univ := by
  rintro ⟨t, y⟩ ⟨ht, hy, hd, hA⟩
  refine ⟨ht, hy, hd, fun r ↦ ?_⟩
  rcases r with g | g
  · have hN := hA (.inr g)
    simp only [exchangeStackedMatrix_def, exchangeStackedRes_def, Matrix.fromRows_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr] at hN ⊢
    exact hN
  · have hN := hA (.inr g)
    simp only [exchangeStackedMatrix_def, exchangeStackedRes_def, Matrix.fromRows_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Sum.elim_inr] at hN ⊢
    exact hN

/-- Convexity of `exchangeTransformedLPSet`. -/
theorem convex_exchangeTransformedLPSet {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    Convex ℝ (exchangeTransformedLPSet e d d₀ S) :=
  convex_multiTransformedLPSet _ _ _ _

/-- Homogenized linear objective map of the exchange economy LP. -/
def exchangeTransformedObj {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (ty : ℝ × (N × m → ℝ)) : N → ℝ :=
  multiTransformedObj (fun i ↦ agentVec i (c i)) c₀ ty

/-- Definitional equality for `exchangeTransformedObj`. -/
theorem exchangeTransformedObj_def {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (ty : ℝ × (N × m → ℝ)) :
    exchangeTransformedObj c c₀ ty = multiTransformedObj (fun i ↦ agentVec i (c i)) c₀ ty := rfl

/-- Coordinatewise evaluation of `exchangeTransformedObj`. -/
@[simp, grind =]
theorem exchangeTransformedObj_apply {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (ty : ℝ × (N × m → ℝ)) (i : N) :
    exchangeTransformedObj c c₀ ty i = agentVec i (c i) ⬝ᵥ ty.2 + c₀ i * ty.1 := rfl

/-- Objective image `T̂_S` of the homogenized exchange LP `T_S`. -/
def exchangeObjImage {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) : Set (N → ℝ) :=
  exchangeTransformedObj c c₀ '' exchangeTransformedLPSet e d d₀ S

/-- Definitional equality for `exchangeObjImage`. -/
theorem exchangeObjImage_def {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    exchangeObjImage e c c₀ d d₀ S =
      exchangeTransformedObj c c₀ '' exchangeTransformedLPSet e d d₀ S := rfl

/-- Membership characterization for `exchangeObjImage`. -/
theorem mem_exchangeObjImage_iff {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ}
    {S : Finset N} {v : N → ℝ} :
    v ∈ exchangeObjImage e c c₀ d d₀ S ↔
      ∃ ty ∈ exchangeTransformedLPSet e d d₀ S, exchangeTransformedObj c c₀ ty = v := .rfl

/-- `0` always belongs to `exchangeObjImage e c c₀ d d₀ S`. -/
theorem zero_mem_exchangeObjImage {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ)
    (S : Finset N) : (0 : N → ℝ) ∈ exchangeObjImage e c c₀ d d₀ S :=
  ⟨(0, 0), zero_mem_exchangeTransformedLPSet e d d₀ S, by ext i; simp⟩

/-- Inclusion `T̂_S ⊆ T̂_N` for every coalition `S : Finset N`. -/
theorem exchangeObjImage_subset_univ {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ)
    (S : Finset N) :
    exchangeObjImage e c c₀ d d₀ S ⊆ exchangeObjImage e c c₀ d d₀ Finset.univ :=
  Set.image_mono (exchangeTransformedLPSet_subset_univ e d d₀ S)

/-- Unconditional compactness of `exchangeTransformedLPSet e d d₀ S` under nonnegative endowments
and strictly positive denominators on `exchangeFeasibleSet e Finset.univ`. -/
theorem isCompact_exchangeTransformedLPSet {N m : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype m] [DecidableEq m] {e : N → m → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ}
    (he : ∀ i : N, 0 ≤ e i)
    (hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : N,
      0 < fracDen (agentVec i (d i)) (d₀ i) z)
    (S : Finset N) :
    IsCompact (exchangeTransformedLPSet e d d₀ S) := by
  refine isCompact_multiTransformedLPSet_of_isBounded (exchangeStackedMatrix S)
    (exchangeStackedRes e S) (fun i ↦ agentVec i (d i)) d₀
    (nonempty_exchangeFeasibleSet he S) (isBounded_exchangeFeasibleSet e S) ?_
  intro z hzA hz0 i
  exact hden z (exchangeFeasibleSet_subset_univ e S ⟨hzA, hz0⟩) i

/-- Compactness of the homogenized exchange LP objective image `T̂_S`. -/
theorem isCompact_exchangeObjImage {N m : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype m] [DecidableEq m] {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ}
    (he : ∀ i : N, 0 ≤ e i)
    (hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : N,
      0 < fracDen (agentVec i (d i)) (d₀ i) z)
    (S : Finset N) :
    IsCompact (exchangeObjImage e c c₀ d d₀ S) := by
  have hcont : Continuous (exchangeTransformedObj c c₀) := continuous_pi fun _ ↦
    (continuous_sum_finset Finset.univ _ fun kg _ ↦
      continuous_const.mul ((continuous_apply kg).comp continuous_snd)).add
      (continuous_const.mul continuous_fst)
  exact (isCompact_exchangeTransformedLPSet he hden S).image hcont

end PureExchangeModel

/-! ### 2. Exchange-economy cooperative game and balancedness -/

section ExchangeCooperativeGame

/-- Cooperative set-valued game `(N, V)` associated with the fractional linear exchange economy. -/
def exchangeGame {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ)
    (γ : ℝ) (S : Finset N) : Set (N → ℝ) :=
  if ¬ S.Nonempty then {0}
  else if S = Finset.univ then
    paretoDownwardNonneg ((γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ)
  else paretoDownwardNonneg (exchangeObjImage e c c₀ d d₀ S)

/-- Definitional equality for `exchangeGame`. -/
theorem exchangeGame_def {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (γ : ℝ) (S : Finset N) :
    exchangeGame e c c₀ d d₀ γ S =
      (if ¬ S.Nonempty then {0}
       else if S = Finset.univ then
         paretoDownwardNonneg ((γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ)
       else paretoDownwardNonneg (exchangeObjImage e c c₀ d d₀ S)) := rfl

/-- Value of `exchangeGame` on the empty coalition. -/
@[simp]
theorem exchangeGame_empty {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]
    (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (γ : ℝ) :
    exchangeGame e c c₀ d d₀ γ ∅ = {0} := by
  simp [exchangeGame]

/-- Value of `exchangeGame` on the grand coalition `Finset.univ` when `N` is nonempty. -/
@[simp]
theorem exchangeGame_univ {N m : Type*} [Fintype N] [Nonempty N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (γ : ℝ) :
    exchangeGame e c c₀ d d₀ γ Finset.univ =
      paretoDownwardNonneg ((γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ) := by
  simp [exchangeGame, Finset.univ_nonempty]

/-- Value of `exchangeGame` on a nonempty proper coalition `S ≠ Finset.univ`. -/
theorem exchangeGame_of_proper {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (γ : ℝ)
    {S : Finset N} (hS : S.Nonempty) (hSne : S ≠ Finset.univ) :
    exchangeGame e c c₀ d d₀ γ S = paretoDownwardNonneg (exchangeObjImage e c c₀ d d₀ S) := by
  simp [exchangeGame, hS, hSne]

/-- Balancedness of the cooperative game associated with a pure exchange economy having
nonnegative endowments, strictly positive denominators, and grand-coalition scaling
`max (maxBalancedWeightSum N) (Fintype.card N) < γ`. -/
theorem exchangeGame_isBalancedSetGame {N m : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype m] [DecidableEq m] {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ}
    {γ : ℝ} (he : ∀ i : N, 0 ≤ e i)
    (hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : N,
      0 < fracDen (agentVec i (d i)) (d₀ i) z)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ) :
    IsBalancedSetGame (exchangeGame e c c₀ d d₀ γ) := by
  intro B w hB v hv
  have hcard_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_lt : (Fintype.card N : ℝ) < γ := (le_max_right _ _).trans_lt hγ
  have hγ_pos : 0 < γ := hcard_pos.trans hcard_lt
  have hS_bound : ∀ S ∈ B, 0 ≤ v S ∧
      ∃ ty ∈ exchangeTransformedLPSet e d d₀ Finset.univ,
        (if S = Finset.univ then w S * γ else w S) • exchangeTransformedObj c c₀ ty ≥
          w S • v S := by
    intro S hS
    have hSne : S.Nonempty := hB.nonempty hS
    have hw_pos : 0 < w S := hB.pos hS
    by_cases hSU : S = Finset.univ
    · subst hSU
      have hvS := hv Finset.univ hS
      rw [exchangeGame_univ, mem_paretoDownwardNonneg_iff] at hvS
      obtain ⟨hv0, z, hzPO, hvz⟩ := hvS
      obtain ⟨z₀, hz₀, rfl⟩ := hzPO.mem
      obtain ⟨ty, hty, rfl⟩ := hz₀
      refine ⟨hv0, ty, hty, ?_⟩
      simp only [↓reduceIte, mul_smul]
      exact fun k ↦ mul_le_mul_of_nonneg_left (hvz k) hw_pos.le
    · have hvS := hv S hS
      rw [exchangeGame_of_proper _ _ _ _ _ _ hSne hSU, mem_paretoDownwardNonneg_iff] at hvS
      obtain ⟨hv0, z, hzPO, hvz⟩ := hvS
      obtain ⟨ty, hty, rfl⟩ := hzPO.mem
      refine ⟨hv0, ty, exchangeTransformedLPSet_subset_univ e d d₀ S hty, ?_⟩
      simp only [hSU, ↓reduceIte]
      exact fun k ↦ mul_le_mul_of_nonneg_left (hvz k) hw_pos.le
  choose hv0 ty hty_univ hdom using fun S (hS : S ∈ B) ↦ hS_bound S hS
  let α : Finset N → ℝ := fun S ↦ if S = Finset.univ then w S else w S / γ
  have hα_nonneg : ∀ S ∈ B, 0 ≤ α S := fun S hS ↦ by
    dsimp [α]; split_ifs
    · exact (hB.pos hS).le
    · exact div_nonneg (hB.pos hS).le hγ_pos.le
  have hα_sum_le : ∑ S ∈ B, α S ≤ 1 := by
    by_cases hU : Finset.univ ∈ B
    · have hcU_le : w Finset.univ ≤ 1 := by
        let i₀ : N := Classical.arbitrary N
        calc w Finset.univ
            ≤ ∑ S ∈ B with i₀ ∈ S, w S := Finset.single_le_sum
              (fun S hS ↦ (hB.pos (Finset.mem_filter.mp hS).1).le)
              (Finset.mem_filter.mpr ⟨hU, Finset.mem_univ i₀⟩)
          _ = 1 := hB.sum_eq i₀
      have herase := sum_erase_univ_weights_le_of_isBalancedCollection hB
      simp only [hU, ↓reduceIte] at herase
      have herase_div : (∑ S ∈ B.erase Finset.univ, w S) / γ ≤ 1 - w Finset.univ := by
        rw [div_le_iff₀ hγ_pos]
        have hmul := mul_le_mul_of_nonneg_right hcard_lt.le (sub_nonneg.mpr hcU_le)
        linarith
      rw [← Finset.add_sum_erase B α hU]
      have hα_U : α Finset.univ = w Finset.univ := by simp [α]
      have hα_er : ∑ S ∈ B.erase Finset.univ, α S = (∑ S ∈ B.erase Finset.univ, w S) / γ := by
        calc ∑ S ∈ B.erase Finset.univ, α S
            = ∑ S ∈ B.erase Finset.univ, w S / γ :=
              Finset.sum_congr rfl fun S hS ↦ by simp [α, Finset.ne_of_mem_erase hS]
          _ = (∑ S ∈ B.erase Finset.univ, w S) / γ := (Finset.sum_div _ _ _).symm
      linarith
    · have hsum_w := sum_weights_le_card_of_isBalancedCollection hB
      calc ∑ S ∈ B, α S
          = ∑ S ∈ B, w S / γ := Finset.sum_congr rfl fun S hS ↦ by
            simp [α, show S ≠ Finset.univ from fun heq ↦ hU (heq ▸ hS)]
        _ = (∑ S ∈ B, w S) / γ := (Finset.sum_div _ _ _).symm
        _ ≤ 1 := (div_le_one hγ_pos).mpr (hsum_w.trans hcard_lt.le)
  let tHat : ℝ := ∑ S ∈ B.attach, α S.1 * (ty S.1 S.2).1
  let yHat : N × m → ℝ := ∑ S ∈ B.attach, α S.1 • (ty S.1 S.2).2
  have htyHat_mem : (tHat, yHat) ∈ exchangeTransformedLPSet e d d₀ Finset.univ := by
    rw [mem_exchangeTransformedLPSet_iff]
    refine ⟨Finset.sum_nonneg fun S _ ↦ mul_nonneg (hα_nonneg S.1 S.2) (hty_univ S.1 S.2).1,
      fun kg ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
    · simp only [yHat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (hα_nonneg S.1 S.2) ((hty_univ S.1 S.2).2.1 kg)
    · have hlin : agentVec i (d i) ⬝ᵥ yHat + d₀ i * tHat =
          ∑ S ∈ B.attach, α S.1 * (agentVec i (d i) ⬝ᵥ (ty S.1 S.2).2 + d₀ i * (ty S.1 S.2).1) := by
        simp only [yHat, tHat, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hlin]
      calc ∑ S ∈ B.attach,
              α S.1 * (agentVec i (d i) ⬝ᵥ (ty S.1 S.2).2 + d₀ i * (ty S.1 S.2).1)
          ≤ ∑ S ∈ B.attach, α S.1 * 1 := Finset.sum_le_sum fun S _ ↦
            mul_le_mul_of_nonneg_left ((hty_univ S.1 S.2).2.2.1 i) (hα_nonneg S.1 S.2)
        _ = ∑ S ∈ B, α S := by simp only [mul_one]; exact Finset.sum_attach B α
        _ ≤ 1 := hα_sum_le
    · have hlin : (exchangeStackedMatrix Finset.univ *ᵥ yHat -
          tHat • exchangeStackedRes e Finset.univ) r =
          ∑ S ∈ B.attach, α S.1 * ((exchangeStackedMatrix Finset.univ *ᵥ (ty S.1 S.2).2 -
            (ty S.1 S.2).1 • exchangeStackedRes e Finset.univ) r) := by
        simp only [yHat, tHat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sum,
          Matrix.mulVec_smul, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hlin]
      exact Finset.sum_nonpos fun S _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hα_nonneg S.1 S.2) ((hty_univ S.1 S.2).2.2.2 r)
  let zHat : N → ℝ := γ • exchangeTransformedObj c c₀ (tHat, yHat)
  have hzHat_mem : zHat ∈ (γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ :=
    ⟨exchangeTransformedObj c c₀ (tHat, yHat), ⟨(tHat, yHat), htyHat_mem, rfl⟩, rfl⟩
  have hsum_le_zHat : ∑ S ∈ B, w S • v S ≤ zHat := by
    have hzHat_eq : zHat = ∑ S ∈ B.attach,
        (if S.1 = Finset.univ then w S.1 * γ else w S.1) •
          exchangeTransformedObj c c₀ (ty S.1 S.2) := by
      ext i
      simp only [zHat, Pi.smul_apply, smul_eq_mul, exchangeTransformedObj_apply, yHat, tHat,
        dotProduct_sum, dotProduct_smul, Finset.sum_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hSU : S.1 = Finset.univ
      · simp only [α, hSU, ↓reduceIte]; ring
      · simp only [α, hSU, ↓reduceIte]
        have heq : γ * (w S.1 / γ) = w S.1 := mul_div_cancel₀ _ hγ_pos.ne'
        calc γ * (w S.1 / γ * (agentVec i (c i) ⬝ᵥ (ty S.1 S.2).2) +
              c₀ i * (w S.1 / γ * (ty S.1 S.2).1))
            = (γ * (w S.1 / γ)) * (agentVec i (c i) ⬝ᵥ (ty S.1 S.2).2 +
                c₀ i * (ty S.1 S.2).1) := by ring
          _ = w S.1 * (agentVec i (c i) ⬝ᵥ (ty S.1 S.2).2 + c₀ i * (ty S.1 S.2).1) := by
              rw [heq]
    rw [hzHat_eq, ← Finset.sum_attach B (fun S ↦ w S • v S)]
    intro i
    simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun S _ ↦ hdom S.1 S.2 i
  have hcomp_scaled : IsCompact ((γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ) :=
    (isCompact_exchangeObjImage he hden Finset.univ).image (continuous_const_smul γ)
  obtain ⟨zStar, hzStar_PO, hzHat_le⟩ :=
    exists_isParetoOptimalOn_ge_of_isCompact hcomp_scaled hzHat_mem
  rw [exchangeGame_univ, mem_paretoDownwardNonneg_iff]
  refine ⟨Finset.sum_nonneg fun S hS ↦ smul_nonneg (hB.pos hS).le (hv0 S hS), zStar, hzStar_PO,
    hsum_le_zHat.trans hzHat_le⟩

end ExchangeCooperativeGame

/-! ### 3. Exchange-economy dual problem, stable outcome, and first-column counterexample -/

section ExchangeDualAndStableOutcome

/-- Augmented MOLP constraint matrix `A'(S)` of the exchange economy with rows `N ⊕ (m ⊕ m)`
and columns `(N × m) ⊕ Unit`. -/
def exchangePrimalBlockMatrix {N m : Type*} [Fintype N] [DecidableEq N] [DecidableEq m]
    (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    Matrix (N ⊕ (m ⊕ m)) ((N × m) ⊕ Unit) ℝ :=
  Matrix.of fun r k ↦ match r, k with
    | .inl i, .inl kg => agentVec i (d i) kg
    | .inl i, .inr () => d₀ i
    | .inr l, .inl kg => exchangeStackedMatrix S l kg
    | .inr l, .inr () => -exchangeStackedRes e S l

/-- Definitional equality for `exchangePrimalBlockMatrix`. -/
theorem exchangePrimalBlockMatrix_def {N m : Type*} [Fintype N] [DecidableEq N] [DecidableEq m]
    (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    exchangePrimalBlockMatrix e d d₀ S = Matrix.of fun r k ↦ match r, k with
      | .inl i, .inl kg => agentVec i (d i) kg
      | .inl i, .inr () => d₀ i
      | .inr l, .inl kg => exchangeStackedMatrix S l kg
      | .inr l, .inr () => -exchangeStackedRes e S l := rfl

/-- Entry evaluation for `exchangePrimalBlockMatrix`. -/
@[simp, grind =]
theorem exchangePrimalBlockMatrix_apply {N m : Type*} [Fintype N] [DecidableEq N] [DecidableEq m]
    (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N)
    (r : N ⊕ (m ⊕ m)) (k : (N × m) ⊕ Unit) :
    exchangePrimalBlockMatrix e d d₀ S r k = match r, k with
      | .inl i, .inl kg => agentVec i (d i) kg
      | .inl i, .inr () => d₀ i
      | .inr l, .inl kg => exchangeStackedMatrix S l kg
      | .inr l, .inr () => -exchangeStackedRes e S l := rfl

/-- Augmented MOLP objective matrix `c'` of the exchange economy with rows `N` and columns
`(N × m) ⊕ Unit`. -/
def exchangePrimalObjMatrix {N m : Type*} [DecidableEq N]
    (c : N → m → ℝ) (c₀ : N → ℝ) : Matrix N ((N × m) ⊕ Unit) ℝ :=
  Matrix.of fun i k ↦ match k with
    | .inl kg => agentVec i (c i) kg
    | .inr () => c₀ i

/-- Definitional equality for `exchangePrimalObjMatrix`. -/
theorem exchangePrimalObjMatrix_def {N m : Type*} [DecidableEq N]
    (c : N → m → ℝ) (c₀ : N → ℝ) :
    exchangePrimalObjMatrix c c₀ = Matrix.of fun i k ↦ match k with
      | .inl kg => agentVec i (c i) kg
      | .inr () => c₀ i := rfl

/-- Entry evaluation for `exchangePrimalObjMatrix`. -/
@[simp, grind =]
theorem exchangePrimalObjMatrix_apply {N m : Type*} [DecidableEq N]
    (c : N → m → ℝ) (c₀ : N → ℝ) (i : N) (k : (N × m) ⊕ Unit) :
    exchangePrimalObjMatrix c c₀ i k = match k with
      | .inl kg => agentVec i (c i) kg
      | .inr () => c₀ i := rfl

/-- Augmented right-hand side `b' = (1_N, 0, 0)` on `N ⊕ (m ⊕ m)`. -/
def exchangePrimalRhs {N m : Type*} : N ⊕ (m ⊕ m) → ℝ := Sum.elim (fun _ ↦ 1) 0

/-- Definitional equality for `exchangePrimalRhs`. -/
theorem exchangePrimalRhs_def {N m : Type*} :
    (exchangePrimalRhs : N ⊕ (m ⊕ m) → ℝ) = Sum.elim (fun _ ↦ 1) 0 := rfl

/-- Evaluation formula for `exchangePrimalRhs`. -/
@[simp, grind =]
theorem exchangePrimalRhs_apply {N m : Type*} (r : N ⊕ (m ⊕ m)) :
    (exchangePrimalRhs : N ⊕ (m ⊕ m) → ℝ) r = Sum.elim (fun _ ↦ 1) 0 r := rfl

/-- When `N` is nonempty, `exchangePrimalRhs ≠ 0`. -/
theorem exchangePrimalRhs_ne_zero {N m : Type*} [Nonempty N] :
    (exchangePrimalRhs : N ⊕ (m ⊕ m) → ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun h (.inl (Classical.arbitrary N))
  simp only [exchangePrimalRhs_apply, Sum.elim_inl, Pi.zero_apply] at h0
  exact one_ne_zero h0

private lemma exchangePrimalBlockMatrix_mulVec_inl {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N)
    (z : (N × m) ⊕ Unit → ℝ) (i : N) :
    (exchangePrimalBlockMatrix e d d₀ S *ᵥ z) (.inl i) =
      agentVec i (d i) ⬝ᵥ (z ∘ Sum.inl) + d₀ i * z (.inr ()) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma exchangePrimalBlockMatrix_mulVec_inr {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] (e d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N)
    (z : (N × m) ⊕ Unit → ℝ) (l : m ⊕ m) :
    (exchangePrimalBlockMatrix e d d₀ S *ᵥ z) (.inr l) =
      (exchangeStackedMatrix S *ᵥ (z ∘ Sum.inl)) l - z (.inr ()) * exchangeStackedRes e S l := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]

private lemma exchangePrimalObjMatrix_mulVec {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    (c : N → m → ℝ) (c₀ : N → ℝ) (z : (N × m) ⊕ Unit → ℝ) :
    exchangePrimalObjMatrix c c₀ *ᵥ z =
      exchangeTransformedObj c c₀ (z (.inr ()), z ∘ Sum.inl) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mem_exchangeTransformedLPSet_iff_block {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] {e d : N → m → ℝ} {d₀ : N → ℝ} {S : Finset N}
    {z : (N × m) ⊕ Unit → ℝ} :
    (z (.inr ()), z ∘ Sum.inl) ∈ exchangeTransformedLPSet e d d₀ S ↔
      exchangePrimalBlockMatrix e d d₀ S *ᵥ z ≤ exchangePrimalRhs ∧ 0 ≤ z := by
  rw [mem_exchangeTransformedLPSet_iff]
  constructor
  · rintro ⟨ht, hy, hd, hA⟩
    refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
    · rcases r with i | l
      · simpa only [exchangePrimalBlockMatrix_mulVec_inl, exchangePrimalRhs_apply,
          Sum.elim_inl] using hd i
      · have hl := hA l
        rw [exchangePrimalBlockMatrix_mulVec_inr, exchangePrimalRhs_apply, Sum.elim_inr,
          Pi.zero_apply]
        simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_nonpos] using hl
    · rcases k with kg | ⟨⟩
      · exact hy kg
      · exact ht
  · rintro ⟨hAz, hz⟩
    refine ⟨hz (.inr ()), fun kg ↦ hz (.inl kg), fun i ↦ ?_, fun l ↦ ?_⟩
    · have hi := hAz (.inl i)
      simpa only [exchangePrimalBlockMatrix_mulVec_inl, exchangePrimalRhs_apply,
        Sum.elim_inl] using hi
    · have hl := hAz (.inr l)
      rw [exchangePrimalBlockMatrix_mulVec_inr, exchangePrimalRhs_apply, Sum.elim_inr,
        Pi.zero_apply] at hl
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_nonpos] using hl

/-- Image equivalence between the block inequality-form MOLP primal and `exchangeObjImage`. -/
theorem exchangePrimal_image_eq {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ) (S : Finset N) :
    (exchangePrimalObjMatrix c c₀ *ᵥ ·) ''
        {z : (N × m) ⊕ Unit → ℝ |
          exchangePrimalBlockMatrix e d d₀ S *ᵥ z ≤ exchangePrimalRhs ∧ 0 ≤ z} =
      exchangeObjImage e c c₀ d d₀ S := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    dsimp only
    rw [exchangePrimalObjMatrix_mulVec]
    exact ⟨(z (.inr ()), z ∘ Sum.inl), mem_exchangeTransformedLPSet_iff_block.mpr hz, rfl⟩
  · rintro ⟨⟨t, y⟩, hty, rfl⟩
    refine ⟨Sum.elim y (fun _ : Unit ↦ t), mem_exchangeTransformedLPSet_iff_block.mp hty, ?_⟩
    dsimp only
    rw [exchangePrimalObjMatrix_mulVec]; rfl

/-- Image equivalence between the slack-extended standard-form MOLP primal and `exchangeObjImage`.
-/
theorem molpSlack_exchangePrimal_image_eq {N m : Type*} [Fintype N] [DecidableEq N] [Fintype m]
    [DecidableEq m] (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ)
    (S : Finset N) :
    molpPrimalObj (molpSlackObj (exchangePrimalObjMatrix c c₀)) ''
        molpPrimalSet (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ S)) exchangePrimalRhs =
      exchangeObjImage e c c₀ d d₀ S := by
  rw [image_molpSlack_eq, exchangePrimal_image_eq]

/-- Image equivalence between the `γ`-scaled slack-extended standard-form MOLP primal and
`(γ • ·) '' exchangeObjImage e c c₀ d d₀ S`. -/
theorem molpSlack_exchangePrimal_smul_image_eq {N m : Type*} [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m] (e c : N → m → ℝ) (c₀ : N → ℝ) (d : N → m → ℝ) (d₀ : N → ℝ)
    (γ : ℝ) (S : Finset N) :
    molpPrimalObj (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) ''
        molpPrimalSet (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ S)) exchangePrimalRhs =
      (γ • ·) '' exchangeObjImage e c c₀ d d₀ S := by
  rw [image_molpSlack_eq, ← exchangePrimal_image_eq e c c₀ d d₀ S, Set.image_image]
  ext v
  simp [Matrix.smul_mulVec]

/-- Existence of a dual Pareto optimal solution `WStar` of the slack-extended grand-coalition dual
problem with `0 ≤ WStar *ᵥ exchangePrimalRhs`. -/
theorem exists_exchange_dualParetoOpt_nonneg {N m : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype m] [DecidableEq m]
    {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ} (γ : ℝ)
    (he : ∀ i : N, 0 ≤ e i)
    (hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : N,
      0 < fracDen (agentVec i (d i)) (d₀ i) z) :
    ∃ WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ,
      IsMolpDualParetoOpt (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        exchangePrimalRhs (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar ∧
      0 ≤ WStar *ᵥ exchangePrimalRhs := by
  have hcomp_scaled : IsCompact ((γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ) :=
    (isCompact_exchangeObjImage he hden Finset.univ).image (continuous_const_smul γ)
  have hzero_mem : (0 : N → ℝ) ∈ (γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ :=
    ⟨0, zero_mem_exchangeObjImage e c c₀ d d₀ Finset.univ, smul_zero γ⟩
  obtain ⟨vStar, hvStar_PO, h0_le⟩ :=
    exists_isParetoOptimalOn_ge_of_isCompact hcomp_scaled hzero_mem
  rw [← molpSlack_exchangePrimal_smul_image_eq e c c₀ d d₀ γ Finset.univ] at hvStar_PO
  obtain ⟨xStar, hxStar, hxStar_eq⟩ := hvStar_PO.mem
  have hxStar_PO : IsMolpPrimalParetoOpt
      (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ)) exchangePrimalRhs
      (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) xStar :=
    isMolpPrimalParetoOpt_iff_isParetoOptimalOn.mpr ⟨hxStar, hxStar_eq ▸ hvStar_PO⟩
  obtain ⟨WStar, hW_feas, hEq⟩ := ((isMolpPrimalParetoOpt_iff_exists_dual_eq
    (exchangePrimalRhs_ne_zero (N := N) (m := m)) hxStar).1).mp hxStar_PO
  have hW_PO : IsMolpDualParetoOpt
      (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ)) exchangePrimalRhs
      (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar :=
    ((isMolpPrimalParetoOpt_iff_exists_dual_eq
      (exchangePrimalRhs_ne_zero (N := N) (m := m)) hxStar).2) WStar hW_feas hEq
  refine ⟨WStar, hW_PO, ?_⟩
  change 0 ≤ molpDualObj exchangePrimalRhs WStar
  rw [← hEq, hxStar_eq]
  exact h0_le

/-- Existence of a dual Pareto optimal solution `WStar` of the slack-extended grand-coalition dual
problem. -/
theorem exists_exchange_dualParetoOpt {N m : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype m] [DecidableEq m]
    {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ} (γ : ℝ)
    (he : ∀ i : N, 0 ≤ e i)
    (hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : N,
      0 < fracDen (agentVec i (d i)) (d₀ i) z) :
    ∃ WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ,
      IsMolpDualParetoOpt (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        exchangePrimalRhs (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar :=
  let ⟨WStar, hW, _⟩ := exists_exchange_dualParetoOpt_nonneg γ he hden
  ⟨WStar, hW⟩

/-- Equal-division payoff matrix induced by a dual matrix `WStar` of the grand-coalition MOLP,
assigning each player `i : N` the uniform share `(1 / |N|) * (WStar *ᵥ exchangePrimalRhs)`. -/
noncomputable def exchangeEqualDualAlloc (N : Type*) [Fintype N] {m : Type*} [Fintype m]
    (WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ) : N → N → ℝ :=
  fun _ k ↦ (1 / (Fintype.card N : ℝ)) * (WStar *ᵥ exchangePrimalRhs) k

/-- Definitional equality for `exchangeEqualDualAlloc`. -/
theorem exchangeEqualDualAlloc_def (N : Type*) [Fintype N] {m : Type*} [Fintype m]
    (WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ) :
    exchangeEqualDualAlloc N WStar =
      fun _ k ↦ (1 / (Fintype.card N : ℝ)) * (WStar *ᵥ exchangePrimalRhs) k := rfl

/-- Coordinate evaluation of `exchangeEqualDualAlloc`. -/
@[simp, grind =]
theorem exchangeEqualDualAlloc_apply (N : Type*) [Fintype N] {m : Type*} [Fintype m]
    (WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ) (i k : N) :
    exchangeEqualDualAlloc N WStar i k =
      (1 / (Fintype.card N : ℝ)) * (WStar *ᵥ exchangePrimalRhs) k := rfl

/-- Total grand-coalition payoff sum of `exchangeEqualDualAlloc N WStar`. -/
theorem sum_univ_exchangeEqualDualAlloc {N m : Type*} [Fintype N] [Nonempty N] [Fintype m]
    (WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ) :
    ∑ i : N, exchangeEqualDualAlloc N WStar i = WStar *ᵥ exchangePrimalRhs := by
  have hcard_ne : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext k
  simp only [Finset.sum_apply, exchangeEqualDualAlloc_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard_ne]

/-- Coalitional payoff sum of `exchangeEqualDualAlloc N WStar` over `S : Finset N`. -/
theorem sum_subset_exchangeEqualDualAlloc {N m : Type*} [Fintype N] [Fintype m]
    (WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ) (S : Finset N) :
    ∑ i ∈ S, exchangeEqualDualAlloc N WStar i =
      ((S.card : ℝ) / (Fintype.card N : ℝ)) • (WStar *ᵥ exchangePrimalRhs) := by
  ext k
  simp only [Finset.sum_apply, exchangeEqualDualAlloc_apply, Finset.sum_const, nsmul_eq_mul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Repaired stable-outcome and imputation theorem for the fractional linear exchange-economy game:
for any dual Pareto optimal `WStar` of the grand-coalition MOLP with
`0 ≤ WStar *ᵥ exchangePrimalRhs`, `exchangeEqualDualAlloc N WStar` has Pareto optimal
grand-coalition sum and belongs to both the stable outcome set and the imputation set. -/
theorem exchangeEqualDualAlloc_mem_stableOutcomeSet {N m : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype m] [DecidableEq m]
    {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ} {γ : ℝ}
    {WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ}
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ)
    (hW : IsMolpDualParetoOpt (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
      exchangePrimalRhs (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar)
    (hNonneg : 0 ≤ WStar *ᵥ exchangePrimalRhs) :
    GameTheory.IsParetoOptimalOn (exchangeGame e c c₀ d d₀ γ Finset.univ)
        (∑ i : N, exchangeEqualDualAlloc N WStar i) ∧
      exchangeEqualDualAlloc N WStar ∈ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) ∧
      exchangeEqualDualAlloc N WStar ∈ imputationSet (exchangeGame e c c₀ d d₀ γ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_lt : (Fintype.card N : ℝ) < γ := (le_max_right _ _).trans_lt hγ
  have hγ_pos : 0 < γ := hcard_pos.trans hcard_lt
  have hne_primal : {z : (N × m) ⊕ Unit → ℝ |
      exchangePrimalBlockMatrix e d d₀ Finset.univ *ᵥ z ≤ exchangePrimalRhs ∧ 0 ≤ z}.Nonempty :=
    ⟨0, by simp [Pi.le_def], le_rfl⟩
  have hPO_img := molpDualObj_mem_paretoOptimalOn_of_slack_dualParetoOpt hne_primal hW
  have himg_eq : ((γ • exchangePrimalObjMatrix c c₀) *ᵥ ·) '' {z : (N × m) ⊕ Unit → ℝ |
      exchangePrimalBlockMatrix e d d₀ Finset.univ *ᵥ z ≤ exchangePrimalRhs ∧ 0 ≤ z} =
      (γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ := by
    rw [← exchangePrimal_image_eq e c c₀ d d₀ Finset.univ, Set.image_image]
    ext v; simp [Matrix.smul_mulVec]
  rw [himg_eq] at hPO_img
  have hPO_univ : GameTheory.IsParetoOptimalOn
      (exchangeGame e c c₀ d d₀ γ Finset.univ) (∑ i : N, exchangeEqualDualAlloc N WStar i) := by
    rw [sum_univ_exchangeEqualDualAlloc, exchangeGame_univ,
      isParetoOptimalOn_paretoDownwardNonneg_iff]
    exact ⟨hNonneg, hPO_img⟩
  have hu_nonneg : ∀ i : N, 0 ≤ exchangeEqualDualAlloc N WStar i := fun i k ↦
    mul_nonneg (one_div_nonneg.mpr hcard_pos.le) (hNonneg k)
  have hu_SO : exchangeEqualDualAlloc N WStar ∈ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) := by
    rw [mem_stableOutcomeSet_iff]
    refine ⟨hu_nonneg, fun S hS ↦ ?_⟩
    by_cases hSU : S = Finset.univ
    · subst hSU; exact fun ⟨_, hnot⟩ ↦ hnot hPO_univ
    · rw [exchangeGame_of_proper _ _ _ _ _ _ hS hSU,
        mem_paretoDownwardNonneg_and_not_isParetoOptimalOn_iff]
      rintro ⟨_, z, hzPO, hlt⟩
      have hγz_mem : γ • z ∈ (γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ :=
        ⟨z, exchangeObjImage_subset_univ e c c₀ d d₀ S hzPO.mem, rfl⟩
      have hcardS : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
      have hscale : γ⁻¹ ≤ (S.card : ℝ) / (Fintype.card N : ℝ) := by
        rw [← one_div]
        exact (one_div_le_one_div_of_le hcard_pos hcard_lt.le).trans
          (div_le_div_of_nonneg_right hcardS hcard_pos.le)
      have hle_sum : γ⁻¹ • (WStar *ᵥ exchangePrimalRhs) ≤
          ∑ i ∈ S, exchangeEqualDualAlloc N WStar i := by
        rw [sum_subset_exchangeEqualDualAlloc]
        intro k
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hscale (hNonneg k)
      have hlt_scaled : WStar *ᵥ exchangePrimalRhs < γ • z := by
        obtain ⟨hle, k₀, hk₀⟩ := Pi.lt_def.mp (hle_sum.trans_lt hlt)
        refine Pi.lt_def.mpr ⟨fun k ↦ ?_, k₀, ?_⟩
        · have hk := mul_le_mul_of_nonneg_left (hle k) hγ_pos.le
          simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hγ_pos.ne', one_mul] using hk
        · have hk := mul_lt_mul_of_pos_left hk₀ hγ_pos
          simpa only [Pi.smul_apply, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hγ_pos.ne', one_mul] using hk
      exact hlt_scaled.ne (hPO_img.eq_of_le hγz_mem hlt_scaled.le).symm
  exact ⟨hPO_univ, hu_SO,
    mem_imputationSet_of_mem_stableOutcomeSet_of_isParetoOptimalOn hu_SO hPO_univ⟩

private lemma eq_zero_of_exchangeStackedMatrix_mulVec_nonpos {N m : Type*} [Fintype N]
    [DecidableEq N] [Fintype m] [DecidableEq m] {e : N → m → ℝ} (he : ∀ i : N, 0 ≤ e i)
    {y : N × m → ℝ} (hy0 : 0 ≤ y) (hAy : exchangeStackedMatrix Finset.univ *ᵥ y ≤ 0) :
    y = 0 := by
  ext kg
  by_contra hne
  have hy_pos : 0 < y kg := lt_of_le_of_ne (hy0 kg) (Ne.symm hne)
  let s : ℝ := (coalitionRes e Finset.univ kg.2 + 1) / y kg
  have hres_nonneg : 0 ≤ coalitionRes e Finset.univ kg.2 :=
    Finset.sum_nonneg fun i _ ↦ he i kg.2
  have hs_pos : 0 < s := div_pos (by linarith) hy_pos
  have hmem : s • y ∈ exchangeFeasibleSet e Finset.univ := by
    rw [exchangeFeasibleSet_def, mem_prodFeasibleSet_iff]
    refine ⟨fun r ↦ ?_, smul_nonneg hs_pos.le hy0⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have h1 : s * (exchangeStackedMatrix Finset.univ *ᵥ y) r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hAy r)
    have h2 : 0 ≤ exchangeStackedRes e Finset.univ r := by
      rcases r with g | g <;>
        · simp only [exchangeStackedRes_apply, Sum.elim_inl, Sum.elim_inr, coalitionRes_apply]
          exact Finset.sum_nonneg fun i _ ↦ he i g
    exact h1.trans h2
  have hle := (exchangeFeasibleSet_subset_Icc e Finset.univ hmem).2 kg
  simp only [Pi.smul_apply, smul_eq_mul, s, div_mul_cancel₀ _ hy_pos.ne'] at hle
  linarith

/-- Unconditional-in-`WStar` stable-outcome and imputation corollary when endowments and every
agent's utility numerator are nonnegative on `exchangeFeasibleSet e Finset.univ`. -/
theorem exchangeEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg {N m : Type*} [Fintype N]
    [Nonempty N] [DecidableEq N] [Fintype m] [DecidableEq m]
    {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ} {γ : ℝ}
    {WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ}
    (he : ∀ i : N, 0 ≤ e i)
    (hnum : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : N,
      0 ≤ fracNum (agentVec i (c i)) (c₀ i) z)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ)
    (hW : IsMolpDualParetoOpt (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
      exchangePrimalRhs (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar) :
    GameTheory.IsParetoOptimalOn (exchangeGame e c c₀ d d₀ γ Finset.univ)
        (∑ i : N, exchangeEqualDualAlloc N WStar i) ∧
      exchangeEqualDualAlloc N WStar ∈ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) ∧
      exchangeEqualDualAlloc N WStar ∈ imputationSet (exchangeGame e c c₀ d d₀ γ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_pos : 0 < γ := hcard_pos.trans ((le_max_right _ _).trans_lt hγ)
  have hP : (molpPrimalSet (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
      exchangePrimalRhs).Nonempty := by
    refine ⟨Sum.elim 0 exchangePrimalRhs, funext fun r ↦ ?_,
      Sum.rec (fun _ ↦ le_rfl) fun r ↦ ?_⟩
    · simp [molpSlackMatrix_def, Matrix.fromCols_mulVec]
    · rcases r with i | l
      · simp
      · rcases l with g | g <;>
          · simp only [exchangePrimalRhs_apply, Sum.elim_inr, Pi.zero_apply]
            exact le_rfl
  obtain ⟨xStar, hxStar, hEq⟩ := exists_molpPrimalParetoOpt_eq_of_isMolpDualParetoOpt hP hW
  have hmem_img : WStar *ᵥ exchangePrimalRhs ∈
      (γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ := by
    rw [← molpSlack_exchangePrimal_smul_image_eq e c c₀ d d₀ γ Finset.univ]
    exact ⟨xStar, hxStar.1, hEq⟩
  obtain ⟨z, ⟨⟨t, y⟩, hty, rfl⟩, hWz⟩ := hmem_img
  have hNonneg : 0 ≤ WStar *ᵥ exchangePrimalRhs := by
    rw [← hWz]
    refine smul_nonneg hγ_pos.le fun i ↦ ?_
    rcases hty.1.eq_or_lt with rfl | ht_pos
    · have hAy : exchangeStackedMatrix Finset.univ *ᵥ y ≤ 0 := fun r ↦ by
        have hr := hty.2.2.2 r
        simpa only [Pi.sub_apply, zero_smul, sub_zero, Pi.zero_apply] using hr
      have hy0 : y = 0 := eq_zero_of_exchangeStackedMatrix_mulVec_nonpos he hty.2.1 hAy
      simp [hy0]
    · have hz_mem : t⁻¹ • y ∈ exchangeFeasibleSet e Finset.univ := by
        rw [exchangeFeasibleSet_def, mem_prodFeasibleSet_iff]
        refine ⟨fun r ↦ ?_, smul_nonneg (inv_pos.mpr ht_pos).le hty.2.1⟩
        have hr := hty.2.2.2 r
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonpos] at hr
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hm := mul_le_mul_of_nonneg_left hr (inv_pos.mpr ht_pos).le
        rwa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hm
      have hmul := mul_nonneg ht_pos.le (hnum (t⁻¹ • y) hz_mem i)
      simp only [fracNum_apply, dotProduct_smul, smul_eq_mul] at hmul
      have heq : t * (t⁻¹ * (agentVec i (c i) ⬝ᵥ y) + c₀ i) =
          exchangeTransformedObj c c₀ (t, y) i := by
        simp only [exchangeTransformedObj_apply]
        field_simp [ht_pos.ne']
      rwa [heq] at hmul
  exact exchangeEqualDualAlloc_mem_stableOutcomeSet hγ hW hNonneg

/-- Existence of a dual Pareto optimal solution `WStar` whose `exchangeEqualDualAlloc N WStar`
is Pareto optimal and lies in both `stableOutcomeSet` and `imputationSet`. -/
theorem exists_exchangeEqualDualAlloc_mem_stableOutcomeSet {N m : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype m] [DecidableEq m]
    {e c : N → m → ℝ} {c₀ : N → ℝ} {d : N → m → ℝ} {d₀ : N → ℝ} {γ : ℝ}
    (he : ∀ i : N, 0 ≤ e i)
    (hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : N,
      0 < fracDen (agentVec i (d i)) (d₀ i) z)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ) :
    ∃ WStar : Matrix N (N ⊕ (m ⊕ m)) ℝ,
      IsMolpDualParetoOpt (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        exchangePrimalRhs (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar ∧
      GameTheory.IsParetoOptimalOn (exchangeGame e c c₀ d d₀ γ Finset.univ)
        (∑ i : N, exchangeEqualDualAlloc N WStar i) ∧
      exchangeEqualDualAlloc N WStar ∈ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) ∧
      exchangeEqualDualAlloc N WStar ∈ imputationSet (exchangeGame e c c₀ d d₀ γ) := by
  obtain ⟨WStar, hW, hNonneg⟩ := exists_exchange_dualParetoOpt_nonneg (c := c) (c₀ := c₀)
    (d := d) (d₀ := d₀) γ he hden
  obtain ⟨hPO, hSO, hImp⟩ := exchangeEqualDualAlloc_mem_stableOutcomeSet hγ hW hNonneg
  exact ⟨WStar, hW, hPO, hSO, hImp⟩

private lemma mem_molpDualSet_molpSlack_of_pos_weights {r m p : Type*} [Fintype r]
    [DecidableEq m] [Fintype m] [Fintype p] {A : Matrix m p ℝ} {C : Matrix r p ℝ}
    {W : Matrix r m ℝ} {lam : r → ℝ} (hlam : ∀ k, 0 < lam k)
    (hcol : ∀ j : p, (Cᵀ *ᵥ lam) j ≤ (Aᵀ *ᵥ (Wᵀ *ᵥ lam)) j)
    (hslk : ∀ i : m, 0 ≤ (Wᵀ *ᵥ lam) i) :
    W ∈ molpDualSet (molpSlackMatrix A) (molpSlackObj C) := by
  rw [mem_molpDualSet_iff_exists_pos_weights]
  refine ⟨lam, hlam, fun j ↦ ?_⟩
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, molpSlackObj_def, molpSlackMatrix_def]
  rcases j with j | i
  · simpa only [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Sum.elim_inl] using hcol j
  · simpa only [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_zero,
      Matrix.zero_mulVec, Matrix.transpose_one, Matrix.one_mulVec, Sum.elim_inr, Pi.zero_apply]
      using hslk i

/-- Counterexample showing that taking only the first column of the dual Pareto optimal matrix
`WStar` (`u_{ik} = (1 / n) * WStar_{k, 0}`) can evaluate to `0` and fail membership in both
`stableOutcomeSet` and `imputationSet`, even on `Fin 2` agents and `Fin 1` commodity with positive
endowments, positive denominators, positive numerators everywhere, and `γ = 3 > 2`, whereas
`exchangeEqualDualAlloc (Fin 2) WStar` belongs to both. -/
theorem exists_exchange_dualParetoOpt_first_col_not_mem_stableOutcomeSet :
    ∃ (e c : Fin 2 → Fin 1 → ℝ) (c₀ : Fin 2 → ℝ) (d : Fin 2 → Fin 1 → ℝ) (d₀ : Fin 2 → ℝ)
      (γ : ℝ) (WStar : Matrix (Fin 2) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ),
      (∀ i : Fin 2, 0 ≤ e i) ∧
      (∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
        0 < fracDen (agentVec i (d i)) (d₀ i) z) ∧
      (∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
        0 < fracNum (agentVec i (c i)) (c₀ i) z) ∧
      max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ ∧
      IsMolpDualParetoOpt (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        exchangePrimalRhs (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar ∧
      (∀ k : Fin 2, WStar k (.inl 0) = 0) ∧
      (∀ k : Fin 2, 0 < WStar k (.inl 1)) ∧
      (let uLit : Fin 2 → Fin 2 → ℝ :=
        fun _ k ↦ (1 / (Fintype.card (Fin 2) : ℝ)) * WStar k (.inl 0)
       uLit ∉ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) ∧
        uLit ∉ imputationSet (exchangeGame e c c₀ d d₀ γ)) ∧
      exchangeEqualDualAlloc (Fin 2) WStar ∈ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) ∧
      exchangeEqualDualAlloc (Fin 2) WStar ∈ imputationSet (exchangeGame e c c₀ d d₀ γ) := by
  let e : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let c : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let c₀ : Fin 2 → ℝ := fun _ ↦ 1
  let d : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 1
  let d₀ : Fin 2 → ℝ := fun _ ↦ 1
  let γ : ℝ := 3
  let WStar : Matrix (Fin 2) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ := Matrix.of fun k r ↦
    match k, r with
    | 0, .inl 0 => 0 | 0, .inl 1 => 9 | 0, .inr (.inl 0) => 3 | 0, .inr (.inr 0) => 0
    | 1, .inl 0 => 0 | 1, .inl 1 => 3 | 1, .inr (.inl 0) => 0 | 1, .inr (.inr 0) => 0
  have he : ∀ i : Fin 2, 0 ≤ e i := fun _ _ ↦ zero_le_one
  have hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
      0 < fracDen (agentVec i (d i)) (d₀ i) z := by
    intro z hz i
    rw [mem_exchangeFeasibleSet_iff, Pi.le_def] at hz
    rw [fracDen_apply, agentVec_dotProduct]
    fin_cases i
    · simp [d, d₀]
    · have h0 : 0 ≤ z (1, 0) := hz.2.2 (1, 0)
      simp [d, d₀]; linarith
  have hnum : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
      0 < fracNum (agentVec i (c i)) (c₀ i) z := by
    intro z hz i
    rw [mem_exchangeFeasibleSet_iff, Pi.le_def] at hz
    rw [fracNum_apply, agentVec_dotProduct]
    fin_cases i
    · have h0 : 0 ≤ z (0, 0) := hz.2.2 (0, 0)
      simp [c, c₀]; linarith
    · have h0 : 0 ≤ z (1, 0) := hz.2.2 (1, 0)
      simp [c, c₀]; linarith
  have hγ : max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  let y₀ : Fin 2 × Fin 1 → ℝ := fun kg ↦ if kg = (0, 0) then 2 else 0
  let x₀ : (Fin 2 × Fin 1) ⊕ Unit → ℝ := Sum.elim y₀ (fun _ ↦ 1)
  let xStar : ((Fin 2 × Fin 1) ⊕ Unit) ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) → ℝ := Sum.elim x₀ 0
  have hxStar_feas : xStar ∈
      molpPrimalSet (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        exchangePrimalRhs := by
    refine ⟨funext fun r ↦ ?_, fun k ↦ ?_⟩
    · rcases r with i | l
      · fin_cases i <;> simp [molpSlackMatrix_def, Matrix.fromCols_mulVec, xStar, x₀, y₀, d, d₀,
          exchangePrimalBlockMatrix_mulVec_inl, agentVec_dotProduct, exchangePrimalRhs_apply]
      · rcases l with g | g <;> fin_cases g <;>
          simp [molpSlackMatrix_def, Matrix.fromCols_mulVec, xStar, x₀, y₀, e,
            exchangePrimalBlockMatrix_mulVec_inr, exchangeStackedMatrix, exchangeStackedRes,
            exchangeCoalitionMatrix_mulVec, coalitionRes_apply, exchangePrimalRhs_apply]
    · rcases k with (kg | u) | r
      · by_cases hkg : kg = (0, 0) <;> simp [xStar, x₀, y₀, hkg]
      · simp [xStar, x₀]
      · simp [xStar]
  have hW_feas : WStar ∈
      molpDualSet (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) := by
    refine mem_molpDualSet_molpSlack_of_pos_weights (lam := ![1, 1])
      (fun k ↦ by fin_cases k <;> norm_num) (fun j ↦ ?_) (fun r ↦ ?_)
    · rcases j with ⟨k, g⟩ | u
      · fin_cases k <;> fin_cases g
        · simp [exchangePrimalBlockMatrix, exchangePrimalObjMatrix, exchangeStackedMatrix,
            agentVec, c, d, γ, WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        · simp [exchangePrimalBlockMatrix, exchangePrimalObjMatrix, exchangeStackedMatrix,
            agentVec, c, d, γ, WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          norm_num
      · simp [exchangePrimalBlockMatrix, exchangePrimalObjMatrix, exchangeStackedRes,
          coalitionRes_apply, e, c₀, d₀, γ, WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        norm_num
    · rcases r with i | l
      · fin_cases i
        · simp [WStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · simp [WStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      · rcases l with g | g <;> fin_cases g <;>
          simp [WStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hEq : molpPrimalObj (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) xStar =
      molpDualObj exchangePrimalRhs WStar := by
    ext k
    fin_cases k
    · simp [molpSlackObj_def, xStar, x₀, y₀, exchangePrimalObjMatrix, exchangePrimalRhs, WStar,
        agentVec, c, c₀, γ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      norm_num
    · simp [molpSlackObj_def, xStar, x₀, y₀, exchangePrimalObjMatrix, exchangePrimalRhs, WStar,
        agentVec, c, c₀, γ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  obtain ⟨hxStar_PO, hW_PO⟩ := molp_paretoOpt_of_obj_eq hxStar_feas hW_feas hEq
  have hW_obj : WStar *ᵥ exchangePrimalRhs = ![9, 3] := by
    ext k
    fin_cases k <;>
      simp [WStar, exchangePrimalRhs, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hNonneg : 0 ≤ WStar *ᵥ exchangePrimalRhs := by
    rw [hW_obj]; intro k; fin_cases k <;> norm_num
  have himg_PO : GameTheory.IsParetoOptimalOn
      ((γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ) ![9, 3] := by
    have h1 := (isMolpPrimalParetoOpt_iff_isParetoOptimalOn.mp hxStar_PO).2
    rw [molpSlack_exchangePrimal_smul_image_eq, hEq] at h1
    change GameTheory.IsParetoOptimalOn
      ((γ • ·) '' exchangeObjImage e c c₀ d d₀ Finset.univ) (WStar *ᵥ exchangePrimalRhs) at h1
    rwa [hW_obj] at h1
  have huLit_not : let uLit : Fin 2 → Fin 2 → ℝ :=
      fun _ k ↦ (1 / (Fintype.card (Fin 2) : ℝ)) * WStar k (.inl 0)
      uLit ∉ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) ∧
        uLit ∉ imputationSet (exchangeGame e c c₀ d d₀ γ) := by
    intro uLit
    have huLit_zero : uLit = 0 := by ext i k; fin_cases k <;> simp [uLit, WStar]
    have hsum0 : ∑ i : Fin 2, uLit i = 0 := by simp [huLit_zero]
    have h0_mem : (0 : Fin 2 → ℝ) ∈ exchangeGame e c c₀ d d₀ γ Finset.univ := by
      rw [exchangeGame_univ, mem_paretoDownwardNonneg_iff]
      refine ⟨le_rfl, ![9, 3], himg_PO, fun k ↦ by fin_cases k <;> norm_num⟩
    have h0_notPO : ¬ GameTheory.IsParetoOptimalOn (exchangeGame e c c₀ d d₀ γ Finset.univ) 0 := by
      intro hPO0
      have h93_mem : (![9, 3] : Fin 2 → ℝ) ∈ exchangeGame e c c₀ d d₀ γ Finset.univ := by
        rw [exchangeGame_univ, mem_paretoDownwardNonneg_iff]
        exact ⟨fun k ↦ by fin_cases k <;> norm_num, ![9, 3], himg_PO, le_rfl⟩
      have h0 := congrFun (hPO0.eq_of_le h93_mem fun k ↦ by fin_cases k <;> norm_num) 0
      norm_num at h0
    refine ⟨fun hSO ↦ ?_, fun hImp ↦ ?_⟩
    · rw [mem_stableOutcomeSet_iff] at hSO
      exact hSO.2 Finset.univ Finset.univ_nonempty ⟨by rwa [hsum0], by rwa [hsum0]⟩
    · rw [mem_imputationSet_iff] at hImp
      exact h0_notPO (hsum0 ▸ hImp.2.1)
  obtain ⟨_, hSO, hImp⟩ := exchangeEqualDualAlloc_mem_stableOutcomeSet hγ hW_PO hNonneg
  refine ⟨e, c, c₀, d, d₀, γ, WStar, he, hden, hnum, hγ, hW_PO,
    fun k ↦ by fin_cases k <;> simp [WStar], fun k ↦ by fin_cases k <;> simp [WStar],
    huLit_not, hSO, hImp⟩

end ExchangeDualAndStableOutcome

/-! ### 4. Joint two-agent, two-commodity exchange economy benchmark -/

section JointExchangeBenchmark

/-- Joint benchmark on `N = Fin 2` agents and `m = Fin 2` commodities with pairwise distinct
positive endowments, distinct fractional linear utility functions, nontrivial coalitional matrix
action, game balancedness, dual Pareto optimality, and stable-outcome / imputation membership. -/
theorem exists_joint_exchange_benchmark_fin2 :
    ∃ (e c : Fin 2 → Fin 2 → ℝ) (c₀ : Fin 2 → ℝ) (d : Fin 2 → Fin 2 → ℝ) (d₀ : Fin 2 → ℝ)
      (γ : ℝ) (x : Fin 2 → Fin 2 → ℝ) (WStar : Matrix (Fin 2) (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℝ),
      e 0 ≠ e 1 ∧ (∀ i : Fin 2, 0 < e i) ∧ c 0 ≠ c 1 ∧ d ≠ 0 ∧
      IsFeasibleExchangeAlloc e x ∧
      (∀ S : Finset (Fin 2), ∀ g : Fin 2,
        (exchangeCoalitionMatrix S *ᵥ Function.uncurry x) g = ∑ k ∈ S, x k g) ∧
      (∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
        0 < fracDen (agentVec i (d i)) (d₀ i) z) ∧
      (∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
        0 ≤ fracNum (agentVec i (c i)) (c₀ i) z) ∧
      max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ ∧
      IsBalancedSetGame (exchangeGame e c c₀ d d₀ γ) ∧
      IsMolpDualParetoOpt (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        exchangePrimalRhs (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) WStar ∧
      GameTheory.IsParetoOptimalOn (exchangeGame e c c₀ d d₀ γ Finset.univ)
        (∑ i : Fin 2, exchangeEqualDualAlloc (Fin 2) WStar i) ∧
      exchangeEqualDualAlloc (Fin 2) WStar ∈ stableOutcomeSet (exchangeGame e c c₀ d d₀ γ) ∧
      exchangeEqualDualAlloc (Fin 2) WStar ∈ imputationSet (exchangeGame e c c₀ d d₀ γ) := by
  let e : Fin 2 → Fin 2 → ℝ := ![ ![2, 1], ![1, 3] ]
  let c : Fin 2 → Fin 2 → ℝ := ![ ![2, 1], ![1, 2] ]
  let c₀ : Fin 2 → ℝ := fun _ ↦ 1
  let d : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let d₀ : Fin 2 → ℝ := fun _ ↦ 1
  let γ : ℝ := 3
  let x : Fin 2 → Fin 2 → ℝ := ![ ![2, 2], ![1, 2] ]
  let WStar : Matrix (Fin 2) (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℝ := Matrix.of fun k r ↦
    match k, r with
    | 0, .inl 0 => 9 / 4 | 0, .inl 1 => 3 | 0, .inr (.inl 0) => 3 / 2
    | 1, .inl 0 => 9 / 4 | 1, .inl 1 => 3 | _, _ => 0
  have he_ne : e 0 ≠ e 1 := fun h ↦ by have h0 := congrFun h 0; simp [e] at h0
  have he_pos : ∀ i : Fin 2, 0 < e i := fun i ↦ by
    refine ⟨fun g ↦ by fin_cases i <;> fin_cases g <;> norm_num [e], ?_⟩
    intro h; have h0 := h 0; fin_cases i <;> simp [e] at h0 <;> norm_num at h0
  have he : ∀ i : Fin 2, 0 ≤ e i := fun i ↦ (he_pos i).le
  have hc_ne : c 0 ≠ c 1 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hd_ne : d ≠ 0 := fun h ↦ by have h0 := congrFun₂ h 0 0; simp [d] at h0
  have hx_feas : IsFeasibleExchangeAlloc e x := by
    rw [isFeasibleExchangeAlloc_iff]
    refine ⟨fun i g ↦ by fin_cases i <;> fin_cases g <;> norm_num [x], fun g ↦ ?_⟩
    fin_cases g
    · simp [x, e, Fin.sum_univ_two]
    · simp [x, e, Fin.sum_univ_two]; norm_num
  have hden : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
      0 < fracDen (agentVec i (d i)) (d₀ i) z := by
    intro z hz i
    rw [mem_exchangeFeasibleSet_iff, Pi.le_def] at hz
    rw [fracDen_apply, agentVec_dotProduct]
    fin_cases i
    · have h0 : 0 ≤ z (0, 0) := hz.2.2 (0, 0)
      have h1 : 0 ≤ z (0, 1) := hz.2.2 (0, 1)
      simp [d, d₀, Fin.sum_univ_two]; linarith
    · have h0 : 0 ≤ z (1, 0) := hz.2.2 (1, 0)
      have h1 : 0 ≤ z (1, 1) := hz.2.2 (1, 1)
      simp [d, d₀, Fin.sum_univ_two]; linarith
  have hnum : ∀ z ∈ exchangeFeasibleSet e Finset.univ, ∀ i : Fin 2,
      0 ≤ fracNum (agentVec i (c i)) (c₀ i) z := by
    intro z hz i
    rw [mem_exchangeFeasibleSet_iff, Pi.le_def] at hz
    rw [fracNum_apply, agentVec_dotProduct]
    fin_cases i
    · have h0 : 0 ≤ z (0, 0) := hz.2.2 (0, 0)
      have h1 : 0 ≤ z (0, 1) := hz.2.2 (0, 1)
      simp [c, c₀, Fin.sum_univ_two]; linarith
    · have h0 : 0 ≤ z (1, 0) := hz.2.2 (1, 0)
      have h1 : 0 ≤ z (1, 1) := hz.2.2 (1, 1)
      simp [c, c₀, Fin.sum_univ_two]; linarith
  have hγ : max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  let y₀ : Fin 2 × Fin 2 → ℝ := fun kg ↦
    match kg with | (0, 0) => 3 / 4 | (1, 1) => 3 / 4 | _ => 0
  let s₀ : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) → ℝ := fun r ↦
    match r with | .inr (.inl 1) => 1 / 4 | .inr (.inr 1) => 1 / 4 | _ => 0
  let xStar : ((Fin 2 × Fin 2) ⊕ Unit) ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) → ℝ :=
    Sum.elim (Sum.elim y₀ (fun _ ↦ 1 / 4)) s₀
  have hxStar_feas : xStar ∈
      molpPrimalSet (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        exchangePrimalRhs := by
    refine ⟨funext fun r ↦ ?_, fun k ↦ ?_⟩
    · rcases r with i | l
      · fin_cases i <;>
          · simp [molpSlackMatrix_def, Matrix.fromCols_mulVec, xStar, y₀, s₀, d, d₀,
              exchangePrimalBlockMatrix_mulVec_inl, agentVec_dotProduct, exchangePrimalRhs_apply,
              Fin.sum_univ_two]
            norm_num
      · rcases l with g | g <;> fin_cases g <;>
          · simp [molpSlackMatrix_def, Matrix.fromCols_mulVec, xStar, y₀, s₀, e,
              exchangePrimalBlockMatrix_mulVec_inr, exchangeStackedMatrix, exchangeStackedRes,
              exchangeCoalitionMatrix_mulVec, coalitionRes_apply, exchangePrimalRhs_apply,
              Fin.sum_univ_two]
            norm_num
    · rcases k with (⟨k, g⟩ | u) | (i | g | g)
      · fin_cases k <;> fin_cases g <;> norm_num [xStar, y₀]
      · norm_num [xStar]
      · fin_cases i <;> norm_num [xStar, s₀]
      · fin_cases g <;> norm_num [xStar, s₀]
      · fin_cases g <;> norm_num [xStar, s₀]
  have hW_feas : WStar ∈
      molpDualSet (molpSlackMatrix (exchangePrimalBlockMatrix e d d₀ Finset.univ))
        (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) := by
    refine mem_molpDualSet_molpSlack_of_pos_weights (lam := ![1, 1])
      (fun k ↦ by fin_cases k <;> norm_num) (fun j ↦ ?_) (fun r ↦ ?_)
    · rcases j with ⟨k, g⟩ | u
      · fin_cases k <;> fin_cases g <;>
          · simp [exchangePrimalBlockMatrix, exchangePrimalObjMatrix, exchangeStackedMatrix,
              agentVec, c, d, γ, WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
            norm_num
      · simp [exchangePrimalBlockMatrix, exchangePrimalObjMatrix, exchangeStackedRes,
          coalitionRes_apply, e, c₀, d₀, γ, WStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        norm_num
    · rcases r with i | l
      · fin_cases i
        · simp [WStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
        · simp [WStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · rcases l with g | g
        · fin_cases g
          · simp [WStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
          · simp [WStar, Matrix.mulVec, dotProduct]
        · fin_cases g <;> simp [WStar, Matrix.mulVec, dotProduct]
  have hEq : molpPrimalObj (molpSlackObj (γ • exchangePrimalObjMatrix c c₀)) xStar =
      molpDualObj exchangePrimalRhs WStar := by
    ext k
    fin_cases k <;>
      · simp [molpSlackObj_def, xStar, y₀, s₀, exchangePrimalObjMatrix, exchangePrimalRhs, WStar,
          agentVec, c, c₀, γ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_prod_type]
        norm_num
  obtain ⟨_, hW_PO⟩ := molp_paretoOpt_of_obj_eq hxStar_feas hW_feas hEq
  obtain ⟨hPO, hSO, hImp⟩ :=
    exchangeEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg he hnum hγ hW_PO
  exact ⟨e, c, c₀, d, d₀, γ, x, WStar, he_ne, he_pos, hc_ne, hd_ne, hx_feas,
    fun S g ↦ exchangeCoalitionMatrix_mulVec_uncurry S x g, hden, hnum, hγ,
    exchangeGame_isBalancedSetGame he hden hγ, hW_PO, hPO, hSO, hImp⟩

end JointExchangeBenchmark

end Papers.arxiv_1303_7041
