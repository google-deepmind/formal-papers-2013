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

public import PaperLib.Optimization.GameTheory.Bargaining
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiobjective Linear Programming Duality and Chakraborty–Gupta Geometry

This module formalizes Isermann's multiobjective linear programming (MOLP) duality theory for
Monica Patriche, *"The core of the games with fractional linear utility functions"*
(`arXiv:1303.7041v1`, CC BY 3.0), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with the `b ≠ 0` counterexample and repaired primal-to-dual
characterization, the slack-variable conversion from inequality-form MOLP to standard form, and
the Chakraborty–Gupta fractional-to-linear transformation geometry:

1. **Standard-form MOLP primal and Isermann dual**: `molpPrimalSet`, `molpPrimalObj`,
   `IsMolpPrimalParetoOpt`, `molpDualSet`, `molpDualObj`, `IsMolpDualParetoOpt`, and their
   bridges to `LinearProgramming.IsPrimalFeasible`, `GameTheory.IsParetoOptimalOn`, and
   `Multiobjective.IsEfficient`.
2. **Isermann duality theorems**: weak duality (`molp_weak_duality`), primal/dual Pareto optimality
   from objective equality (`molp_paretoOpt_of_obj_eq`), positive-weight scalarization and dual
   feasibility characterizations (`mem_molpDualSet_iff_exists_pos_weights`,
   `isMolpPrimalParetoOpt_iff_exists_pos_weights`), the rank-2 matrix construction
   (`exists_matrix_mulVec_and_transpose_mulVec`), the dual converse
   (`exists_molpPrimalParetoOpt_eq_of_isMolpDualParetoOpt`), unconditional strong duality
   equivalence (`molp_strong_duality_equiv`), and primal characterization for `b ≠ 0`
   (`isMolpPrimalParetoOpt_iff_exists_dual_eq`).
3. **Zero-RHS counterexample (`b = 0`)**: `exists_zero_rhs_primalParetoOpt_no_dual_eq`, showing
   that `b ≠ 0` is necessary for arbitrary primal Pareto optimal solutions to admit an equal-value
   dual solution.
4. **Inequality-form slack bridge and Chakraborty–Gupta transformation**: `molpSlackMatrix`,
   `molpSlackObj`, `image_molpSlack_eq`, `molpDualObj_mem_paretoOptimalOn_of_slack_dualParetoOpt`,
   `multiQuotSet`, `multiTransformedLPSet`, `multiTransformedObj`, convexity and compactness of
   `multiTransformedLPSet` (`convex_multiTransformedLPSet`,
   `isCompact_multiTransformedLPSet_of_isBounded`), Pareto external stability on compact sets
   (`exists_isParetoOptimalOn_ge_of_isCompact`), and a concrete `Fin 2` benchmark.

## Main declarations

- `Papers.«arxiv-1303.7041».molpPrimalSet`, `Papers.«arxiv-1303.7041».molpPrimalObj`,
  `Papers.«arxiv-1303.7041».IsMolpPrimalParetoOpt`, `Papers.«arxiv-1303.7041».molpDualSet`,
  `Papers.«arxiv-1303.7041».molpDualObj`, `Papers.«arxiv-1303.7041».IsMolpDualParetoOpt`.
- `Papers.«arxiv-1303.7041».molp_weak_duality`,
  `Papers.«arxiv-1303.7041».molp_paretoOpt_of_obj_eq`,
  `Papers.«arxiv-1303.7041».mem_molpDualSet_iff_exists_pos_weights`,
  `Papers.«arxiv-1303.7041».isMolpPrimalParetoOpt_iff_exists_pos_weights`,
  `Papers.«arxiv-1303.7041».exists_matrix_mulVec_and_transpose_mulVec`,
  `Papers.«arxiv-1303.7041».exists_molpPrimalParetoOpt_eq_of_isMolpDualParetoOpt`,
  `Papers.«arxiv-1303.7041».molp_strong_duality_equiv`,
  `Papers.«arxiv-1303.7041».isMolpPrimalParetoOpt_iff_exists_dual_eq`,
  `Papers.«arxiv-1303.7041».exists_zero_rhs_primalParetoOpt_no_dual_eq`.
- `Papers.«arxiv-1303.7041».molpSlackMatrix`, `Papers.«arxiv-1303.7041».molpSlackObj`,
  `Papers.«arxiv-1303.7041».image_molpSlack_eq`,
  `Papers.«arxiv-1303.7041».molpDualObj_mem_paretoOptimalOn_of_slack_dualParetoOpt`,
  `Papers.«arxiv-1303.7041».multiQuotSet`, `Papers.«arxiv-1303.7041».multiTransformedLPSet`,
  `Papers.«arxiv-1303.7041».multiTransformedObj`,
  `Papers.«arxiv-1303.7041».convex_multiTransformedLPSet`,
  `Papers.«arxiv-1303.7041».isCompact_multiTransformedLPSet_of_isBounded`,
  `Papers.«arxiv-1303.7041».exists_isParetoOptimalOn_ge_of_isCompact`.

## Source correspondence (`main.tex`, `arXiv:1303.7041v1`)

- Section 3.1 (lines 542–575): `multiQuotSet`, `multiTransformedLPSet`, `multiTransformedObj`,
  `convex_multiTransformedLPSet`, `isCompact_multiTransformedLPSet_of_isBounded`.
- Section 3.2 (lines 680–731): `molpPrimalSet`, `molpDualSet`, `molp_weak_duality`,
  `molp_paretoOpt_of_obj_eq`, `molp_strong_duality_equiv`,
  `isMolpPrimalParetoOpt_iff_exists_dual_eq`.

## Formalization notes

- **Nonzero right-hand side in primal-to-dual characterization** (Section 3.2, lines 725–730):
  for `b = 0`, `molpDualObj 0 W = 0` for all `W`, whereas `molpPrimalSet A 0` can admit Pareto
  optimal rays with `C *ᵥ xStar ≠ 0` (`exists_zero_rhs_primalParetoOpt_no_dual_eq`); adding `b ≠ 0`
  yields the sharp equivalence (`isMolpPrimalParetoOpt_iff_exists_dual_eq`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_1303_7041

/-! ### 1. Standard-form MOLP primal and Isermann dual -/

section MolpDefs

/-- Primal feasible set `T_p = {x : A *ᵥ x = b ∧ 0 ≤ x}` of the standard-form MOLP. -/
def molpPrimalSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) : Set (p → ℝ) :=
  {x | A *ᵥ x = b ∧ 0 ≤ x}

/-- Definitional equality for `molpPrimalSet`. -/
theorem molpPrimalSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) :
    molpPrimalSet A b = {x | A *ᵥ x = b ∧ 0 ≤ x} := rfl

/-- Membership characterization for `molpPrimalSet`. -/
@[simp, grind =]
theorem mem_molpPrimalSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {x : p → ℝ} : x ∈ molpPrimalSet A b ↔ A *ᵥ x = b ∧ 0 ≤ x := Iff.rfl

/-- Bridge equating `molpPrimalSet` membership with `LinearProgramming.IsPrimalFeasible`. -/
theorem mem_molpPrimalSet_iff_isPrimalFeasible {m p : Type*} [Fintype p] {A : Matrix m p ℝ}
    {b : m → ℝ} {x : p → ℝ} :
    x ∈ molpPrimalSet A b ↔ LinearProgramming.IsPrimalFeasible A b x := by
  simp only [mem_molpPrimalSet_iff, LinearProgramming.isPrimalFeasible_iff, Pi.le_def,
    Pi.zero_apply]

/-- Primal objective map `z(x) = C *ᵥ x` of the standard-form MOLP. -/
def molpPrimalObj {r p : Type*} [Fintype p] (C : Matrix r p ℝ) (x : p → ℝ) : r → ℝ := C *ᵥ x

/-- Definitional equality for `molpPrimalObj`. -/
theorem molpPrimalObj_def {r p : Type*} [Fintype p] (C : Matrix r p ℝ) (x : p → ℝ) :
    molpPrimalObj C x = C *ᵥ x := rfl

/-- Evaluation formula for `molpPrimalObj`. -/
@[simp, grind =]
theorem molpPrimalObj_apply {r p : Type*} [Fintype p] (C : Matrix r p ℝ) (x : p → ℝ) (k : r) :
    molpPrimalObj C x k = (C *ᵥ x) k := rfl

/-- Primal Pareto optimality: `xStar` is primal feasible and no feasible `x` dominates
`molpPrimalObj C xStar` in the semi-positive order (`molpPrimalObj C xStar < molpPrimalObj C x`).
-/
def IsMolpPrimalParetoOpt {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (C : Matrix r p ℝ) (xStar : p → ℝ) : Prop :=
  xStar ∈ molpPrimalSet A b ∧ ¬ ∃ x ∈ molpPrimalSet A b, molpPrimalObj C xStar < molpPrimalObj C x

/-- Definitional equality for `IsMolpPrimalParetoOpt`. -/
theorem isMolpPrimalParetoOpt_def {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (C : Matrix r p ℝ) (xStar : p → ℝ) :
    IsMolpPrimalParetoOpt A b C xStar =
      (xStar ∈ molpPrimalSet A b ∧
        ¬ ∃ x ∈ molpPrimalSet A b, molpPrimalObj C xStar < molpPrimalObj C x) := rfl

/-- Characterization of `IsMolpPrimalParetoOpt`. -/
@[simp, grind =]
theorem isMolpPrimalParetoOpt_iff {r m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {C : Matrix r p ℝ} {xStar : p → ℝ} :
    IsMolpPrimalParetoOpt A b C xStar ↔
      xStar ∈ molpPrimalSet A b ∧
        ¬ ∃ x ∈ molpPrimalSet A b, molpPrimalObj C xStar < molpPrimalObj C x := Iff.rfl

/-- Bridge equating `IsMolpPrimalParetoOpt` with `GameTheory.IsParetoOptimalOn` on the primal
objective image. -/
theorem isMolpPrimalParetoOpt_iff_isParetoOptimalOn {r m p : Type*} [Fintype p]
    {A : Matrix m p ℝ} {b : m → ℝ} {C : Matrix r p ℝ} {xStar : p → ℝ} :
    IsMolpPrimalParetoOpt A b C xStar ↔
      xStar ∈ molpPrimalSet A b ∧
        GameTheory.IsParetoOptimalOn (molpPrimalObj C '' molpPrimalSet A b)
          (molpPrimalObj C xStar) := by
  rw [isMolpPrimalParetoOpt_iff, GameTheory.isParetoOptimalOn_iff]
  refine and_congr_right fun hxStar ↦ ⟨fun hndom ↦ ⟨⟨xStar, hxStar, rfl⟩, ?_⟩, fun hpo ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hle
    by_contra hne
    exact hndom ⟨x, hx, lt_of_le_of_ne hle (Ne.symm hne)⟩
  · rintro ⟨x, hx, hlt⟩
    exact hlt.ne' (hpo.2 (molpPrimalObj C x) ⟨x, hx, rfl⟩ hlt.le)

/-- Isermann dual feasible set `T_d = {W | ¬ ∃ u ≥ 0, (W * A) *ᵥ u < C *ᵥ u}`. -/
def molpDualSet {r m p : Type*} [Fintype m] [Fintype p] (A : Matrix m p ℝ) (C : Matrix r p ℝ) :
    Set (Matrix r m ℝ) :=
  {W | ¬ ∃ u : p → ℝ, 0 ≤ u ∧ (W * A) *ᵥ u < C *ᵥ u}

/-- Definitional equality for `molpDualSet`. -/
theorem molpDualSet_def {r m p : Type*} [Fintype m] [Fintype p] (A : Matrix m p ℝ)
    (C : Matrix r p ℝ) :
    molpDualSet A C = {W | ¬ ∃ u : p → ℝ, 0 ≤ u ∧ (W * A) *ᵥ u < C *ᵥ u} := rfl

/-- Membership characterization for `molpDualSet`. -/
@[simp, grind =]
theorem mem_molpDualSet_iff {r m p : Type*} [Fintype m] [Fintype p] {A : Matrix m p ℝ}
    {C : Matrix r p ℝ} {W : Matrix r m ℝ} :
    W ∈ molpDualSet A C ↔ ¬ ∃ u : p → ℝ, 0 ≤ u ∧ (W * A) *ᵥ u < C *ᵥ u := Iff.rfl

/-- Dual objective map `g(W) = W *ᵥ b` of the Isermann MOLP dual. -/
def molpDualObj {r m : Type*} [Fintype m] (b : m → ℝ) (W : Matrix r m ℝ) : r → ℝ := W *ᵥ b

/-- Definitional equality for `molpDualObj`. -/
theorem molpDualObj_def {r m : Type*} [Fintype m] (b : m → ℝ) (W : Matrix r m ℝ) :
    molpDualObj b W = W *ᵥ b := rfl

/-- Evaluation formula for `molpDualObj`. -/
@[simp, grind =]
theorem molpDualObj_apply {r m : Type*} [Fintype m] (b : m → ℝ) (W : Matrix r m ℝ) (k : r) :
    molpDualObj b W k = (W *ᵥ b) k := rfl

/-- Dual Pareto optimality: `WStar` is Pareto efficient on `molpDualSet A C` for minimizing
`molpDualObj b`. -/
def IsMolpDualParetoOpt {r m p : Type*} [Fintype m] [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (C : Matrix r p ℝ) (WStar : Matrix r m ℝ) : Prop :=
  Multiobjective.IsEfficient (molpDualSet A C) (molpDualObj b) WStar

/-- Definitional equality for `IsMolpDualParetoOpt`. -/
theorem isMolpDualParetoOpt_def {r m p : Type*} [Fintype m] [Fintype p] (A : Matrix m p ℝ)
    (b : m → ℝ) (C : Matrix r p ℝ) (WStar : Matrix r m ℝ) :
    IsMolpDualParetoOpt A b C WStar =
      Multiobjective.IsEfficient (molpDualSet A C) (molpDualObj b) WStar := rfl

/-- Characterization of `IsMolpDualParetoOpt`. -/
@[simp, grind =]
theorem isMolpDualParetoOpt_iff {r m p : Type*} [Fintype m] [Fintype p] {A : Matrix m p ℝ}
    {b : m → ℝ} {C : Matrix r p ℝ} {WStar : Matrix r m ℝ} :
    IsMolpDualParetoOpt A b C WStar ↔
      WStar ∈ molpDualSet A C ∧ ∀ W ∈ molpDualSet A C, ¬ molpDualObj b W < molpDualObj b WStar :=
  Multiobjective.isEfficient_iff

end MolpDefs

/-! ### 2. Isermann weak duality, objective-equality sufficiency, and positive weights -/

section MolpWeakAndWeights

/-- **Isermann weak duality**: for primal feasible `x` and dual feasible `W`, it is never the case
that `molpDualObj b W < molpPrimalObj C x`. -/
theorem molp_weak_duality {r m p : Type*} [Fintype m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {C : Matrix r p ℝ} {x : p → ℝ} {W : Matrix r m ℝ} (hx : x ∈ molpPrimalSet A b)
    (hW : W ∈ molpDualSet A C) : ¬ molpDualObj b W < molpPrimalObj C x := by
  intro hlt
  rw [mem_molpDualSet_iff] at hW
  refine hW ⟨x, hx.2, ?_⟩
  rw [← Matrix.mulVec_mulVec, hx.1]
  exact hlt

/-- **Objective-equality optimality**: if primal feasible `xStar` and dual feasible `WStar` satisfy
`molpPrimalObj C xStar = molpDualObj b WStar`, then both are Pareto optimal. -/
theorem molp_paretoOpt_of_obj_eq {r m p : Type*} [Fintype m] [Fintype p] {A : Matrix m p ℝ}
    {b : m → ℝ} {C : Matrix r p ℝ} {xStar : p → ℝ} {WStar : Matrix r m ℝ}
    (hxStar : xStar ∈ molpPrimalSet A b) (hWStar : WStar ∈ molpDualSet A C)
    (heq : molpPrimalObj C xStar = molpDualObj b WStar) :
    IsMolpPrimalParetoOpt A b C xStar ∧ IsMolpDualParetoOpt A b C WStar := by
  refine ⟨⟨hxStar, ?_⟩, hWStar, ?_⟩
  · rintro ⟨x, hx, hlt⟩
    exact molp_weak_duality hx hWStar (heq ▸ hlt)
  · intro W hW hlt
    exact molp_weak_duality hxStar hW (heq.symm ▸ hlt)

/-- Positive-weight characterization of Isermann dual feasibility: `W ∈ molpDualSet A C` iff there
exists a strictly positive weight vector `lam` with `Cᵀ *ᵥ lam ≤ (W * A)ᵀ *ᵥ lam`. -/
theorem mem_molpDualSet_iff_exists_pos_weights {r m p : Type*} [Fintype r] [Fintype m]
    [Fintype p] {A : Matrix m p ℝ} {C : Matrix r p ℝ} {W : Matrix r m ℝ} :
    W ∈ molpDualSet A C ↔
      ∃ lam : r → ℝ, (∀ k, 0 < lam k) ∧ ∀ j : p, (Cᵀ *ᵥ lam) j ≤ ((W * A)ᵀ *ᵥ lam) j := by
  classical
  constructor
  · intro hW
    let D : Matrix r p ℝ := W * A - C
    let M : Matrix r (p ⊕ r) ℝ := Matrix.fromCols D 1
    have hMfeas : ∃ z : p ⊕ r → ℝ, LinearProgramming.IsPrimalFeasible M 0 z :=
      ⟨0, by simp [LinearProgramming.isPrimalFeasible_iff]⟩
    have hdual_k : ∀ k : r, ∃ μ : r → ℝ, (∀ i, 0 ≤ μ i) ∧
        ∀ j : p, 0 ≤ (Dᵀ *ᵥ (Pi.single k 1 + μ)) j := by
      intro k
      let cost : p ⊕ r → ℝ := Sum.elim (fun j ↦ D k j) 0
      have hbound : ∀ z : p ⊕ r → ℝ,
          LinearProgramming.IsPrimalFeasible M 0 z → 0 ≤ cost ⬝ᵥ z := by
        intro z hz
        let u : p → ℝ := z ∘ Sum.inl
        have hDu_le : (D *ᵥ u) ≤ 0 := by
          intro i
          have hi := congrFun hz.mulVec_eq i
          simp only [M, Matrix.fromCols_mulVec, Matrix.one_mulVec, Pi.add_apply,
            Pi.zero_apply] at hi
          have hsi : 0 ≤ (z ∘ Sum.inr) i := hz.nonneg (.inr i)
          change (D *ᵥ u) i + (z ∘ Sum.inr) i = 0 at hi
          change (D *ᵥ u) i ≤ 0
          linarith
        have hWAu : (W * A) *ᵥ u ≤ C *ᵥ u := fun i ↦ by
          have := hDu_le i
          simp only [D, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_nonpos] at this
          exact this
        have hnot : ¬ (W * A) *ᵥ u < C *ᵥ u :=
          fun hlt ↦ hW ⟨u, fun j ↦ hz.nonneg (.inl j), hlt⟩
        have heq : (W * A) *ᵥ u = C *ᵥ u := by
          by_contra hne
          exact hnot (lt_of_le_of_ne hWAu hne)
        have hDk : (D *ᵥ u) k = 0 := by
          simp only [D, Matrix.sub_mulVec, Pi.sub_apply, heq, sub_self]
        have hcz : cost ⬝ᵥ z = (D *ᵥ u) k := by
          simp [cost, u, dotProduct, Fintype.sum_sum_type, Matrix.mulVec]
        rw [hcz, hDk]
      obtain ⟨ν, hν, _⟩ :=
        LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hMfeas hbound
      let μ : r → ℝ := -ν
      refine ⟨μ, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := hν.le (.inr i)
        simp only [M, cost, Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_one,
          Matrix.one_mulVec, Sum.elim_inr, Pi.zero_apply] at hi
        exact neg_nonneg.mpr hi
      · have hj := hν.le (.inl j)
        simp only [M, cost, Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Sum.elim_inl] at hj
        have hadd : (Dᵀ *ᵥ (Pi.single k 1 + μ)) j = D k j - (Dᵀ *ᵥ ν) j := by
          rw [Matrix.mulVec_add, Pi.add_apply]
          have h1 : (Dᵀ *ᵥ Pi.single k (1 : ℝ)) j = D k j := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          have h2 : (Dᵀ *ᵥ μ) j = -(Dᵀ *ᵥ ν) j := by simp [μ, Matrix.mulVec_neg]
          linarith
        linarith
    choose μ hμ_nonneg hμ_ge using hdual_k
    let lam : r → ℝ := ∑ k : r, (Pi.single k (1 : ℝ) + μ k)
    refine ⟨lam, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hsum : lam i = 1 + ∑ k : r, μ k i := by
        simp only [lam, Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib]
        congr 1
        simp
      have hμs : 0 ≤ ∑ k : r, μ k i := Finset.sum_nonneg fun k _ ↦ hμ_nonneg k i
      linarith
    · have hDlam : 0 ≤ (Dᵀ *ᵥ lam) j := by
        simp only [lam, Matrix.mulVec_sum, Finset.sum_apply]
        exact Finset.sum_nonneg fun k _ ↦ hμ_ge k j
      have hsub : (Dᵀ *ᵥ lam) j = ((W * A)ᵀ *ᵥ lam) j - (Cᵀ *ᵥ lam) j := by
        simp [D, Matrix.transpose_sub, Matrix.sub_mulVec]
      linarith
  · rintro ⟨lam, hlam_pos, hle⟩ ⟨u, hu0, hlt⟩
    have hdot_lt : lam ⬝ᵥ ((W * A) *ᵥ u) < lam ⬝ᵥ (C *ᵥ u) := by
      obtain ⟨hle_u, k₀, hlt_k₀⟩ := Pi.lt_def.mp hlt
      exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hle_u k) (hlam_pos k).le)
        ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hlt_k₀ (hlam_pos k₀)⟩
    have hdot_le : lam ⬝ᵥ (C *ᵥ u) ≤ lam ⬝ᵥ ((W * A) *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle j) (hu0 j)
    exact not_lt_of_ge hdot_le hdot_lt

end MolpWeakAndWeights

section MolpStrongAndConverse

private lemma exists_pos_weights_and_dual_multiplier_of_isMolpPrimalParetoOpt
    {r m p : Type*} [Fintype r] [Fintype m] [Fintype p]
    {A : Matrix m p ℝ} {b : m → ℝ} {C : Matrix r p ℝ} {xStar : p → ℝ}
    (hxStar : IsMolpPrimalParetoOpt A b C xStar) :
    ∃ (lam : r → ℝ) (y : m → ℝ), (∀ k, 0 < lam k) ∧
      (∀ j : p, (Cᵀ *ᵥ lam) j ≤ (Aᵀ *ᵥ y) j) ∧
      y ⬝ᵥ b = lam ⬝ᵥ (C *ᵥ xStar) := by
  classical
  let M : Matrix (r ⊕ m) (p ⊕ r) ℝ := Matrix.fromBlocks C (-1) A 0
  let rhs : r ⊕ m → ℝ := Sum.elim (C *ᵥ xStar) b
  let z₀ : p ⊕ r → ℝ := Sum.elim xStar 0
  have hz₀_feas : LinearProgramming.IsPrimalFeasible M rhs z₀ := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨?_, Sum.rec hxStar.1.2 fun _ ↦ le_rfl⟩
    simp [M, rhs, z₀, Matrix.fromBlocks_mulVec, hxStar.1.1]
  have hdual_k : ∀ k : r, ∃ (y : m → ℝ) (μ : r → ℝ), (∀ i, 0 ≤ μ i) ∧
      (∀ j : p, (Cᵀ *ᵥ (Pi.single k 1 + μ)) j ≤ (Aᵀ *ᵥ y) j) ∧
      b ⬝ᵥ y = (C *ᵥ xStar) ⬝ᵥ (Pi.single k 1 + μ) := by
    intro k
    let cost : p ⊕ r → ℝ := Sum.elim (fun j ↦ -C k j) 0
    have hz₀_opt : LinearProgramming.IsPrimalOptimal M rhs cost z₀ := by
      refine ⟨hz₀_feas, fun z hz ↦ ?_⟩
      let x : p → ℝ := z ∘ Sum.inl
      let s : r → ℝ := z ∘ Sum.inr
      have hmul := hz.mulVec_eq
      simp only [M, rhs, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.zero_mulVec, add_zero] at hmul
      have hx_feas : x ∈ molpPrimalSet A b := by
        refine ⟨?_, fun j ↦ hz.nonneg (.inl j)⟩
        simpa [x] using congrArg (fun f ↦ f ∘ Sum.inr) hmul
      have hCx_ge : C *ᵥ xStar ≤ C *ᵥ x := fun i ↦ by
        have hi := congrFun hmul (.inl i)
        simp only [Function.comp_apply, Sum.elim_inl, Pi.add_apply, Pi.neg_apply] at hi
        have hsi : 0 ≤ s i := hz.nonneg (.inr i)
        change (C *ᵥ x) i + -s i = (C *ᵥ xStar) i at hi
        linarith
      have hnot : ¬ molpPrimalObj C xStar < molpPrimalObj C x :=
        fun hlt ↦ hxStar.2 ⟨x, hx_feas, hlt⟩
      have hCx_eq : C *ᵥ xStar = C *ᵥ x := by
        by_contra hne
        exact hnot (lt_of_le_of_ne hCx_ge hne)
      have hCk : (C *ᵥ xStar) k = (C *ᵥ x) k := congrFun hCx_eq k
      have hcost_z₀ : cost ⬝ᵥ z₀ = -(C *ᵥ xStar) k := by
        simp [cost, z₀, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Finset.sum_neg_distrib]
      have hcost_z : cost ⬝ᵥ z = -(C *ᵥ x) k := by
        simp [cost, x, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Finset.sum_neg_distrib]
      rw [hcost_z₀, hcost_z, hCk]
    obtain ⟨v, hv_feas, hv_eq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hz₀_opt
    let y : m → ℝ := -(v ∘ Sum.inr)
    let μ : r → ℝ := v ∘ Sum.inl
    have hM_mul := hv_feas.le
    simp only [M, cost, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec,
      Matrix.transpose_neg, Matrix.transpose_one, Matrix.transpose_zero, Matrix.neg_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hM_mul
    refine ⟨y, μ, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · have hi := hM_mul (.inr i)
      simp only [Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, neg_nonpos] at hi
      exact hi
    · have hj := hM_mul (.inl j)
      simp only [Sum.elim_inl, Pi.add_apply] at hj
      have hCadd : (Cᵀ *ᵥ (Pi.single k 1 + μ)) j = C k j + (Cᵀ *ᵥ μ) j := by
        rw [Matrix.mulVec_add, Pi.add_apply]
        have h1 : (Cᵀ *ᵥ Pi.single k (1 : ℝ)) j = C k j := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        linarith
      have hAy : (Aᵀ *ᵥ y) j = -(Aᵀ *ᵥ (v ∘ Sum.inr)) j := by
        simp [y, Matrix.mulVec_neg]
      have hCμ : (Cᵀ *ᵥ μ) j = (Cᵀ *ᵥ (v ∘ Sum.inl)) j := rfl
      linarith
    · have hleft : rhs ⬝ᵥ v = (C *ᵥ xStar) ⬝ᵥ μ - b ⬝ᵥ y := by
        simp [rhs, y, μ, Matrix.dotProduct_block]
      have hright : cost ⬝ᵥ z₀ = -(C *ᵥ xStar) k := by
        simp [cost, z₀, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, Finset.sum_neg_distrib]
      rw [hleft, hright] at hv_eq
      have hdot : (C *ᵥ xStar) ⬝ᵥ (Pi.single k (1 : ℝ) + μ) =
          (C *ᵥ xStar) k + (C *ᵥ xStar) ⬝ᵥ μ := by
        rw [dotProduct_add]
        have h1 : (C *ᵥ xStar) ⬝ᵥ Pi.single k (1 : ℝ) = (C *ᵥ xStar) k := by
          simp [dotProduct, Pi.single_apply]
        linarith
      linarith
  choose y μ hμ0 hle heq using hdual_k
  let lam : r → ℝ := ∑ k : r, (Pi.single k (1 : ℝ) + μ k)
  let ySum : m → ℝ := ∑ k : r, y k
  refine ⟨lam, ySum, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hsum : lam i = 1 + ∑ k : r, μ k i := by
      simp only [lam, Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib]
      congr 1
      simp
    have hμs : 0 ≤ ∑ k : r, μ k i := Finset.sum_nonneg fun k _ ↦ hμ0 k i
    linarith
  · simp only [lam, ySum, Matrix.mulVec_sum, Finset.sum_apply]
    exact Finset.sum_le_sum fun k _ ↦ hle k j
  · have hyb : ySum ⬝ᵥ b = ∑ k : r, b ⬝ᵥ y k := by
      simp only [ySum, dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hlamc : lam ⬝ᵥ (C *ᵥ xStar) = ∑ k : r, (C *ᵥ xStar) ⬝ᵥ (Pi.single k 1 + μ k) := by
      simp only [lam, dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hyb, hlamc]
    exact Finset.sum_congr rfl fun k _ ↦ heq k

/-- Positive-weight characterization of primal Pareto optimality for a standard-form MOLP:
`IsMolpPrimalParetoOpt A b C xStar` iff `xStar ∈ molpPrimalSet A b` and `xStar` maximizes
`(Cᵀ *ᵥ lam) ⬝ᵥ x` over `molpPrimalSet A b` for some strictly positive weight vector `lam`. -/
theorem isMolpPrimalParetoOpt_iff_exists_pos_weights {r m p : Type*} [Fintype r]
    [Finite m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {C : Matrix r p ℝ} {xStar : p → ℝ} :
    IsMolpPrimalParetoOpt A b C xStar ↔
      xStar ∈ molpPrimalSet A b ∧
        ∃ lam : r → ℝ, (∀ k, 0 < lam k) ∧
          ∀ x ∈ molpPrimalSet A b, (Cᵀ *ᵥ lam) ⬝ᵥ x ≤ (Cᵀ *ᵥ lam) ⬝ᵥ xStar := by
  have := Fintype.ofFinite m
  constructor
  · intro hxStar
    obtain ⟨lam, y, hlam_pos, hle, heq⟩ :=
      exists_pos_weights_and_dual_multiplier_of_isMolpPrimalParetoOpt hxStar
    refine ⟨hxStar.1, lam, hlam_pos, fun x hx ↦ ?_⟩
    have h1 : (Cᵀ *ᵥ lam) ⬝ᵥ x ≤ (Aᵀ *ᵥ y) ⬝ᵥ x :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle j) (hx.2 j)
    have h2 : (Aᵀ *ᵥ y) ⬝ᵥ x = b ⬝ᵥ y := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hx.1, dotProduct_comm]
    have h3 : lam ⬝ᵥ (C *ᵥ xStar) = (Cᵀ *ᵥ lam) ⬝ᵥ xStar := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h4 : y ⬝ᵥ b = b ⬝ᵥ y := dotProduct_comm _ _
    linarith
  · rintro ⟨hxStar, lam, hlam_pos, hmax⟩
    refine ⟨hxStar, fun ⟨x, hx, hlt⟩ ↦ ?_⟩
    have hdot_lt : lam ⬝ᵥ (C *ᵥ xStar) < lam ⬝ᵥ (C *ᵥ x) := by
      obtain ⟨hle_c, k₀, hlt_k₀⟩ := Pi.lt_def.mp hlt
      exact Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hle_c k) (hlam_pos k).le)
        ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left hlt_k₀ (hlam_pos k₀)⟩
    have h1 : lam ⬝ᵥ (C *ᵥ x) = (Cᵀ *ᵥ lam) ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : lam ⬝ᵥ (C *ᵥ xStar) = (Cᵀ *ᵥ lam) ⬝ᵥ xStar := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    linarith [hmax x hx]

/-- Rank-2 matrix construction lemma: when `b ≠ 0`, `lam > 0` componentwise, and
`lam ⬝ᵥ z = y ⬝ᵥ b`, there exists a matrix `W` with `W *ᵥ b = z` and `Wᵀ *ᵥ lam = y`. -/
theorem exists_matrix_mulVec_and_transpose_mulVec {r m : Type*} [Fintype r] [Nonempty r]
    [Fintype m] {b y : m → ℝ} {lam z : r → ℝ} (hb : b ≠ 0) (hlam : ∀ k, 0 < lam k)
    (hcompat : lam ⬝ᵥ z = y ⬝ᵥ b) :
    ∃ W : Matrix r m ℝ, W *ᵥ b = z ∧ Wᵀ *ᵥ lam = y := by
  have hbb_pos : 0 < b ⬝ᵥ b := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb
    have hsq : 0 < b i₀ * b i₀ := mul_self_pos.mpr hi₀
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (b i))
      ⟨i₀, Finset.mem_univ i₀, hsq⟩
  let S : ℝ := ∑ k : r, lam k
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ hlam k) Finset.univ_nonempty
  let e : r → ℝ := fun _ ↦ S⁻¹
  have hlam_e : lam ⬝ᵥ e = 1 := by
    simp only [dotProduct, e, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hS_pos.ne'
  let W : Matrix r m ℝ := Matrix.of fun k i ↦
    (z k * b i) / (b ⬝ᵥ b) + e k * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i)
  refine ⟨W, funext fun k ↦ ?_, funext fun i ↦ ?_⟩
  · have h1 : ∑ i : m, ((z k * b i) / (b ⬝ᵥ b)) * b i = (z k / (b ⬝ᵥ b)) * (b ⬝ᵥ b) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h2 : ∑ i : m, (e k * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i)) * b i =
        e k * (y ⬝ᵥ b - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * (b ⬝ᵥ b)) := by
      have ha : ∑ i : m, e k * y i * b i = e k * (y ⬝ᵥ b) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hb' : ∑ i : m, e k * (((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i) * b i =
          e k * (((y ⬝ᵥ b) / (b ⬝ᵥ b)) * (b ⬝ᵥ b)) := by
        calc
          _ = ∑ i : m, (e k * ((y ⬝ᵥ b) / (b ⬝ᵥ b))) * (b i * b i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          _ = (e k * ((y ⬝ᵥ b) / (b ⬝ᵥ b))) * (∑ i : m, b i * b i) := by
            rw [← Finset.mul_sum]
          _ = _ := by rw [← dotProduct, mul_assoc]
      calc
        _ = ∑ i : m, (e k * y i * b i - e k * (((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i) * b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        _ = _ := by rw [Finset.sum_sub_distrib, ha, hb', ← mul_sub]
    have hsum : (W *ᵥ b) k =
        (z k / (b ⬝ᵥ b)) * (b ⬝ᵥ b) +
          e k * (y ⬝ᵥ b - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * (b ⬝ᵥ b)) := by
      calc
        (W *ᵥ b) k = ∑ i : m,
            (((z k * b i) / (b ⬝ᵥ b)) * b i +
              (e k * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i)) * b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _
        _ = _ := by rw [Finset.sum_add_distrib, h1, h2]
    rw [hsum, div_mul_cancel₀ _ hbb_pos.ne', div_mul_cancel₀ _ hbb_pos.ne', sub_self, mul_zero,
      add_zero]
  · have h1 : ∑ k : r, ((z k * b i) / (b ⬝ᵥ b)) * lam k = ((lam ⬝ᵥ z) / (b ⬝ᵥ b)) * b i := by
      calc
        _ = (∑ k : r, lam k * z k) * (b i / (b ⬝ᵥ b)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        _ = ((lam ⬝ᵥ z) / (b ⬝ᵥ b)) * b i := by
          rw [← dotProduct]
          ring
    have h2 : ∑ k : r, (e k * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i)) * lam k =
        (lam ⬝ᵥ e) * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i) := by
      calc
        _ = (∑ k : r, lam k * e k) * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        _ = _ := by rw [← dotProduct]
    have hsum : (Wᵀ *ᵥ lam) i =
        ((lam ⬝ᵥ z) / (b ⬝ᵥ b)) * b i + (lam ⬝ᵥ e) * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i) := by
      calc
        (Wᵀ *ᵥ lam) i = ∑ k : r,
            (((z k * b i) / (b ⬝ᵥ b)) * lam k +
              (e k * (y i - ((y ⬝ᵥ b) / (b ⬝ᵥ b)) * b i)) * lam k) := by
          refine Finset.sum_congr rfl fun k _ ↦ add_mul _ _ _
        _ = _ := by rw [Finset.sum_add_distrib, h1, h2]
    rw [hsum, hcompat, hlam_e, one_mul]
    ring

/-- **Dual converse of Isermann MOLP duality**: whenever the primal feasible set is nonempty and
`WStar` is dual Pareto optimal, there exists a primal Pareto optimal `xStar` with
`molpPrimalObj C xStar = molpDualObj b WStar`. -/
theorem exists_molpPrimalParetoOpt_eq_of_isMolpDualParetoOpt {r m p : Type*} [Finite r]
    [Fintype m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {C : Matrix r p ℝ}
    {WStar : Matrix r m ℝ} (hP : (molpPrimalSet A b).Nonempty)
    (hW : IsMolpDualParetoOpt A b C WStar) :
    ∃ xStar, IsMolpPrimalParetoOpt A b C xStar ∧
      molpPrimalObj C xStar = molpDualObj b WStar := by
  classical
  have := Fintype.ofFinite r
  by_cases hempty : IsEmpty r
  · obtain ⟨x₀, hx₀⟩ := hP
    have hEq : molpPrimalObj C x₀ = molpDualObj b WStar := Subsingleton.elim _ _
    exact ⟨x₀, (molp_paretoOpt_of_obj_eq hx₀ hW.1 hEq).1, hEq⟩
  have : Nonempty r := not_isEmpty_iff.mp hempty
  by_cases hb : b = 0
  · subst hb
    have h0 : (0 : p → ℝ) ∈ molpPrimalSet A 0 := ⟨Matrix.mulVec_zero A, le_rfl⟩
    have hEq : molpPrimalObj C 0 = molpDualObj 0 WStar := by
      simp [molpPrimalObj, molpDualObj, Matrix.mulVec_zero]
    exact ⟨0, (molp_paretoOpt_of_obj_eq h0 hW.1 hEq).1, hEq⟩
  have hsub : ∃ xStar ∈ molpPrimalSet A b, WStar *ᵥ b ≤ C *ᵥ xStar := by
    by_contra hno
    let Mleft : Matrix (m ⊕ r) (p ⊕ r) ℝ := Matrix.fromBlocks A 0 C (-1)
    let Mright : Matrix (m ⊕ r) Unit ℝ := Matrix.fromRows 0 (Matrix.of fun _ _ ↦ 1)
    let M : Matrix (m ⊕ r) ((p ⊕ r) ⊕ Unit) ℝ := Matrix.fromCols Mleft Mright
    let rhs : m ⊕ r → ℝ := Sum.elim b (WStar *ᵥ b)
    let cost : (p ⊕ r) ⊕ Unit → ℝ := Sum.elim 0 (fun () ↦ 1)
    obtain ⟨x₀, hx₀⟩ := hP
    let t₀ : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty
      fun i : r ↦ (WStar *ᵥ b) i - (C *ᵥ x₀) i)
    have ht₀_nonneg : 0 ≤ t₀ := le_max_left _ _
    let s₀ : r → ℝ := fun i ↦ (C *ᵥ x₀) i + t₀ - (WStar *ᵥ b) i
    have hs₀_nonneg : ∀ i, 0 ≤ s₀ i := fun i ↦ by
      have hle : (WStar *ᵥ b) i - (C *ᵥ x₀) i ≤ t₀ :=
        le_trans (Finset.le_sup' (fun k : r ↦ (WStar *ᵥ b) k - (C *ᵥ x₀) k) (Finset.mem_univ i))
          (le_max_right _ _)
      dsimp [s₀]; linarith
    let z₀ : (p ⊕ r) ⊕ Unit → ℝ := Sum.elim (Sum.elim x₀ s₀) (fun () ↦ t₀)
    have hz₀_feas : LinearProgramming.IsPrimalFeasible M rhs z₀ := by
      rw [LinearProgramming.isPrimalFeasible_iff]
      refine ⟨?_, Sum.rec (Sum.rec hx₀.2 hs₀_nonneg) fun () ↦ ht₀_nonneg⟩
      ext row
      simp only [M, Mleft, Mright, rhs, z₀, Matrix.fromCols_mulVec, Function.comp_def,
        Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
        Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, add_zero]
      cases row with
      | inl l => simpa using congrFun hx₀.1 l
      | inr i =>
        simp [s₀, Matrix.mulVec, dotProduct]
        ring
    have hbdd : BddBelow ((cost ⬝ᵥ ·) '' {z | LinearProgramming.IsPrimalFeasible M rhs z}) :=
      ⟨0, by
        rintro _ ⟨z, hz, rfl⟩
        simpa [cost, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique] using
          hz.nonneg (.inr ())⟩
    obtain ⟨zOpt, vOpt, hzOpt, hvOpt, hEq_lp⟩ :=
      LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow ⟨z₀, hz₀_feas⟩
        hbdd
    have ht_pos : 0 < zOpt (.inr ()) := by
      refine lt_of_le_of_ne (hzOpt.isPrimalFeasible.nonneg (.inr ())) fun ht0 ↦ hno ?_
      let x : p → ℝ := (zOpt ∘ Sum.inl) ∘ Sum.inl
      let s : r → ℝ := (zOpt ∘ Sum.inl) ∘ Sum.inr
      have hmul := hzOpt.isPrimalFeasible.mulVec_eq
      simp only [M, Mleft, Mright, rhs, Matrix.fromCols_mulVec, Matrix.fromBlocks_mulVec,
        Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
        add_zero] at hmul
      refine ⟨x, ⟨funext fun l ↦ ?_, fun j ↦ hzOpt.isPrimalFeasible.nonneg (.inl (.inl j))⟩,
        fun i ↦ ?_⟩
      · have hl := congrFun hmul (.inl l)
        simpa [x] using hl
      · have hi := congrFun hmul (.inr i)
        simp only [Pi.add_apply, Sum.elim_inr] at hi
        have hmr : (Mright *ᵥ (zOpt ∘ Sum.inr)) (.inr i) = 0 := by
          simp [Mright, Matrix.mulVec, dotProduct, ht0]
        have hsi : 0 ≤ s i := hzOpt.isPrimalFeasible.nonneg (.inl (.inr i))
        change (C *ᵥ x) i + -s i + (Mright *ᵥ (zOpt ∘ Sum.inr)) (.inr i) = (WStar *ᵥ b) i at hi
        rw [hmr, add_zero] at hi
        linarith
    have hcost_pos : 0 < cost ⬝ᵥ zOpt := by
      simpa [cost, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique] using ht_pos
    let y₁ : m → ℝ := -(vOpt ∘ Sum.inl)
    let μ : r → ℝ := vOpt ∘ Sum.inr
    have hdual_mul := hvOpt.isDualFeasible.le
    simp only [M, Mleft, Mright, cost, Matrix.transpose_fromCols, Matrix.transpose_fromRows,
      Matrix.fromBlocks_transpose, Matrix.fromRows_mulVec, Matrix.fromBlocks_mulVec,
      Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add] at hdual_mul
    have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
      have hi := hdual_mul (.inl (.inr i))
      simpa [μ] using hi
    have hCμ_le : ∀ j : p, (Cᵀ *ᵥ μ) j ≤ (Aᵀ *ᵥ y₁) j := fun j ↦ by
      have hj := hdual_mul (.inl (.inl j))
      simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply] at hj
      have hAy₁ : (Aᵀ *ᵥ y₁) j = -(Aᵀ *ᵥ (vOpt ∘ Sum.inl)) j := by simp [y₁, Matrix.mulVec_neg]
      have hCμ : (Cᵀ *ᵥ μ) j = (Cᵀ *ᵥ (vOpt ∘ Sum.inr)) j := rfl
      linarith
    have hgap_lt : y₁ ⬝ᵥ b < μ ⬝ᵥ (WStar *ᵥ b) := by
      have hdot : rhs ⬝ᵥ vOpt = μ ⬝ᵥ (WStar *ᵥ b) - y₁ ⬝ᵥ b := by
        simp only [rhs, Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
        rw [dotProduct_comm b (vOpt ∘ Sum.inl), dotProduct_comm (WStar *ᵥ b) (vOpt ∘ Sum.inr)]
        have hyb : y₁ ⬝ᵥ b = -((vOpt ∘ Sum.inl) ⬝ᵥ b) := by simp [y₁, neg_dotProduct]
        change (vOpt ∘ Sum.inl) ⬝ᵥ b + (vOpt ∘ Sum.inr) ⬝ᵥ (WStar *ᵥ b) =
          μ ⬝ᵥ (WStar *ᵥ b) - y₁ ⬝ᵥ b
        rw [hyb]
        change (vOpt ∘ Sum.inl) ⬝ᵥ b + μ ⬝ᵥ (WStar *ᵥ b) =
          μ ⬝ᵥ (WStar *ᵥ b) - -((vOpt ∘ Sum.inl) ⬝ᵥ b)
        ring
      linarith
    obtain ⟨lam₀, hlam₀_pos, hlam₀_le⟩ :=
      mem_molpDualSet_iff_exists_pos_weights.mp hW.1
    let y₀ : m → ℝ := WStarᵀ *ᵥ lam₀
    have hlam₀_CA : ∀ j : p, (Cᵀ *ᵥ lam₀) j ≤ (Aᵀ *ᵥ y₀) j := fun j ↦ by
      have hj := hlam₀_le j
      rwa [Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hj
    have hy₀_eq : y₀ ⬝ᵥ b = lam₀ ⬝ᵥ (WStar *ᵥ b) := by
      dsimp [y₀]
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    let lam : r → ℝ := lam₀ + μ
    let y : m → ℝ := y₀ + y₁
    have hlam_pos : ∀ k, 0 < lam k := fun k ↦ add_pos_of_pos_of_nonneg (hlam₀_pos k) (hμ_nonneg k)
    have hlam_CA : ∀ j : p, (Cᵀ *ᵥ lam) j ≤ (Aᵀ *ᵥ y) j := fun j ↦ by
      simp only [lam, y, Matrix.mulVec_add, Pi.add_apply]
      exact add_le_add (hlam₀_CA j) (hCμ_le j)
    let Δ : ℝ := lam ⬝ᵥ (WStar *ᵥ b) - y ⬝ᵥ b
    have hΔ_pos : 0 < Δ := by
      have hdiff : Δ = μ ⬝ᵥ (WStar *ᵥ b) - y₁ ⬝ᵥ b := by
        simp only [Δ, lam, y, add_dotProduct]
        linarith
      linarith
    let S : ℝ := ∑ k : r, lam k
    have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ hlam_pos k) Finset.univ_nonempty
    let e : r → ℝ := fun _ ↦ S⁻¹
    have hlam_e : lam ⬝ᵥ e = 1 := by
      simp only [dotProduct, e, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hS_pos.ne'
    let g' : r → ℝ := WStar *ᵥ b - Δ • e
    have hg'_lt : g' < WStar *ᵥ b := by
      refine Pi.lt_def.mpr ⟨fun k ↦ ?_, Classical.arbitrary r, ?_⟩
      · have hpos : 0 < Δ * S⁻¹ := mul_pos hΔ_pos (inv_pos.mpr hS_pos)
        simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
        linarith
      · have hpos : 0 < Δ * S⁻¹ := mul_pos hΔ_pos (inv_pos.mpr hS_pos)
        simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e]
        linarith
    have hcompat : lam ⬝ᵥ g' = y ⬝ᵥ b := by
      simp only [g', dotProduct_sub, dotProduct_smul, smul_eq_mul, hlam_e, mul_one, Δ]
      ring
    obtain ⟨W', hW'b, hW'lam⟩ := exists_matrix_mulVec_and_transpose_mulVec hb hlam_pos hcompat
    have hW'_feas : W' ∈ molpDualSet A C := by
      rw [mem_molpDualSet_iff_exists_pos_weights]
      refine ⟨lam, hlam_pos, fun j ↦ ?_⟩
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hW'lam]
      exact hlam_CA j
    have hW'_lt : molpDualObj b W' < molpDualObj b WStar := by
      simpa [molpDualObj, hW'b] using hg'_lt
    exact hW.2 W' hW'_feas hW'_lt
  obtain ⟨xStar, hxStar, hle⟩ := hsub
  have hnot_lt : ¬ WStar *ᵥ b < C *ᵥ xStar := molp_weak_duality hxStar hW.1
  have hEq : molpPrimalObj C xStar = molpDualObj b WStar := by
    by_contra hne
    exact hnot_lt (lt_of_le_of_ne hle (Ne.symm hne))
  exact ⟨xStar, (molp_paretoOpt_of_obj_eq hxStar hW.1 hEq).1, hEq⟩

/-- **Strong Isermann MOLP duality equivalence**: for all `A, b, C`, primal and dual
feasibility hold simultaneously if and only if both problems admit Pareto optimal solutions with
equal objective values `molpPrimalObj C xStar = molpDualObj b WStar`. -/
theorem molp_strong_duality_equiv {r m p : Type*} [Finite r] [Fintype m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (C : Matrix r p ℝ) :
    ((molpPrimalSet A b).Nonempty ∧ (molpDualSet A C).Nonempty) ↔
      ((∃ x, IsMolpPrimalParetoOpt A b C x) ∧ (∃ W, IsMolpDualParetoOpt A b C W) ∧
        ∃ xStar WStar, IsMolpPrimalParetoOpt A b C xStar ∧
          IsMolpDualParetoOpt A b C WStar ∧ molpPrimalObj C xStar = molpDualObj b WStar) := by
  classical
  have := Fintype.ofFinite r
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, ⟨W₀, hW₀⟩⟩
    by_cases hempty : IsEmpty r
    · have hEq : molpPrimalObj C x₀ = molpDualObj b W₀ := Subsingleton.elim _ _
      obtain ⟨hxPO, hWPO⟩ := molp_paretoOpt_of_obj_eq hx₀ hW₀ hEq
      exact ⟨⟨x₀, hxPO⟩, ⟨W₀, hWPO⟩, x₀, W₀, hxPO, hWPO, hEq⟩
    have : Nonempty r := not_isEmpty_iff.mp hempty
    obtain ⟨lam, hlam_pos, hlam_le⟩ := mem_molpDualSet_iff_exists_pos_weights.mp hW₀
    let cScal : p → ℝ := -(Cᵀ *ᵥ lam)
    let y₀ : m → ℝ := -(W₀ᵀ *ᵥ lam)
    have hy₀_dual : LinearProgramming.IsDualFeasible A cScal y₀ := fun j ↦ by
      have hj := hlam_le j
      rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec] at hj
      simpa [cScal, y₀, Matrix.mulVec_neg] using neg_le_neg hj
    obtain ⟨xStar, yStar, hxStar_opt, hyStar_opt, hEq_lp⟩ :=
      LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible
        ⟨x₀, mem_molpPrimalSet_iff_isPrimalFeasible.mp hx₀⟩ ⟨y₀, hy₀_dual⟩
    have hxStar_feas : xStar ∈ molpPrimalSet A b :=
      mem_molpPrimalSet_iff_isPrimalFeasible.mpr hxStar_opt.isPrimalFeasible
    have hxStar_PO : IsMolpPrimalParetoOpt A b C xStar := by
      rw [isMolpPrimalParetoOpt_iff_exists_pos_weights]
      refine ⟨hxStar_feas, lam, hlam_pos, fun x hx ↦ ?_⟩
      have hle := hxStar_opt.le_dotProduct (mem_molpPrimalSet_iff_isPrimalFeasible.mp hx)
      simpa [cScal, neg_dotProduct] using hle
    by_cases hb : b = 0
    · subst hb
      have h0 : (0 : p → ℝ) ∈ molpPrimalSet A 0 := ⟨Matrix.mulVec_zero A, le_rfl⟩
      have hEq0 : molpPrimalObj C 0 = molpDualObj 0 W₀ := by
        simp [molpPrimalObj, molpDualObj, Matrix.mulVec_zero]
      obtain ⟨h0PO, hW₀PO⟩ := molp_paretoOpt_of_obj_eq h0 hW₀ hEq0
      exact ⟨⟨0, h0PO⟩, ⟨W₀, hW₀PO⟩, 0, W₀, h0PO, hW₀PO, hEq0⟩
    · have hcompat : lam ⬝ᵥ (C *ᵥ xStar) = (-yStar) ⬝ᵥ b := by
        have hc : cScal ⬝ᵥ xStar = -(lam ⬝ᵥ (C *ᵥ xStar)) := by
          dsimp [cScal]
          rw [neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
        have hy : (-yStar) ⬝ᵥ b = -(b ⬝ᵥ yStar) := by
          rw [neg_dotProduct, dotProduct_comm]
        linarith
      obtain ⟨WStar, hWStar_b, hWStar_lam⟩ :=
        exists_matrix_mulVec_and_transpose_mulVec hb hlam_pos hcompat
      have hWStar_feas : WStar ∈ molpDualSet A C := by
        rw [mem_molpDualSet_iff_exists_pos_weights]
        refine ⟨lam, hlam_pos, fun j ↦ ?_⟩
        rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hWStar_lam]
        have hj := hyStar_opt.isDualFeasible.le j
        simpa [cScal, Matrix.mulVec_neg] using neg_le_neg hj
      have hEq : molpPrimalObj C xStar = molpDualObj b WStar := by
        simpa [molpPrimalObj, molpDualObj] using hWStar_b.symm
      obtain ⟨_, hWStar_PO⟩ := molp_paretoOpt_of_obj_eq hxStar_feas hWStar_feas hEq
      exact ⟨⟨xStar, hxStar_PO⟩, ⟨WStar, hWStar_PO⟩, xStar, WStar, hxStar_PO, hWStar_PO, hEq⟩
  · rintro ⟨⟨x, hx⟩, ⟨W, hW⟩, _⟩
    exact ⟨⟨x, hx.1⟩, ⟨W, hW.1⟩⟩

/-- **Primal Pareto optimality iff dual attainment with equal objective for `b ≠ 0`**:
when `b ≠ 0` and `xStar ∈ molpPrimalSet A b`, `xStar` is primal Pareto optimal iff some dual
feasible `WStar` satisfies `molpPrimalObj C xStar = molpDualObj b WStar`, and any such `WStar`
is dual Pareto optimal. -/
theorem isMolpPrimalParetoOpt_iff_exists_dual_eq {r m p : Type*} [Finite r] [Fintype m]
    [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {C : Matrix r p ℝ} {xStar : p → ℝ} (hb : b ≠ 0)
    (hxStar : xStar ∈ molpPrimalSet A b) :
    (IsMolpPrimalParetoOpt A b C xStar ↔
        ∃ WStar ∈ molpDualSet A C, molpPrimalObj C xStar = molpDualObj b WStar) ∧
      (∀ WStar ∈ molpDualSet A C,
        molpPrimalObj C xStar = molpDualObj b WStar → IsMolpDualParetoOpt A b C WStar) := by
  have := Fintype.ofFinite r
  refine ⟨⟨fun hPO ↦ ?_, fun ⟨WStar, hWStar, hEq⟩ ↦ (molp_paretoOpt_of_obj_eq hxStar hWStar hEq).1⟩,
    fun WStar hWStar hEq ↦ (molp_paretoOpt_of_obj_eq hxStar hWStar hEq).2⟩
  by_cases hempty : IsEmpty r
  · refine ⟨0, ?_, Subsingleton.elim _ _⟩
    rw [mem_molpDualSet_iff]
    rintro ⟨u, -, hlt⟩
    obtain ⟨-, i, -⟩ := Pi.lt_def.mp hlt
    exact hempty.false i
  have : Nonempty r := not_isEmpty_iff.mp hempty
  obtain ⟨lam, y, hlam_pos, hle, hcompat⟩ :=
    exists_pos_weights_and_dual_multiplier_of_isMolpPrimalParetoOpt hPO
  obtain ⟨WStar, hWStar_b, hWStar_lam⟩ :=
    exists_matrix_mulVec_and_transpose_mulVec hb hlam_pos hcompat.symm
  refine ⟨WStar, ?_, ?_⟩
  · rw [mem_molpDualSet_iff_exists_pos_weights]
    refine ⟨lam, hlam_pos, fun j ↦ ?_⟩
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hWStar_lam]
    exact hle j
  · simpa [molpPrimalObj, molpDualObj] using hWStar_b.symm

/-- **Zero-RHS counterexample to primal-to-dual objective attainment without `b ≠ 0`**: when
`A = 0`, `b = 0`, `C = Matrix.of ![![1], ![-1]]`, and `xStar = fun _ ↦ 1`, both
`molpPrimalSet A b` and `molpDualSet A C` are nonempty and `xStar` is primal Pareto optimal, yet
no dual feasible `W` satisfies `molpPrimalObj C xStar = molpDualObj b W`. -/
theorem exists_zero_rhs_primalParetoOpt_no_dual_eq :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 1) ℝ)
      (xStar : Fin 1 → ℝ),
      (molpPrimalSet A b).Nonempty ∧ (molpDualSet A C).Nonempty ∧
        IsMolpPrimalParetoOpt A b C xStar ∧
        ¬ ∃ W ∈ molpDualSet A C, molpPrimalObj C xStar = molpDualObj b W := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : Fin 1 → ℝ := 0
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let xStar : Fin 1 → ℝ := fun _ ↦ 1
  have hxStar_feas : xStar ∈ molpPrimalSet A b :=
    ⟨by simp [A, b], fun _ ↦ zero_le_one⟩
  have hD_ne : (molpDualSet A C).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_molpDualSet_iff]
    rintro ⟨u, hu0, hlt⟩
    obtain ⟨hle, _, _⟩ := Pi.lt_def.mp hlt
    have h0 := hle 0
    have h1 := hle 1
    simp only [A, C, Matrix.zero_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
    have hu0' : 0 ≤ u 0 := hu0 0
    have h0' : 0 ≤ u 0 := by simpa using h0
    have h1' : 0 ≤ -u 0 := by simpa using h1
    have hu_eq : u 0 = 0 := by linarith
    have hCu0 : C *ᵥ u = 0 := by
      ext k; fin_cases k <;> simp [C, Matrix.mulVec, dotProduct, hu_eq]
    rw [Matrix.zero_mul, Matrix.zero_mulVec, hCu0] at hlt
    exact lt_irrefl 0 hlt
  have hxStar_PO : IsMolpPrimalParetoOpt A b C xStar := by
    refine ⟨hxStar_feas, ?_⟩
    rintro ⟨x, hx, hlt⟩
    obtain ⟨hle, k₀, hlt_k₀⟩ := Pi.lt_def.mp hlt
    have h0 := hle 0
    have h1 := hle 1
    simp only [molpPrimalObj, C, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
    have hx_eq : x 0 = 1 := by linarith
    fin_cases k₀ <;>
      simp [molpPrimalObj, C, xStar, Matrix.mulVec, dotProduct, hx_eq] at hlt_k₀
  refine ⟨A, b, C, xStar, ⟨xStar, hxStar_feas⟩, hD_ne, hxStar_PO, ?_⟩
  rintro ⟨W, -, hEq⟩
  have h0 := congrFun hEq 0
  simp [molpPrimalObj, molpDualObj, C, xStar, b, Matrix.mulVec, dotProduct] at h0

end MolpStrongAndConverse

/-! ### 3. Slack-variable bridge and Chakraborty–Gupta fractional-to-linear geometry -/

section SlackAndChakrabortyGupta

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

/-- Slack-variable constraint matrix `Matrix.fromCols A 1` converting `A *ᵥ u ≤ b, u ≥ 0` to
standard form `A *ᵥ u + s = b, (u, s) ≥ 0`. -/
noncomputable def molpSlackMatrix {m p : Type*} [DecidableEq m] (A : Matrix m p ℝ) :
    Matrix m (p ⊕ m) ℝ :=
  Matrix.fromCols A 1

/-- Definitional equality for `molpSlackMatrix`. -/
theorem molpSlackMatrix_def {m p : Type*} [DecidableEq m] (A : Matrix m p ℝ) :
    molpSlackMatrix A = Matrix.fromCols A 1 := rfl

/-- Slack-variable objective matrix `Matrix.fromCols C 0` extending `C` with zero slack weights.
-/
def molpSlackObj {r m p : Type*} (C : Matrix r p ℝ) : Matrix r (p ⊕ m) ℝ :=
  Matrix.fromCols C 0

/-- Definitional equality for `molpSlackObj`. -/
theorem molpSlackObj_def {r m p : Type*} (C : Matrix r p ℝ) :
    molpSlackObj (m := m) C = Matrix.fromCols C 0 := rfl

/-- Exact image equivalence between the slack-extended standard-form MOLP primal and the
inequality-form MOLP `max {C *ᵥ u | A *ᵥ u ≤ b ∧ 0 ≤ u}`. -/
theorem image_molpSlack_eq {r m p : Type*} [DecidableEq m] [Fintype m] [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) (C : Matrix r p ℝ) :
    molpPrimalObj (molpSlackObj C) '' molpPrimalSet (molpSlackMatrix A) b =
      (C *ᵥ ·) '' {u : p → ℝ | A *ᵥ u ≤ b ∧ 0 ≤ u} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let u : p → ℝ := x ∘ Sum.inl
    refine ⟨u, ⟨fun i ↦ ?_, fun j ↦ hx.2 (.inl j)⟩, ?_⟩
    · have hi := congrFun hx.1 i
      simp only [molpSlackMatrix, Matrix.fromCols_mulVec, Pi.add_apply, Matrix.one_mulVec] at hi
      have hsi : 0 ≤ x (.inr i) := hx.2 (.inr i)
      have hi' : (A *ᵥ u) i + x (.inr i) = b i := hi
      linarith
    · ext k
      simp [molpPrimalObj, molpSlackObj, u, Matrix.fromCols_mulVec]
  · rintro ⟨u, ⟨hAu, hu0⟩, rfl⟩
    let s : m → ℝ := b - A *ᵥ u
    refine ⟨Sum.elim u s, ⟨funext fun i ↦ ?_, Sum.rec hu0 fun i ↦ sub_nonneg.mpr (hAu i)⟩, ?_⟩
    · simp only [molpSlackMatrix, s, Matrix.fromCols_mulVec, Function.comp_def, Sum.elim_inl,
        Sum.elim_inr, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply]
      ring
    · ext k
      simp [molpPrimalObj, molpSlackObj, Matrix.fromCols_mulVec]

/-- Any dual Pareto optimal solution `WStar` of the slack-extended MOLP induces a strongly Pareto
optimal payoff vector `WStar *ᵥ b` on the inequality-form MOLP objective image. -/
theorem molpDualObj_mem_paretoOptimalOn_of_slack_dualParetoOpt {r m p : Type*} [DecidableEq m]
    [Finite r] [Fintype m] [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {C : Matrix r p ℝ}
    {WStar : Matrix r m ℝ} (hne : {u : p → ℝ | A *ᵥ u ≤ b ∧ 0 ≤ u}.Nonempty)
    (hW : IsMolpDualParetoOpt (molpSlackMatrix A) b (molpSlackObj C) WStar) :
    GameTheory.IsParetoOptimalOn ((C *ᵥ ·) '' {u : p → ℝ | A *ᵥ u ≤ b ∧ 0 ≤ u}) (WStar *ᵥ b) := by
  have := Fintype.ofFinite r
  obtain ⟨u₀, hu₀⟩ := hne
  have hP : (molpPrimalSet (molpSlackMatrix A) b).Nonempty := by
    refine ⟨Sum.elim u₀ (b - A *ᵥ u₀), funext fun i ↦ ?_,
      Sum.rec hu₀.2 fun i ↦ sub_nonneg.mpr (hu₀.1 i)⟩
    simp only [molpSlackMatrix, Matrix.fromCols_mulVec, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply]
    ring
  obtain ⟨xStar, hxStar, hEq⟩ := exists_molpPrimalParetoOpt_eq_of_isMolpDualParetoOpt hP hW
  have hpo := (isMolpPrimalParetoOpt_iff_isParetoOptimalOn.mp hxStar).2
  change molpPrimalObj (molpSlackObj C) xStar = WStar *ᵥ b at hEq
  rw [image_molpSlack_eq, hEq] at hpo
  exact hpo

/-- Chakraborty–Gupta un-cleared fractional quotient feasible set (`t > 0` with empty nonpositive
numerator index set). -/
def multiQuotSet {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ) (d : r → p → ℝ)
    (d₀ : r → ℝ) : Set (ℝ × (p → ℝ)) :=
  {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ (∀ k : r, ty.1 * (d k ⬝ᵥ (ty.1⁻¹ • ty.2) + d₀ k) ≤ 1) ∧
    A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0}

/-- Definitional equality for `multiQuotSet`. -/
theorem multiQuotSet_def {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) :
    multiQuotSet A bS d d₀ =
      {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ (∀ k : r, ty.1 * (d k ⬝ᵥ (ty.1⁻¹ • ty.2) + d₀ k) ≤ 1) ∧
        A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0} := rfl

/-- Membership characterization for `multiQuotSet`. -/
@[simp, grind =]
theorem mem_multiQuotSet_iff {r m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {d : r → p → ℝ} {d₀ : r → ℝ} {ty : ℝ × (p → ℝ)} :
    ty ∈ multiQuotSet A bS d d₀ ↔
      0 < ty.1 ∧ 0 ≤ ty.2 ∧ (∀ k : r, ty.1 * (d k ⬝ᵥ (ty.1⁻¹ • ty.2) + d₀ k) ≤ 1) ∧
        A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0 := Iff.rfl

/-- Chakraborty–Gupta homogenized LP feasible set `T_S`. -/
def multiTransformedLPSet {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) : Set (ℝ × (p → ℝ)) :=
  {ty | 0 ≤ ty.1 ∧ 0 ≤ ty.2 ∧ (∀ k : r, d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1) ∧
    A *ᵥ ty.2 - ty.1 • bS ≤ 0}

/-- Definitional equality for `multiTransformedLPSet`. -/
theorem multiTransformedLPSet_def {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) :
    multiTransformedLPSet A bS d d₀ =
      {ty | 0 ≤ ty.1 ∧ 0 ≤ ty.2 ∧ (∀ k : r, d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1) ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0} := rfl

/-- Membership characterization for `multiTransformedLPSet`. -/
@[simp, grind =]
theorem mem_multiTransformedLPSet_iff {r m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {d : r → p → ℝ} {d₀ : r → ℝ} {ty : ℝ × (p → ℝ)} :
    ty ∈ multiTransformedLPSet A bS d d₀ ↔
      0 ≤ ty.1 ∧ 0 ≤ ty.2 ∧ (∀ k : r, d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1) ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0 := Iff.rfl

/-- Homogenized multiobjective linear objective `F(t, y) = (k ↦ c k ⬝ᵥ y + c₀ k * t)`. -/
def multiTransformedObj {r p : Type*} [Fintype p] (c : r → p → ℝ) (c₀ : r → ℝ)
    (ty : ℝ × (p → ℝ)) : r → ℝ :=
  fun k ↦ c k ⬝ᵥ ty.2 + c₀ k * ty.1

/-- Definitional equality for `multiTransformedObj`. -/
theorem multiTransformedObj_def {r p : Type*} [Fintype p] (c : r → p → ℝ) (c₀ : r → ℝ)
    (ty : ℝ × (p → ℝ)) :
    multiTransformedObj c c₀ ty = fun k ↦ c k ⬝ᵥ ty.2 + c₀ k * ty.1 := rfl

/-- Evaluation formula for `multiTransformedObj`. -/
@[simp, grind =]
theorem multiTransformedObj_apply {r p : Type*} [Fintype p] (c : r → p → ℝ) (c₀ : r → ℝ)
    (ty : ℝ × (p → ℝ)) (k : r) :
    multiTransformedObj c c₀ ty k = c k ⬝ᵥ ty.2 + c₀ k * ty.1 := rfl

/-- The origin `(0, 0)` always belongs to `multiTransformedLPSet A bS d d₀`. -/
theorem zero_mem_multiTransformedLPSet {r m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ) :
    (0, (0 : p → ℝ)) ∈ multiTransformedLPSet A bS d d₀ := by
  simp [mem_multiTransformedLPSet_iff]

/-- Convexity of the Chakraborty–Gupta homogenized LP feasible set `multiTransformedLPSet`. -/
theorem convex_multiTransformedLPSet {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) :
    Convex ℝ (multiTransformedLPSet A bS d d₀) := by
  rintro ⟨t₁, y₁⟩ ⟨ht₁, hy₁, hd₁, hA₁⟩ ⟨t₂, y₂⟩ ⟨ht₂, hy₂, hd₂, hA₂⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂),
    fun j ↦ add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j)),
    fun k ↦ ?_, fun i ↦ ?_⟩
  · change d k ⬝ᵥ (a • y₁ + b • y₂) + d₀ k * (a * t₁ + b * t₂) ≤ 1
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hd₁ k, hd₂ k]
  · have hi₁ := hA₁ i
    have hi₂ := hA₂ i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi₁ hi₂
    change (A *ᵥ (a • y₁ + b • y₂)) i - (a * t₁ + b * t₂) * bS i ≤ 0
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith

/-- Equivalence between `multiQuotSet` and the positive-`t` slice of `multiTransformedLPSet`. -/
theorem multiQuotSet_eq_inter_pos {r m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : r → p → ℝ) (d₀ : r → ℝ) :
    multiQuotSet A bS d d₀ = {ty ∈ multiTransformedLPSet A bS d d₀ | 0 < ty.1} := by
  ext ⟨t, y⟩
  simp only [mem_multiQuotSet_iff, Set.mem_ofPred_eq, mem_multiTransformedLPSet_iff]
  refine ⟨fun ⟨ht, hy, hd, hA⟩ ↦ ?_, fun ⟨⟨_, hy, hd, hA⟩, ht⟩ ↦ ⟨ht, hy, ?_, ?_⟩⟩
  · refine ⟨⟨ht.le, hy, fun k ↦ ?_, fun i ↦ ?_⟩, ht⟩
    · have hk := hd k
      rw [dotProduct_smul, smul_eq_mul] at hk
      have hmul : t * (t⁻¹ * (d k ⬝ᵥ y) + d₀ k) = d k ⬝ᵥ y + d₀ k * t := by
        field_simp [ht.ne']
      linarith
    · have hi := hA i
      simp only [Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      have hmul := mul_le_mul_of_nonneg_left hi ht.le
      rw [mul_zero] at hmul
      have heq : t * (t⁻¹ * (A *ᵥ y) i - bS i) = (A *ᵥ y) i - t * bS i := by
        field_simp [ht.ne']
      linarith
  · intro k
    have hk := hd k
    rw [dotProduct_smul, smul_eq_mul]
    have hmul : t * (t⁻¹ * (d k ⬝ᵥ y) + d₀ k) = d k ⬝ᵥ y + d₀ k * t := by
      field_simp [ht.ne']
    linarith
  · intro i
    have hi := hA i
    simp only [Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    have hmul : t * (t⁻¹ * (A *ᵥ y) i - bS i) = (A *ᵥ y) i - t * bS i := by
      field_simp [ht.ne']
    have hle : t * (t⁻¹ * (A *ᵥ y) i - bS i) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hle ht

private lemma mem_recessionCone_zero_of_isBounded {m p : Type*} [Fintype p] {A : Matrix m p ℝ}
    {bS : m → ℝ} (hne : {x : p → ℝ | A *ᵥ x ≤ bS ∧ 0 ≤ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : p → ℝ | A *ᵥ x ≤ bS ∧ 0 ≤ x}) {y : p → ℝ} (hy0 : 0 ≤ y)
    (hAy : A *ᵥ y ≤ 0) : y = 0 := by
  obtain ⟨x₀, hx₀A, hx₀0⟩ := hne
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hray : ∀ s : ℝ, 0 ≤ s → x₀ + s • y ∈ {x : p → ℝ | A *ᵥ x ≤ bS ∧ 0 ≤ x} := fun s hs ↦
    ⟨fun i ↦ by
      have hi₁ := hx₀A i
      have hi₂ := mul_le_mul_of_nonneg_left (hAy i) hs
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (A *ᵥ x₀) i + s * (A *ᵥ y) i ≤ bS i
      have hi₃ : (A *ᵥ y) i ≤ 0 := hAy i
      nlinarith,
      fun j ↦ add_nonneg (hx₀0 j) (mul_nonneg hs (hy0 j))⟩
  ext j
  by_contra hj
  have hj_pos : 0 < y j := lt_of_le_of_ne (hy0 j) (Ne.symm hj)
  have hR0 : 0 ≤ R := by
    have h0 := hR ⟨hx₀A, hx₀0⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at h0
    exact (norm_nonneg _).trans h0
  let s : ℝ := (R + 1 + ‖x₀ j‖) / y j
  have hs_nonneg : 0 ≤ s := div_nonneg (by positivity) hj_pos.le
  have hmem := hR (hray s hs_nonneg)
  simp only [Metric.mem_closedBall, dist_zero_right] at hmem
  have hj_le : ‖(x₀ + s • y) j‖ ≤ ‖x₀ + s • y‖ := norm_le_pi_norm (x₀ + s • y) j
  have hs_eq : (x₀ + s • y) j = x₀ j + (R + 1 + ‖x₀ j‖) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
    field_simp [hj_pos.ne']
  have hnorm_ge : R + 1 ≤ ‖(x₀ + s • y) j‖ := by
    rw [hs_eq, Real.norm_eq_abs]
    have h1 : x₀ j + ‖x₀ j‖ ≥ 0 := by
      rw [Real.norm_eq_abs]
      linarith [neg_abs_le (x₀ j)]
    rw [abs_of_nonneg (by linarith)]
    linarith
  linarith

/-- Compactness of the Chakraborty–Gupta homogenized feasible set `multiTransformedLPSet`
whenever the underlying polyhedron `{x | A *ᵥ x ≤ bS ∧ 0 ≤ x}` is nonempty and bounded and
all denominators `d k ⬝ᵥ x + d₀ k` are strictly positive on it. -/
theorem isCompact_multiTransformedLPSet_of_isBounded {r m p : Type*} [Nonempty r] [Finite m]
    [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ) (d : r → p → ℝ) (d₀ : r → ℝ)
    (hne : {x : p → ℝ | A *ᵥ x ≤ bS ∧ 0 ≤ x}.Nonempty)
    (hbdd : Bornology.IsBounded {x : p → ℝ | A *ᵥ x ≤ bS ∧ 0 ≤ x})
    (hden : ∀ x, A *ᵥ x ≤ bS → 0 ≤ x → ∀ k : r, 0 < d k ⬝ᵥ x + d₀ k) :
    IsCompact (multiTransformedLPSet A bS d d₀) := by
  have := Fintype.ofFinite m
  let S : Set (ℝ × (p → ℝ)) := multiTransformedLPSet A bS d d₀
  have hS_closed : IsClosed S := by
    let S₁ : Set (ℝ × (p → ℝ)) := {ty | 0 ≤ ty.1}
    let S₂ : Set (ℝ × (p → ℝ)) := {ty | 0 ≤ ty.2}
    let S₃ : Set (ℝ × (p → ℝ)) := ⋂ k : r, {ty | d k ⬝ᵥ ty.2 + d₀ k * ty.1 ≤ 1}
    let S₄ : Set (ℝ × (p → ℝ)) := ⋂ i : m, {ty | (A *ᵥ ty.2) i - ty.1 * bS i ≤ 0}
    have hEq : S = S₁ ∩ S₂ ∩ S₃ ∩ S₄ := by
      ext ⟨t, y⟩
      simp only [S, S₁, S₂, S₃, S₄, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        mem_multiTransformedLPSet_iff, Pi.le_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      tauto
    rw [hEq]
    refine (((isClosed_le continuous_const continuous_fst).inter ?_).inter ?_).inter ?_
    · have hS₂ : S₂ = ⋂ j : p, {ty : ℝ × (p → ℝ) | 0 ≤ ty.2 j} := by
        ext ⟨t, y⟩; simp [S₂, Pi.le_def]
      rw [hS₂]
      exact isClosed_iInter fun j : p ↦
        isClosed_le continuous_const ((continuous_apply (A := fun _ : p ↦ ℝ) j).comp continuous_snd)
    · refine isClosed_iInter fun k : r ↦ isClosed_le ?_ continuous_const
      have hdot : Continuous fun ty : ℝ × (p → ℝ) ↦ d k ⬝ᵥ ty.2 :=
        continuous_sum_finset Finset.univ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_snd)
      exact hdot.add (continuous_const.mul continuous_fst)
    · refine isClosed_iInter fun i : m ↦ isClosed_le ?_ continuous_const
      have hmul : Continuous fun ty : ℝ × (p → ℝ) ↦ (A *ᵥ ty.2) i :=
        continuous_sum_finset Finset.univ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_snd)
      exact hmul.sub (continuous_fst.mul continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    by_contra hunbdd
    have hseq : ∀ n : ℕ, ∃ ty ∈ S, (n : ℝ) + 1 ≤ ‖ty‖ := by
      intro n
      by_contra hno
      push Not at hno
      exact hunbdd (Metric.isBounded_iff_subset_closedBall 0 |>.mpr
        ⟨(n : ℝ) + 1, fun ty hty ↦ (mem_closedBall_zero_iff).mpr (hno ty hty).le⟩)
    choose ty hty_mem hty_norm using hseq
    let u : ℕ → ℝ × (p → ℝ) := fun n ↦ (‖ty n‖)⁻¹ • ty n
    have hu_norm : ∀ n, ‖u n‖ = 1 := fun n ↦ by
      have hpos : 0 < ‖ty n‖ := by linarith [hty_norm n, Nat.cast_nonneg (α := ℝ) n]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hu_mem : ∀ n, u n ∈ Metric.closedBall (0 : ℝ × (p → ℝ)) 1 := fun n ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, hu_norm n]
    obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℝ × (p → ℝ)) 1).tendsto_subseq hu_mem
    have hw_norm : ‖w‖ = 1 := by
      have hlim_norm := (continuous_norm.tendsto w).comp hφ_lim
      rw [Function.comp_def] at hlim_norm
      simp_rw [Function.comp_apply, hu_norm] at hlim_norm
      exact (tendsto_const_nhds_iff.mp hlim_norm).symm
    have hinv_tendsto : Filter.Tendsto (fun n ↦ (‖ty (φ n)‖)⁻¹) Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop))
      refine squeeze_zero (fun n ↦ inv_nonneg.mpr (norm_nonneg _)) (fun n ↦ ?_) hnat
      have h1 : (n : ℝ) ≤ φ n := Nat.cast_le.mpr (hφ_mono.id_le n)
      have h2 : (φ n : ℝ) + 1 ≤ ‖ty (φ n)‖ := hty_norm (φ n)
      exact inv_anti₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hw_t : 0 ≤ w.1 := by
      refine ge_of_tendsto (continuous_fst.tendsto w |>.comp hφ_lim) ?_
      refine Filter.Eventually.of_forall fun n ↦ ?_
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hty_mem (φ n)).1
    have hw_y : 0 ≤ w.2 := fun j ↦ by
      refine ge_of_tendsto ((continuous_apply j).comp continuous_snd |>.tendsto w |>.comp hφ_lim) ?_
      refine Filter.Eventually.of_forall fun n ↦ ?_
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((hty_mem (φ n)).2.1 j)
    have hw_d : ∀ k : r, d k ⬝ᵥ w.2 + d₀ k * w.1 ≤ 0 := fun k ↦ by
      have hlim_lhs : Filter.Tendsto (fun n ↦ d k ⬝ᵥ (u (φ n)).2 + d₀ k * (u (φ n)).1)
          Filter.atTop (nhds (d k ⬝ᵥ w.2 + d₀ k * w.1)) := by
        have hcont : Continuous fun q : ℝ × (p → ℝ) ↦ d k ⬝ᵥ q.2 + d₀ k * q.1 :=
          (continuous_sum_finset Finset.univ _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
            (continuous_const.mul continuous_fst)
        exact (hcont.tendsto w).comp hφ_lim
      refine le_of_tendsto_of_tendsto hlim_lhs hinv_tendsto (Filter.Eventually.of_forall fun n ↦ ?_)
      have hmem := hty_mem (φ n)
      have hpos : 0 < ‖ty (φ n)‖ := by linarith [hty_norm (φ n), Nat.cast_nonneg (α := ℝ) (φ n)]
      have hd_n := hmem.2.2.1 k
      have hlin : d k ⬝ᵥ (u (φ n)).2 + d₀ k * (u (φ n)).1 =
          (‖ty (φ n)‖)⁻¹ * (d k ⬝ᵥ (ty (φ n)).2 + d₀ k * (ty (φ n)).1) := by
        simp only [u, Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul]
        ring
      change d k ⬝ᵥ (u (φ n)).2 + d₀ k * (u (φ n)).1 ≤ (‖ty (φ n)‖)⁻¹
      rw [hlin]
      simpa using mul_le_mul_of_nonneg_left hd_n (inv_nonneg.mpr hpos.le)
    have hw_A : A *ᵥ w.2 - w.1 • bS ≤ 0 := fun i ↦ by
      have hcont : Continuous fun q : ℝ × (p → ℝ) ↦ (A *ᵥ q.2) i - q.1 * bS i :=
        (continuous_sum_finset Finset.univ _ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
          (continuous_fst.mul continuous_const)
      refine le_of_tendsto ((hcont.tendsto w).comp hφ_lim) (Filter.Eventually.of_forall fun n ↦ ?_)
      have hpos : 0 < ‖ty (φ n)‖ := by linarith [hty_norm (φ n), Nat.cast_nonneg (α := ℝ) (φ n)]
      have hA_n := (hty_mem (φ n)).2.2.2 i
      have hlin : (A *ᵥ (u (φ n)).2) i - (u (φ n)).1 * bS i =
          (‖ty (φ n)‖)⁻¹ * ((A *ᵥ (ty (φ n)).2) i - (ty (φ n)).1 * bS i) := by
        simp only [u, Prod.smul_snd, Prod.smul_fst, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      change (A *ᵥ (u (φ n)).2) i - (u (φ n)).1 * bS i ≤ 0
      rw [hlin]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (by simpa using hA_n)
    rcases hw_t.eq_or_lt with ht0 | ht_pos
    · have hw_y0 : w.2 = 0 := mem_recessionCone_zero_of_isBounded hne hbdd hw_y (by
        intro i
        have hi := hw_A i
        simpa [← ht0] using hi)
      have hw_zero : w = 0 := Prod.ext ht0.symm hw_y0
      rw [hw_zero, norm_zero] at hw_norm
      exact zero_ne_one hw_norm
    · let x : p → ℝ := w.1⁻¹ • w.2
      have hx0 : 0 ≤ x := fun j ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hw_y j)
      have hxA : A *ᵥ x ≤ bS := fun i ↦ by
        have hi := hw_A i
        simp only [x, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hmul : w.1 * (w.1⁻¹ * (A *ᵥ w.2) i) ≤ w.1 * bS i := by
          rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
          linarith [show (A *ᵥ w.2) i - w.1 * bS i ≤ 0 from hi]
        exact (mul_le_mul_iff_right₀ ht_pos).mp hmul
      obtain ⟨k₀⟩ := ‹Nonempty r›
      have hden_pos := hden x hxA hx0 k₀
      have hdot : d k₀ ⬝ᵥ x + d₀ k₀ = w.1⁻¹ * (d k₀ ⬝ᵥ w.2 + d₀ k₀ * w.1) := by
        simp only [x, dotProduct_smul, smul_eq_mul]
        field_simp [ht_pos.ne']
      have hnonpos : d k₀ ⬝ᵥ x + d₀ k₀ ≤ 0 := by
        rw [hdot]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) (hw_d k₀)
      linarith
  exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

/-- **Pareto external stability on compact sets**: on any compact set `X : Set (r → ℝ)`, every
point `z₀ ∈ X` is coordinatewise dominated by some strongly Pareto optimal point `zStar ∈ X`. -/
theorem exists_isParetoOptimalOn_ge_of_isCompact {r : Type*} [Finite r] {X : Set (r → ℝ)}
    (hX : IsCompact X) {z₀ : r → ℝ} (hz₀ : z₀ ∈ X) :
    ∃ zStar, GameTheory.IsParetoOptimalOn X zStar ∧ z₀ ≤ zStar := by
  have := Fintype.ofFinite r
  let S : Set (r → ℝ) := {z ∈ X | z₀ ≤ z}
  have hS_compact : IsCompact S := by
    have hEq : S = X ∩ ⋂ k : r, {z : r → ℝ | z₀ k ≤ z k} := by
      ext z; simp [S, Pi.le_def]
    rw [hEq]
    exact hX.inter_right (isClosed_iInter fun k : r ↦
      isClosed_le continuous_const (continuous_apply (A := fun _ : r ↦ ℝ) k))
  have hS_ne : S.Nonempty := ⟨z₀, hz₀, le_rfl⟩
  have hcont : Continuous fun z : r → ℝ ↦ ∑ k : r, z k :=
    continuous_sum_finset Finset.univ _ fun k _ ↦ continuous_apply k
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
  refine ⟨zStar, ⟨hzStar_mem.1, fun z hz hle ↦ ?_⟩, hzStar_mem.2⟩
  have hzS : z ∈ S := ⟨hz, hzStar_mem.2.trans hle⟩
  have hsum_le : ∑ k : r, z k ≤ ∑ k : r, zStar k := hzStar_max hzS
  ext k
  by_contra hne
  have hlt : zStar k < z k := lt_of_le_of_ne (hle k) (Ne.symm hne)
  have hsum_lt : ∑ k : r, zStar k < ∑ k : r, z k :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨k, Finset.mem_univ k, hlt⟩
  linarith

end SlackAndChakrabortyGupta

/-! ### 4. Concrete `Fin 2` MOLP duality benchmark -/

section Benchmark

/-- Concrete `Fin 2`-objective, `Fin 2`-variable benchmark verifying Isermann weak duality,
objective-equality Pareto optimality, strong duality equivalence, and primal dual-attainment
simultaneously. -/
theorem molp_duality_fin2_benchmark :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let b : Fin 1 → ℝ := ![1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let xStar : Fin 2 → ℝ := ![1, 0]
    let WStar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    xStar ∈ molpPrimalSet A b ∧ WStar ∈ molpDualSet A C ∧
      molpPrimalObj C xStar = molpDualObj b WStar ∧
      IsMolpPrimalParetoOpt A b C xStar ∧ IsMolpDualParetoOpt A b C WStar := by
  intro A b C xStar WStar
  have hx : xStar ∈ molpPrimalSet A b := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      simp [A, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [xStar]
  have hW : WStar ∈ molpDualSet A C := by
    rw [mem_molpDualSet_iff_exists_pos_weights]
    refine ⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num, fun j ↦ ?_⟩
    fin_cases j <;> simp [A, C, WStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hEq : molpPrimalObj C xStar = molpDualObj b WStar := by
    ext k
    fin_cases k <;> simp [molpPrimalObj, molpDualObj, C, xStar, b, WStar, Matrix.mulVec, dotProduct]
  obtain ⟨hxPO, hWPO⟩ := molp_paretoOpt_of_obj_eq hx hW hEq
  exact ⟨hx, hW, hEq, hxPO, hWPO⟩

end Benchmark

end Papers.arxiv_1303_7041
