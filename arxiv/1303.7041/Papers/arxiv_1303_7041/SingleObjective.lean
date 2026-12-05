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

public import Papers.arxiv_1303_7041.CooperativeCore
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Real

/-!
# Single-Objective Fractional Linear Production Games and Cooperative Core

Formalization of Section 2 of Monica Patriche, *"The core of the games with fractional linear
utility functions"* (`arXiv:1303.7041v1`, CC BY 3.0), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `Papers.«arxiv-1303.7041».CooperativeCore`:

1. **Fractional linear production problems and Schaible's transformations**: `coalitionRes`,
   `prodFeasibleSet`, `fracNum`, `fracDen`, `fracObj`, `transformedObj`, `charnesCooperQuotSet`,
   `transformedPosSet`, `charnesCooperEqSet`, `transformedLPSet`, equivalence of the quotient and
   homogenized Charnes–Cooper feasible sets (`charnesCooperQuotSet_eq_transformedPosSet`),
   Schaible's optimality and concavity/convexity results (`schaible_transformed_max_of_frac_max`,
   `concaveOn_transformedObj`, `convex_transformedPosSet`, `schaible_eq_max_of_frac_max`,
   `isCompact_transformedLPSet_of_isBounded`), and counterexample
   `exists_frac_max_not_transformedPos_max_of_neg` when the numerator is negative everywhere.
2. **Single-objective cooperative game, balancedness, and dual core allocations**: `primalOptVal`,
   `singleObjGame`, balancedness (`singleObjGame_isBalancedTUGame`), core nonemptiness
   (`exists_inCore_singleObjGame`), negative-endowment counterexample
   `exists_neg_endowment_not_isBalancedTUGame_and_empty_core`, augmented LP block system
   (`primalBlockMatrix`, `primalObjVec`, `primalRhs`), strong duality, equal dual-variable core
   membership (`equalDualAlloc_inCore_singleObjGame`), and the `Fin 3` benchmark
   `exists_joint_singleObj_benchmark_fin3`.

## Source correspondence (`main.tex`, `arXiv:1303.7041v1`)

- Section 2.1 (lines 242–318): `coalitionRes`, `prodFeasibleSet`, `fracNum`, `fracDen`, `fracObj`,
  `transformedObj`, `charnesCooperQuotSet`, `transformedPosSet`, `charnesCooperEqSet`,
  `transformedLPSet`, `charnesCooperQuotSet_eq_transformedPosSet`,
  `schaible_transformed_max_of_frac_max`, `concaveOn_transformedObj`, `convex_transformedPosSet`,
  `schaible_eq_max_of_frac_max`, `exists_frac_max_not_transformedPos_max_of_neg`.
- Section 2.2 (lines 320–487): `primalOptVal`, `singleObjGame`, `singleObjGame_isBalancedTUGame`,
  `exists_inCore_singleObjGame`, `primalBlockMatrix`, `primalObjVec`, `primalRhs`,
  `equalDualAlloc_inCore_singleObjGame`.

## Formalization notes

1. **Schaible transformation without nonnegativity of the numerator** (Section 2.1, lines 313–318):
   omits `∃ ξ ∈ Δ, N(ξ) ≥ 0` while using `d y + d₀ t ≤ 1` in the homogenized inequality LP. When
   `N(x) < 0` on `Δ`, no `(t, y)` with `t > 0` maximizes `c y + c₀ t` under `d y + d₀ t ≤ 1`, and
   the closure attains `0` (`exists_frac_max_not_transformedPos_max_of_neg`); equality
   normalization `d y + d₀ t = 1` restores equivalence (`schaible_eq_max_of_frac_max`).
2. **Omitted nonnegative endowment hypothesis** (Section 2.1–2.2, lines 244–246, 341–390):
   `b^i ≥ 0` is needed for `b(S) ≤ b(N)` and `A y(S) ≤ t(S) b(N)`; negative entries in `b 1`
   can yield a non-balanced game with empty core even when every coalition has nonempty compact
   feasible set, positive denominator, nonnegative numerator, and `γ > max (γ*, n)`
   (`exists_neg_endowment_not_isBalancedTUGame_and_empty_core`).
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

/-! ### 1. Fractional linear production model and Schaible transformations -/

section FractionalProductionModel

/-- Total endowment vector `b(S)` of coalition `S : Finset N`. -/
def coalitionRes {N m : Type*} (b : N → m → ℝ) (S : Finset N) : m → ℝ :=
  fun k ↦ ∑ i ∈ S, b i k

lemma coalitionRes_def {N m : Type*} (b : N → m → ℝ) (S : Finset N) :
    coalitionRes b S = fun k ↦ ∑ i ∈ S, b i k := rfl

@[simp, grind =]
lemma coalitionRes_apply {N m : Type*} (b : N → m → ℝ) (S : Finset N) (k : m) :
    coalitionRes b S k = ∑ i ∈ S, b i k := rfl

@[simp]
lemma coalitionRes_empty {N m : Type*} (b : N → m → ℝ) : coalitionRes b ∅ = 0 := by
  ext k; simp

/-- Under nonnegative player endowments, `coalitionRes b` is monotone with respect to coalition
inclusion. -/
theorem coalitionRes_mono_of_nonneg {N m : Type*} {b : N → m → ℝ} (hb : ∀ i : N, 0 ≤ b i)
    {S T : Finset N} (hST : S ⊆ T) : coalitionRes b S ≤ coalitionRes b T := fun k ↦
  Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hb i k

/-- Weighted coalitional resource sums over any balanced collection equal the grand-coalition
endowment `coalitionRes b Finset.univ`. -/
theorem sum_balanced_coalitionRes {N m : Type*} [Fintype N] {B : Finset (Finset N)}
    {γ : Finset N → ℝ} (hB : IsBalancedCollection B γ) (b : N → m → ℝ) :
    ∑ S ∈ B, γ S • coalitionRes b S = coalitionRes b Finset.univ := by
  classical
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coalitionRes_apply]
  calc ∑ S ∈ B, γ S * ∑ i ∈ S, b i k
      = ∑ S ∈ B, ∑ i : N, (if i ∈ S then γ S * b i k else 0) :=
        Finset.sum_congr rfl fun S _ ↦ by
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ i : N, (∑ S ∈ B with i ∈ S, γ S) * b i k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ i : N, b i k := Finset.sum_congr rfl fun i _ ↦ by rw [hB.sum_eq i, one_mul]

/-- Production feasible set `{x | A *ᵥ x ≤ bS ∧ 0 ≤ x}`. -/
def prodFeasibleSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ) :
    Set (p → ℝ) := {x | A *ᵥ x ≤ bS ∧ 0 ≤ x}

lemma prodFeasibleSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ) :
    prodFeasibleSet A bS = {x | A *ᵥ x ≤ bS ∧ 0 ≤ x} := rfl

@[simp, grind =]
lemma mem_prodFeasibleSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {x : p → ℝ} : x ∈ prodFeasibleSet A bS ↔ A *ᵥ x ≤ bS ∧ 0 ≤ x := .rfl

/-- Convexity of the linear production polyhedron `prodFeasibleSet A bS`. -/
theorem convex_prodFeasibleSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ) :
    Convex ℝ (prodFeasibleSet A bS) := by
  rintro x ⟨hAx, hx0⟩ y ⟨hAy, hy0⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, add_nonneg (smul_nonneg ha hx0) (smul_nonneg hb hy0)⟩
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * (A *ᵥ x) i + b * (A *ᵥ y) i
      ≤ a * bS i + b * bS i :=
        add_le_add (mul_le_mul_of_nonneg_left (hAx i) ha) (mul_le_mul_of_nonneg_left (hAy i) hb)
    _ = bS i := by linear_combination bS i * hab

/-- Linear numerator `c ⬝ᵥ x + c₀` of the fractional production objective. -/
def fracNum {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (x : p → ℝ) : ℝ := c ⬝ᵥ x + c₀
lemma fracNum_def {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (x : p → ℝ) :
    fracNum c c₀ x = c ⬝ᵥ x + c₀ := rfl
@[simp, grind =] lemma fracNum_apply {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (x : p → ℝ) :
    fracNum c c₀ x = c ⬝ᵥ x + c₀ := rfl

/-- Linear denominator `d ⬝ᵥ x + d₀` of the fractional production objective. -/
def fracDen {p : Type*} [Fintype p] (d : p → ℝ) (d₀ : ℝ) (x : p → ℝ) : ℝ := d ⬝ᵥ x + d₀
lemma fracDen_def {p : Type*} [Fintype p] (d : p → ℝ) (d₀ : ℝ) (x : p → ℝ) :
    fracDen d d₀ x = d ⬝ᵥ x + d₀ := rfl
@[simp, grind =] lemma fracDen_apply {p : Type*} [Fintype p] (d : p → ℝ) (d₀ : ℝ) (x : p → ℝ) :
    fracDen d d₀ x = d ⬝ᵥ x + d₀ := rfl

/-- Fractional linear production objective `(c ⬝ᵥ x + c₀) / (d ⬝ᵥ x + d₀)`. -/
noncomputable def fracObj {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ)
    (x : p → ℝ) : ℝ := fracNum c c₀ x / fracDen d d₀ x
lemma fracObj_def {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ)
    (x : p → ℝ) : fracObj c c₀ d d₀ x = fracNum c c₀ x / fracDen d d₀ x := rfl
@[simp, grind =] lemma fracObj_apply {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ)
    (d₀ : ℝ) (x : p → ℝ) : fracObj c c₀ d d₀ x = fracNum c c₀ x / fracDen d d₀ x := rfl

/-- Homogenized Charnes–Cooper linear objective `c ⬝ᵥ y + c₀ * t` on `ℝ × (p → ℝ)`. -/
def transformedObj {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (ty : ℝ × (p → ℝ)) : ℝ :=
  c ⬝ᵥ ty.2 + c₀ * ty.1
lemma transformedObj_def {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) (ty : ℝ × (p → ℝ)) :
    transformedObj c c₀ ty = c ⬝ᵥ ty.2 + c₀ * ty.1 := rfl
@[simp, grind =] lemma transformedObj_apply {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ)
    (ty : ℝ × (p → ℝ)) : transformedObj c c₀ ty = c ⬝ᵥ ty.2 + c₀ * ty.1 := rfl

/-- Intermediate Charnes–Cooper quotient feasible set with `0 < t` and un-cleared `t⁻¹ • y`. -/
noncomputable def charnesCooperQuotSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) : Set (ℝ × (p → ℝ)) :=
  {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ ty.1 * fracDen d d₀ (ty.1⁻¹ • ty.2) ≤ 1 ∧
    A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0}

lemma charnesCooperQuotSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) :
    charnesCooperQuotSet A bS d d₀ =
      {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ ty.1 * fracDen d d₀ (ty.1⁻¹ • ty.2) ≤ 1 ∧
        A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0} := rfl

@[simp, grind =]
lemma mem_charnesCooperQuotSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ}
    {bS : m → ℝ} {d : p → ℝ} {d₀ : ℝ} {ty : ℝ × (p → ℝ)} :
    ty ∈ charnesCooperQuotSet A bS d d₀ ↔
      0 < ty.1 ∧ 0 ≤ ty.2 ∧ ty.1 * fracDen d d₀ (ty.1⁻¹ • ty.2) ≤ 1 ∧
        A *ᵥ (ty.1⁻¹ • ty.2) - bS ≤ 0 := .rfl

/-- Homogenized Charnes–Cooper positive-`t` feasible set with `0 < t` and `d ⬝ᵥ y + d₀ * t ≤ 1`. -/
def transformedPosSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) : Set (ℝ × (p → ℝ)) :=
  {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 ≤ 1 ∧ A *ᵥ ty.2 - ty.1 • bS ≤ 0}

lemma transformedPosSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) :
    transformedPosSet A bS d d₀ =
      {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 ≤ 1 ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0} := rfl

@[simp, grind =]
lemma mem_transformedPosSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {d : p → ℝ} {d₀ : ℝ} {ty : ℝ × (p → ℝ)} :
    ty ∈ transformedPosSet A bS d d₀ ↔
      0 < ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 ≤ 1 ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0 := .rfl

/-- Equality-normalized Charnes–Cooper feasible set with `0 < t` and `d ⬝ᵥ y + d₀ * t = 1`. -/
def charnesCooperEqSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) : Set (ℝ × (p → ℝ)) :=
  {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 = 1 ∧ A *ᵥ ty.2 - ty.1 • bS ≤ 0}

lemma charnesCooperEqSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) :
    charnesCooperEqSet A bS d d₀ =
      {ty | 0 < ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 = 1 ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0} := rfl

@[simp, grind =]
lemma mem_charnesCooperEqSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {d : p → ℝ} {d₀ : ℝ} {ty : ℝ × (p → ℝ)} :
    ty ∈ charnesCooperEqSet A bS d d₀ ↔
      0 < ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 = 1 ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0 := .rfl

/-- Closed transformed LP feasible set `P(S)` with `0 ≤ t`. -/
def transformedLPSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) : Set (ℝ × (p → ℝ)) :=
  {ty | 0 ≤ ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 ≤ 1 ∧ A *ᵥ ty.2 - ty.1 • bS ≤ 0}

lemma transformedLPSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) :
    transformedLPSet A bS d d₀ =
      {ty | 0 ≤ ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 ≤ 1 ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0} := rfl

@[simp, grind =]
lemma mem_transformedLPSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {d : p → ℝ} {d₀ : ℝ} {ty : ℝ × (p → ℝ)} :
    ty ∈ transformedLPSet A bS d d₀ ↔
      0 ≤ ty.1 ∧ 0 ≤ ty.2 ∧ d ⬝ᵥ ty.2 + d₀ * ty.1 ≤ 1 ∧
        A *ᵥ ty.2 - ty.1 • bS ≤ 0 := .rfl

/-- The origin `(0, 0)` belongs to `transformedLPSet A bS d d₀` for all `A, bS, d, d₀`. -/
theorem zero_mem_transformedLPSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) : ((0 : ℝ), (0 : p → ℝ)) ∈ transformedLPSet A bS d d₀ :=
  ⟨le_rfl, le_rfl, by simp, by simp⟩

/-- Clearing `0 < t` identifies `charnesCooperQuotSet` with `transformedPosSet`. -/
theorem charnesCooperQuotSet_eq_transformedPosSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) :
    charnesCooperQuotSet A bS d d₀ = transformedPosSet A bS d d₀ := by
  ext ⟨t, y⟩
  simp only [mem_charnesCooperQuotSet_iff, mem_transformedPosSet_iff, fracDen_apply]
  refine and_congr_right fun ht ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [show t * (d ⬝ᵥ (t⁻¹ • y) + d₀) = d ⬝ᵥ y + d₀ * t by
      rw [dotProduct_smul, smul_eq_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul,
        mul_comm t d₀]]
  · constructor <;> intro h i <;> have hi := h i <;>
      simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
        sub_nonpos] at hi ⊢
    · have hm := mul_le_mul_of_nonneg_left hi ht.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hm
    · have hm := mul_le_mul_of_nonneg_left hi (inv_pos.mpr ht).le
      rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hm

/-- For `0 < t`, scaling `fracNum c c₀ (t⁻¹ • y)` by `t` recovers `transformedObj c c₀ (t, y)`. -/
theorem mul_fracNum_inv_smul_eq_transformedObj {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ)
    {t : ℝ} (y : p → ℝ) (ht : 0 < t) :
    t * fracNum c c₀ (t⁻¹ • y) = transformedObj c c₀ (t, y) := by
  simp only [fracNum_apply, transformedObj_apply, dotProduct_smul, smul_eq_mul]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_comm t c₀]

private lemma inv_smul_mem_prodFeasibleSet {m p : Type*} [Fintype p] {A : Matrix m p ℝ}
    {bS : m → ℝ} {t : ℝ} {y : p → ℝ} (ht : 0 < t) (hy0 : 0 ≤ y)
    (hAy : A *ᵥ y - t • bS ≤ 0) : t⁻¹ • y ∈ prodFeasibleSet A bS := by
  refine ⟨fun i ↦ ?_, smul_nonneg (inv_pos.mpr ht).le hy0⟩
  have hAyi := hAy i
  simp only [Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    sub_nonpos] at hAyi ⊢
  have hm := mul_le_mul_of_nonneg_left hAyi (inv_pos.mpr ht).le
  rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hm

private lemma mul_fracDen_inv_smul_eq {p : Type*} [Fintype p] (d : p → ℝ) (d₀ : ℝ) {t : ℝ}
    (y : p → ℝ) (ht : 0 < t) : t * fracDen d d₀ (t⁻¹ • y) = d ⬝ᵥ y + d₀ * t := by
  simp only [fracDen_apply, dotProduct_smul, smul_eq_mul]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_comm t d₀]

/-- **Schaible's inequality-form transformation theorem**: when `0 < fracDen` on `prodFeasibleSet`
and some feasible `ξ` satisfies `0 ≤ fracNum c c₀ ξ`, a maximizer `xStar` of `fracObj` maps via
`tStar = (fracDen d d₀ xStar)⁻¹` and `yStar = tStar • xStar` to a global maximizer of
`transformedObj` on both `transformedPosSet` and `transformedLPSet` with equal value. -/
theorem schaible_transformed_max_of_frac_max {m p : Type*} [Fintype p] {A : Matrix m p ℝ}
    {bS : m → ℝ} {c d : p → ℝ} {c₀ d₀ : ℝ} {xStar : p → ℝ}
    (hDen : ∀ x ∈ prodFeasibleSet A bS, 0 < fracDen d d₀ x)
    (hNum : ∃ ξ ∈ prodFeasibleSet A bS, 0 ≤ fracNum c c₀ ξ)
    (hxStar : xStar ∈ prodFeasibleSet A bS)
    (hMax : IsMaxOn (fracObj c c₀ d d₀) (prodFeasibleSet A bS) xStar) :
    let tStar := (fracDen d d₀ xStar)⁻¹
    let yStar := tStar • xStar
    0 < tStar ∧ tStar⁻¹ • yStar = xStar ∧
      transformedObj c c₀ (tStar, yStar) = fracObj c c₀ d d₀ xStar ∧
      IsMaxOn (transformedObj c c₀) (transformedPosSet A bS d d₀) (tStar, yStar) ∧
      IsMaxOn (transformedObj c c₀) (transformedLPSet A bS d d₀) (tStar, yStar) := by
  intro tStar yStar
  have hdenStar : 0 < fracDen d d₀ xStar := hDen xStar hxStar
  have htStar : 0 < tStar := inv_pos.mpr hdenStar
  have hobj_eq : transformedObj c c₀ (tStar, yStar) = fracObj c c₀ d d₀ xStar := by
    simp only [transformedObj_apply, fracObj_apply, fracNum_apply, yStar, dotProduct_smul,
      smul_eq_mul, tStar]
    rw [div_eq_inv_mul]; ring
  have hmax_nonneg : 0 ≤ fracObj c c₀ d d₀ xStar := by
    obtain ⟨ξ, hξ, hξ0⟩ := hNum
    exact (div_nonneg hξ0 (hDen ξ hξ).le).trans (hMax hξ)
  have hboundLP : ∀ ty ∈ transformedLPSet A bS d d₀,
      transformedObj c c₀ ty ≤ transformedObj c c₀ (tStar, yStar) := by
    rintro ⟨t, y⟩ ⟨ht, hy0, hdy, hAy⟩
    rw [hobj_eq]
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hxsum : xStar + y ∈ prodFeasibleSet A bS := by
        refine ⟨fun i ↦ ?_, add_nonneg hxStar.2 hy0⟩
        have hAyi := hAy i
        simp only [zero_smul, sub_zero, Pi.zero_apply] at hAyi
        rw [Matrix.mulVec_add, Pi.add_apply]
        exact add_le_of_le_of_nonpos (hxStar.1 i) hAyi
      have hle' : fracNum c c₀ (xStar + y) ≤
          fracObj c c₀ d d₀ xStar * fracDen d d₀ (xStar + y) :=
        (div_le_iff₀ (hDen (xStar + y) hxsum)).mp (hMax hxsum)
      have hnum_split : fracNum c c₀ (xStar + y) = fracNum c c₀ xStar + c ⬝ᵥ y := by
        simp [dotProduct_add]; ring
      have hden_split : fracDen d d₀ (xStar + y) = fracDen d d₀ xStar + d ⬝ᵥ y := by
        simp [dotProduct_add]; ring
      have hstar_mul : fracObj c c₀ d d₀ xStar * fracDen d d₀ xStar = fracNum c c₀ xStar := by
        simp only [fracObj_apply]; exact div_mul_cancel₀ _ hdenStar.ne'
      rw [hnum_split, hden_split, mul_add, hstar_mul] at hle'
      have hdy0 : d ⬝ᵥ y ≤ 1 := by simpa only [mul_zero, add_zero] using hdy
      have hcy : c ⬝ᵥ y ≤ fracObj c c₀ d d₀ xStar * (d ⬝ᵥ y) := by linarith
      calc transformedObj c c₀ (0, y) = c ⬝ᵥ y := by simp
        _ ≤ fracObj c c₀ d d₀ xStar * (d ⬝ᵥ y) := hcy
        _ ≤ fracObj c c₀ d d₀ xStar * 1 := mul_le_mul_of_nonneg_left hdy0 hmax_nonneg
        _ = fracObj c c₀ d d₀ xStar := mul_one _
    · have hx_mem := inv_smul_mem_prodFeasibleSet ht_pos hy0 hAy
      have hle : fracNum c c₀ (t⁻¹ • y) ≤ fracObj c c₀ d d₀ xStar * fracDen d d₀ (t⁻¹ • y) :=
        (div_le_iff₀ (hDen _ hx_mem)).mp (hMax hx_mem)
      have hmul : t * fracNum c c₀ (t⁻¹ • y) ≤
          fracObj c c₀ d d₀ xStar * (t * fracDen d d₀ (t⁻¹ • y)) := by
        have h1 := mul_le_mul_of_nonneg_left hle ht_pos.le; linarith
      rw [← mul_fracNum_inv_smul_eq_transformedObj c c₀ y ht_pos]
      exact hmul.trans (by
        rw [mul_fracDen_inv_smul_eq d d₀ y ht_pos]
        exact (mul_le_mul_of_nonneg_left hdy hmax_nonneg).trans_eq (mul_one _))
  exact ⟨htStar, inv_smul_smul₀ htStar.ne' xStar, hobj_eq,
    isMaxOn_iff.mpr fun ty hty ↦ hboundLP ty ⟨hty.1.le, hty.2⟩, isMaxOn_iff.mpr hboundLP⟩

/-- Concavity of the linear objective `transformedObj c c₀` on `Set.univ`. -/
theorem concaveOn_transformedObj {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ) :
    ConcaveOn ℝ Set.univ (transformedObj c c₀) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [transformedObj_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, dotProduct_add, dotProduct_smul]
  ring_nf; rfl

/-- Convexity of the positive-`t` homogenized feasible set `transformedPosSet A bS d d₀`. -/
theorem convex_transformedPosSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) : Convex ℝ (transformedPosSet A bS d d₀) := by
  rintro ⟨t₁, y₁⟩ ⟨ht₁, hy₁, hd₁, hA₁⟩ ⟨t₂, y₂⟩ ⟨ht₂, hy₂, hd₂, hA₂⟩ a b ha hb hab
  refine ⟨?_, add_nonneg (smul_nonneg ha hy₁) (smul_nonneg hb hy₂), ?_, fun i ↦ ?_⟩
  · rcases ha.eq_or_lt with rfl | ha_pos
    · simpa [show b = 1 by linarith] using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      dotProduct_add, dotProduct_smul]; nlinarith
  · have h1 := hA₁ i; have h2 := hA₂ i
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, sub_nonpos] at h1 h2 ⊢; nlinarith

/-- Convexity of the closed homogenized feasible set `transformedLPSet A bS d d₀`. -/
theorem convex_transformedLPSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) : Convex ℝ (transformedLPSet A bS d d₀) := by
  rintro ⟨t₁, y₁⟩ ⟨ht₁, hy₁, hd₁, hA₁⟩ ⟨t₂, y₂⟩ ⟨ht₂, hy₂, hd₂, hA₂⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂),
    add_nonneg (smul_nonneg ha hy₁) (smul_nonneg hb hy₂), ?_, fun i ↦ ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      dotProduct_add, dotProduct_smul]; nlinarith
  · have h1 := hA₁ i; have h2 := hA₂ i
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, sub_nonpos] at h1 h2 ⊢; nlinarith

/-- Convexity of the equality-normalized Charnes–Cooper set `charnesCooperEqSet A bS d d₀`. -/
theorem convex_charnesCooperEqSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (d : p → ℝ) (d₀ : ℝ) : Convex ℝ (charnesCooperEqSet A bS d d₀) := by
  rintro ⟨t₁, y₁⟩ ⟨ht₁, hy₁, hd₁, hA₁⟩ ⟨t₂, y₂⟩ ⟨ht₂, hy₂, hd₂, hA₂⟩ a b ha hb hab
  refine ⟨?_, add_nonneg (smul_nonneg ha hy₁) (smul_nonneg hb hy₂), ?_, fun i ↦ ?_⟩
  · rcases ha.eq_or_lt with rfl | ha_pos
    · simpa [show b = 1 by linarith] using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      dotProduct_add, dotProduct_smul]; linear_combination a * hd₁ + b * hd₂ + hab
  · have h1 := hA₁ i; have h2 := hA₂ i
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, sub_nonpos] at h1 h2 ⊢; nlinarith

/-- Repaired equality-constrained Charnes–Cooper theorem (without `∃ ξ ∈ Δ, N(ξ) ≥ 0`). -/
theorem schaible_eq_max_of_frac_max {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {c d : p → ℝ} {c₀ d₀ : ℝ} {xStar : p → ℝ}
    (hDen : ∀ x ∈ prodFeasibleSet A bS, 0 < fracDen d d₀ x)
    (hxStar : xStar ∈ prodFeasibleSet A bS)
    (hMax : IsMaxOn (fracObj c c₀ d d₀) (prodFeasibleSet A bS) xStar) :
    let tStar := (fracDen d d₀ xStar)⁻¹
    let yStar := tStar • xStar
    0 < tStar ∧ tStar⁻¹ • yStar = xStar ∧
      transformedObj c c₀ (tStar, yStar) = fracObj c c₀ d d₀ xStar ∧
      IsMaxOn (transformedObj c c₀) (charnesCooperEqSet A bS d d₀) (tStar, yStar) := by
  intro tStar yStar
  have htStar : 0 < tStar := inv_pos.mpr (hDen xStar hxStar)
  have hobj_eq : transformedObj c c₀ (tStar, yStar) = fracObj c c₀ d d₀ xStar := by
    simp only [transformedObj_apply, fracObj_apply, fracNum_apply, yStar, dotProduct_smul,
      smul_eq_mul, tStar]
    rw [div_eq_inv_mul]; ring
  refine ⟨htStar, inv_smul_smul₀ htStar.ne' xStar, hobj_eq, isMaxOn_iff.mpr ?_⟩
  rintro ⟨t, y⟩ ⟨ht, hy0, hdy, hAy⟩
  rw [hobj_eq]
  have hx_mem := inv_smul_mem_prodFeasibleSet ht hy0 hAy
  have hle : fracNum c c₀ (t⁻¹ • y) ≤ fracObj c c₀ d d₀ xStar * fracDen d d₀ (t⁻¹ • y) :=
    (div_le_iff₀ (hDen _ hx_mem)).mp (hMax hx_mem)
  have htd : t * fracDen d d₀ (t⁻¹ • y) = 1 := by
    rw [mul_fracDen_inv_smul_eq d d₀ y ht, hdy]
  rw [← mul_fracNum_inv_smul_eq_transformedObj c c₀ y ht]
  calc t * fracNum c c₀ (t⁻¹ • y)
      ≤ t * (fracObj c c₀ d d₀ xStar * fracDen d d₀ (t⁻¹ • y)) :=
        mul_le_mul_of_nonneg_left hle ht.le
    _ = fracObj c c₀ d d₀ xStar * (t * fracDen d d₀ (t⁻¹ • y)) := by ring
    _ = fracObj c c₀ d d₀ xStar := by rw [htd, mul_one]

/-- Counterexample showing that without `∃ ξ ∈ Δ, N(ξ) ≥ 0`, the inequality-constrained
homogenized problem can fail to attain a maximum on `transformedPosSet` and attain `0 ≠ -1` on
`transformedLPSet`. -/
theorem exists_frac_max_not_transformedPos_max_of_neg :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (bS : Fin 1 → ℝ) (c : Fin 1 → ℝ) (c₀ : ℝ)
      (d : Fin 1 → ℝ) (d₀ : ℝ) (xStar : Fin 1 → ℝ),
      (prodFeasibleSet A bS).Nonempty ∧ IsCompact (prodFeasibleSet A bS) ∧
        (∀ x ∈ prodFeasibleSet A bS, 0 < fracDen d d₀ x) ∧
        xStar ∈ prodFeasibleSet A bS ∧
        IsMaxOn (fracObj c c₀ d d₀) (prodFeasibleSet A bS) xStar ∧
        fracObj c c₀ d d₀ xStar = -1 ∧
        (¬ ∃ ty ∈ transformedPosSet A bS d d₀,
          IsMaxOn (transformedObj c c₀) (transformedPosSet A bS d d₀) ty) ∧
        IsMaxOn (transformedObj c c₀) (transformedLPSet A bS d d₀) (0, 0) ∧
        transformedObj c c₀ (0, 0) = 0 ∧
        transformedObj c c₀ (0, 0) ≠ fracObj c c₀ d d₀ xStar := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let bS : Fin 1 → ℝ := fun _ ↦ 1
  let c : Fin 1 → ℝ := 0; let c₀ : ℝ := -1; let d : Fin 1 → ℝ := 0; let d₀ : ℝ := 1
  let xStar : Fin 1 → ℝ := 0
  have hx0_mem : (0 : Fin 1 → ℝ) ∈ prodFeasibleSet A bS := ⟨fun _ ↦ by simp [A, bS], le_rfl⟩
  refine ⟨A, bS, c, c₀, d, d₀, xStar, ⟨0, hx0_mem⟩, ?_, fun x _ ↦ by simp [fracDen, d, d₀],
    hx0_mem, isMaxOn_iff.mpr fun x _ ↦ by simp [fracObj, fracNum, fracDen, c, c₀, d, d₀, xStar],
    by simp [fracObj, fracNum, fracDen, c, c₀, d, d₀, xStar], ?_,
    isMaxOn_iff.mpr fun ⟨t, y⟩ ⟨ht, _⟩ ↦ by
      simp only [transformedObj_apply, c, c₀, zero_dotProduct, zero_add]; linarith,
    by simp [transformedObj, c, c₀],
    by simp [transformedObj, fracObj, fracNum, fracDen, c, c₀, d, d₀, xStar]⟩
  · have hEq : prodFeasibleSet A bS = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [mem_prodFeasibleSet_iff, A, bS, Matrix.one_mulVec, Set.mem_univ_pi,
        Set.mem_Icc, Pi.le_def, Pi.zero_apply]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩
    rw [hEq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  · rintro ⟨⟨t, y⟩, ⟨ht, _, hdy, _⟩, hmax⟩
    have hhalf : (t / 2, (0 : Fin 1 → ℝ)) ∈ transformedPosSet A bS d d₀ :=
      ⟨half_pos ht, le_rfl,
        by have ht1 : t ≤ 1 := by simpa [d, d₀] using hdy
           simp only [d, d₀, dotProduct_zero, zero_add, one_mul]; linarith,
        fun i ↦ by
          simp only [Matrix.mulVec_zero, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
            zero_sub, Left.neg_nonpos_iff]
          exact mul_nonneg (half_pos ht).le (by simp [bS])⟩
    have hle := isMaxOn_iff.mp hmax (t / 2, 0) hhalf
    simp only [transformedObj_apply, c, c₀, zero_dotProduct, zero_add] at hle
    linarith

private lemma isClosed_prodFeasibleSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) : IsClosed (prodFeasibleSet A bS) := by
  have h1 : IsClosed {x : p → ℝ | A *ᵥ x ≤ bS} := by
    rw [show {x : p → ℝ | A *ᵥ x ≤ bS} = ⋂ i : m, {x : p → ℝ | (A *ᵥ x) i ≤ bS i} by
      ext x; simp [Pi.le_def]]
    exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_sum_finset Finset.univ _ fun j _ ↦ continuous_const.mul (continuous_apply j))
      continuous_const
  have h2 : IsClosed {x : p → ℝ | (0 : p → ℝ) ≤ x} := by
    rw [show {x : p → ℝ | (0 : p → ℝ) ≤ x} = ⋂ j : p, {x : p → ℝ | 0 ≤ x j} by
      ext x; simp [Pi.le_def]]
    exact isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j)
  exact h1.inter h2

private lemma isClosed_transformedLPSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) : IsClosed (transformedLPSet A bS d d₀) := by
  have h1 : IsClosed {ty : ℝ × (p → ℝ) | 0 ≤ ty.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {ty : ℝ × (p → ℝ) | 0 ≤ ty.2} := by
    rw [show {ty : ℝ × (p → ℝ) | 0 ≤ ty.2} = ⋂ j : p, {ty : ℝ × (p → ℝ) | 0 ≤ ty.2 j} by
      ext ty; simp [Pi.le_def]]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp continuous_snd)
  have h3 : IsClosed {ty : ℝ × (p → ℝ) | d ⬝ᵥ ty.2 + d₀ * ty.1 ≤ 1} :=
    isClosed_le ((continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
      (continuous_const.mul continuous_fst)) continuous_const
  have h4 : IsClosed {ty : ℝ × (p → ℝ) | A *ᵥ ty.2 - ty.1 • bS ≤ 0} := by
    rw [show {ty : ℝ × (p → ℝ) | A *ᵥ ty.2 - ty.1 • bS ≤ 0} =
        ⋂ i : m, {ty : ℝ × (p → ℝ) | (A *ᵥ ty.2) i - ty.1 * bS i ≤ 0} by
      ext ty; simp [Pi.le_def]]
    exact isClosed_iInter fun i ↦ isClosed_le ((continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).sub
      (continuous_fst.mul continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Compactness of `transformedLPSet A bS d d₀` when `prodFeasibleSet A bS` is nonempty,
bounded, and has strictly positive denominator throughout. -/
theorem isCompact_transformedLPSet {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {d : p → ℝ} {d₀ : ℝ} (hne : (prodFeasibleSet A bS).Nonempty)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A bS))
    (hDen : ∀ x ∈ prodFeasibleSet A bS, 0 < fracDen d d₀ x) :
    IsCompact (transformedLPSet A bS d d₀) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.exists_norm_le
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hbound_x : ∀ x ∈ prodFeasibleSet A bS, ∀ j : p, x j ∈ Set.Icc (-R) R := fun x hx j ↦
    abs_le.mp ((Real.norm_eq_abs _ ▸ norm_le_pi_norm x j).trans
      ((hR₀ x hx).trans (le_max_left R₀ 0)))
  have hcomp_prod : IsCompact (prodFeasibleSet A bS) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      (isClosed_prodFeasibleSet A bS) fun x hx j _ ↦ hbound_x x hx j
  have hcont_den : Continuous (fracDen d d₀) :=
    (continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul (continuous_apply j)).add continuous_const
  obtain ⟨x_min, hx_min, hmin⟩ := hcomp_prod.exists_isMinOn hne hcont_den.continuousOn
  let δ : ℝ := fracDen d d₀ x_min
  have hδ : 0 < δ := hDen x_min hx_min
  have hsub : transformedLPSet A bS d d₀ ⊆
      Set.Icc 0 δ⁻¹ ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc 0 (δ⁻¹ * R) := by
    rintro ⟨t, y⟩ ⟨ht, hy0, hdy, hAy⟩
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hy_zero : y = 0 := by
        ext j; by_contra hj_ne
        have hj_pos : 0 < y j := lt_of_le_of_ne (hy0 j) (Ne.symm hj_ne)
        obtain ⟨x₀, hx₀⟩ := hne
        let s : ℝ := (R + 1) / y j
        have hs : 0 < s := div_pos (by linarith) hj_pos
        have hx_ray : x₀ + s • y ∈ prodFeasibleSet A bS := by
          refine ⟨fun i ↦ ?_, add_nonneg hx₀.2 (smul_nonneg hs.le hy0)⟩
          have hAyi := hAy i
          simp only [zero_smul, sub_zero, Pi.zero_apply] at hAyi
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_le_of_le_of_nonpos (hx₀.1 i) (mul_nonpos_of_nonneg_of_nonpos hs.le hAyi)
        have hle := (hbound_x (x₀ + s • y) hx_ray j).2
        have hx₀j : 0 ≤ x₀ j := hx₀.2 j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, s, div_mul_cancel₀ _ hj_pos.ne']
          at hle
        linarith
      subst hy_zero
      exact ⟨⟨le_rfl, (inv_pos.mpr hδ).le⟩,
        fun j _ ↦ ⟨le_rfl, mul_nonneg (inv_pos.mpr hδ).le hR_nonneg⟩⟩
    · have hx_mem := inv_smul_mem_prodFeasibleSet ht_pos hy0 hAy
      have htd : t * fracDen d d₀ (t⁻¹ • y) ≤ 1 :=
        (mul_fracDen_inv_smul_eq d d₀ y ht_pos).symm ▸ hdy
      have ht_le : t ≤ δ⁻¹ := calc
        t = (t * δ) / δ := by field_simp [hδ.ne']
        _ ≤ 1 / δ := div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hmin hx_mem) ht_pos.le).trans htd) hδ.le
        _ = δ⁻¹ := one_div δ
      refine ⟨⟨ht_pos.le, ht_le⟩, fun j _ ↦ ⟨hy0 j, ?_⟩⟩
      have hyj : (t, y).2 j = t * (t⁻¹ • y) j := by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      rw [hyj]
      exact mul_le_mul ht_le (hbound_x _ hx_mem j).2 (smul_nonneg (inv_pos.mpr ht_pos).le hy0 j)
        (inv_pos.mpr hδ).le
  exact (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset
    (isClosed_transformedLPSet A bS d d₀) hsub

/-- Compactness and attainment on `transformedLPSet A bS d d₀`. -/
theorem isCompact_transformedLPSet_of_isBounded {m p : Type*} [Fintype p] {A : Matrix m p ℝ}
    {bS : m → ℝ} {d : p → ℝ} {d₀ : ℝ} (c : p → ℝ) (c₀ : ℝ)
    (hne : (prodFeasibleSet A bS).Nonempty)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A bS))
    (hDen : ∀ x ∈ prodFeasibleSet A bS, 0 < fracDen d d₀ x) :
    IsCompact (transformedLPSet A bS d d₀) ∧
      ∃ ty ∈ transformedLPSet A bS d d₀,
        IsMaxOn (transformedObj c c₀) (transformedLPSet A bS d d₀) ty := by
  have hcomp := isCompact_transformedLPSet hne hbdd hDen
  have hcont : Continuous (transformedObj c c₀) :=
    (continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
      (continuous_const.mul continuous_fst)
  exact ⟨hcomp, hcomp.exists_isMaxOn ⟨(0, 0), zero_mem_transformedLPSet A bS d d₀⟩
    hcont.continuousOn⟩

end FractionalProductionModel

/-! ### 2. Single-objective cooperative game, balancedness, LP dual, and core payoff -/

section SingleObjectiveCooperativeGame

/-- Optimal objective value of the transformed LP `P(S)`. -/
noncomputable def primalOptVal {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ) : ℝ :=
  sSup (transformedObj c c₀ '' transformedLPSet A bS d d₀)

lemma primalOptVal_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (bS : m → ℝ)
    (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ) :
    primalOptVal A bS c c₀ d d₀ = sSup (transformedObj c c₀ '' transformedLPSet A bS d d₀) := rfl

/-- When `transformedObj` is bounded above on `transformedLPSet`, `primalOptVal` is nonnegative
since `(0, 0)` is feasible with objective value `0`. -/
theorem primalOptVal_nonneg_of_bddAbove {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {c d : p → ℝ} {c₀ d₀ : ℝ}
    (hBdd : BddAbove (transformedObj c c₀ '' transformedLPSet A bS d d₀)) :
    0 ≤ primalOptVal A bS c c₀ d d₀ :=
  le_csSup hBdd ⟨(0, 0), zero_mem_transformedLPSet A bS d d₀, by simp⟩

/-- At any maximizer `ty ∈ transformedLPSet`, `primalOptVal` equals `transformedObj c c₀ ty`. -/
theorem primalOptVal_eq_of_isMaxOn {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {bS : m → ℝ}
    {c d : p → ℝ} {c₀ d₀ : ℝ} {ty : ℝ × (p → ℝ)}
    (hty : ty ∈ transformedLPSet A bS d d₀)
    (hMax : IsMaxOn (transformedObj c c₀) (transformedLPSet A bS d d₀) ty) :
    primalOptVal A bS c c₀ d d₀ = transformedObj c c₀ ty :=
  IsGreatest.csSup_eq ⟨⟨ty, hty, rfl⟩, by rintro _ ⟨ty', hty', rfl⟩; exact hMax hty'⟩

/-- Single-objective fractional linear production cooperative game `(N, V)`. -/
noncomputable def singleObjGame {N m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ)
    (γ : ℝ) (S : Finset N) : ℝ :=
  if ¬ S.Nonempty then 0
  else if S = Finset.univ then γ * primalOptVal A (coalitionRes b Finset.univ) c c₀ d d₀
  else primalOptVal A (coalitionRes b S) c c₀ d d₀

lemma singleObjGame_def {N m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ)
    (γ : ℝ) (S : Finset N) :
    singleObjGame A b c c₀ d d₀ γ S =
      (if ¬ S.Nonempty then 0
       else if S = Finset.univ then γ * primalOptVal A (coalitionRes b Finset.univ) c c₀ d d₀
       else primalOptVal A (coalitionRes b S) c c₀ d d₀) := rfl

@[simp]
theorem singleObjGame_empty {N m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ)
    (γ : ℝ) : singleObjGame A b c c₀ d d₀ γ ∅ = 0 := by simp [singleObjGame]

@[simp]
theorem singleObjGame_univ {N m p : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype p] (A : Matrix m p ℝ) (b : N → m → ℝ) (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ)
    (γ : ℝ) :
    singleObjGame A b c c₀ d d₀ γ Finset.univ =
      γ * primalOptVal A (coalitionRes b Finset.univ) c c₀ d d₀ := by
  simp [singleObjGame, Finset.univ_nonempty]

/-- Value of `singleObjGame` on a nonempty proper coalition `S ≠ Finset.univ`. -/
theorem singleObjGame_of_proper {N m p : Type*} [Fintype N] [DecidableEq N] [Fintype p]
    (A : Matrix m p ℝ) (b : N → m → ℝ) (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ) (d₀ : ℝ)
    (γ : ℝ) {S : Finset N} (hS : S.Nonempty) (hSne : S ≠ Finset.univ) :
    singleObjGame A b c c₀ d d₀ γ S = primalOptVal A (coalitionRes b S) c c₀ d d₀ := by
  simp [singleObjGame, hS, hSne]

/-- Evaluation of `singleObjGame` on a nonempty proper coalition at a maximizer `ty` of `P(S)`. -/
theorem singleObjGame_eq_transformedObj_of_isMaxOn {N m p : Type*} [Fintype N] [DecidableEq N]
    [Fintype p] (A : Matrix m p ℝ) (b : N → m → ℝ) (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ)
    (d₀ : ℝ) (γ : ℝ) {S : Finset N} (hS : S.Nonempty) (hSne : S ≠ Finset.univ)
    {ty : ℝ × (p → ℝ)} (hty : ty ∈ transformedLPSet A (coalitionRes b S) d d₀)
    (hMax : IsMaxOn (transformedObj c c₀) (transformedLPSet A (coalitionRes b S) d d₀) ty) :
    singleObjGame A b c c₀ d d₀ γ S = transformedObj c c₀ ty := by
  rw [singleObjGame_of_proper A b c c₀ d d₀ γ hS hSne, primalOptVal_eq_of_isMaxOn hty hMax]

/-- Evaluation of `singleObjGame` on `Finset.univ` at a maximizer `ty` of `P(N)`. -/
theorem singleObjGame_univ_eq_of_isMaxOn {N m p : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype p] (A : Matrix m p ℝ) (b : N → m → ℝ) (c : p → ℝ) (c₀ : ℝ) (d : p → ℝ)
    (d₀ : ℝ) (γ : ℝ) {ty : ℝ × (p → ℝ)}
    (hty : ty ∈ transformedLPSet A (coalitionRes b Finset.univ) d d₀)
    (hMax : IsMaxOn (transformedObj c c₀)
      (transformedLPSet A (coalitionRes b Finset.univ) d d₀) ty) :
    singleObjGame A b c c₀ d d₀ γ Finset.univ = γ * transformedObj c c₀ ty := by
  rw [singleObjGame_univ, primalOptVal_eq_of_isMaxOn hty hMax]

private lemma transformedLPSet_mono_b {m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    {b₁ b₂ : m → ℝ} (hb : b₁ ≤ b₂) (d : p → ℝ) (d₀ : ℝ) :
    transformedLPSet A b₁ d d₀ ⊆ transformedLPSet A b₂ d d₀ := by
  rintro ⟨t, y⟩ ⟨ht, hy0, hdy, hAy⟩
  refine ⟨ht, hy0, hdy, fun i ↦ ?_⟩
  have hi := hAy i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_nonpos] at hi ⊢
  exact hi.trans (mul_le_mul_of_nonneg_left (hb i) ht)

/-- Under nonnegative endowments, boundedness above of `P(N)`, and
`max (maxBalancedWeightSum N) (Fintype.card N) < γ`, `singleObjGame` is balanced. -/
theorem singleObjGame_isBalancedTUGame {N m p : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype p] {A : Matrix m p ℝ} {b : N → m → ℝ} {c d : p → ℝ} {c₀ d₀ γ : ℝ}
    (hb : ∀ i : N, 0 ≤ b i)
    (hBdd : BddAbove
      (transformedObj c c₀ '' transformedLPSet A (coalitionRes b Finset.univ) d d₀))
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ) :
    IsBalancedTUGame (singleObjGame A b c c₀ d d₀ γ) := by
  intro B w hB
  let vN := primalOptVal A (coalitionRes b Finset.univ) c c₀ d d₀
  have hvN_nonneg : 0 ≤ vN := primalOptVal_nonneg_of_bddAbove hBdd
  have hcard_lt : (Fintype.card N : ℝ) < γ := (le_max_right _ _).trans_lt hγ
  have hproper_le : ∀ S ∈ B.erase Finset.univ, singleObjGame A b c c₀ d d₀ γ S ≤ vN := by
    intro S hS
    rw [singleObjGame_of_proper A b c c₀ d d₀ γ (hB.nonempty (Finset.mem_of_mem_erase hS))
      (Finset.ne_of_mem_erase hS)]
    refine csSup_le ⟨0, (0, 0), zero_mem_transformedLPSet A (coalitionRes b S) d d₀, by simp⟩ ?_
    rintro _ ⟨ty, hty, rfl⟩
    exact le_csSup hBdd ⟨ty, transformedLPSet_mono_b A
      (coalitionRes_mono_of_nonneg hb (Finset.subset_univ S)) d d₀ hty, rfl⟩
  let cU : ℝ := if Finset.univ ∈ B then w Finset.univ else 0
  have hcU_le : cU ≤ 1 := by
    by_cases hU : Finset.univ ∈ B
    · simp only [cU, hU, ↓reduceIte]
      let i₀ : N := Classical.arbitrary N
      calc w Finset.univ
          ≤ ∑ S ∈ B with i₀ ∈ S, w S := Finset.single_le_sum
            (fun S hS ↦ (hB.pos (Finset.mem_filter.mp hS).1).le)
            (Finset.mem_filter.mpr ⟨hU, Finset.mem_univ i₀⟩)
        _ = 1 := hB.sum_eq i₀
    · simp [cU, hU]
  have hsum_erase : ∑ S ∈ B.erase Finset.univ, w S * singleObjGame A b c c₀ d d₀ γ S ≤
      γ * (1 - cU) * vN := calc
    ∑ S ∈ B.erase Finset.univ, w S * singleObjGame A b c c₀ d d₀ γ S
      ≤ ∑ S ∈ B.erase Finset.univ, w S * vN := Finset.sum_le_sum fun S hS ↦
          mul_le_mul_of_nonneg_left (hproper_le S hS) (hB.pos (Finset.mem_of_mem_erase hS)).le
    _ = (∑ S ∈ B.erase Finset.univ, w S) * vN := (Finset.sum_mul _ _ _).symm
    _ ≤ ((Fintype.card N : ℝ) * (1 - cU)) * vN := mul_le_mul_of_nonneg_right
          (sum_erase_univ_weights_le_of_isBalancedCollection hB) hvN_nonneg
    _ ≤ (γ * (1 - cU)) * vN := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard_lt.le (sub_nonneg.mpr hcU_le)) hvN_nonneg
  rw [singleObjGame_univ]
  by_cases hU : Finset.univ ∈ B
  · rw [← Finset.add_sum_erase B (fun S ↦ w S * singleObjGame A b c c₀ d d₀ γ S) hU,
      singleObjGame_univ]
    simp only [cU, hU, ↓reduceIte] at hsum_erase
    change w Finset.univ * (γ * vN) +
      ∑ S ∈ B.erase Finset.univ, w S * singleObjGame A b c c₀ d d₀ γ S ≤ γ * vN
    linarith
  · rw [Finset.erase_eq_of_notMem hU] at hsum_erase
    simp only [cU, hU, ↓reduceIte, sub_zero, mul_one] at hsum_erase
    exact hsum_erase

/-- Balancedness of `singleObjGame` when `prodFeasibleSet A (coalitionRes b Finset.univ)` is
bounded with strictly positive denominator throughout. -/
theorem singleObjGame_isBalancedTUGame_of_isBounded {N m p : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype p] {A : Matrix m p ℝ} {b : N → m → ℝ} {c d : p → ℝ} {c₀ d₀ γ : ℝ}
    (hb : ∀ i : N, 0 ≤ b i)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)))
    (hDen : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ), 0 < fracDen d d₀ x)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ) :
    IsBalancedTUGame (singleObjGame A b c c₀ d d₀ γ) := by
  have hne : (prodFeasibleSet A (coalitionRes b Finset.univ)).Nonempty :=
    ⟨0, fun k ↦ by simpa using Finset.sum_nonneg fun i _ ↦ hb i k, le_rfl⟩
  have hcomp := isCompact_transformedLPSet hne hbdd hDen
  have hcont : Continuous (transformedObj c c₀) :=
    (continuous_sum_finset Finset.univ _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
      (continuous_const.mul continuous_fst)
  exact singleObjGame_isBalancedTUGame hb (hcomp.image hcont).bddAbove hγ

/-- Counterexample showing that without `b i ≥ 0`, `singleObjGame` can fail balancedness and have
empty core despite nonempty compact feasible sets, positive denominators, nonnegative numerators,
and `max (maxBalancedWeightSum N) (Fintype.card N) < γ`. -/
theorem exists_neg_endowment_not_isBalancedTUGame_and_empty_core :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → Fin 2 → ℝ) (c d : Fin 2 → ℝ)
      (c₀ d₀ γ : ℝ),
      (∀ S : Finset (Fin 2), S.Nonempty →
        (prodFeasibleSet A (coalitionRes b S)).Nonempty ∧
          IsCompact (prodFeasibleSet A (coalitionRes b S)) ∧
          (∀ x ∈ prodFeasibleSet A (coalitionRes b S), 0 < fracDen d d₀ x) ∧
          (∀ x ∈ prodFeasibleSet A (coalitionRes b S), 0 ≤ fracNum c c₀ x)) ∧
        max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ ∧
        ¬ IsBalancedTUGame (singleObjGame A b c c₀ d d₀ γ) ∧
        ¬ ∃ u : Fin 2 → ℝ, GameTheory.InCore (singleObjGame A b c c₀ d d₀ γ) u := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, 1]]
  let b : Fin 2 → Fin 2 → ℝ := fun i ↦ if i = 0 then ![10, 10] else ![-9, 10]
  let c : Fin 2 → ℝ := ![0, 1]; let d : Fin 2 → ℝ := ![1, 0]
  let c₀ : ℝ := 0; let d₀ : ℝ := 1; let γ : ℝ := 3
  have hS_prop : ∀ S : Finset (Fin 2), S.Nonempty →
      (prodFeasibleSet A (coalitionRes b S)).Nonempty ∧
        IsCompact (prodFeasibleSet A (coalitionRes b S)) ∧
        (∀ x ∈ prodFeasibleSet A (coalitionRes b S), 0 < fracDen d d₀ x) ∧
        (∀ x ∈ prodFeasibleSet A (coalitionRes b S), 0 ≤ fracNum c c₀ x) := by
    intro S hS
    have hb1_le : coalitionRes b S 1 ≤ 20 := by
      have hb1_nonneg : ∀ i : Fin 2, 0 ≤ b i 1 := fun i ↦ by fin_cases i <;> simp [b]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun i _ _ ↦ hb1_nonneg i
      have huniv1 : ∑ i : Fin 2, b i 1 = 20 := by rw [Fin.sum_univ_two]; simp [b]; norm_num
      exact hsub.trans huniv1.le
    have hcomp : IsCompact (prodFeasibleSet A (coalitionRes b S)) := by
      refine (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 20)).of_isClosed_subset
        (isClosed_prodFeasibleSet A (coalitionRes b S)) fun x ⟨hAx, hx0⟩ j _ ↦ ?_
      have h1 := hAx 1
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_one, Matrix.cons_val_zero, one_mul] at h1
      have hx00 : 0 ≤ x 0 := hx0 0; have hx01 : 0 ≤ x 1 := hx0 1
      fin_cases j <;> dsimp <;> exact ⟨by assumption, by linarith⟩
    have hpos : ∀ x ∈ prodFeasibleSet A (coalitionRes b S), 0 < fracDen d d₀ x := by
      intro x ⟨_, hx0⟩
      have hx00 : 0 ≤ x 0 := hx0 0
      simp only [fracDen_apply, d, d₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero]; linarith
    have hnum : ∀ x ∈ prodFeasibleSet A (coalitionRes b S), 0 ≤ fracNum c c₀ x := by
      intro x ⟨_, hx0⟩
      simp only [fracNum_apply, c, c₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]
      exact hx0 1
    have hne : (prodFeasibleSet A (coalitionRes b S)).Nonempty := by
      have hcases : S = {0} ∨ S = {1} ∨ S = Finset.univ := by
        by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
        · right; right; ext i; fin_cases i <;> simp [h0, h1]
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; left; ext i; fin_cases i <;> simp [h0, h1]
        · exfalso; obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction
      rcases hcases with rfl | rfl | rfl
      · exact ⟨![0, 0], fun i ↦ by fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct],
          fun j ↦ by fin_cases j <;> simp⟩
      · exact ⟨![9, 0], fun i ↦ by fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct]; norm_num,
          fun j ↦ by fin_cases j <;> norm_num⟩
      · exact ⟨![0, 0], fun i ↦ by
          fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num,
          fun j ↦ by fin_cases j <;> simp⟩
    exact ⟨hne, hcomp, hpos, hnum⟩
  have hγ : max (maxBalancedWeightSum (Fin 2)) (Fintype.card (Fin 2)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  have hnotBal : ¬ IsBalancedTUGame (singleObjGame A b c c₀ d d₀ γ) := by
    intro hBal
    let B : Finset (Finset (Fin 2)) := Finset.univ.image (fun i : Fin 2 ↦ ({i} : Finset (Fin 2)))
    have hle := hBal B (fun _ ↦ 1) isBalancedCollection_singletons
    have hcont : Continuous (transformedObj c c₀) :=
      (continuous_sum_finset Finset.univ _ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp continuous_snd)).add
        (continuous_const.mul continuous_fst)
    have hbdd0 : BddAbove (transformedObj c c₀ '' transformedLPSet A (coalitionRes b {0}) d d₀) :=
      ((isCompact_transformedLPSet (hS_prop {0} ⟨0, by simp⟩).1
        (hS_prop {0} ⟨0, by simp⟩).2.1.isBounded
        (hS_prop {0} ⟨0, by simp⟩).2.2.1).image hcont).bddAbove
    have hbdd1 : BddAbove (transformedObj c c₀ '' transformedLPSet A (coalitionRes b {1}) d d₀) :=
      ((isCompact_transformedLPSet (hS_prop {1} ⟨1, by simp⟩).1
        (hS_prop {1} ⟨1, by simp⟩).2.1.isBounded
        (hS_prop {1} ⟨1, by simp⟩).2.2.1).image hcont).bddAbove
    have hmem0 : ((1 : ℝ), ![0, 10]) ∈ transformedLPSet A (coalitionRes b {0}) d d₀ :=
      ⟨zero_le_one, fun j ↦ by fin_cases j <;> norm_num, by simp [d, d₀, dotProduct],
        fun i ↦ by fin_cases i <;> simp [A, b]⟩
    have hV0_ge : 10 ≤ singleObjGame A b c c₀ d d₀ γ {0} := by
      rw [singleObjGame_of_proper A b c c₀ d d₀ γ ⟨0, by simp⟩
        (fun h ↦ by have := h ▸ Finset.mem_univ (1 : Fin 2); simp at this),
        ← show transformedObj c c₀ (1, ![0, 10]) = 10 by simp [transformedObj, c, c₀, dotProduct]]
      exact le_csSup hbdd0 ⟨(1, ![0, 10]), hmem0, rfl⟩
    have hV1_ge : 0 ≤ singleObjGame A b c c₀ d d₀ γ {1} := by
      rw [singleObjGame_of_proper A b c c₀ d d₀ γ ⟨1, by simp⟩
        (fun h ↦ by have := h ▸ Finset.mem_univ (0 : Fin 2); simp at this)]
      exact primalOptVal_nonneg_of_bddAbove hbdd1
    have hVN_le : singleObjGame A b c c₀ d d₀ γ Finset.univ ≤ 3 := by
      rw [singleObjGame_univ]
      have hsup : primalOptVal A (coalitionRes b Finset.univ) c c₀ d d₀ ≤ 1 := by
        refine csSup_le ⟨0, (0, 0), zero_mem_transformedLPSet _ _ _ _, by simp⟩ ?_
        rintro _ ⟨⟨t, y⟩, ⟨ht, hy0, hdy, hAy⟩, rfl⟩
        have hdy' : y 0 + t ≤ 1 := by simpa [d, d₀, dotProduct, Fin.sum_univ_two] using hdy
        have h0 := hAy 0
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, coalitionRes_apply, Pi.sub_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_nonpos] at h0
        norm_num at h0
        simp only [transformedObj_apply, c, c₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]
        linarith
      linarith
    have hBeq : B = ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} :
        Finset (Finset (Fin 2))) := by
      ext S; simp only [B, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.exists_fin_two]; tauto
    rw [hBeq, Finset.sum_pair (fun h ↦ by
      have := h ▸ Finset.mem_singleton_self (0 : Fin 2); simp at this)] at hle
    simp only [one_mul] at hle; linarith
  exact ⟨A, b, c, d, c₀, d₀, γ, hS_prop, hγ, hnotBal, fun h ↦ hnotBal
    ((nonempty_inCore_iff_isBalancedTUGame (singleObjGame_empty A b c c₀ d d₀ γ)).mp h)⟩

/-- **Core nonemptiness of `singleObjGame`**: under nonnegative endowments, boundedness above of
`P(N)`, and `max (maxBalancedWeightSum N) (Fintype.card N) < γ`, `singleObjGame` has a nonempty
core. -/
theorem exists_inCore_singleObjGame {N m p : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype p] {A : Matrix m p ℝ} {b : N → m → ℝ} {c d : p → ℝ} {c₀ d₀ γ : ℝ}
    (hb : ∀ i : N, 0 ≤ b i)
    (hBdd : BddAbove
      (transformedObj c c₀ '' transformedLPSet A (coalitionRes b Finset.univ) d d₀))
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ) :
    ∃ u : N → ℝ, GameTheory.InCore (singleObjGame A b c c₀ d d₀ γ) u :=
  (nonempty_inCore_iff_isBalancedTUGame (singleObjGame_empty A b c c₀ d d₀ γ)).mpr
    (singleObjGame_isBalancedTUGame hb hBdd hγ)

/-- Core nonemptiness of `singleObjGame` when `prodFeasibleSet A (coalitionRes b Finset.univ)` is
bounded with strictly positive denominator throughout. -/
theorem exists_inCore_singleObjGame_of_isBounded {N m p : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype p] {A : Matrix m p ℝ} {b : N → m → ℝ} {c d : p → ℝ}
    {c₀ d₀ γ : ℝ} (hb : ∀ i : N, 0 ≤ b i)
    (hbdd : Bornology.IsBounded (prodFeasibleSet A (coalitionRes b Finset.univ)))
    (hDen : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ), 0 < fracDen d d₀ x)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ) :
    ∃ u : N → ℝ, GameTheory.InCore (singleObjGame A b c c₀ d d₀ γ) u :=
  (nonempty_inCore_iff_isBalancedTUGame (singleObjGame_empty A b c c₀ d d₀ γ)).mpr
    (singleObjGame_isBalancedTUGame_of_isBounded hb hbdd hDen hγ)

/-! #### Augmented LP block matrix, strong duality, and dual-variable core payoff -/

/-- Augmented LP constraint matrix `A'(S) = [[d, d₀], [A, -b(S)]]`. -/
def primalBlockMatrix {m p : Type*} (A : Matrix m p ℝ) (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) :
    Matrix (Unit ⊕ m) (p ⊕ Unit) ℝ :=
  Matrix.of fun r k ↦ match r, k with
    | .inl (), .inl j => d j | .inl (), .inr () => d₀
    | .inr i, .inl j => A i j | .inr i, .inr () => -bS i

lemma primalBlockMatrix_def {m p : Type*} (A : Matrix m p ℝ) (bS : m → ℝ) (d : p → ℝ)
    (d₀ : ℝ) :
    primalBlockMatrix A bS d d₀ = Matrix.of fun r k ↦ match r, k with
      | .inl (), .inl j => d j | .inl (), .inr () => d₀
      | .inr i, .inl j => A i j | .inr i, .inr () => -bS i := rfl

@[simp, grind =]
lemma primalBlockMatrix_apply {m p : Type*} (A : Matrix m p ℝ) (bS : m → ℝ) (d : p → ℝ)
    (d₀ : ℝ) (r : Unit ⊕ m) (k : p ⊕ Unit) :
    primalBlockMatrix A bS d d₀ r k = match r, k with
      | .inl (), .inl j => d j | .inl (), .inr () => d₀
      | .inr i, .inl j => A i j | .inr i, .inr () => -bS i := rfl

/-- Augmented primal objective vector `(c, c₀)` on `p ⊕ Unit`. -/
def primalObjVec {p : Type*} (c : p → ℝ) (c₀ : ℝ) : p ⊕ Unit → ℝ :=
  Sum.elim c (fun _ ↦ c₀)
lemma primalObjVec_def {p : Type*} (c : p → ℝ) (c₀ : ℝ) :
    primalObjVec c c₀ = Sum.elim c (fun _ ↦ c₀) := rfl
@[simp, grind =] lemma primalObjVec_apply {p : Type*} (c : p → ℝ) (c₀ : ℝ) (k : p ⊕ Unit) :
    primalObjVec c c₀ k = Sum.elim c (fun _ ↦ c₀) k := rfl

/-- Augmented primal right-hand side `(1, 0)` on `Unit ⊕ m`. -/
def primalRhs {m : Type*} : Unit ⊕ m → ℝ := Sum.elim (fun _ ↦ (1 : ℝ)) 0
lemma primalRhs_def {m : Type*} : (primalRhs : Unit ⊕ m → ℝ) = Sum.elim (fun _ ↦ 1) 0 := rfl
@[simp, grind =] lemma primalRhs_apply {m : Type*} (r : Unit ⊕ m) :
    (primalRhs : Unit ⊕ m → ℝ) r = Sum.elim (fun _ ↦ 1) 0 r := rfl

private lemma primalBlockMatrix_mulVec_inl {m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) (z : p ⊕ Unit → ℝ) :
    (primalBlockMatrix A bS d d₀ *ᵥ z) (.inl ()) = d ⬝ᵥ (z ∘ Sum.inl) + d₀ * z (.inr ()) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma primalBlockMatrix_mulVec_inr {m p : Type*} [Fintype p] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) (z : p ⊕ Unit → ℝ) (i : m) :
    (primalBlockMatrix A bS d d₀ *ᵥ z) (.inr i) = (A *ᵥ (z ∘ Sum.inl)) i - z (.inr ()) * bS i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]

private lemma primalBlockMatrix_transpose_mulVec_inl {m p : Type*} [Fintype m] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) (ω : Unit ⊕ m → ℝ) (j : p) :
    ((primalBlockMatrix A bS d d₀)ᵀ *ᵥ ω) (.inl j) =
      ω (.inl ()) * d j + (Aᵀ *ᵥ (ω ∘ Sum.inr)) j := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

private lemma primalBlockMatrix_transpose_mulVec_inr {m p : Type*} [Fintype m] (A : Matrix m p ℝ)
    (bS : m → ℝ) (d : p → ℝ) (d₀ : ℝ) (ω : Unit ⊕ m → ℝ) :
    ((primalBlockMatrix A bS d d₀)ᵀ *ᵥ ω) (.inr ()) =
      d₀ * ω (.inl ()) - bS ⬝ᵥ (ω ∘ Sum.inr) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

private lemma primalObjVec_dotProduct {p : Type*} [Fintype p] (c : p → ℝ) (c₀ : ℝ)
    (z : p ⊕ Unit → ℝ) :
    primalObjVec c c₀ ⬝ᵥ z = transformedObj c c₀ (z (.inr ()), z ∘ Sum.inl) := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma primalRhs_dotProduct {m : Type*} [Fintype m] (ω : Unit ⊕ m → ℝ) :
    primalRhs ⬝ᵥ ω = ω (.inl ()) := by simp [dotProduct, Fintype.sum_sum_type]

/-- Explicit characterization of dual feasibility `D(S)`. -/
theorem isIneqPrimalFeasible_primalBlockMatrix_transpose_iff {m p : Type*} [Fintype m]
    {A : Matrix m p ℝ} {bS : m → ℝ} {c d : p → ℝ} {c₀ d₀ : ℝ} {ω : Unit ⊕ m → ℝ} :
    LinearProgramming.IsIneqPrimalFeasible (primalBlockMatrix A bS d d₀)ᵀ
        (primalObjVec c c₀) ω ↔
      0 ≤ ω ∧ c ≤ ω (.inl ()) • d + Aᵀ *ᵥ (ω ∘ Sum.inr) ∧
        c₀ ≤ d₀ * ω (.inl ()) - bS ⬝ᵥ (ω ∘ Sum.inr) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, Sum.forall]
  refine ⟨fun ⟨⟨h1, h2⟩, h0⟩ ↦ ⟨h0, fun j ↦ ?_, ?_⟩,
    fun ⟨h0, hc, hc₀⟩ ↦ ⟨⟨fun j ↦ ?_, fun () ↦ ?_⟩, h0⟩⟩
  · have hj := h1 j
    rw [primalObjVec_apply, Sum.elim_inl, primalBlockMatrix_transpose_mulVec_inl] at hj
    change c j ≤ ω (.inl ()) * d j + (Aᵀ *ᵥ (ω ∘ Sum.inr)) j; exact hj
  · have hr := h2 ()
    rw [primalObjVec_apply, Sum.elim_inr, primalBlockMatrix_transpose_mulVec_inr] at hr
    exact hr
  · have hj := hc j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    rw [primalObjVec_apply, Sum.elim_inl, primalBlockMatrix_transpose_mulVec_inl]; linarith
  · rw [primalObjVec_apply, Sum.elim_inr, primalBlockMatrix_transpose_mulVec_inr]; linarith

/-- Equivalence between `IsIneqDualFeasible (primalBlockMatrix A bS d d₀)ᵀ primalRhs` and
`transformedLPSet A bS d d₀`. -/
theorem isIneqDualFeasible_primalBlockMatrix_transpose_iff {m p : Type*} [Fintype p]
    {A : Matrix m p ℝ} {bS : m → ℝ} {d : p → ℝ} {d₀ : ℝ} {z : p ⊕ Unit → ℝ} :
    LinearProgramming.IsIneqDualFeasible (primalBlockMatrix A bS d d₀)ᵀ primalRhs z ↔
      (z (.inr ()), z ∘ Sum.inl) ∈ transformedLPSet A bS d d₀ := by
  rw [LinearProgramming.isIneqDualFeasible_iff, Matrix.transpose_transpose, Sum.forall,
    Sum.forall, mem_transformedLPSet_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hz, ht⟩
    refine ⟨ht (), hz, ?_, fun i ↦ ?_⟩
    · simpa only [primalBlockMatrix_mulVec_inl, primalRhs_apply, Sum.elim_inl] using h1 ()
    · have hi := h2 i
      rw [primalBlockMatrix_mulVec_inr, primalRhs_apply, Sum.elim_inr, Pi.zero_apply] at hi
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_nonpos] using hi
  · rintro ⟨ht, hy0, hdy, hAy⟩
    refine ⟨⟨fun () ↦ ?_, fun i ↦ ?_⟩, hy0, fun _ ↦ ht⟩
    · simpa only [primalBlockMatrix_mulVec_inl, primalRhs_apply, Sum.elim_inl] using hdy
    · have hi := hAy i
      rw [primalBlockMatrix_mulVec_inr, primalRhs_apply, Sum.elim_inr, Pi.zero_apply]
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_nonpos] using hi

/-- Membership of `ty` in `transformedLPSet A bS d d₀` is equivalent to inequality dual
feasibility of `Sum.elim ty.2 (fun _ ↦ ty.1)`. -/
theorem mem_transformedLPSet_iff_isIneqDualFeasible {m p : Type*} [Fintype p]
    {A : Matrix m p ℝ} {bS : m → ℝ} {d : p → ℝ} {d₀ : ℝ} {ty : ℝ × (p → ℝ)} :
    ty ∈ transformedLPSet A bS d d₀ ↔
      LinearProgramming.IsIneqDualFeasible (primalBlockMatrix A bS d d₀)ᵀ primalRhs
        (Sum.elim ty.2 (fun _ : Unit ↦ ty.1)) := by
  rw [isIneqDualFeasible_primalBlockMatrix_transpose_iff]; rfl

/-- When `0 ≤ γ` and `transformedObj` is bounded above on `transformedLPSet A bN d d₀`, the
grand-coalition dual linear program `D(N)` admits an optimal solution `ωStar`. -/
theorem exists_isIneqPrimalOptimal_dualBlock_of_bddAbove {m p : Type*} [Fintype m] [Fintype p]
    {A : Matrix m p ℝ} {bN : m → ℝ} {c d : p → ℝ} {c₀ d₀ γ : ℝ} (hγ : 0 ≤ γ)
    (hBdd : BddAbove (transformedObj c c₀ '' transformedLPSet A bN d d₀)) :
    ∃ ωStar : Unit ⊕ m → ℝ,
      LinearProgramming.IsIneqPrimalOptimal (primalBlockMatrix A bN d d₀)ᵀ
        (γ • primalObjVec c c₀) primalRhs ωStar := by
  let B := (primalBlockMatrix A bN d d₀)ᵀ
  let obj := γ • primalObjVec c c₀
  have hPrimal_iff : ∀ z : p ⊕ Unit → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (-Bᵀ) (-primalRhs) z ↔
        LinearProgramming.IsIneqDualFeasible B primalRhs z := fun z ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, LinearProgramming.isIneqDualFeasible_iff]
    exact and_congr (forall_congr' fun r ↦ by
      simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]) Iff.rfl
  have hDual_iff : ∀ ω : Unit ⊕ m → ℝ,
      LinearProgramming.IsIneqDualFeasible (-Bᵀ) (-obj) ω ↔
        LinearProgramming.IsIneqPrimalFeasible B obj ω := fun ω ↦ by
    rw [LinearProgramming.isIneqDualFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
    exact and_congr (forall_congr' fun k ↦ by
      simp only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mulVec, Pi.neg_apply,
        neg_le_neg_iff]) Iff.rfl
  have hfeas : ∃ z, LinearProgramming.IsIneqPrimalFeasible (-Bᵀ) (-primalRhs) z :=
    ⟨Sum.elim (0 : p → ℝ) (fun _ : Unit ↦ (0 : ℝ)), (hPrimal_iff _).mpr
      (mem_transformedLPSet_iff_isIneqDualFeasible.mp (zero_mem_transformedLPSet A bN d d₀))⟩
  obtain ⟨M, hM⟩ := hBdd
  have hbddBelow : BddBelow (((-obj) ⬝ᵥ ·) ''
      {z | LinearProgramming.IsIneqPrimalFeasible (-Bᵀ) (-primalRhs) z}) := by
    refine ⟨-(γ * M), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzLP := isIneqDualFeasible_primalBlockMatrix_transpose_iff.mp ((hPrimal_iff z).mp hz)
    have hdot : obj ⬝ᵥ z = γ * transformedObj c c₀ (z (.inr ()), z ∘ Sum.inl) := by
      simp only [obj, smul_dotProduct, smul_eq_mul, primalObjVec_dotProduct]
    dsimp only; rw [neg_dotProduct, hdot]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hM ⟨_, hzLP, rfl⟩) hγ)
  obtain ⟨_, ωStar, _, hω, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbddBelow
  refine ⟨ωStar, (hDual_iff ωStar).mp hω.isIneqDualFeasible, fun ω' hω' ↦ ?_⟩
  have hle := hω.dotProduct_le ((hDual_iff ω').mpr hω')
  simp only [neg_dotProduct, neg_le_neg_iff] at hle; exact hle

/-- Strong LP duality identifies the grand-coalition value `singleObjGame ... Finset.univ` with
the first dual coordinate `ωStar (Sum.inl ())` of any optimal dual vector `ωStar`. -/
theorem singleObjGame_univ_eq_of_isIneqPrimalOptimal {N m p : Type*} [Fintype N] [Nonempty N]
    [DecidableEq N] [Fintype m] [Fintype p] {A : Matrix m p ℝ} {b : N → m → ℝ}
    {c d : p → ℝ} {c₀ d₀ γ : ℝ} {ωStar : Unit ⊕ m → ℝ} (hγ : 0 < γ)
    (hω : LinearProgramming.IsIneqPrimalOptimal
      (primalBlockMatrix A (coalitionRes b Finset.univ) d d₀)ᵀ
      (γ • primalObjVec c c₀) primalRhs ωStar) :
    singleObjGame A b c c₀ d d₀ γ Finset.univ = ωStar (Sum.inl ()) := by
  obtain ⟨zStar, hzStar, hEq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hω
  have hzLP := isIneqDualFeasible_primalBlockMatrix_transpose_iff.mp hzStar.isIneqDualFeasible
  have hMax : IsMaxOn (transformedObj c c₀)
      (transformedLPSet A (coalitionRes b Finset.univ) d d₀)
      (zStar (.inr ()), zStar ∘ Sum.inl) := by
    refine isMaxOn_iff.mpr fun ty hty ↦ ?_
    have hle := hzStar.dotProduct_le (mem_transformedLPSet_iff_isIneqDualFeasible.mp hty)
    simp only [smul_dotProduct, primalObjVec_dotProduct, smul_eq_mul] at hle
    exact (mul_le_mul_iff_right₀ hγ).mp hle
  rw [singleObjGame_univ_eq_of_isMaxOn A b c c₀ d d₀ γ hzLP hMax,
    ← primalObjVec_dotProduct c c₀ zStar, ← smul_eq_mul, ← smul_dotProduct, hEq,
    primalRhs_dotProduct]

/-- **LP dual core payoff theorem**: equal division of `ωStar (Sum.inl ())` lies in the core of
`singleObjGame`. -/
theorem equalDualAlloc_inCore_singleObjGame {N m p : Type*} [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype m] [Fintype p] {A : Matrix m p ℝ} {b : N → m → ℝ} {c d : p → ℝ}
    {c₀ d₀ γ : ℝ} {ωStar : Unit ⊕ m → ℝ} (hb : ∀ i : N, 0 ≤ b i)
    (hγ : max (maxBalancedWeightSum N) (Fintype.card N) < γ)
    (hω : LinearProgramming.IsIneqPrimalOptimal
      (primalBlockMatrix A (coalitionRes b Finset.univ) d d₀)ᵀ
      (γ • primalObjVec c c₀) primalRhs ωStar) :
    (∀ S : Finset N, LinearProgramming.IsIneqPrimalFeasible
      (primalBlockMatrix A (coalitionRes b S) d d₀)ᵀ (primalObjVec c c₀) (γ⁻¹ • ωStar)) ∧
      (∀ S : Finset N, S ≠ Finset.univ →
        singleObjGame A b c c₀ d d₀ γ S ≤ ωStar (Sum.inl ()) / γ) ∧
      GameTheory.InCore (singleObjGame A b c c₀ d d₀ γ)
        (fun _ : N ↦ (1 / (Fintype.card N : ℝ)) * ωStar (Sum.inl ())) := by
  have hcard_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_lt : (Fintype.card N : ℝ) < γ := (le_max_right _ _).trans_lt hγ
  have hγ_pos : 0 < γ := hcard_pos.trans hcard_lt
  have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
  have hsmul : γ • primalObjVec c c₀ = primalObjVec (γ • c) (γ * c₀) := by
    ext k; rcases k with j | k <;> simp
  have hω_feas : LinearProgramming.IsIneqPrimalFeasible
      (primalBlockMatrix A (coalitionRes b Finset.univ) d d₀)ᵀ
      (primalObjVec (γ • c) (γ * c₀)) ωStar := by rw [← hsmul]; exact hω.isIneqPrimalFeasible
  have hω_feas' := isIneqPrimalFeasible_primalBlockMatrix_transpose_iff.mp hω_feas
  have hω_nonneg : 0 ≤ ωStar := hω_feas'.1
  have hD_feas : ∀ S : Finset N, LinearProgramming.IsIneqPrimalFeasible
      (primalBlockMatrix A (coalitionRes b S) d d₀)ᵀ (primalObjVec c c₀) (γ⁻¹ • ωStar) := by
    intro S
    rw [isIneqPrimalFeasible_primalBlockMatrix_transpose_iff]
    refine ⟨smul_nonneg hγ_inv_pos.le hω_nonneg, fun j ↦ ?_, ?_⟩
    · have hj := hω_feas'.2.1 j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj ⊢
      have hAT : (Aᵀ *ᵥ ((γ⁻¹ • ωStar) ∘ Sum.inr)) j = γ⁻¹ * (Aᵀ *ᵥ (ωStar ∘ Sum.inr)) j := by
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hAT]
      calc c j = γ⁻¹ * (γ * c j) := by field_simp [hγ_pos.ne']
        _ ≤ γ⁻¹ * (ωStar (.inl ()) * d j + (Aᵀ *ᵥ (ωStar ∘ Sum.inr)) j) :=
          mul_le_mul_of_nonneg_left hj hγ_inv_pos.le
        _ = γ⁻¹ * ωStar (.inl ()) * d j + γ⁻¹ * (Aᵀ *ᵥ (ωStar ∘ Sum.inr)) j := by ring
    · have hc₀ := hω_feas'.2.2
      simp only [Pi.smul_apply, smul_eq_mul] at hc₀ ⊢
      have hdot_le : coalitionRes b S ⬝ᵥ (ωStar ∘ Sum.inr) ≤
          coalitionRes b Finset.univ ⬝ᵥ (ωStar ∘ Sum.inr) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (coalitionRes_mono_of_nonneg hb (Finset.subset_univ S) i) (hω_nonneg (.inr i))
      have hdot_sc : coalitionRes b S ⬝ᵥ ((γ⁻¹ • ωStar) ∘ Sum.inr) =
          γ⁻¹ * (coalitionRes b S ⬝ᵥ (ωStar ∘ Sum.inr)) := by
        simp [dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hdot_sc]
      calc c₀ = γ⁻¹ * (γ * c₀) := by field_simp [hγ_pos.ne']
        _ ≤ γ⁻¹ * (d₀ * ωStar (.inl ()) - coalitionRes b Finset.univ ⬝ᵥ (ωStar ∘ Sum.inr)) :=
          mul_le_mul_of_nonneg_left hc₀ hγ_inv_pos.le
        _ ≤ γ⁻¹ * (d₀ * ωStar (.inl ()) - coalitionRes b S ⬝ᵥ (ωStar ∘ Sum.inr)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hdot_le _) hγ_inv_pos.le
        _ = d₀ * (γ⁻¹ * ωStar (.inl ())) - γ⁻¹ * (coalitionRes b S ⬝ᵥ (ωStar ∘ Sum.inr)) := by
          ring
  have hω1_nonneg : 0 ≤ ωStar (.inl ()) := by
    have hz0 := mem_transformedLPSet_iff_isIneqDualFeasible.mp
      (zero_mem_transformedLPSet A (coalitionRes b Finset.univ) d d₀)
    have hwd := LinearProgramming.ineq_weak_duality hω.isIneqPrimalFeasible hz0
    have hL : (γ • primalObjVec c c₀) ⬝ᵥ (Sum.elim (0 : p → ℝ) (fun _ : Unit ↦ (0 : ℝ))) = 0 := by
      simp [primalObjVec_dotProduct]
    have hR : primalRhs ⬝ᵥ ωStar = ωStar (.inl ()) := primalRhs_dotProduct ωStar
    linarith
  have hproper_le : ∀ S : Finset N, S ≠ Finset.univ →
      singleObjGame A b c c₀ d d₀ γ S ≤ ωStar (Sum.inl ()) / γ := by
    intro S hSne
    by_cases hS : S.Nonempty
    · rw [singleObjGame_of_proper A b c c₀ d d₀ γ hS hSne]
      refine csSup_le ⟨0, (0, 0), zero_mem_transformedLPSet _ _ _ _, by simp⟩ ?_
      rintro _ ⟨ty, hty, rfl⟩
      have hwd := LinearProgramming.ineq_weak_duality (hD_feas S)
        (mem_transformedLPSet_iff_isIneqDualFeasible.mp hty)
      have hL : (primalObjVec c c₀) ⬝ᵥ (Sum.elim ty.2 (fun _ : Unit ↦ ty.1)) =
          transformedObj c c₀ ty := by rw [primalObjVec_dotProduct]; rfl
      have hR : primalRhs ⬝ᵥ (γ⁻¹ • ωStar) = ωStar (Sum.inl ()) / γ := by
        rw [primalRhs_dotProduct, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, singleObjGame_empty]
      exact div_nonneg hω1_nonneg hγ_pos.le
  refine ⟨hD_feas, hproper_le, ?_⟩
  let u : N → ℝ := fun _ ↦ (1 / (Fintype.card N : ℝ)) * ωStar (Sum.inl ())
  have hVN : singleObjGame A b c c₀ d d₀ γ Finset.univ = ωStar (Sum.inl ()) :=
    singleObjGame_univ_eq_of_isIneqPrimalOptimal hγ_pos hω
  refine ⟨?_, fun S ↦ ?_⟩
  · change (∑ _i : N, u _i) = singleObjGame A b c c₀ d d₀ γ Finset.univ
    simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVN]
    field_simp [hcard_pos.ne']
  · by_cases hSU : S = Finset.univ
    · subst hSU
      change singleObjGame A b c c₀ d d₀ γ Finset.univ ≤ ∑ _i : N, u _i
      simp only [u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hVN]
      exact le_of_eq (by field_simp [hcard_pos.ne'])
    · by_cases hS : S.Nonempty
      · have hcardS : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
        have hdiv : 1 / γ ≤ (S.card : ℝ) * (1 / (Fintype.card N : ℝ)) :=
          (one_div_le_one_div_of_le hcard_pos hcard_lt.le).trans
            (le_mul_of_one_le_left (one_div_nonneg.mpr hcard_pos.le) hcardS)
        calc singleObjGame A b c c₀ d d₀ γ S ≤ ωStar (Sum.inl ()) / γ := hproper_le S hSU
          _ = (1 / γ) * ωStar (Sum.inl ()) := by ring
          _ ≤ ((S.card : ℝ) * (1 / (Fintype.card N : ℝ))) * ωStar (Sum.inl ()) :=
              mul_le_mul_of_nonneg_right hdiv hω1_nonneg
          _ = ∑ _i ∈ S, u _i := by simp [u, mul_assoc]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, singleObjGame_empty, Finset.sum_empty]

end SingleObjectiveCooperativeGame

/-! ### 3. Joint non-vacuity benchmark (`Fin 3` players, `Fin 2` resources, `Fin 2` goods) -/

section JointNonVacuityBenchmark

/-- Joint non-vacuity benchmark on `N = Fin 3`, `m = Fin 2`, `p = Fin 2` with positive pairwise
distinct endowments and non-constant denominator. -/
theorem exists_joint_singleObj_benchmark_fin3 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 3 → Fin 2 → ℝ) (c d : Fin 2 → ℝ)
      (c₀ d₀ γ : ℝ) (xStar : Fin 2 → ℝ) (ωStar : Unit ⊕ Fin 2 → ℝ),
      (∀ i j : Fin 3, i ≠ j → b i ≠ b j) ∧ (∀ i : Fin 3, 0 < b i) ∧ d ≠ 0 ∧
        (∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ), 0 < fracDen d d₀ x) ∧
        (∃ ξ ∈ prodFeasibleSet A (coalitionRes b Finset.univ), 0 ≤ fracNum c c₀ ξ) ∧
        xStar ∈ prodFeasibleSet A (coalitionRes b Finset.univ) ∧
        IsMaxOn (fracObj c c₀ d d₀) (prodFeasibleSet A (coalitionRes b Finset.univ)) xStar ∧
        IsMaxOn (transformedObj c c₀) (transformedLPSet A (coalitionRes b Finset.univ) d d₀)
          ((fracDen d d₀ xStar)⁻¹, (fracDen d d₀ xStar)⁻¹ • xStar) ∧
        max (maxBalancedWeightSum (Fin 3)) (Fintype.card (Fin 3)) < γ ∧
        IsBalancedTUGame (singleObjGame A b c c₀ d d₀ γ) ∧
        (∃ u : Fin 3 → ℝ, GameTheory.InCore (singleObjGame A b c c₀ d d₀ γ) u) ∧
        LinearProgramming.IsIneqPrimalOptimal
          (primalBlockMatrix A (coalitionRes b Finset.univ) d d₀)ᵀ
          (γ • primalObjVec c c₀) primalRhs ωStar ∧
        GameTheory.InCore (singleObjGame A b c c₀ d d₀ γ)
          (fun _ : Fin 3 ↦ (1 / (Fintype.card (Fin 3) : ℝ)) * ωStar (Sum.inl ())) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let b : Fin 3 → Fin 2 → ℝ := ![ ![1, 2], ![2, 1], ![1, 3] ]
  let c : Fin 2 → ℝ := ![2, 3]; let d : Fin 2 → ℝ := ![1, 2]
  let c₀ : ℝ := 1; let d₀ : ℝ := 1; let γ : ℝ := 4
  let xStar : Fin 2 → ℝ := ![4, 0]
  let ωStar : Unit ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 36 / 5) ![4 / 5, 0]
  have hb_pos : ∀ i : Fin 3, 0 < b i := fun i ↦ by
    refine ⟨fun k ↦ by fin_cases i <;> fin_cases k <;> norm_num [b], ?_⟩
    intro h; have h0 := h 0; fin_cases i <;> simp [b] at h0 <;> norm_num at h0
  have hb_nonneg : ∀ i : Fin 3, 0 ≤ b i := fun i ↦ (hb_pos i).le
  have hb_dist : ∀ i j : Fin 3, i ≠ j → b i ≠ b j := fun i j hij heq ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    · have h := congrFun heq 0; simp [b] at h
    · have h := congrFun heq 1; simp [b] at h
    · have h := congrFun heq 0; simp [b] at h
    · have h := congrFun heq 0; simp [b] at h
    · have h := congrFun heq 1; simp [b] at h
    · have h := congrFun heq 0; simp [b] at h
  have hd_ne : d ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [d] at h0
  have hbN : coalitionRes b Finset.univ = ![4, 6] := by
    ext k; fin_cases k <;> simp [coalitionRes_apply, b, Fin.sum_univ_three] <;> norm_num
  have hDen : ∀ x ∈ prodFeasibleSet A (coalitionRes b Finset.univ), 0 < fracDen d d₀ x := by
    intro x ⟨_, hx0⟩
    have hx00 : 0 ≤ x 0 := hx0 0; have hx01 : 0 ≤ x 1 := hx0 1
    simp only [fracDen_apply, d, d₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linarith
  have hNum : ∃ ξ ∈ prodFeasibleSet A (coalitionRes b Finset.univ), 0 ≤ fracNum c c₀ ξ :=
    ⟨0, ⟨fun i ↦ by rw [hbN]; fin_cases i <;> simp, le_rfl⟩, by simp [fracNum, c, c₀]⟩
  have hxStar : xStar ∈ prodFeasibleSet A (coalitionRes b Finset.univ) :=
    ⟨fun i ↦ by rw [hbN]; fin_cases i <;> simp [A, xStar, Matrix.mulVec, dotProduct]; norm_num,
      fun j ↦ by fin_cases j <;> norm_num [xStar]⟩
  have hMax : IsMaxOn (fracObj c c₀ d d₀)
      (prodFeasibleSet A (coalitionRes b Finset.univ)) xStar := by
    refine isMaxOn_iff.mpr fun x ⟨hAx, hx0⟩ ↦ ?_
    have hAx0 : x 0 + x 1 ≤ 4 := by
      have h0 := hAx 0; rw [hbN] at h0
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    have hx00 : 0 ≤ x 0 := hx0 0; have hx01 : 0 ≤ x 1 := hx0 1
    have hval : fracObj c c₀ d d₀ xStar = 9 / 5 := by
      simp [fracObj, fracNum, fracDen, c, c₀, d, d₀, xStar, dotProduct]; norm_num
    rw [hval]
    simp only [fracObj_apply, fracNum_apply, fracDen_apply, c, c₀, d, d₀, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hSch := schaible_transformed_max_of_frac_max hDen hNum hxStar hMax
  have hγ : max (maxBalancedWeightSum (Fin 3)) (Fintype.card (Fin 3)) < γ := by
    rw [max_maxBalancedWeightSum_card_eq]; norm_num [γ]
  have hBdd : BddAbove
      (transformedObj c c₀ '' transformedLPSet A (coalitionRes b Finset.univ) d d₀) :=
    ⟨transformedObj c c₀ ((fracDen d d₀ xStar)⁻¹, (fracDen d d₀ xStar)⁻¹ • xStar),
      by rintro _ ⟨ty, hty, rfl⟩; exact hSch.2.2.2.2 hty⟩
  let ty'Star : Fin 2 ⊕ Unit → ℝ := Sum.elim ![4 / 5, 0] (fun _ ↦ 1 / 5)
  have hty'Star_feas : LinearProgramming.IsIneqDualFeasible
      (primalBlockMatrix A (coalitionRes b Finset.univ) d d₀)ᵀ primalRhs ty'Star := by
    rw [isIneqDualFeasible_primalBlockMatrix_transpose_iff]
    refine ⟨by norm_num [ty'Star], fun j ↦ by fin_cases j <;> norm_num [ty'Star],
      by simp [d, d₀, dotProduct, ty'Star]; norm_num,
      fun i ↦ by rw [hbN]; fin_cases i <;> simp [A, ty'Star] <;> norm_num⟩
  have hω_feas : LinearProgramming.IsIneqPrimalFeasible
      (primalBlockMatrix A (coalitionRes b Finset.univ) d d₀)ᵀ
      (γ • primalObjVec c c₀) ωStar := by
    have hsmul : γ • primalObjVec c c₀ = primalObjVec (γ • c) (γ * c₀) := by
      ext k; rcases k with j | k <;> simp
    rw [hsmul, isIneqPrimalFeasible_primalBlockMatrix_transpose_iff]
    refine ⟨fun r ↦ ?_, fun j ↦ ?_, ?_⟩
    · rcases r with r | i
      · simp [ωStar]; norm_num
      · fin_cases i <;> simp [ωStar]; norm_num
    · fin_cases j <;> simp [A, c, d, γ, ωStar] <;> norm_num
    · rw [hbN]; simp [d₀, c₀, γ, ωStar, dotProduct]; norm_num
  have hω_opt : LinearProgramming.IsIneqPrimalOptimal
      (primalBlockMatrix A (coalitionRes b Finset.univ) d d₀)ᵀ
      (γ • primalObjVec c c₀) primalRhs ωStar := by
    refine ⟨hω_feas, fun ω' hω' ↦ ?_⟩
    have hwd := LinearProgramming.ineq_weak_duality hω' hty'Star_feas
    have hL : (γ • primalObjVec c c₀) ⬝ᵥ ty'Star = 36 / 5 := by
      simp [γ, primalObjVec, c, c₀, ty'Star, dotProduct, Fintype.sum_sum_type]; norm_num
    have hR : primalRhs ⬝ᵥ ωStar = 36 / 5 := by rw [primalRhs_dotProduct]; simp [ωStar]
    linarith
  exact ⟨A, b, c, d, c₀, d₀, γ, xStar, ωStar, hb_dist, hb_pos, hd_ne, hDen, hNum, hxStar, hMax,
    hSch.2.2.2.2, hγ, singleObjGame_isBalancedTUGame hb_nonneg hBdd hγ,
    exists_inCore_singleObjGame hb_nonneg hBdd hγ, hω_opt,
    (equalDualAlloc_inCore_singleObjGame hb_nonneg hγ hω_opt).2.2⟩

end JointNonVacuityBenchmark

end Papers.arxiv_1303_7041
