module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masakazu Muramatsu, Hayato Waki, and Levent
   Tunçel, "A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications",
   arXiv:1304.0065 (v2), https://arxiv.org/abs/1304.0065v2, DOI: 10.1080/10556788.2015.1052969.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.SumOfSquares.PerturbedSOS
public import PaperLib.Optimization.SumOfSquares.RunningIntersection

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial Optimization and Adaptive Sum-of-Squares Relaxations

Core optimization problems, box-truncation penalty polynomials, and sum-of-squares (SOS) relaxation
hierarchies under standard Lean axioms for Muramatsu, Waki, and Tunçel, *A Perturbed Sums of
Squares Theorem for Polynomial Optimization and its Applications* (`arXiv:1304.0065v2`):

1. **Polynomial optimization problem (POP)**: feasible region `feasibleSet`, lower-bound set
   `popLowerBoundSet`, optimal value `popOptVal`, and global minimizer predicate `IsPOPMinimizer`,
   together with closedness, boundedness, `sInf`-duality, and strict lower-bound positivity.
2. **Coordinate-box truncation, penalty polynomials, and augmented supports**: reusable Bernoulli
   real bounds, coordinate-box radius `boxBound`, hypercube `boxSet`, truncated feasible set
   `truncFeasibleSet`, maximum modulus `polyBoxMax`, penalty polynomial `boxPenaltyPoly`,
   augmented exponent support `augSupport`, and unit-coefficient cone `IsUnitCoeffPoly`.
3. **Lasserre, perturbed sparse, and Adaptive SOS relaxations**: multiplier degree order
   `lasserreOrder`, degree-guarded multiplier predicate `IsLasserreMultSOS`, truncated quadratic
   module `InTruncatedQuadraticModule`, Lasserre SOS hierarchy (`lasserreSOSFeasibleSet`,
   `lasserreSOSOptVal`) with weak duality and Archimedean Putinar convergence, perturbed sparse SOS
   relaxation (`perturbedSparseSOSFeasibleSet`, `perturbedSparseSOSOptVal`), and the Adaptive SOS
   relaxation (`adaptiveOrder`, `adaptiveSupportSet`, `adaptiveSOSFeasibleSet`,
   `adaptiveSOSOptVal`) together with its comparison to Lasserre's hierarchy.
4. **Optimality and comparison criteria**: relative objective gap `relObjError`, minimum constraint
   evaluation `minFeasVal`, exact POP optimality certificate
   `isPOPMinimizer_of_minFeasVal_nonneg_of_relObjError_eq_zero`, and relaxation ratio
   `relaxationRatio`.

## Main declarations

- `Papers.arxiv_1304_0065.feasibleSet`, `popLowerBoundSet`, `popOptVal`, `IsPOPMinimizer`.
- `Papers.arxiv_1304_0065.boxBound`, `boxSet`, `truncFeasibleSet`, `polyBoxMax`,
  `boxPenaltyPoly`, `augSupport`, `IsUnitCoeffPoly`.
- `Papers.arxiv_1304_0065.lasserreOrder`, `IsLasserreMultSOS`, `InTruncatedQuadraticModule`,
  `lasserreSOSFeasibleSet`, `lasserreSOSOptVal`,
  `tendsto_lasserreSOSOptVal_of_isArchimedeanQuadraticModule`.
- `Papers.arxiv_1304_0065.perturbedSparseSOSFeasibleSet`, `perturbedSparseSOSOptVal`,
  `adaptiveOrder`, `adaptiveSupportSet`, `adaptiveSOSFeasibleSet`, `adaptiveSOSOptVal`,
  `adaptiveSOSOptVal_le_lasserreSOSOptVal`.
- `Papers.arxiv_1304_0065.relObjError`, `minFeasVal`,
  `isPOPMinimizer_of_minFeasVal_nonneg_of_relObjError_eq_zero`, `relaxationRatio`.

## Source correspondence

Corresponds to `{newSec1.tex,newSec2.tex,newSec3.tex}`:
- `newSec1.tex`: `feasibleSet`, `feasibleSet_def`, `mem_feasibleSet_iff`,
  `feasibleSet_eq_basicClosedSet_range`, `isClosed_feasibleSet`, `popLowerBoundSet`,
  `popLowerBoundSet_def`, `mem_popLowerBoundSet_iff`, `bddAbove_popLowerBoundSet_of_nonempty`,
  `popOptVal`, `popOptVal_def`, `IsPOPMinimizer`, `isPOPMinimizer_def`, `isPOPMinimizer_iff`,
  `IsPOPMinimizer.popOptVal_eq`, `IsPOPMinimizer.eq_sInf_image`, `IsPOPMinimizer.sub_pos_of_lt`.
- `newSec1.tex`: `lasserreOrder`, `IsLasserreMultSOS`,
  `InTruncatedQuadraticModule`, `exists_inTruncatedQuadraticModule_of_mem_quadraticModuleClosure`,
  `lasserreSOSFeasibleSet`, `lasserreSOSOptVal`, `lasserreSOSFeasibleSet_subset_popLowerBoundSet`,
  `lasserreSOSOptVal_le_popOptVal`, `isCompact_feasibleSet_of_isArchimedeanQuadraticModule`,
  `tendsto_lasserreSOSOptVal_of_isArchimedeanQuadraticModule`.
- `newSec2.tex`:
  `one_sub_pow_mul_one_add_le_one`, `mul_one_sub_pow_le_inv`, `neg_mul_one_sub_pow_mono`,
  `boxBound`, `boxSet`, `truncFeasibleSet`, `polyBoxMax`, `boxPenaltyPoly`,
  `eval_boxPenaltyPoly_mono`, `augSupport`, `totalDegree_le_of_mem_nsmul_augSupport`,
  `isSupportedSOS_one_sub_C_mul_pow`, `IsUnitCoeffPoly`, `isUnitCoeffPoly_thetaBoxPoly`,
  `perturbedSparseSOSFeasibleSet`, `perturbedSparseSOSOptVal`,
  `le_eval_add_smul_of_mem_perturbedSparseSOSFeasibleSet`.
- `newSec2.tex`: `adaptiveOrder`, `cast_adaptiveOrder_eq_floor`,
  `adaptiveOrder_two`, `adaptiveSupportSet`, `adaptiveSupportSet_isLasserreMultSOS`,
  `adaptiveSOSFeasibleSet`, `adaptiveSOSOptVal`,
  `adaptiveSOSFeasibleSet_subset_lasserreSOSFeasibleSet`,
  `adaptiveSOSFeasibleSet_subset_popLowerBoundSet`,
  `sSup_ereal_adaptiveSOSFeasibleSet_le_lasserreSOSFeasibleSet`,
  `adaptiveSOSOptVal_le_lasserreSOSOptVal`.
- `newSec3.tex`: `relObjError`, `minFeasVal`,
  `mem_feasibleSet_iff_minFeasVal_nonneg`,
  `isPOPMinimizer_of_minFeasVal_nonneg_of_relObjError_eq_zero`, `relaxationRatio`
  (all in `Papers.arxiv_1304_0065`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1304_0065

open Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Pointwise

/-! ### 1. Polynomial optimization problem -/

section POP

variable {σ ι : Type*}

/-- The feasible region `{x : σ → ℝ | ∀ j, 0 ≤ eval x (fConstr j)}` of the polynomial
optimization problem Eq. (1) (`newSec1.tex:4-14`) with inequality constraints
`fConstr : ι → MvPolynomial σ ℝ`. -/
@[expose]
def feasibleSet (fConstr : ι → MvPolynomial σ ℝ) : Set (σ → ℝ) :=
  {x | ∀ j, 0 ≤ eval x (fConstr j)}

theorem feasibleSet_def (fConstr : ι → MvPolynomial σ ℝ) :
    feasibleSet fConstr = {x | ∀ j, 0 ≤ eval x (fConstr j)} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff {fConstr : ι → MvPolynomial σ ℝ} {x : σ → ℝ} :
    x ∈ feasibleSet fConstr ↔ ∀ j, 0 ≤ eval x (fConstr j) := Iff.rfl

/-- `feasibleSet fConstr` equals the basic closed semialgebraic locus of `Set.range fConstr`. -/
theorem feasibleSet_eq_basicClosedSet_range (fConstr : ι → MvPolynomial σ ℝ) :
    feasibleSet fConstr = MvPolynomial.basicClosedSet (Set.range fConstr) := by ext x; simp

/-- The feasible region `feasibleSet fConstr` is closed in the product topology on `σ → ℝ`. -/
theorem isClosed_feasibleSet (fConstr : ι → MvPolynomial σ ℝ) :
    IsClosed (feasibleSet fConstr) := by
  rw [feasibleSet_eq_basicClosedSet_range]
  exact MvPolynomial.isClosed_basicClosedSet (Set.range fConstr)

/-- The set `{ρ : ℝ | ∀ x ∈ feasibleSet fConstr, 0 ≤ eval x f - ρ}` of real lower bounds of `f` on
`feasibleSet fConstr`. -/
@[expose]
def popLowerBoundSet (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) : Set ℝ :=
  {ρ | ∀ x ∈ feasibleSet fConstr, 0 ≤ eval x f - ρ}

theorem popLowerBoundSet_def (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) :
    popLowerBoundSet f fConstr = {ρ | ∀ x ∈ feasibleSet fConstr, 0 ≤ eval x f - ρ} := rfl

@[simp, grind =] theorem mem_popLowerBoundSet_iff {f : MvPolynomial σ ℝ}
    {fConstr : ι → MvPolynomial σ ℝ} {ρ : ℝ} :
    ρ ∈ popLowerBoundSet f fConstr ↔ ∀ x ∈ feasibleSet fConstr, 0 ≤ eval x f - ρ := Iff.rfl

/-- Every lower bound in `popLowerBoundSet f fConstr` is at most `eval x f` on `feasibleSet`. -/
theorem le_eval_of_mem_popLowerBoundSet {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {ρ : ℝ} (hρ : ρ ∈ popLowerBoundSet f fConstr) {x : σ → ℝ} (hx : x ∈ feasibleSet fConstr) :
    ρ ≤ eval x f := sub_nonneg.mp (hρ x hx)

/-- Whenever `feasibleSet fConstr` is nonempty, `popLowerBoundSet f fConstr` is bounded above. -/
theorem bddAbove_popLowerBoundSet_of_nonempty (f : MvPolynomial σ ℝ)
    {fConstr : ι → MvPolynomial σ ℝ} (hne : (feasibleSet fConstr).Nonempty) :
    BddAbove (popLowerBoundSet f fConstr) :=
  let ⟨x₀, hx₀⟩ := hne; ⟨eval x₀ f, fun _ hρ ↦ le_eval_of_mem_popLowerBoundSet hρ hx₀⟩

/-- The optimal value `sSup (popLowerBoundSet f fConstr)` of the polynomial optimization problem
Eq. (1) (`newSec1.tex:4-14`) minimizing `f` subject to `fConstr`. -/
@[expose]
noncomputable def popOptVal (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) : ℝ :=
  sSup (popLowerBoundSet f fConstr)

theorem popOptVal_def (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) :
    popOptVal f fConstr = sSup (popLowerBoundSet f fConstr) := rfl

/-- When `feasibleSet fConstr` is nonempty, every `ρ ∈ popLowerBoundSet f fConstr` satisfies
`ρ ≤ popOptVal f fConstr`. -/
theorem le_popOptVal_of_mem_popLowerBoundSet {f : MvPolynomial σ ℝ}
    {fConstr : ι → MvPolynomial σ ℝ} (hne : (feasibleSet fConstr).Nonempty)
    {ρ : ℝ} (hρ : ρ ∈ popLowerBoundSet f fConstr) : ρ ≤ popOptVal f fConstr :=
  le_csSup (bddAbove_popLowerBoundSet_of_nonempty f hne) hρ

/-- `xStar : σ → ℝ` is a global minimizer of `f` on `feasibleSet fConstr` if `xStar` is feasible
and `eval xStar f ≤ eval x f` for all `x ∈ feasibleSet fConstr`. -/
@[expose]
def IsPOPMinimizer (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (xStar : σ → ℝ) :
    Prop :=
  xStar ∈ feasibleSet fConstr ∧ ∀ x ∈ feasibleSet fConstr, eval xStar f ≤ eval x f

theorem isPOPMinimizer_def (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (xStar : σ → ℝ) :
    IsPOPMinimizer f fConstr xStar =
      (xStar ∈ feasibleSet fConstr ∧ ∀ x ∈ feasibleSet fConstr, eval xStar f ≤ eval x f) := rfl

@[simp, grind =] theorem isPOPMinimizer_iff {f : MvPolynomial σ ℝ}
    {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ} :
    IsPOPMinimizer f fConstr xStar ↔
      xStar ∈ feasibleSet fConstr ∧ ∀ x ∈ feasibleSet fConstr, eval xStar f ≤ eval x f := Iff.rfl

/-- Every POP minimizer belongs to `feasibleSet fConstr`. -/
theorem IsPOPMinimizer.mem_feasibleSet {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {xStar : σ → ℝ} (h : IsPOPMinimizer f fConstr xStar) : xStar ∈ feasibleSet fConstr := h.1

/-- Objective minimality of a POP minimizer across `feasibleSet fConstr`. -/
theorem IsPOPMinimizer.eval_le {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {xStar : σ → ℝ} (h : IsPOPMinimizer f fConstr xStar) {x : σ → ℝ}
    (hx : x ∈ feasibleSet fConstr) : eval xStar f ≤ eval x f := h.2 x hx

/-- The objective value at any POP minimizer belongs to `popLowerBoundSet f fConstr`. -/
theorem IsPOPMinimizer.eval_mem_popLowerBoundSet {f : MvPolynomial σ ℝ}
    {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ} (h : IsPOPMinimizer f fConstr xStar) :
    eval xStar f ∈ popLowerBoundSet f fConstr := fun _ hx ↦ sub_nonneg.mpr (h.eval_le hx)

/-- At any global minimizer `xStar`, `popOptVal f fConstr` equals `eval xStar f`. -/
theorem IsPOPMinimizer.popOptVal_eq {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {xStar : σ → ℝ} (h : IsPOPMinimizer f fConstr xStar) : popOptVal f fConstr = eval xStar f :=
  IsGreatest.csSup_eq
    ⟨h.eval_mem_popLowerBoundSet, fun _ hρ ↦ le_eval_of_mem_popLowerBoundSet hρ h.mem_feasibleSet⟩

/-- When a global minimizer exists, `popOptVal f fConstr` equals the infimum of `f` over
`feasibleSet fConstr`. -/
theorem IsPOPMinimizer.eq_sInf_image {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {xStar : σ → ℝ} (h : IsPOPMinimizer f fConstr xStar) :
    popOptVal f fConstr = sInf ((fun x ↦ eval x f) '' feasibleSet fConstr) := by
  rw [h.popOptVal_eq]; symm
  refine IsLeast.csInf_eq ⟨⟨xStar, h.mem_feasibleSet, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact h.eval_le hx

/-- For any strict lower bound `ρ < popOptVal f fConstr` in the presence of a global minimizer,
`eval x f - ρ` is strictly positive at every feasible point `x`. -/
theorem IsPOPMinimizer.sub_pos_of_lt {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {xStar : σ → ℝ} (h : IsPOPMinimizer f fConstr xStar) {ρ : ℝ} (hρ : ρ < popOptVal f fConstr)
    {x : σ → ℝ} (hx : x ∈ feasibleSet fConstr) : 0 < eval x f - ρ := by
  rw [h.popOptVal_eq] at hρ; exact sub_pos.mpr (hρ.trans_le (h.eval_le hx))

end POP

/-! ### 2. Box truncation, penalty polynomials, and augmented supports -/

section RealBernoulliBounds

/-- Uniform Bernoulli product bound: `(1 - t) ^ k * (1 + k * t) ≤ 1` for all `t ∈ [0, 1]` and
`k : ℕ`. -/
theorem one_sub_pow_mul_one_add_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (1 - t) ^ k * (1 + (k : ℝ) * t) ≤ 1 := by
  have hbern : 1 + (k : ℝ) * t ≤ (1 + t) ^ k := one_add_mul_le_pow (by linarith) k
  calc (1 - t) ^ k * (1 + (k : ℝ) * t)
      ≤ (1 - t) ^ k * (1 + t) ^ k :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg (sub_nonneg.mpr ht1) k)
    _ = ((1 - t) * (1 + t)) ^ k := (mul_pow (1 - t) (1 + t) k).symm
    _ = (1 - t ^ 2) ^ k := by ring_nf
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- Uniform `1 / k` decay bound on `[0, 1]`: for `t ∈ [0, 1]` and `1 ≤ k`,
`t * (1 - t) ^ k ≤ 1 / k`. -/
theorem mul_one_sub_pow_le_inv {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    t * (1 - t) ^ k ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hk_pos]
  nlinarith [one_sub_pow_mul_one_add_le_one ht0 ht1 k, pow_nonneg (sub_nonneg.mpr ht1) k]

/-- Monotonicity of `-(t * (1 - t) ^ (2 * r))` in `r` for all `t ≤ 2`. -/
theorem neg_mul_one_sub_pow_mono {t : ℝ} (ht : t ≤ 2) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    -(t * (1 - t) ^ (2 * r₁)) ≤ -(t * (1 - t) ^ (2 * r₂)) := by
  rcases lt_or_ge t 0 with ht_neg | ht_nn
  · have hpow : (1 - t) ^ (2 * r₁) ≤ (1 - t) ^ (2 * r₂) := by
      rw [pow_mul, pow_mul]; exact pow_le_pow_right₀ (by nlinarith) hr
    linarith [mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ -t)]
  · have hpow : (1 - t) ^ (2 * r₂) ≤ (1 - t) ^ (2 * r₁) := by
      rw [pow_mul, pow_mul]; exact pow_le_pow_of_le_one (sq_nonneg _) (by nlinarith) hr
    linarith [mul_le_mul_of_nonneg_left hpow ht_nn]

end RealBernoulliBounds

section BoxAndPenalty

/-- Coordinate box radius `b = max(1, max_i |xStar i|)` enclosing a point `xStar : σ → ℝ`. -/
@[expose]
noncomputable def boxBound {σ : Type*} [Fintype σ] (xStar : σ → ℝ) : ℝ :=
  Finset.univ.fold max 1 (fun i ↦ |xStar i|)

theorem boxBound_def {σ : Type*} [Fintype σ] (xStar : σ → ℝ) :
    boxBound xStar = Finset.univ.fold max 1 (fun i ↦ |xStar i|) := rfl

/-- `boxBound xStar` is always at least `1`. -/
theorem one_le_boxBound {σ : Type*} [Fintype σ] (xStar : σ → ℝ) : 1 ≤ boxBound xStar := by
  rw [boxBound_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- `boxBound xStar` is strictly positive. -/
theorem boxBound_pos {σ : Type*} [Fintype σ] (xStar : σ → ℝ) : 0 < boxBound xStar :=
  zero_lt_one.trans_le (one_le_boxBound xStar)

/-- Every coordinate of `xStar` has absolute value at most `boxBound xStar`. -/
theorem abs_le_boxBound {σ : Type*} [Fintype σ] (xStar : σ → ℝ) (i : σ) :
    |xStar i| ≤ boxBound xStar := by
  rw [boxBound_def, Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

/-- The coordinate hypercube `[-b, b]^σ = Set.pi Set.univ (fun _ ↦ Set.Icc (-b) b)`. -/
@[expose]
def boxSet (σ : Type*) (b : ℝ) : Set (σ → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc (-b) b)

theorem boxSet_def (σ : Type*) (b : ℝ) :
    boxSet σ b = Set.pi Set.univ (fun _ ↦ Set.Icc (-b) b) := rfl

@[simp, grind =] theorem mem_boxSet_iff {σ : Type*} {b : ℝ} {x : σ → ℝ} :
    x ∈ boxSet σ b ↔ ∀ i, x i ∈ Set.Icc (-b) b := Set.mem_univ_pi

/-- Absolute-value coordinate characterization of `boxSet σ b`. -/
theorem mem_boxSet_iff_abs_le {σ : Type*} {b : ℝ} {x : σ → ℝ} :
    x ∈ boxSet σ b ↔ ∀ i, |x i| ≤ b := by
  rw [mem_boxSet_iff]; exact forall_congr' fun _ ↦ abs_le.symm

/-- Every coordinate hypercube `boxSet σ b` is compact in `σ → ℝ`. -/
theorem isCompact_boxSet (σ : Type*) (b : ℝ) : IsCompact (boxSet σ b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For `0 ≤ b`, the zero vector belongs to `boxSet σ b`. -/
theorem zero_mem_boxSet (σ : Type*) {b : ℝ} (hb : 0 ≤ b) : (0 : σ → ℝ) ∈ boxSet σ b :=
  mem_boxSet_iff.mpr fun _ ↦ by simp only [Pi.zero_apply, mem_Icc]; exact ⟨by linarith, hb⟩

/-- For `0 ≤ b`, `boxSet σ b` is nonempty. -/
theorem boxSet_nonempty (σ : Type*) {b : ℝ} (hb : 0 ≤ b) : (boxSet σ b).Nonempty :=
  ⟨0, zero_mem_boxSet σ hb⟩

/-- Every point `xStar : σ → ℝ` belongs to `boxSet σ (boxBound xStar)`. -/
theorem mem_boxSet_boxBound {σ : Type*} [Fintype σ] (xStar : σ → ℝ) :
    xStar ∈ boxSet σ (boxBound xStar) := mem_boxSet_iff_abs_le.mpr (abs_le_boxBound xStar)

/-- The box-truncated feasible region `K̄ = boxSet σ b ∩ feasibleSet fConstr`. -/
@[expose]
def truncFeasibleSet {σ ι : Type*} (fConstr : ι → MvPolynomial σ ℝ) (b : ℝ) : Set (σ → ℝ) :=
  boxSet σ b ∩ feasibleSet fConstr

theorem truncFeasibleSet_def {σ ι : Type*} (fConstr : ι → MvPolynomial σ ℝ) (b : ℝ) :
    truncFeasibleSet fConstr b = boxSet σ b ∩ feasibleSet fConstr := rfl

@[simp, grind =] theorem mem_truncFeasibleSet_iff {σ ι : Type*}
    {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} {x : σ → ℝ} :
    x ∈ truncFeasibleSet fConstr b ↔ x ∈ boxSet σ b ∧ x ∈ feasibleSet fConstr := Iff.rfl

/-- The truncated feasible region `truncFeasibleSet fConstr b` is always compact. -/
theorem isCompact_truncFeasibleSet {σ ι : Type*} (fConstr : ι → MvPolynomial σ ℝ) (b : ℝ) :
    IsCompact (truncFeasibleSet fConstr b) :=
  (isCompact_boxSet σ b).inter_right (isClosed_feasibleSet fConstr)

/-- Maximum absolute value `sSup ((fun x ↦ |eval x p|) '' boxSet σ b)` of a polynomial `p` on
`boxSet σ b`. -/
@[expose]
noncomputable def polyBoxMax {σ : Type*} (p : MvPolynomial σ ℝ) (b : ℝ) : ℝ :=
  sSup ((fun x ↦ |eval x p|) '' boxSet σ b)

theorem polyBoxMax_def {σ : Type*} (p : MvPolynomial σ ℝ) (b : ℝ) :
    polyBoxMax p b = sSup ((fun x ↦ |eval x p|) '' boxSet σ b) := rfl

/-- At every point `x ∈ boxSet σ b`, `|eval x p| ≤ polyBoxMax p b`. -/
theorem abs_eval_le_polyBoxMax {σ : Type*} (p : MvPolynomial σ ℝ) {b : ℝ} {x : σ → ℝ}
    (hx : x ∈ boxSet σ b) : |eval x p| ≤ polyBoxMax p b :=
  le_csSup
    ((isCompact_boxSet σ b).image (continuous_abs.comp (MvPolynomial.continuous_eval p))).bddAbove
    ⟨x, hx, rfl⟩

/-- For `0 ≤ b`, `polyBoxMax p b` is nonnegative. -/
theorem polyBoxMax_nonneg {σ : Type*} (p : MvPolynomial σ ℝ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ polyBoxMax p b :=
  (abs_nonneg _).trans (abs_eval_le_polyBoxMax p (zero_mem_boxSet σ hb))

/-- For `0 ≤ b`, `|eval x p|` attains `polyBoxMax p b` at some `x ∈ boxSet σ b`. -/
theorem exists_mem_boxSet_abs_eval_eq_polyBoxMax {σ : Type*} (p : MvPolynomial σ ℝ) {b : ℝ}
    (hb : 0 ≤ b) : ∃ x ∈ boxSet σ b, |eval x p| = polyBoxMax p b :=
  ((isCompact_boxSet σ b).image (continuous_abs.comp (MvPolynomial.continuous_eval p))).sSup_mem
    ((boxSet_nonempty σ hb).image _)

/-- If `polyBoxMax p b = 0`, then `p` vanishes identically on `boxSet σ b`. -/
theorem eval_eq_zero_of_mem_boxSet_of_polyBoxMax_eq_zero {σ : Type*} {p : MvPolynomial σ ℝ}
    {b : ℝ} (hp : polyBoxMax p b = 0) {x : σ → ℝ} (hx : x ∈ boxSet σ b) : eval x p = 0 :=
  abs_nonpos_iff.mp (hp ▸ abs_eval_le_polyBoxMax p hx)

/-- Uniform single-constraint upper bound on `boxSet σ b`: for `x ∈ boxSet σ b` and `1 ≤ r`,
`eval x p * (1 - (polyBoxMax p b)⁻¹ * eval x p) ^ (2 * r) ≤ polyBoxMax p b / (2 * r)`. -/
theorem mul_one_sub_inv_polyBoxMax_pow_le {σ : Type*} (p : MvPolynomial σ ℝ) {b : ℝ}
    {x : σ → ℝ} (hx : x ∈ boxSet σ b) {r : ℕ} (hr : 1 ≤ r) :
    eval x p * (1 - (polyBoxMax p b)⁻¹ * eval x p) ^ (2 * r) ≤
      polyBoxMax p b / (2 * (r : ℝ)) := by
  have hR_nn : 0 ≤ polyBoxMax p b := (abs_nonneg _).trans (abs_eval_le_polyBoxMax p hx)
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · rw [eval_eq_zero_of_mem_boxSet_of_polyBoxMax_eq_zero hR0.symm hx, ← hR0]; simp
  · rcases lt_or_ge (eval x p) 0 with hneg | hnn
    · have hpow_nn : 0 ≤ (1 - (polyBoxMax p b)⁻¹ * eval x p) ^ (2 * r) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
      exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hpow_nn).trans (by positivity)
    · let t : ℝ := (polyBoxMax p b)⁻¹ * eval x p
      have ht0 : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hR_pos.le) hnn
      have ht1 : t ≤ 1 := by
        dsimp [t]; rw [inv_mul_le_iff₀ hR_pos, mul_one]
        exact (le_abs_self _).trans (abs_eval_le_polyBoxMax p hx)
      have hbern := mul_one_sub_pow_le_inv ht0 ht1 (show 1 ≤ 2 * r by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
      calc eval x p * (1 - t) ^ (2 * r)
          = polyBoxMax p b * (t * (1 - t) ^ (2 * r)) := by
            dsimp [t]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
        _ ≤ polyBoxMax p b * (1 / (2 * (r : ℝ))) := mul_le_mul_of_nonneg_left hbern hR_pos.le
        _ = polyBoxMax p b / (2 * (r : ℝ)) := mul_one_div _ _

/-- The polynomial box-penalty `ψ_r = - ∑ j, fConstr j * (1 - C (R_j⁻¹) * fConstr j) ^ (2 * r)`. -/
@[expose]
noncomputable def boxPenaltyPoly {σ ι : Type*} [Fintype ι] (fConstr : ι → MvPolynomial σ ℝ)
    (b : ℝ) (r : ℕ) : MvPolynomial σ ℝ :=
  - ∑ j : ι, fConstr j * (1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ (2 * r)

theorem boxPenaltyPoly_def {σ ι : Type*} [Fintype ι] (fConstr : ι → MvPolynomial σ ℝ)
    (b : ℝ) (r : ℕ) :
    boxPenaltyPoly fConstr b r =
      - ∑ j : ι, fConstr j * (1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ (2 * r) := rfl

@[simp, grind =] theorem eval_boxPenaltyPoly {σ ι : Type*} [Fintype ι]
    (fConstr : ι → MvPolynomial σ ℝ) (b : ℝ) (r : ℕ) (x : σ → ℝ) :
    eval x (boxPenaltyPoly fConstr b r) =
      - ∑ j : ι, eval x (fConstr j) *
        (1 - (polyBoxMax (fConstr j) b)⁻¹ * eval x (fConstr j)) ^ (2 * r) := by
  simp [boxPenaltyPoly_def]

/-- Pointwise monotonicity of `boxPenaltyPoly fConstr b r` in `r` on `boxSet σ b`. -/
theorem eval_boxPenaltyPoly_mono {σ ι : Type*} [Fintype ι] (fConstr : ι → MvPolynomial σ ℝ)
    {b : ℝ} {x : σ → ℝ} (hx : x ∈ boxSet σ b) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    eval x (boxPenaltyPoly fConstr b r₁) ≤ eval x (boxPenaltyPoly fConstr b r₂) := by
  rw [eval_boxPenaltyPoly, eval_boxPenaltyPoly, neg_le_neg_iff]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hR_nn : 0 ≤ polyBoxMax (fConstr j) b :=
    (abs_nonneg _).trans (abs_eval_le_polyBoxMax (fConstr j) hx)
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · rw [eval_eq_zero_of_mem_boxSet_of_polyBoxMax_eq_zero hR0.symm hx]; simp
  · let t : ℝ := (polyBoxMax (fConstr j) b)⁻¹ * eval x (fConstr j)
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [inv_mul_le_iff₀ hR_pos, mul_one]
      exact (le_abs_self _).trans (abs_eval_le_polyBoxMax (fConstr j) hx)
    have hmono := neg_le_neg_iff.mp (neg_mul_one_sub_pow_mono (by linarith : t ≤ 2) hr)
    have hid (k : ℕ) : eval x (fConstr j) * (1 - t) ^ k =
        polyBoxMax (fConstr j) b * (t * (1 - t) ^ k) := by
      dsimp [t]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul]
    rw [hid (2 * r₂), hid (2 * r₁)]
    exact mul_le_mul_of_nonneg_left hmono hR_pos.le

end BoxAndPenalty

section AugSupportAndUnitCoeff

/-- The augmented exponent support `insert 0 p.support` (`F̃ = F ∪ {0}`) of a polynomial `p`. -/
@[expose]
noncomputable def augSupport {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ) :
    Finset (σ →₀ ℕ) := insert 0 p.support

theorem augSupport_def {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ) :
    augSupport p = insert 0 p.support := rfl

@[simp, grind =] theorem mem_augSupport_iff {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ ℝ} {α : σ →₀ ℕ} :
    α ∈ augSupport p ↔ α = 0 ∨ α ∈ p.support := Finset.mem_insert

/-- The zero multi-index belongs to `augSupport p` for every polynomial `p`. -/
theorem zero_mem_augSupport {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ) :
    (0 : σ →₀ ℕ) ∈ augSupport p := Finset.mem_insert_self 0 p.support

/-- `p.support` is contained in `augSupport p`. -/
theorem support_subset_augSupport {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ) :
    p.support ⊆ augSupport p := Finset.subset_insert 0 p.support

/-- Every multi-index in `k • augSupport p` has total degree at most `k * p.totalDegree`. -/
theorem totalDegree_le_of_mem_nsmul_augSupport {σ : Type*} [DecidableEq σ]
    {p : MvPolynomial σ ℝ} {k : ℕ} {α : σ →₀ ℕ} (hα : α ∈ k • augSupport p) :
    α.degree ≤ k * p.totalDegree := by
  induction k generalizing α with
  | zero => rw [zero_nsmul, Finset.mem_zero] at hα; simp [hα]
  | succ n ih =>
    rw [succ_nsmul, Finset.mem_add] at hα
    obtain ⟨β, hβ, γ, hγ, rfl⟩ := hα
    have hγ_deg : γ.degree ≤ p.totalDegree :=
      (mem_augSupport_iff.mp hγ).elim (fun h0 ↦ by simp [h0]) MvPolynomial.le_totalDegree
    calc (β + γ).degree = β.degree + γ.degree := map_add _ β γ
      _ ≤ n * p.totalDegree + p.totalDegree := Nat.add_le_add (ih hβ) hγ_deg
      _ = (n + 1) * p.totalDegree := (Nat.succ_mul n p.totalDegree).symm

/-- For every scalar `c : ℝ` and `r : ℕ`, `(1 - C c * p) ^ (2 * r)` belongs to the sparse SOS cone
`IsSupportedSOS (r • augSupport p)`. -/
theorem isSupportedSOS_one_sub_C_mul_pow {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (c : ℝ) (r : ℕ) :
    IsSupportedSOS (r • augSupport p) ((1 - C c * p) ^ (2 * r)) := by
  refine isSupportedSOS_pow_two_mul (fun α hα ↦ ?_) r
  rw [mem_augSupport_iff]
  by_cases h0 : α = 0
  · exact Or.inl h0
  · refine Or.inr (MvPolynomial.mem_support_iff.mpr fun hp0 ↦ ?_)
    apply MvPolynomial.mem_support_iff.mp hα
    have hsub : (1 - C c * p).coeff α = (1 : MvPolynomial σ ℝ).coeff α - (C c * p).coeff α :=
      (lcoeff ℝ α).map_sub 1 (C c * p)
    rw [hsub, coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h.symm h0, coeff_C_mul, hp0,
      mul_zero, sub_zero]

/-- The set `Π` of polynomials whose coefficients all have absolute value at most `1`. -/
@[expose]
def IsUnitCoeffPoly {σ : Type*} (p : MvPolynomial σ ℝ) : Prop := ∀ α : σ →₀ ℕ, |p.coeff α| ≤ 1

theorem isUnitCoeffPoly_def {σ : Type*} (p : MvPolynomial σ ℝ) :
    IsUnitCoeffPoly p = (∀ α : σ →₀ ℕ, |p.coeff α| ≤ 1) := rfl

@[simp, grind =] theorem isUnitCoeffPoly_iff {σ : Type*} {p : MvPolynomial σ ℝ} :
    IsUnitCoeffPoly p ↔ ∀ α : σ →₀ ℕ, |p.coeff α| ≤ 1 := Iff.rfl

/-- For `1 ≤ r` and `1 ≤ b`, `thetaBoxPoly σ r b` belongs to `IsUnitCoeffPoly`. -/
theorem isUnitCoeffPoly_thetaBoxPoly {σ : Type*} [Fintype σ] {r : ℕ} (hr : 1 ≤ r)
    {b : ℝ} (hb : 1 ≤ b) : IsUnitCoeffPoly (thetaBoxPoly σ r b) := by
  classical
  intro α
  have hadd : (1 + ∑ i : σ, C (b⁻¹ ^ (2 * r)) * (X i : MvPolynomial σ ℝ) ^ (2 * r)).coeff α =
      (1 : MvPolynomial σ ℝ).coeff α +
        (∑ i : σ, C (b⁻¹ ^ (2 * r)) * (X i : MvPolynomial σ ℝ) ^ (2 * r)).coeff α :=
    (lcoeff ℝ α).map_add _ _
  rw [thetaBoxPoly_def, hadd, coeff_one, coeff_sum]
  have h2r_ne : 2 * r ≠ 0 := by omega
  have hterm (i : σ) : (C (b⁻¹ ^ (2 * r)) * (X i : MvPolynomial σ ℝ) ^ (2 * r)).coeff α =
      if Finsupp.single i (2 * r) = α then b⁻¹ ^ (2 * r) else 0 := by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  simp_rw [hterm]
  by_cases hα0 : α = 0
  · subst hα0
    have hne0 (i : σ) : Finsupp.single i (2 * r) ≠ 0 :=
      fun h ↦ h2r_ne (by simpa using Finsupp.ext_iff.mp h i)
    simp [hne0]
  · simp only [Ne.symm hα0, ↓reduceIte, zero_add]
    by_cases hex : ∃ i : σ, Finsupp.single i (2 * r) = α
    · obtain ⟨i₀, hi₀⟩ := hex
      have huniq (i : σ) : Finsupp.single i (2 * r) = α ↔ i = i₀ :=
        ⟨fun hi ↦ Finsupp.single_left_injective h2r_ne (hi.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
      simp_rw [huniq]
      rw [Finset.sum_ite_eq' Finset.univ i₀]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hinv_nn : 0 ≤ b⁻¹ := inv_nonneg.mpr (zero_le_one.trans hb)
      rw [abs_of_nonneg (pow_nonneg hinv_nn _)]
      exact pow_le_one₀ hinv_nn (inv_le_one_of_one_le₀ hb)
    · push Not at hex; simp [hex]

end AugSupportAndUnitCoeff

/-! ### 3. Lasserre SOS, perturbed sparse SOS, and Adaptive SOS relaxations -/

section LasserreHierarchy

/-- Lasserre multiplier half-degree bound `r_j = r - ⌈d / 2⌉ = r - (d + 1) / 2`. -/
@[expose]
def lasserreOrder (r d : ℕ) : ℕ := r - (d + 1) / 2

theorem lasserreOrder_def (r d : ℕ) : lasserreOrder r d = r - (d + 1) / 2 := rfl

/-- Whenever `d ≤ 2 * r`, `2 * lasserreOrder r d + d ≤ 2 * r`. -/
theorem two_mul_lasserreOrder_add_le {r d : ℕ} (hd : d ≤ 2 * r) :
    2 * lasserreOrder r d + d ≤ 2 * r := by rw [lasserreOrder_def]; omega

/-- `lasserreOrder r d` is monotone in the relaxation order `r`. -/
theorem lasserreOrder_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (d : ℕ) :
    lasserreOrder r₁ d ≤ lasserreOrder r₂ d := by rw [lasserreOrder_def, lasserreOrder_def]; omega

/-- Degree-guarded Lasserre SOS multiplier condition for constraint `p` at relaxation order `r`:
either `σj = 0`, or `p.totalDegree ≤ 2 * r` and `σj ∈ Σ_{lasserreOrder r p.totalDegree}`. -/
@[expose]
def IsLasserreMultSOS {σ : Type*} (r : ℕ) (p σj : MvPolynomial σ ℝ) : Prop :=
  σj = 0 ∨ (p.totalDegree ≤ 2 * r ∧ IsBoundedDegreeSOS (lasserreOrder r p.totalDegree) σj)

theorem isLasserreMultSOS_def {σ : Type*} (r : ℕ) (p σj : MvPolynomial σ ℝ) :
    IsLasserreMultSOS r p σj =
      (σj = 0 ∨ (p.totalDegree ≤ 2 * r ∧
        IsBoundedDegreeSOS (lasserreOrder r p.totalDegree) σj)) := rfl

@[simp, grind =] theorem isLasserreMultSOS_iff {σ : Type*} {r : ℕ} {p σj : MvPolynomial σ ℝ} :
    IsLasserreMultSOS r p σj ↔
      σj = 0 ∨ (p.totalDegree ≤ 2 * r ∧
        IsBoundedDegreeSOS (lasserreOrder r p.totalDegree) σj) := Iff.rfl

/-- Zero is a valid Lasserre SOS multiplier at every order `r`. -/
theorem isLasserreMultSOS_zero {σ : Type*} (r : ℕ) (p : MvPolynomial σ ℝ) :
    IsLasserreMultSOS r p 0 := Or.inl rfl

/-- When `p.totalDegree ≤ 2 * r`, `IsLasserreMultSOS r p σj` reduces to
`IsBoundedDegreeSOS (lasserreOrder r p.totalDegree) σj`. -/
theorem isLasserreMultSOS_of_totalDegree_le {σ : Type*} {r : ℕ} {p σj : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ 2 * r) :
    IsLasserreMultSOS r p σj ↔ IsBoundedDegreeSOS (lasserreOrder r p.totalDegree) σj :=
  ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ isBoundedDegreeSOS_zero _) And.right, fun h ↦ Or.inr ⟨hp, h⟩⟩

/-- When `2 * r < p.totalDegree`, the only valid Lasserre SOS multiplier at order `r` is `0`. -/
theorem isLasserreMultSOS_of_lt_totalDegree {σ : Type*} {r : ℕ} {p σj : MvPolynomial σ ℝ}
    (hp : 2 * r < p.totalDegree) : IsLasserreMultSOS r p σj ↔ σj = 0 :=
  ⟨fun h ↦ h.elim id fun ⟨hle, _⟩ ↦ absurd hle hp.not_ge, Or.inl⟩

/-- Every Lasserre SOS multiplier is a sum of squares. -/
theorem IsLasserreMultSOS.isSumSq {σ : Type*} {r : ℕ} {p σj : MvPolynomial σ ℝ}
    (h : IsLasserreMultSOS r p σj) : IsSumSq σj :=
  h.elim (fun h0 ↦ h0 ▸ IsSumSq.zero) fun ⟨_, hsos⟩ ↦ hsos.isSumSq

/-- Every Lasserre SOS multiplier evaluates nonnegatively at every point `x : σ → ℝ`. -/
theorem IsLasserreMultSOS.eval_nonneg {σ : Type*} {r : ℕ} {p σj : MvPolynomial σ ℝ}
    (h : IsLasserreMultSOS r p σj) (x : σ → ℝ) : 0 ≤ eval x σj :=
  MvPolynomial.isSumSq_eval_nonneg h.isSumSq x

/-- For any Lasserre SOS multiplier `σj` of `p` at order `r`, `(σj * p).totalDegree ≤ 2 * r`. -/
theorem IsLasserreMultSOS.totalDegree_mul_le {σ : Type*} {r : ℕ} {p σj : MvPolynomial σ ℝ}
    (h : IsLasserreMultSOS r p σj) : (σj * p).totalDegree ≤ 2 * r := by
  rcases h with rfl | ⟨hp, hsos⟩
  · simp
  · exact (totalDegree_mul σj p).trans
      ((Nat.add_le_add_right hsos.totalDegree_le _).trans (two_mul_lasserreOrder_add_le hp))

/-- Monotonicity of `IsLasserreMultSOS` in the relaxation order `r`. -/
theorem IsLasserreMultSOS.mono {σ : Type*} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {p σj : MvPolynomial σ ℝ} (h : IsLasserreMultSOS r₁ p σj) : IsLasserreMultSOS r₂ p σj := by
  rcases h with rfl | ⟨hp, hsos⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hp.trans (Nat.mul_le_mul_left 2 hr), hsos.mono (lasserreOrder_mono hr _)⟩

/-- `IsLasserreMultSOS r p` is closed under addition. -/
theorem IsLasserreMultSOS.add {σ : Type*} {r : ℕ} {p σ₁ σ₂ : MvPolynomial σ ℝ}
    (h₁ : IsLasserreMultSOS r p σ₁) (h₂ : IsLasserreMultSOS r p σ₂) :
    IsLasserreMultSOS r p (σ₁ + σ₂) := by
  rcases h₁ with rfl | ⟨hp, hs₁⟩
  · rw [zero_add]; exact h₂
  · rcases h₂ with rfl | ⟨_, hs₂⟩
    · rw [add_zero]; exact Or.inr ⟨hp, hs₁⟩
    · exact Or.inr ⟨hp, hs₁.add hs₂⟩

private lemma totalDegree_finset_sum_le {σ κ : Type*} (s : Finset κ)
    (g : κ → MvPolynomial σ ℝ) {d : ℕ} (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans <|
      max_le (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma isBoundedDegreeSOS_sq_mul {σ : Type*} {d : ℕ} (a : MvPolynomial σ ℝ)
    {p : MvPolynomial σ ℝ} (hp : IsBoundedDegreeSOS d p) :
    IsBoundedDegreeSOS (d + a.totalDegree) (a ^ 2 * p) := by
  obtain ⟨k, h, hdeg, rfl⟩ := isBoundedDegreeSOS_iff.mp hp
  refine isBoundedDegreeSOS_iff.mpr ⟨k, fun j ↦ a * h j, fun j ↦ ?_, ?_⟩
  · calc (a * h j).totalDegree ≤ a.totalDegree + (h j).totalDegree := totalDegree_mul a (h j)
      _ ≤ a.totalDegree + d := Nat.add_le_add_left (hdeg j) _
      _ = d + a.totalDegree := Nat.add_comm _ _
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_pow a (h j) 2).symm

/-- Membership in the truncated quadratic module `M_r(f_1, ..., f_m)` of degree at most `2 * r`. -/
@[expose]
def InTruncatedQuadraticModule {σ ι : Type*} [Fintype ι] (r : ℕ)
    (fConstr : ι → MvPolynomial σ ℝ) (g : MvPolynomial σ ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsLasserreMultSOS r (fConstr j) (σm j)) ∧
      g = σ₀ + ∑ j, σm j * fConstr j

theorem inTruncatedQuadraticModule_def {σ ι : Type*} [Fintype ι] (r : ℕ)
    (fConstr : ι → MvPolynomial σ ℝ) (g : MvPolynomial σ ℝ) :
    InTruncatedQuadraticModule r fConstr g =
      (∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsLasserreMultSOS r (fConstr j) (σm j)) ∧
          g = σ₀ + ∑ j, σm j * fConstr j) := rfl

@[simp, grind =] theorem inTruncatedQuadraticModule_iff {σ ι : Type*} [Fintype ι] {r : ℕ}
    {fConstr : ι → MvPolynomial σ ℝ} {g : MvPolynomial σ ℝ} :
    InTruncatedQuadraticModule r fConstr g ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsLasserreMultSOS r (fConstr j) (σm j)) ∧
          g = σ₀ + ∑ j, σm j * fConstr j := Iff.rfl

/-- Every element of `InTruncatedQuadraticModule r fConstr` has total degree at most `2 * r`. -/
theorem InTruncatedQuadraticModule.totalDegree_le {σ ι : Type*} [Fintype ι] {r : ℕ}
    {fConstr : ι → MvPolynomial σ ℝ} {g : MvPolynomial σ ℝ}
    (hg : InTruncatedQuadraticModule r fConstr g) : g.totalDegree ≤ 2 * r := by
  obtain ⟨σ₀, σm, hσ₀, hσm, rfl⟩ := hg
  exact (totalDegree_add _ _).trans <|
    max_le hσ₀.totalDegree_le
      (totalDegree_finset_sum_le Finset.univ _ fun j _ ↦ (hσm j).totalDegree_mul_le)

/-- Every element of `InTruncatedQuadraticModule r fConstr` belongs to
`AddSubmonoid.quadraticModuleClosure (Set.range fConstr)`. -/
theorem InTruncatedQuadraticModule.mem_quadraticModuleClosure {σ ι : Type*} [Fintype ι] {r : ℕ}
    {fConstr : ι → MvPolynomial σ ℝ} {g : MvPolynomial σ ℝ}
    (hg : InTruncatedQuadraticModule r fConstr g) :
    g ∈ AddSubmonoid.quadraticModuleClosure (Set.range fConstr) := by
  obtain ⟨σ₀, σm, hσ₀, hσm, rfl⟩ := hg
  set M := AddSubmonoid.quadraticModuleClosure (Set.range fConstr)
  have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range fConstr)
  refine M.add_mem (hM.mem_of_isSumSq hσ₀.isSumSq) (M.sum_mem fun j _ ↦ ?_)
  exact hM.isSumSq_mul_mem (hσm j).isSumSq
    (AddSubmonoid.subset_quadraticModuleClosure (Set.range fConstr) ⟨j, rfl⟩)

/-- Every polynomial in `InTruncatedQuadraticModule r fConstr` evaluates nonnegatively on
`feasibleSet fConstr`. -/
theorem InTruncatedQuadraticModule.eval_nonneg_of_mem_feasibleSet {σ ι : Type*} [Fintype ι]
    {r : ℕ} {fConstr : ι → MvPolynomial σ ℝ} {g : MvPolynomial σ ℝ}
    (hg : InTruncatedQuadraticModule r fConstr g)
    {x : σ → ℝ} (hx : x ∈ feasibleSet fConstr) : 0 ≤ eval x g := by
  obtain ⟨σ₀, σm, hσ₀, hσm, rfl⟩ := hg
  rw [map_add, map_sum]
  exact add_nonneg (hσ₀.eval_nonneg x) <| Finset.sum_nonneg fun j _ ↦ by
    rw [map_mul]; exact mul_nonneg ((hσm j).eval_nonneg x) (hx j)

/-- Monotonicity of `InTruncatedQuadraticModule` in the relaxation order `r`. -/
theorem InTruncatedQuadraticModule.mono {σ ι : Type*} [Fintype ι] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {fConstr : ι → MvPolynomial σ ℝ} {g : MvPolynomial σ ℝ}
    (hg : InTruncatedQuadraticModule r₁ fConstr g) : InTruncatedQuadraticModule r₂ fConstr g :=
  let ⟨σ₀, σm, hσ₀, hσm, h⟩ := hg; ⟨σ₀, σm, hσ₀.mono hr, fun j ↦ (hσm j).mono hr, h⟩

/-- `InTruncatedQuadraticModule r fConstr` is closed under addition. -/
theorem InTruncatedQuadraticModule.add {σ ι : Type*} [Fintype ι] {r : ℕ}
    {fConstr : ι → MvPolynomial σ ℝ} {g₁ g₂ : MvPolynomial σ ℝ}
    (h₁ : InTruncatedQuadraticModule r fConstr g₁)
    (h₂ : InTruncatedQuadraticModule r fConstr g₂) :
    InTruncatedQuadraticModule r fConstr (g₁ + g₂) := by
  obtain ⟨σ₀, σm, hσ₀, hσm, rfl⟩ := h₁; obtain ⟨τ₀, τm, hτ₀, hτm, rfl⟩ := h₂
  refine ⟨σ₀ + τ₀, fun j ↦ σm j + τm j, hσ₀.add hτ₀, fun j ↦ (hσm j).add (hτm j), ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]; ring

/-- Exhaustion of the quadratic module by truncated quadratic modules: every element of
`AddSubmonoid.quadraticModuleClosure (Set.range fConstr)` lies in
`InTruncatedQuadraticModule r fConstr` for some relaxation order `r : ℕ`. -/
theorem exists_inTruncatedQuadraticModule_of_mem_quadraticModuleClosure
    {σ ι : Type*} [Fintype ι] {fConstr : ι → MvPolynomial σ ℝ} {g : MvPolynomial σ ℝ}
    (hg : g ∈ AddSubmonoid.quadraticModuleClosure (Set.range fConstr)) :
    ∃ r : ℕ, InTruncatedQuadraticModule r fConstr g := by
  classical
  let U : AddSubmonoid (MvPolynomial σ ℝ) :=
    { carrier := {p | ∃ r : ℕ, InTruncatedQuadraticModule r fConstr p}
      zero_mem' := ⟨0, 0, 0, isBoundedDegreeSOS_zero 0, fun _ ↦ isLasserreMultSOS_zero 0 _, by simp⟩
      add_mem' := fun {p q} ⟨r₁, hp⟩ ⟨r₂, hq⟩ ↦
        ⟨max r₁ r₂, (hp.mono (le_max_left _ _)).add (hq.mono (le_max_right _ _))⟩ }
  have hU_qm : U.IsQuadraticModule := by
    refine AddSubmonoid.isQuadraticModule_iff.mpr ⟨?_, fun a p ⟨r, σ₀, σm, hσ₀, hσm, hp_eq⟩ ↦ ?_⟩
    · exact ⟨0, 1, 0, isBoundedDegreeSOS_one 0, fun _ ↦ isLasserreMultSOS_zero 0 _, by simp⟩
    · refine ⟨r + a.totalDegree, a ^ 2 * σ₀, fun j ↦ a ^ 2 * σm j,
        isBoundedDegreeSOS_sq_mul a hσ₀, fun j ↦ ?_, ?_⟩
      · dsimp only
        rcases hσm j with h0 | ⟨hdj, hsj⟩
        · rw [h0, mul_zero]; exact isLasserreMultSOS_zero _ _
        · refine Or.inr ⟨hdj.trans (by omega), ?_⟩
          have hord : lasserreOrder r (fConstr j).totalDegree + a.totalDegree =
              lasserreOrder (r + a.totalDegree) (fConstr j).totalDegree := by
            rw [lasserreOrder_def, lasserreOrder_def]; omega
          exact hord ▸ isBoundedDegreeSOS_sq_mul a hsj
      · rw [hp_eq, mul_add, Finset.mul_sum]
        exact congrArg (a ^ 2 * σ₀ + ·)
          (Finset.sum_congr rfl fun j _ ↦ (mul_assoc (a ^ 2) (σm j) (fConstr j)).symm)
  have hrange : Set.range fConstr ⊆ (U : Set (MvPolynomial σ ℝ)) := by
    rintro _ ⟨j₀, rfl⟩
    refine ⟨(fConstr j₀).totalDegree, 0, fun j ↦ if j = j₀ then 1 else 0,
      isBoundedDegreeSOS_zero _, fun j ↦ ?_, by simp⟩
    by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte]; exact Or.inr ⟨by omega, isBoundedDegreeSOS_one _⟩
    · simp [hj]
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hU_qm).mpr hrange hg

/-- Feasible set `{ρ : ℝ | InTruncatedQuadraticModule r fConstr (f - C ρ)}` of Lasserre's order-`r`
SOS relaxation Eq. (2) (`newSec1.tex:39-47`). -/
@[expose]
def lasserreSOSFeasibleSet {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) : Set ℝ :=
  {ρ | InTruncatedQuadraticModule r fConstr (f - C ρ)}

theorem lasserreSOSFeasibleSet_def {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    lasserreSOSFeasibleSet f fConstr r = {ρ | InTruncatedQuadraticModule r fConstr (f - C ρ)} := rfl

@[simp, grind =] theorem mem_lasserreSOSFeasibleSet_iff {σ ι : Type*} [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {r : ℕ} {ρ : ℝ} :
    ρ ∈ lasserreSOSFeasibleSet f fConstr r ↔ InTruncatedQuadraticModule r fConstr (f - C ρ) :=
  Iff.rfl

/-- `lasserreSOSFeasibleSet` is monotone in the relaxation order `r`. -/
theorem lasserreSOSFeasibleSet_mono {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    lasserreSOSFeasibleSet f fConstr r₁ ⊆ lasserreSOSFeasibleSet f fConstr r₂ :=
  fun _ hρ ↦ hρ.mono hr

/-- Weak duality at the feasible-set level: every Lasserre SOS feasible bound is a true lower bound
of the POP on `feasibleSet fConstr`. -/
theorem lasserreSOSFeasibleSet_subset_popLowerBoundSet {σ ι : Type*} [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    lasserreSOSFeasibleSet f fConstr r ⊆ popLowerBoundSet f fConstr := by
  intro ρ hρ x hx
  have hev := hρ.eval_nonneg_of_mem_feasibleSet hx
  rwa [map_sub, eval_C] at hev

/-- When `feasibleSet fConstr` is nonempty, `lasserreSOSFeasibleSet` is bounded above. -/
theorem bddAbove_lasserreSOSFeasibleSet_of_nonempty {σ ι : Type*} [Fintype ι]
    (f : MvPolynomial σ ℝ) {fConstr : ι → MvPolynomial σ ℝ}
    (hfeas : (feasibleSet fConstr).Nonempty) (r : ℕ) :
    BddAbove (lasserreSOSFeasibleSet f fConstr r) :=
  (bddAbove_popLowerBoundSet_of_nonempty f hfeas).mono
    (lasserreSOSFeasibleSet_subset_popLowerBoundSet f fConstr r)

/-- Optimal value `ρ_r = sSup (lasserreSOSFeasibleSet f fConstr r)` of Lasserre's order-`r` SOS
relaxation Eq. (2) (`newSec1.tex:39-47`). -/
@[expose]
noncomputable def lasserreSOSOptVal {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) : ℝ :=
  sSup (lasserreSOSFeasibleSet f fConstr r)

theorem lasserreSOSOptVal_def {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    lasserreSOSOptVal f fConstr r = sSup (lasserreSOSFeasibleSet f fConstr r) := rfl

/-- When `lasserreSOSFeasibleSet f fConstr r` is nonempty, `lasserreSOSOptVal f fConstr r` belongs
to `popLowerBoundSet f fConstr`. -/
theorem lasserreSOSOptVal_mem_popLowerBoundSet {σ ι : Type*} [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {r : ℕ}
    (hlas : (lasserreSOSFeasibleSet f fConstr r).Nonempty) :
    lasserreSOSOptVal f fConstr r ∈ popLowerBoundSet f fConstr := fun _ hx ↦
  sub_nonneg.mpr <| csSup_le hlas fun _ hρ ↦
    le_eval_of_mem_popLowerBoundSet (lasserreSOSFeasibleSet_subset_popLowerBoundSet f fConstr r hρ)
      hx

/-- Weak duality between Lasserre's SOS relaxation and the POP optimal value. -/
theorem lasserreSOSOptVal_le_popOptVal {σ ι : Type*} [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ)
    (hlas : (lasserreSOSFeasibleSet f fConstr r).Nonempty)
    (hfeas : (feasibleSet fConstr).Nonempty) :
    lasserreSOSOptVal f fConstr r ≤ popOptVal f fConstr :=
  csSup_le_csSup (bddAbove_popLowerBoundSet_of_nonempty f hfeas) hlas
    (lasserreSOSFeasibleSet_subset_popLowerBoundSet f fConstr r)

/-- Monotonicity of `lasserreSOSOptVal` in `r` when feasible. -/
theorem lasserreSOSOptVal_mono {σ ι : Type*} [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hlas : (lasserreSOSFeasibleSet f fConstr r₁).Nonempty)
    (hfeas : (feasibleSet fConstr).Nonempty) :
    lasserreSOSOptVal f fConstr r₁ ≤ lasserreSOSOptVal f fConstr r₂ :=
  csSup_le_csSup (bddAbove_lasserreSOSFeasibleSet_of_nonempty f hfeas r₂) hlas
    (lasserreSOSFeasibleSet_mono f fConstr hr)

/-- Compactness of the POP feasible set when the generated quadratic module is Archimedean. -/
theorem isCompact_feasibleSet_of_isArchimedeanQuadraticModule {σ ι : Type*}
    {fConstr : ι → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure
      (Set.range fConstr)).IsArchimedeanQuadraticModule) :
    IsCompact (feasibleSet fConstr) := by
  rw [feasibleSet_eq_basicClosedSet_range, ← MvPolynomial.basicClosedSet_quadraticModuleClosure]
  exact hArch.isCompact_basicClosedSet

/-- **Lasserre's Archimedean Convergence Theorem**: over finitely many variables (`[Finite σ]`),
if `AddSubmonoid.quadraticModuleClosure (Set.range fConstr)` is Archimedean and
`feasibleSet fConstr` is nonempty, then `feasibleSet fConstr` is compact and
`lasserreSOSOptVal f fConstr r` converges to `popOptVal f fConstr` as `r → ∞`. -/
theorem tendsto_lasserreSOSOptVal_of_isArchimedeanQuadraticModule
    {σ ι : Type*} [Finite σ] [Fintype ι] (f : MvPolynomial σ ℝ) {fConstr : ι → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure
      (Set.range fConstr)).IsArchimedeanQuadraticModule)
    (hne : (feasibleSet fConstr).Nonempty) :
    IsCompact (feasibleSet fConstr) ∧
      Tendsto (lasserreSOSOptVal f fConstr) atTop (𝓝 (popOptVal f fConstr)) := by
  have hK : IsCompact (feasibleSet fConstr) :=
    isCompact_feasibleSet_of_isArchimedeanQuadraticModule hArch
  refine ⟨hK, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨xStar, hxStar, hmin⟩ :=
    hK.exists_isMinOn hne (MvPolynomial.continuous_eval f).continuousOn
  have hxMin : IsPOPMinimizer f fConstr xStar := ⟨hxStar, isMinOn_iff.mp hmin⟩
  let fStar : ℝ := popOptVal f fConstr
  have hfStar_eq : fStar = eval xStar f := hxMin.popOptVal_eq
  have hpos : ∀ x ∈ MvPolynomial.basicClosedSet
      (AddSubmonoid.quadraticModuleClosure (Set.range fConstr) : Set (MvPolynomial σ ℝ)),
      0 < eval x (f - C (fStar - ε / 2)) := fun x hx ↦ by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure,
      ← feasibleSet_eq_basicClosedSet_range] at hx
    have hle : fStar ≤ eval x f := hfStar_eq ▸ hxMin.eval_le hx
    rw [map_sub, eval_C]; linarith
  have hmem := MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch hpos
  obtain ⟨N, hN⟩ := exists_inTruncatedQuadraticModule_of_mem_quadraticModuleClosure hmem
  refine ⟨N, fun r hr ↦ ?_⟩
  have hfeas_r : fStar - ε / 2 ∈ lasserreSOSFeasibleSet f fConstr r :=
    lasserreSOSFeasibleSet_mono f fConstr hr hN
  have hlo : fStar - ε / 2 ≤ lasserreSOSOptVal f fConstr r :=
    le_csSup (bddAbove_lasserreSOSFeasibleSet_of_nonempty f hne r) hfeas_r
  have hhi : lasserreSOSOptVal f fConstr r ≤ fStar :=
    lasserreSOSOptVal_le_popOptVal f fConstr r ⟨_, hfeas_r⟩ hne
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end LasserreHierarchy

section PerturbedAndAdaptiveSOS

/-- Feasible set of the perturbed sparse SOS relaxation Eq. (5) (`newSec2.tex:137-146`):
`f - C ρ + ε • thetaBoxPoly σ r b - ∑ j, fConstr j * σm j = σ₀` with `σ₀ ∈ Σ_r` and
`σm j ∈ Σ(rTilde • augSupport (fConstr j))`. -/
@[expose]
def perturbedSparseSOSFeasibleSet {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (rTilde r : ℕ) : Set ℝ :=
  {ρ | ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsSupportedSOS (rTilde • augSupport (fConstr j)) (σm j)) ∧
      f - C ρ + ε • thetaBoxPoly σ r b - ∑ j, fConstr j * σm j = σ₀}

theorem perturbedSparseSOSFeasibleSet_def {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (rTilde r : ℕ) :
    perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r =
      {ρ | ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsSupportedSOS (rTilde • augSupport (fConstr j)) (σm j)) ∧
          f - C ρ + ε • thetaBoxPoly σ r b - ∑ j, fConstr j * σm j = σ₀} := rfl

@[simp, grind =] theorem mem_perturbedSparseSOSFeasibleSet_iff
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b ε : ℝ} {rTilde r : ℕ} {ρ : ℝ} :
    ρ ∈ perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsSupportedSOS (rTilde • augSupport (fConstr j)) (σm j)) ∧
          f - C ρ + ε • thetaBoxPoly σ r b - ∑ j, fConstr j * σm j = σ₀ := Iff.rfl

/-- Optimal value `ρ̂(ε, rTilde, r) = sSup (perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r)`
of the perturbed sparse SOS relaxation Eq. (5) (`newSec2.tex:137-146`). -/
@[expose]
noncomputable def perturbedSparseSOSOptVal {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (rTilde r : ℕ) : ℝ :=
  sSup (perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r)

theorem perturbedSparseSOSOptVal_def {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (rTilde r : ℕ) :
    perturbedSparseSOSOptVal f fConstr b ε rTilde r =
      sSup (perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r) := rfl

/-- Pointwise upper bound on `perturbedSparseSOSFeasibleSet`: at every `x ∈ feasibleSet fConstr`,
`ρ ≤ eval x f + ε * eval x (thetaBoxPoly σ r b)`. -/
theorem le_eval_add_smul_of_mem_perturbedSparseSOSFeasibleSet
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b ε : ℝ} {rTilde r : ℕ}
    {ρ : ℝ} (hρ : ρ ∈ perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r)
    {x : σ → ℝ} (hx : x ∈ feasibleSet fConstr) :
    ρ ≤ eval x f + ε * eval x (thetaBoxPoly σ r b) := by
  obtain ⟨σ₀, σm, hσ₀, hσm, heq⟩ := hρ
  have hev := congrArg (eval x) heq
  rw [smul_eq_C_mul] at hev
  simp only [map_sub, map_add, eval_C, map_mul, map_sum] at hev
  have h0 : 0 ≤ eval x σ₀ := hσ₀.eval_nonneg x
  have hsum : 0 ≤ ∑ j : ι, eval x (fConstr j) * eval x (σm j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j) ((hσm j).eval_nonneg x)
  linarith

/-- When `feasibleSet fConstr` is nonempty, `perturbedSparseSOSFeasibleSet` is bounded above. -/
theorem bddAbove_perturbedSparseSOSFeasibleSet_of_nonempty
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) {fConstr : ι → MvPolynomial σ ℝ}
    (hfeas : (feasibleSet fConstr).Nonempty) (b ε : ℝ) (rTilde r : ℕ) :
    BddAbove (perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r) :=
  let ⟨x₀, hx₀⟩ := hfeas
  ⟨eval x₀ f + ε * eval x₀ (thetaBoxPoly σ r b),
    fun _ hρ ↦ le_eval_add_smul_of_mem_perturbedSparseSOSFeasibleSet hρ hx₀⟩

/-- Multiplier support order `r̃_j = ⌊r / d - 1 / 2⌋` for Adaptive SOS at relaxation order `r` and
constraint degree `d` (`r` when `d = 0`, and `(2 * r - d) / (2 * d)` otherwise). -/
@[expose]
def adaptiveOrder (r d : ℕ) : ℕ := if d = 0 then r else (2 * r - d) / (2 * d)

theorem adaptiveOrder_def (r d : ℕ) :
    adaptiveOrder r d = if d = 0 then r else (2 * r - d) / (2 * d) := rfl

@[simp] theorem adaptiveOrder_zero (r : ℕ) : adaptiveOrder r 0 = r := rfl

@[simp] theorem adaptiveOrder_two (r : ℕ) : adaptiveOrder r 2 = (r - 1) / 2 := by
  change (2 * r - 2) / 4 = (r - 1) / 2; omega

/-- Floor characterization of `adaptiveOrder`: for `1 ≤ d` and `d ≤ 2 * r`,
`(adaptiveOrder r d : ℤ) = ⌊(r : ℝ) / (d : ℝ) - 1 / 2⌋`. -/
theorem cast_adaptiveOrder_eq_floor {r d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * r) :
    (adaptiveOrder r d : ℤ) = ⌊(r : ℝ) / (d : ℝ) - 1 / 2⌋ := by
  have hd_ne : d ≠ 0 := by omega
  rw [adaptiveOrder_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd_ne]
  symm
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_pos : 0 < 2 * d := by omega
  have h2d_rpos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hlo_nat : 2 * d * ((2 * r - d) / (2 * d)) ≤ 2 * r - d :=
    Nat.mul_div_le (2 * r - d) (2 * d)
  have hhi_nat : 2 * r - d < 2 * d * ((2 * r - d) / (2 * d)) + 2 * d :=
    calc 2 * r - d
        = 2 * d * ((2 * r - d) / (2 * d)) + (2 * r - d) % (2 * d) :=
          (Nat.div_add_mod (2 * r - d) (2 * d)).symm
      _ < 2 * d * ((2 * r - d) / (2 * d)) + 2 * d :=
          Nat.add_lt_add_left (Nat.mod_lt _ h2d_pos) _
  have hlo_real : (2 * (d : ℝ)) * (((2 * r - d) / (2 * d) : ℕ) : ℝ) ≤ 2 * (r : ℝ) - (d : ℝ) := by
    have hcast : ((2 * d * ((2 * r - d) / (2 * d)) : ℕ) : ℝ) ≤ ((2 * r - d : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlo_nat
    rw [Nat.cast_sub hd2] at hcast; push_cast at hcast; exact hcast
  have hhi_real :
      2 * (r : ℝ) - (d : ℝ) < (2 * (d : ℝ)) * ((((2 * r - d) / (2 * d) : ℕ) : ℝ) + 1) := by
    have hcast :
        ((2 * r - d : ℕ) : ℝ) < ((2 * d * ((2 * r - d) / (2 * d)) + 2 * d : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hhi_nat
    rw [Nat.cast_sub hd2] at hcast; push_cast at hcast; linarith
  have hrew : (r : ℝ) / (d : ℝ) - 1 / 2 = (2 * (r : ℝ) - (d : ℝ)) / (2 * (d : ℝ)) := by
    field_simp [hd_pos.ne']
  rw [hrew]
  exact ⟨(le_div_iff₀ h2d_rpos).mpr (by linarith), (div_lt_iff₀ h2d_rpos).mpr (by linarith)⟩

/-- For all `r, d : ℕ`, `adaptiveOrder r d * d ≤ lasserreOrder r d`. -/
theorem adaptiveOrder_mul_le_lasserreOrder (r d : ℕ) :
    adaptiveOrder r d * d ≤ lasserreOrder r d := by
  rw [adaptiveOrder_def, lasserreOrder_def]
  split_ifs with hd0
  · simp [hd0]
  · by_cases hd2r : d ≤ 2 * r
    · have hmul : 2 * d * ((2 * r - d) / (2 * d)) ≤ 2 * r - d := Nat.mul_div_le (2 * r - d) (2 * d)
      have hlin : 2 * (((2 * r - d) / (2 * d)) * d) + d ≤ 2 * r :=
        calc 2 * (((2 * r - d) / (2 * d)) * d) + d
            = 2 * d * ((2 * r - d) / (2 * d)) + d := by ring
          _ ≤ (2 * r - d) + d := Nat.add_le_add_right hmul d
          _ = 2 * r := Nat.sub_add_cancel hd2r
      omega
    · simp [show 2 * r - d = 0 by omega]

/-- Exponent-support set `adaptiveSupportSet r p` for the Adaptive SOS multiplier of constraint `p`
at relaxation order `r` (`adaptiveOrder r p.totalDegree • augSupport p` if `p.totalDegree ≤ 2 * r`,
and `∅` otherwise). -/
@[expose]
noncomputable def adaptiveSupportSet {σ : Type*} [DecidableEq σ] (r : ℕ)
    (p : MvPolynomial σ ℝ) : Finset (σ →₀ ℕ) :=
  if p.totalDegree ≤ 2 * r then adaptiveOrder r p.totalDegree • augSupport p else ∅

theorem adaptiveSupportSet_def {σ : Type*} [DecidableEq σ] (r : ℕ) (p : MvPolynomial σ ℝ) :
    adaptiveSupportSet r p =
      if p.totalDegree ≤ 2 * r then adaptiveOrder r p.totalDegree • augSupport p else ∅ := rfl

/-- When `p.totalDegree ≤ 2 * r`, `adaptiveSupportSet r p` equals
`adaptiveOrder r p.totalDegree • augSupport p`. -/
theorem adaptiveSupportSet_of_totalDegree_le {σ : Type*} [DecidableEq σ] {r : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 2 * r) :
    adaptiveSupportSet r p = adaptiveOrder r p.totalDegree • augSupport p := by
  rw [adaptiveSupportSet_def]; simp only [hp, ↓reduceIte]

/-- When `2 * r < p.totalDegree`, `adaptiveSupportSet r p` is empty. -/
theorem adaptiveSupportSet_of_lt_totalDegree {σ : Type*} [DecidableEq σ] {r : ℕ}
    {p : MvPolynomial σ ℝ} (hp : 2 * r < p.totalDegree) :
    adaptiveSupportSet r p = ∅ := by
  rw [adaptiveSupportSet_def]; simp only [hp.not_ge, ↓reduceIte]

/-- Every Adaptive SOS multiplier supported in `adaptiveSupportSet r p` is a valid Lasserre SOS
multiplier at the same relaxation order `r`. -/
theorem adaptiveSupportSet_isLasserreMultSOS {σ : Type*} [DecidableEq σ] {r : ℕ}
    {p σj : MvPolynomial σ ℝ} (h : IsSupportedSOS (adaptiveSupportSet r p) σj) :
    IsLasserreMultSOS r p σj := by
  rw [adaptiveSupportSet_def] at h
  split_ifs at h with hp
  · exact Or.inr ⟨hp, (h.isBoundedDegreeSOS fun _ hα ↦
      totalDegree_le_of_mem_nsmul_augSupport hα).mono
      (adaptiveOrder_mul_le_lasserreOrder r p.totalDegree)⟩
  · exact Or.inl (isSupportedSOS_empty_iff.mp h)

/-- Feasible set of the Adaptive SOS relaxation Eq. (9) (`newSec2.tex:294-301`)
at order `r`: `f - C ρ - ∑ j, fConstr j * σm j = σ₀` with `σ₀ ∈ Σ_r` and
`σm j ∈ Σ(adaptiveSupportSet r (fConstr j))`. -/
@[expose]
def adaptiveSOSFeasibleSet {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) : Set ℝ :=
  {ρ | ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsSupportedSOS (adaptiveSupportSet r (fConstr j)) (σm j)) ∧
      f - C ρ - ∑ j, fConstr j * σm j = σ₀}

theorem adaptiveSOSFeasibleSet_def {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    adaptiveSOSFeasibleSet f fConstr r =
      {ρ | ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsSupportedSOS (adaptiveSupportSet r (fConstr j)) (σm j)) ∧
          f - C ρ - ∑ j, fConstr j * σm j = σ₀} := rfl

@[simp, grind =] theorem mem_adaptiveSOSFeasibleSet_iff {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {r : ℕ} {ρ : ℝ} :
    ρ ∈ adaptiveSOSFeasibleSet f fConstr r ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧ (∀ j, IsSupportedSOS (adaptiveSupportSet r (fConstr j)) (σm j)) ∧
          f - C ρ - ∑ j, fConstr j * σm j = σ₀ := Iff.rfl

/-- Optimal value `ρ*(r) = sSup (adaptiveSOSFeasibleSet f fConstr r)` of the Adaptive SOS
relaxation Eq. (9) (`newSec2.tex:294-301`) of order `r`. -/
@[expose]
noncomputable def adaptiveSOSOptVal {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) : ℝ :=
  sSup (adaptiveSOSFeasibleSet f fConstr r)

theorem adaptiveSOSOptVal_def {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    adaptiveSOSOptVal f fConstr r = sSup (adaptiveSOSFeasibleSet f fConstr r) := rfl

/-- Every Adaptive SOS feasible lower bound at order `r` is feasible for Lasserre's order-`r` SOS
relaxation. -/
theorem adaptiveSOSFeasibleSet_subset_lasserreSOSFeasibleSet
    {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    adaptiveSOSFeasibleSet f fConstr r ⊆ lasserreSOSFeasibleSet f fConstr r := by
  rintro ρ ⟨σ₀, σm, hσ₀, hσm, heq⟩
  refine ⟨σ₀, σm, hσ₀, fun j ↦ adaptiveSupportSet_isLasserreMultSOS (hσm j), ?_⟩
  rw [← heq, sub_add]
  have hcomm : ∑ j, fConstr j * σm j = ∑ j, σm j * fConstr j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm (fConstr j) (σm j)
  rw [hcomm, sub_self, sub_zero]

/-- Every Adaptive SOS feasible lower bound is a valid lower bound on `feasibleSet fConstr`. -/
theorem adaptiveSOSFeasibleSet_subset_popLowerBoundSet {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    adaptiveSOSFeasibleSet f fConstr r ⊆ popLowerBoundSet f fConstr :=
  (adaptiveSOSFeasibleSet_subset_lasserreSOSFeasibleSet f fConstr r).trans
    (lasserreSOSFeasibleSet_subset_popLowerBoundSet f fConstr r)

/-- When `adaptiveSOSFeasibleSet f fConstr r` is nonempty, `adaptiveSOSOptVal f fConstr r` belongs
to `popLowerBoundSet f fConstr`. -/
theorem adaptiveSOSOptVal_mem_popLowerBoundSet {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {r : ℕ}
    (hadapt : (adaptiveSOSFeasibleSet f fConstr r).Nonempty) :
    adaptiveSOSOptVal f fConstr r ∈ popLowerBoundSet f fConstr := fun _ hx ↦
  sub_nonneg.mpr <| csSup_le hadapt fun _ hρ ↦
    le_eval_of_mem_popLowerBoundSet (adaptiveSOSFeasibleSet_subset_popLowerBoundSet f fConstr r hρ)
      hx

/-- Unconditional `EReal` optimal-value comparison: for every relaxation order `r`, the extended
real supremum of `adaptiveSOSFeasibleSet` is at most that of `lasserreSOSFeasibleSet`. -/
theorem sSup_ereal_adaptiveSOSFeasibleSet_le_lasserreSOSFeasibleSet
    {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ) :
    sSup ((fun ρ : ℝ ↦ (ρ : EReal)) '' adaptiveSOSFeasibleSet f fConstr r) ≤
      sSup ((fun ρ : ℝ ↦ (ρ : EReal)) '' lasserreSOSFeasibleSet f fConstr r) :=
  sSup_le_sSup (Set.image_mono (adaptiveSOSFeasibleSet_subset_lasserreSOSFeasibleSet f fConstr r))

/-- Real optimal-value comparison: when `adaptiveSOSFeasibleSet` and `feasibleSet` are nonempty,
`adaptiveSOSOptVal f fConstr r ≤ lasserreSOSOptVal f fConstr r`. -/
theorem adaptiveSOSOptVal_le_lasserreSOSOptVal {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ)
    (hadapt : (adaptiveSOSFeasibleSet f fConstr r).Nonempty)
    (hfeas : (feasibleSet fConstr).Nonempty) :
    adaptiveSOSOptVal f fConstr r ≤ lasserreSOSOptVal f fConstr r :=
  csSup_le_csSup (bddAbove_lasserreSOSFeasibleSet_of_nonempty f hfeas r) hadapt
    (adaptiveSOSFeasibleSet_subset_lasserreSOSFeasibleSet f fConstr r)

/-- Weak duality for Adaptive SOS: when `adaptiveSOSFeasibleSet` and `feasibleSet` are nonempty,
`adaptiveSOSOptVal f fConstr r ≤ popOptVal f fConstr`. -/
theorem adaptiveSOSOptVal_le_popOptVal {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (r : ℕ)
    (hadapt : (adaptiveSOSFeasibleSet f fConstr r).Nonempty)
    (hfeas : (feasibleSet fConstr).Nonempty) :
    adaptiveSOSOptVal f fConstr r ≤ popOptVal f fConstr :=
  csSup_le_csSup (bddAbove_popLowerBoundSet_of_nonempty f hfeas) hadapt
    (adaptiveSOSFeasibleSet_subset_popLowerBoundSet f fConstr r)

end PerturbedAndAdaptiveSOS

/-! ### 4. Optimality and relaxation-comparison criteria -/

section OptimalityCriteria

/-- Relative objective gap `ε_obj = |sdpVal - eval xHat f| / max 1 |eval xHat f|`
(`newSec3.tex:24-31`) between a relaxation value `sdpVal` and the objective value at a candidate
point `xHat : σ → ℝ`. -/
@[expose]
noncomputable def relObjError {σ : Type*} (sdpVal : ℝ) (f : MvPolynomial σ ℝ) (xHat : σ → ℝ) :
    ℝ :=
  |sdpVal - eval xHat f| / max 1 |eval xHat f|

theorem relObjError_def {σ : Type*} (sdpVal : ℝ) (f : MvPolynomial σ ℝ) (xHat : σ → ℝ) :
    relObjError sdpVal f xHat = |sdpVal - eval xHat f| / max 1 |eval xHat f| := rfl

/-- `relObjError sdpVal f xHat` is always nonnegative. -/
theorem relObjError_nonneg {σ : Type*} (sdpVal : ℝ) (f : MvPolynomial σ ℝ) (xHat : σ → ℝ) :
    0 ≤ relObjError sdpVal f xHat := by
  rw [relObjError_def]; exact div_nonneg (abs_nonneg _) (zero_le_one.trans (le_max_left 1 _))

@[simp, grind =] theorem relObjError_eq_zero_iff {σ : Type*} {sdpVal : ℝ}
    {f : MvPolynomial σ ℝ} {xHat : σ → ℝ} :
    relObjError sdpVal f xHat = 0 ↔ sdpVal = eval xHat f := by
  rw [relObjError_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero]
  exact or_iff_left (zero_lt_one.trans_le (le_max_left 1 |eval xHat f|)).ne'

/-- Minimum constraint evaluation `ε_feas = min_k f_k(xHat)` (`newSec3.tex:25-31`) at a candidate
point `xHat`. -/
@[expose]
noncomputable def minFeasVal {σ ι : Type*} [Fintype ι] [Nonempty ι]
    (fConstr : ι → MvPolynomial σ ℝ) (xHat : σ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ eval xHat (fConstr k)

theorem minFeasVal_def {σ ι : Type*} [Fintype ι] [Nonempty ι]
    (fConstr : ι → MvPolynomial σ ℝ) (xHat : σ → ℝ) :
    minFeasVal fConstr xHat =
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ eval xHat (fConstr k) := rfl

/-- A candidate point `xHat` belongs to `feasibleSet fConstr` if and only if
`0 ≤ minFeasVal fConstr xHat`. -/
theorem mem_feasibleSet_iff_minFeasVal_nonneg {σ ι : Type*} [Fintype ι] [Nonempty ι]
    {fConstr : ι → MvPolynomial σ ℝ} {xHat : σ → ℝ} :
    xHat ∈ feasibleSet fConstr ↔ 0 ≤ minFeasVal fConstr xHat := by
  rw [mem_feasibleSet_iff, minFeasVal_def, Finset.le_inf'_iff]; simp

/-- Exact POP optimality certificate (`newSec3.tex:33-34`): if `0 ≤ minFeasVal fConstr xHat`,
`sdpVal` is a valid POP lower bound (`sdpVal ∈ popLowerBoundSet f fConstr`), and
`relObjError sdpVal f xHat = 0`, then `xHat` is a global POP minimizer and
`popOptVal f fConstr = eval xHat f`. -/
theorem isPOPMinimizer_of_minFeasVal_nonneg_of_relObjError_eq_zero
    {σ ι : Type*} [Fintype ι] [Nonempty ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {sdpVal : ℝ} {xHat : σ → ℝ}
    (hfeas : 0 ≤ minFeasVal fConstr xHat) (hlb : sdpVal ∈ popLowerBoundSet f fConstr)
    (herr : relObjError sdpVal f xHat = 0) :
    IsPOPMinimizer f fConstr xHat ∧ popOptVal f fConstr = eval xHat f := by
  have hx : xHat ∈ feasibleSet fConstr := mem_feasibleSet_iff_minFeasVal_nonneg.mpr hfeas
  have hsdp : sdpVal = eval xHat f := relObjError_eq_zero_iff.mp herr
  have hmin : IsPOPMinimizer f fConstr xHat :=
    ⟨hx, fun _ hx' ↦ hsdp ▸ le_eval_of_mem_popLowerBoundSet hlb hx'⟩
  exact ⟨hmin, hmin.popOptVal_eq⟩

/-- Ratio `refVal / adaptiveVal` (Eq. (15), `newSec3.tex:37-40`) comparing the
optimal value of Lasserre's or correlatively sparse SDP relaxation to that of the Adaptive SOS
relaxation. -/
@[expose]
noncomputable def relaxationRatio (refVal adaptiveVal : ℝ) : ℝ := refVal / adaptiveVal

theorem relaxationRatio_def (refVal adaptiveVal : ℝ) :
    relaxationRatio refVal adaptiveVal = refVal / adaptiveVal := rfl

/-- When `adaptiveVal ≠ 0`, `relaxationRatio refVal adaptiveVal = 1` if and only if
`refVal = adaptiveVal`. -/
theorem relaxationRatio_eq_one_iff {refVal adaptiveVal : ℝ} (hne : adaptiveVal ≠ 0) :
    relaxationRatio refVal adaptiveVal = 1 ↔ refVal = adaptiveVal := by
  rw [relaxationRatio_def]; exact div_eq_one_iff_eq hne

end OptimalityCriteria

end Papers.arxiv_1304_0065
