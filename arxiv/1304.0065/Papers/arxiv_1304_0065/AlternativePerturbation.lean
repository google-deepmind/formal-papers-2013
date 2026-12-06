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

public import Papers.arxiv_1304_0065.Defs

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Kim–Kojima–Waki Global Positivity and Exponential-Perturbed Sparse SOS

Alternative perturbed sum-of-squares theorem and exponential-perturbed sparse SOS relaxation
hierarchy under standard Lean axioms for Muramatsu, Waki, and Tunçel, *A Perturbed Sums of Squares
Theorem for Polynomial Optimization and its Applications* (`arXiv:1304.0065v2`):

1. **Supremum norm, POP degree bound, and Kim–Kojima–Waki scaling**: coordinatewise supremum norm
   `vecSupNorm`, maximum polynomial degree `popMaxDegree` and positive degree guard
   `posPopMaxDegree`, and the two-regime growth predicate `IsKimKojimaWakiBound` together with its
   unconditional existence theorem `exists_isKimKojimaWakiBound`.
2. **Generalized Lagrangian penalty polynomials**: constraint penalty polynomial
   `scaledPenaltyPoly` and coordinate-box boundary penalty polynomial `boxBoundaryPenaltyPoly`,
   with evaluation formulas, total-degree bounds, monotonicity, and `O(1 / r)` lower bounds.
3. **Global positivity via Kim–Kojima–Waki penalties**: global positivity on `ℝ^σ` of
   `f - C ρ + scaledPenaltyPoly + boxBoundaryPenaltyPoly` from positivity on `truncFeasibleSet`
   (`exists_global_pos_of_pos_on_truncFeasibleSet`) and unconditional deduction under
   `feasibleSet fConstr ⊆ boxSet σ b` (`exists_global_pos_of_subset_box`).
4. **Exponential-perturbed SOS theorems and constant-POP counterexample**: bridge to Lasserre's
   global exponential-perturbed SOS theorem (`lasserre_exp_perturbed_sos`), combined global
   perturbation theorems (`another_perturbed_sos`, `another_perturbed_sos_of_pos_on_feasibleSet`,
   `another_perturbed_sos_of_subset_box`, `another_perturbed_sos_of_isPOPMinimizer`), and the
   constant-POP counterexample `not_another_perturbed_sos_constant_pop`.
5. **Exponential-perturbed sparse SOS relaxation**: feasible set
   `expPerturbedSparseSOSFeasibleSet`, optimal value `expPerturbedSparseSOSOptVal`, weak-duality
   upper bounds on `truncFeasibleSet`, unconditional two-sided `ε`-approximation bounds
   `exists_expPerturbedSparseSOSOptVal_bounds` and `exists_expPerturbedSparseSOSOptVal_approx`, and
   intended-domain verification on a non-compact POP
   (`exists_expPerturbedSparseSOSOptVal_bounds_quadratic_ray`).

## Main declarations

- `Papers.arxiv_1304_0065.vecSupNorm`, `popMaxDegree`, `posPopMaxDegree`,
  `IsKimKojimaWakiBound`, `exists_isKimKojimaWakiBound`.
- `Papers.arxiv_1304_0065.scaledPenaltyPoly`, `boxBoundaryPenaltyPoly`.
- `Papers.arxiv_1304_0065.exists_global_pos_of_pos_on_truncFeasibleSet`,
  `exists_global_pos_of_subset_box`.
- `Papers.arxiv_1304_0065.lasserre_exp_perturbed_sos`, `another_perturbed_sos`,
  `another_perturbed_sos_of_pos_on_feasibleSet`, `another_perturbed_sos_of_subset_box`,
  `another_perturbed_sos_of_isPOPMinimizer`, `not_another_perturbed_sos_constant_pop`.
- `Papers.arxiv_1304_0065.expPerturbedSparseSOSFeasibleSet`, `expPerturbedSparseSOSOptVal`,
  `exists_expPerturbedSparseSOSOptVal_bounds`, `exists_expPerturbedSparseSOSOptVal_approx`,
  `exists_expPerturbedSparseSOSOptVal_bounds_quadratic_ray`.

## Source correspondence

Corresponds to `newSec4.tex`:
- `newSec4.tex:240-251` (Section 4.4): `vecSupNorm`, `vecSupNorm_def`, `vecSupNorm_nonneg`,
  `abs_le_vecSupNorm`, `vecSupNorm_le_iff`, `exists_abs_eq_vecSupNorm`,
  `mem_boxSet_iff_vecSupNorm_le`, `continuous_vecSupNorm`, `popMaxDegree`, `popMaxDegree_def`,
  `totalDegree_obj_le_popMaxDegree`, `totalDegree_constr_le_popMaxDegree`, `posPopMaxDegree`,
  `posPopMaxDegree_def`, `one_le_posPopMaxDegree`, `popMaxDegree_le_posPopMaxDegree`,
  `IsKimKojimaWakiBound`, `isKimKojimaWakiBound_def`, `isKimKojimaWakiBound_iff`,
  `exists_isKimKojimaWakiBound`, `scaledPenaltyPoly`, `scaledPenaltyPoly_def`,
  `eval_scaledPenaltyPoly`, `totalDegree_scaledPenaltyPoly_le`, `boxBoundaryPenaltyPoly`,
  `boxBoundaryPenaltyPoly_def`, `eval_boxBoundaryPenaltyPoly`,
  `totalDegree_boxBoundaryPenaltyPoly_le`.
- `newSec4.tex:254-260` (Proposition 10): `exists_global_pos_of_pos_on_truncFeasibleSet`,
  `exists_global_pos_of_subset_box`.
- `newSec4.tex:262-268` (Theorem 11): `lasserre_exp_perturbed_sos`.
- `newSec4.tex:272-283` (Theorem 12): `another_perturbed_sos`,
  `another_perturbed_sos_of_pos_on_feasibleSet`, `another_perturbed_sos_of_subset_box`,
  `another_perturbed_sos_of_isPOPMinimizer`, `not_another_perturbed_sos_constant_pop`.
- `newSec4.tex:286-314` (Eq. (25) and Theorem 13): `expPerturbedSparseSOSFeasibleSet`,
  `expPerturbedSparseSOSFeasibleSet_def`, `mem_expPerturbedSparseSOSFeasibleSet_iff`,
  `expPerturbedSparseSOSOptVal`, `expPerturbedSparseSOSOptVal_def`,
  `le_eval_add_smul_thetaExpPoly_of_mem_expPerturbedSparseSOSFeasibleSet`,
  `bddAbove_expPerturbedSparseSOSFeasibleSet_of_nonempty`,
  `exists_expPerturbedSparseSOSOptVal_bounds`, `exists_expPerturbedSparseSOSOptVal_approx`,
  `exists_expPerturbedSparseSOSOptVal_bounds_quadratic_ray` (all in `Papers.arxiv_1304_0065`).

## Formalization Notes

- **Degenerate constant-POP (`d = 0`) case when `K ⊆ B` is dropped in `newSec4.tex:259-283`
  (`arXiv:1304.0065v2`)**: Under `feasibleSet fConstr ⊆ boxSet σ b`, Proposition 10
  (`newSec4.tex:254-257`) holds unconditionally for `d = popMaxDegree f fConstr`
  (`exists_global_pos_of_subset_box`). When `K ⊆ B` is dropped by replacing `K` with
  `truncFeasibleSet fConstr b` in the remark (`newSec4.tex:259-260`) and in Theorem 12
  (`newSec4.tex:272-283`), global positivity of `f - ρ + ψ_r + φ_{r, b}` requires
  `1 ≤ d ∨ IsEmpty σ` (automatically satisfied for every non-constant POP or with
  `d = posPopMaxDegree f fConstr`): when `n ≥ 1` and `d = 0`, the exponent `2d(r + 1) = 0` makes
  `φ_{r, b}(0) = -n(m + 2)γ < 0` independent of `r`. For `n = m = 1`, `f = 1`, `f_1 = 1`,
  `x^\ast = 0` (`b = 1`), `γ = 1`, and `ρ = 1 / 2`, we have `f - ρ = 1 / 2 > 0` on `K = ℝ`, yet
  `(f - ρ + ψ_r + φ_{r, 1})(0) ≤ -5 / 2` for every `r : ℕ`
  (`not_another_perturbed_sos_constant_pop`). By contrast, Theorem 13 (`newSec4.tex:310-314`)
  holds unconditionally with exact `d = popMaxDegree f fConstr`
  (`exists_expPerturbedSparseSOSOptVal_bounds`).
-/

public section

namespace Papers.arxiv_1304_0065

open Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Pointwise

/-! ### 1. Supremum norm, degree bound, and Kim–Kojima–Waki scaling bound -/

section ScalingBound

/-- Coordinatewise `ℓ_∞` supremum norm `max_i |x i|` (`0` when `σ` is empty) on `σ → ℝ`. -/
@[expose]
noncomputable def vecSupNorm {σ : Type*} [Fintype σ] (x : σ → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i ↦ |x i|)

/-- Definitional formula for `vecSupNorm`. -/
theorem vecSupNorm_def {σ : Type*} [Fintype σ] (x : σ → ℝ) :
    vecSupNorm x = Finset.univ.fold max 0 (fun i ↦ |x i|) := rfl

/-- `vecSupNorm x` is nonnegative for every `x : σ → ℝ`. -/
theorem vecSupNorm_nonneg {σ : Type*} [Fintype σ] (x : σ → ℝ) : 0 ≤ vecSupNorm x := by
  rw [vecSupNorm_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- Every coordinate `|x i|` is bounded above by `vecSupNorm x`. -/
theorem abs_le_vecSupNorm {σ : Type*} [Fintype σ] (x : σ → ℝ) (i : σ) :
    |x i| ≤ vecSupNorm x := by
  rw [vecSupNorm_def, Finset.le_fold_max]; exact Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩

/-- For `0 ≤ c`, `vecSupNorm x ≤ c` holds if and only if `|x i| ≤ c` for every coordinate `i`. -/
theorem vecSupNorm_le_iff {σ : Type*} [Fintype σ] {x : σ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    vecSupNorm x ≤ c ↔ ∀ i, |x i| ≤ c := by
  rw [vecSupNorm_def, Finset.fold_max_le]
  exact ⟨fun h i ↦ h.2 i (Finset.mem_univ i), fun h ↦ ⟨hc, fun i _ ↦ h i⟩⟩

/-- When `σ` is nonempty, `vecSupNorm x` is attained by `|x i|` at some coordinate `i : σ`. -/
theorem exists_abs_eq_vecSupNorm {σ : Type*} [Fintype σ] [Nonempty σ] (x : σ → ℝ) :
    ∃ i : σ, |x i| = vecSupNorm x := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i : σ ↦ |x i|) Finset.univ_nonempty
  exact ⟨i, le_antisymm (abs_le_vecSupNorm x i)
    ((vecSupNorm_le_iff (abs_nonneg (x i))).mpr fun j ↦ hi j (Finset.mem_univ j))⟩

/-- For `0 ≤ b`, membership in `boxSet σ b` is equivalent to `vecSupNorm x ≤ b`. -/
theorem mem_boxSet_iff_vecSupNorm_le {σ : Type*} [Fintype σ] {b : ℝ} (hb : 0 ≤ b) {x : σ → ℝ} :
    x ∈ boxSet σ b ↔ vecSupNorm x ≤ b := by
  rw [mem_boxSet_iff_abs_le, vecSupNorm_le_iff hb]

/-- `vecSupNorm` is continuous on `σ → ℝ`. -/
theorem continuous_vecSupNorm {σ : Type*} [Fintype σ] :
    Continuous (vecSupNorm : (σ → ℝ) → ℝ) := by
  classical
  suffices h : ∀ s : Finset σ, Continuous (fun x : σ → ℝ ↦ s.fold max 0 (fun i ↦ |x i|)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact (continuous_abs.comp (continuous_apply a)).max ih

/-- Maximum total degree `max (deg f, max_j deg (fConstr j))` of the objective and constraints of a
polynomial optimization problem. -/
@[expose]
noncomputable def popMaxDegree {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) : ℕ :=
  Finset.univ.fold max f.totalDegree (fun j ↦ (fConstr j).totalDegree)

/-- Definitional formula for `popMaxDegree`. -/
theorem popMaxDegree_def {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) :
    popMaxDegree f fConstr =
      Finset.univ.fold max f.totalDegree (fun j ↦ (fConstr j).totalDegree) := rfl

/-- The objective polynomial has total degree at most `popMaxDegree f fConstr`. -/
theorem totalDegree_obj_le_popMaxDegree {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) : f.totalDegree ≤ popMaxDegree f fConstr := by
  rw [popMaxDegree_def, Finset.le_fold_max]; exact Or.inl le_rfl

/-- Every constraint polynomial `fConstr j` has total degree at most `popMaxDegree f fConstr`. -/
theorem totalDegree_constr_le_popMaxDegree {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (j : ι) :
    (fConstr j).totalDegree ≤ popMaxDegree f fConstr := by
  rw [popMaxDegree_def, Finset.le_fold_max]; exact Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩

/-- Positive-guarded POP degree `max 1 (popMaxDegree f fConstr)`, ensuring positive exponent growth
even when all defining polynomials are constant. -/
@[expose]
noncomputable def posPopMaxDegree {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) : ℕ :=
  max 1 (popMaxDegree f fConstr)

/-- Definitional formula for `posPopMaxDegree`. -/
theorem posPopMaxDegree_def {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) :
    posPopMaxDegree f fConstr = max 1 (popMaxDegree f fConstr) := rfl

/-- `posPopMaxDegree f fConstr` is always at least `1`. -/
theorem one_le_posPopMaxDegree {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) : 1 ≤ posPopMaxDegree f fConstr := le_max_left _ _

/-- `popMaxDegree f fConstr` is bounded above by `posPopMaxDegree f fConstr`. -/
theorem popMaxDegree_le_posPopMaxDegree {σ ι : Type*} [Fintype ι] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) : popMaxDegree f fConstr ≤ posPopMaxDegree f fConstr :=
  le_max_right _ _

/-- Kim–Kojima–Waki scaling condition for a POP `(f, fConstr)` at box radius `b` and degree bound
`d`: `1 ≤ γ`, `|p(x) / γ| ≤ 1` whenever `‖x‖_∞ ≤ √2 * b`, and `|p(x) / γ| ≤ (‖x‖_∞ / b)^d` whenever
`√2 * b ≤ ‖x‖_∞`, simultaneously for `p = f` and every `p = fConstr j`. -/
@[expose]
def IsKimKojimaWakiBound {σ ι : Type*} [Fintype σ] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (b : ℝ) (d : ℕ) (γ : ℝ) : Prop :=
  1 ≤ γ ∧
    (∀ x : σ → ℝ, vecSupNorm x ≤ Real.sqrt 2 * b →
      |eval x f / γ| ≤ 1 ∧ ∀ j, |eval x (fConstr j) / γ| ≤ 1) ∧
    (∀ x : σ → ℝ, Real.sqrt 2 * b ≤ vecSupNorm x →
      |eval x f / γ| ≤ (vecSupNorm x / b) ^ d ∧
        ∀ j, |eval x (fConstr j) / γ| ≤ (vecSupNorm x / b) ^ d)

/-- Definitional formula for `IsKimKojimaWakiBound`. -/
theorem isKimKojimaWakiBound_def {σ ι : Type*} [Fintype σ] (f : MvPolynomial σ ℝ)
    (fConstr : ι → MvPolynomial σ ℝ) (b : ℝ) (d : ℕ) (γ : ℝ) :
    IsKimKojimaWakiBound f fConstr b d γ =
      (1 ≤ γ ∧
        (∀ x : σ → ℝ, vecSupNorm x ≤ Real.sqrt 2 * b →
          |eval x f / γ| ≤ 1 ∧ ∀ j, |eval x (fConstr j) / γ| ≤ 1) ∧
        (∀ x : σ → ℝ, Real.sqrt 2 * b ≤ vecSupNorm x →
          |eval x f / γ| ≤ (vecSupNorm x / b) ^ d ∧
            ∀ j, |eval x (fConstr j) / γ| ≤ (vecSupNorm x / b) ^ d)) := rfl

/-- Characterization of `IsKimKojimaWakiBound`. -/
@[simp, grind =] theorem isKimKojimaWakiBound_iff {σ ι : Type*} [Fintype σ]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} {d : ℕ} {γ : ℝ} :
    IsKimKojimaWakiBound f fConstr b d γ ↔
      1 ≤ γ ∧
        (∀ x : σ → ℝ, vecSupNorm x ≤ Real.sqrt 2 * b →
          |eval x f / γ| ≤ 1 ∧ ∀ j, |eval x (fConstr j) / γ| ≤ 1) ∧
        (∀ x : σ → ℝ, Real.sqrt 2 * b ≤ vecSupNorm x →
          |eval x f / γ| ≤ (vecSupNorm x / b) ^ d ∧
            ∀ j, |eval x (fConstr j) / γ| ≤ (vecSupNorm x / b) ^ d) := Iff.rfl

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma exists_poly_growth_bound {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ)
    {b : ℝ} (hb : 0 < b) {d : ℕ} (hp : p.totalDegree ≤ d) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧
      (∀ x : σ → ℝ, vecSupNorm x ≤ Real.sqrt 2 * b → |eval x p| ≤ Cp) ∧
      (∀ x : σ → ℝ, Real.sqrt 2 * b ≤ vecSupNorm x →
        |eval x p| ≤ Cp * (vecSupNorm x / b) ^ d) := by
  classical
  let cBox : ℝ := polyBoxMax p (Real.sqrt 2 * b)
  let cSum : ℝ := ∑ α ∈ p.support, |p.coeff α| * b ^ α.degree
  have hcSum_nn : 0 ≤ cSum := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨max cBox cSum, hcSum_nn.trans (le_max_right _ _), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hbox : x ∈ boxSet σ (Real.sqrt 2 * b) :=
      (mem_boxSet_iff_vecSupNorm_le (by positivity)).mpr hx
    exact (abs_eval_le_polyBoxMax p hbox).trans (le_max_left _ _)
  · let M : ℝ := vecSupNorm x / b
    have hM_ge : Real.sqrt 2 ≤ M := (le_div_iff₀ hb).mpr hx
    have hM1 : 1 ≤ M := one_le_sqrt_two.trans hM_ge
    have hM_nn : 0 ≤ M := zero_le_one.trans hM1
    have hprod_le (α : σ →₀ ℕ) (hα : α ∈ p.support) :
        |eval x (monomial α (p.coeff α))| ≤ |p.coeff α| * b ^ α.degree * M ^ d := by
      rw [eval_monomial, abs_mul, Finsupp.prod, Finset.abs_prod]
      have hcoord : ∏ i ∈ α.support, |x i ^ α i| ≤ ∏ i ∈ α.support, (b * M) ^ α i := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_pow]
        have hxi : |x i| ≤ b * M := by
          dsimp [M]; rw [mul_div_cancel₀ _ hb.ne']; exact abs_le_vecSupNorm x i
        exact pow_le_pow_left₀ (abs_nonneg _) hxi _
      have hbm : ∏ i ∈ α.support, (b * M) ^ α i = b ^ α.degree * M ^ α.degree := by
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rfl
      have hMd : M ^ α.degree ≤ M ^ d :=
        pow_le_pow_right₀ hM1 ((MvPolynomial.le_totalDegree hα).trans hp)
      calc |p.coeff α| * ∏ i ∈ α.support, |x i ^ α i|
          ≤ |p.coeff α| * (b ^ α.degree * M ^ α.degree) :=
            mul_le_mul_of_nonneg_left (hcoord.trans_eq hbm) (abs_nonneg _)
        _ ≤ |p.coeff α| * (b ^ α.degree * M ^ d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMd (by positivity))
              (abs_nonneg _)
        _ = |p.coeff α| * b ^ α.degree * M ^ d := (mul_assoc _ _ _).symm
    have hev : eval x p = ∑ α ∈ p.support, eval x (monomial α (p.coeff α)) := by
      conv_lhs => rw [p.as_sum]; rw [map_sum]
    calc |eval x p|
        ≤ ∑ α ∈ p.support, |eval x (monomial α (p.coeff α))| := hev ▸ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ p.support, (|p.coeff α| * b ^ α.degree * M ^ d) :=
          Finset.sum_le_sum fun α hα ↦ hprod_le α hα
      _ = cSum * M ^ d := (Finset.sum_mul _ _ _).symm
      _ ≤ max cBox cSum * M ^ d :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hM_nn d)

/-- Unconditional existence of a Kim–Kojima–Waki scaling bound `γ` for any POP `(f, fConstr)` with
`0 < b` and `popMaxDegree f fConstr ≤ d`. -/
theorem exists_isKimKojimaWakiBound {σ ι : Type*} [Fintype σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) {b : ℝ} (hb : 0 < b)
    {d : ℕ} (hd : popMaxDegree f fConstr ≤ d) :
    ∃ γ : ℝ, IsKimKojimaWakiBound f fConstr b d γ := by
  obtain ⟨Cf, -, hCf_in, hCf_out⟩ :=
    exists_poly_growth_bound f hb ((totalDegree_obj_le_popMaxDegree f fConstr).trans hd)
  have hC : ∀ j : ι, ∃ Cj : ℝ, 0 ≤ Cj ∧
      (∀ x : σ → ℝ, vecSupNorm x ≤ Real.sqrt 2 * b → |eval x (fConstr j)| ≤ Cj) ∧
      (∀ x : σ → ℝ, Real.sqrt 2 * b ≤ vecSupNorm x →
        |eval x (fConstr j)| ≤ Cj * (vecSupNorm x / b) ^ d) := fun j ↦
    exists_poly_growth_bound (fConstr j) hb
      ((totalDegree_constr_le_popMaxDegree f fConstr j).trans hd)
  choose Cj _ hCj_in hCj_out using hC
  let γ : ℝ := max 1 (max Cf (Finset.univ.fold max 0 Cj))
  have hγ1 : 1 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ1
  have hCf_le : Cf ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
  have hCj_le (j : ι) : Cj j ≤ γ := by
    have hj : Cj j ≤ Finset.univ.fold max 0 Cj := by
      rw [Finset.le_fold_max]; exact Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩
    exact hj.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨γ, hγ1, fun x hx ↦ ⟨?_, fun j ↦ ?_⟩, fun x hx ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · rw [abs_div, abs_of_pos hγ_pos, div_le_one hγ_pos]
    exact (hCf_in x hx).trans hCf_le
  · rw [abs_div, abs_of_pos hγ_pos, div_le_one hγ_pos]
    exact (hCj_in j x hx).trans (hCj_le j)
  · rw [abs_div, abs_of_pos hγ_pos, div_le_iff₀ hγ_pos]
    have hMd_nn : 0 ≤ (vecSupNorm x / b) ^ d :=
      pow_nonneg (div_nonneg (vecSupNorm_nonneg x) hb.le) d
    exact (hCf_out x hx).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hCf_le hMd_nn)
  · rw [abs_div, abs_of_pos hγ_pos, div_le_iff₀ hγ_pos]
    have hMd_nn : 0 ≤ (vecSupNorm x / b) ^ d :=
      pow_nonneg (div_nonneg (vecSupNorm_nonneg x) hb.le) d
    exact (hCj_out j x hx).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hCj_le j) hMd_nn)

end ScalingBound

/-! ### 2. Generalized Lagrangian penalty polynomials -/

section PenaltyPolynomials

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by
    ext α
    have hneg := (lcoeff ℝ α).map_neg p
    rw [lcoeff_apply, lcoeff_apply] at hneg
    rw [mem_support_iff, mem_support_iff, hneg, neg_ne_zero]
  simp only [MvPolynomial.totalDegree, hsupp]

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]; exact (totalDegree_add p (-q)).trans (by rw [totalDegree_neg_eq])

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

/-- Generalized Lagrangian constraint penalty polynomial
`ψ_r = - ∑ j, (1 - C γ⁻¹ * fConstr j) ^ (2 * r) * fConstr j` with uniform scaling constant `γ`. -/
@[expose]
noncomputable def scaledPenaltyPoly {σ ι : Type*} [Fintype ι]
    (fConstr : ι → MvPolynomial σ ℝ) (γ : ℝ) (r : ℕ) : MvPolynomial σ ℝ :=
  - ∑ j : ι, (1 - C γ⁻¹ * fConstr j) ^ (2 * r) * fConstr j

/-- Definitional formula for `scaledPenaltyPoly`. -/
theorem scaledPenaltyPoly_def {σ ι : Type*} [Fintype ι]
    (fConstr : ι → MvPolynomial σ ℝ) (γ : ℝ) (r : ℕ) :
    scaledPenaltyPoly fConstr γ r =
      - ∑ j : ι, (1 - C γ⁻¹ * fConstr j) ^ (2 * r) * fConstr j := rfl

/-- Pointwise evaluation formula for `scaledPenaltyPoly`. -/
@[simp, grind =] theorem eval_scaledPenaltyPoly {σ ι : Type*} [Fintype ι]
    (fConstr : ι → MvPolynomial σ ℝ) (γ : ℝ) (r : ℕ) (x : σ → ℝ) :
    eval x (scaledPenaltyPoly fConstr γ r) =
      - ∑ j : ι, (1 - eval x (fConstr j) / γ) ^ (2 * r) * eval x (fConstr j) := by
  simp [scaledPenaltyPoly_def, div_eq_inv_mul]

/-- Total-degree bound `(scaledPenaltyPoly fConstr γ r).totalDegree ≤ (2 * r + 1) * d` when every
constraint has total degree at most `d`. -/
theorem totalDegree_scaledPenaltyPoly_le {σ ι : Type*} [Fintype ι]
    (fConstr : ι → MvPolynomial σ ℝ) (γ : ℝ) (r : ℕ) {d : ℕ}
    (hd : ∀ j, (fConstr j).totalDegree ≤ d) :
    (scaledPenaltyPoly fConstr γ r).totalDegree ≤ (2 * r + 1) * d := by
  rw [scaledPenaltyPoly_def, totalDegree_neg_eq]
  refine totalDegree_finset_sum_le Finset.univ _ fun j _ ↦ ?_
  have hbase : (1 - C γ⁻¹ * fConstr j).totalDegree ≤ d :=
    (totalDegree_sub_le _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp [hd j])))
  calc ((1 - C γ⁻¹ * fConstr j) ^ (2 * r) * fConstr j).totalDegree
      ≤ ((1 - C γ⁻¹ * fConstr j) ^ (2 * r)).totalDegree + (fConstr j).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 2 * r * (1 - C γ⁻¹ * fConstr j).totalDegree + d :=
        Nat.add_le_add (totalDegree_pow _ _) (hd j)
    _ ≤ 2 * r * d + d := Nat.add_le_add_right (Nat.mul_le_mul_left (2 * r) hbase) d
    _ = (2 * r + 1) * d := by ring

/-- Coordinate-box boundary penalty polynomial
`- C (((m + 2) * γ) / b^2) * ∑ i, (C b⁻¹ * X i) ^ (2 * d * (r + 1)) * (C (b^2) - X i^2)`
controlling growth outside `[-b, b]^σ`. -/
@[expose]
noncomputable def boxBoundaryPenaltyPoly (σ : Type*) [Fintype σ]
    (m : ℕ) (γ b : ℝ) (d r : ℕ) : MvPolynomial σ ℝ :=
  - C (((m + 2 : ℝ) * γ) / b ^ 2) *
    ∑ i : σ, (C b⁻¹ * X i) ^ (2 * d * (r + 1)) * (C (b ^ 2) - X i ^ 2)

/-- Definitional formula for `boxBoundaryPenaltyPoly`. -/
theorem boxBoundaryPenaltyPoly_def (σ : Type*) [Fintype σ]
    (m : ℕ) (γ b : ℝ) (d r : ℕ) :
    boxBoundaryPenaltyPoly σ m γ b d r =
      - C (((m + 2 : ℝ) * γ) / b ^ 2) *
        ∑ i : σ, (C b⁻¹ * X i) ^ (2 * d * (r + 1)) * (C (b ^ 2) - X i ^ 2) := rfl

/-- Pointwise evaluation formula for `boxBoundaryPenaltyPoly`. -/
@[simp, grind =] theorem eval_boxBoundaryPenaltyPoly {σ : Type*} [Fintype σ]
    (m : ℕ) (γ b : ℝ) (d r : ℕ) (x : σ → ℝ) :
    eval x (boxBoundaryPenaltyPoly σ m γ b d r) =
      - (((m + 2 : ℝ) * γ) / b ^ 2) *
        ∑ i : σ, (x i / b) ^ (2 * d * (r + 1)) * (b ^ 2 - x i ^ 2) := by
  simp [boxBoundaryPenaltyPoly_def, div_eq_inv_mul]

private lemma eval_boxBoundaryPenaltyPoly_of_ne_zero {σ : Type*} [Fintype σ]
    (m : ℕ) (γ : ℝ) {b : ℝ} (hb : b ≠ 0) (d r : ℕ) (x : σ → ℝ) :
    eval x (boxBoundaryPenaltyPoly σ m γ b d r) =
      ((m + 2 : ℝ) * γ) * ∑ i : σ, ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  rw [eval_boxBoundaryPenaltyPoly, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show 2 * d * (r + 1) = 2 * (d * (r + 1)) by ring, pow_mul]
  field_simp [hb, hb2]
  ring

/-- Total-degree bound `(boxBoundaryPenaltyPoly σ m γ b d r).totalDegree ≤ 2 * d * (r + 1) + 2`. -/
theorem totalDegree_boxBoundaryPenaltyPoly_le (σ : Type*) [Fintype σ]
    (m : ℕ) (γ b : ℝ) (d r : ℕ) :
    (boxBoundaryPenaltyPoly σ m γ b d r).totalDegree ≤ 2 * d * (r + 1) + 2 := by
  rw [boxBoundaryPenaltyPoly_def, neg_mul, totalDegree_neg_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ ?_
  have h1 : (C b⁻¹ * (X i : MvPolynomial σ ℝ)).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  have h2 : (C (b ^ 2) - (X i : MvPolynomial σ ℝ) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_sub_le _ _).trans
      (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) (by simp [totalDegree_X_pow]))
  calc ((C b⁻¹ * (X i : MvPolynomial σ ℝ)) ^ (2 * d * (r + 1)) *
        (C (b ^ 2) - X i ^ 2)).totalDegree
      ≤ ((C b⁻¹ * (X i : MvPolynomial σ ℝ)) ^ (2 * d * (r + 1))).totalDegree +
          (C (b ^ 2) - (X i : MvPolynomial σ ℝ) ^ 2).totalDegree := totalDegree_mul _ _
    _ ≤ 2 * d * (r + 1) * 1 + 2 :=
        Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h1)) h2
    _ = 2 * d * (r + 1) + 2 := by ring

end PenaltyPolynomials

/-! ### 3. Global positivity via Kim–Kojima–Waki penalties -/

section GlobalPositivity

private lemma eval_scaledPenaltyPoly_mono {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b) {d : ℕ}
    {γ : ℝ} (hγ : IsKimKojimaWakiBound f fConstr b d γ) {x : σ → ℝ}
    (hx : x ∈ boxSet σ (Real.sqrt 2 * b)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    eval x (scaledPenaltyPoly fConstr γ r₁) ≤ eval x (scaledPenaltyPoly fConstr γ r₂) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ.1
  have hnorm : vecSupNorm x ≤ Real.sqrt 2 * b :=
    (mem_boxSet_iff_vecSupNorm_le (by positivity)).mp hx
  rw [eval_scaledPenaltyPoly, eval_scaledPenaltyPoly, neg_le_neg_iff]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let t : ℝ := eval x (fConstr j) / γ
  have ht_le : t ≤ 2 := by
    have habs : |t| ≤ 1 := (hγ.2.1 x hnorm).2 j
    linarith [(le_abs_self t).trans habs]
  have hmono := neg_le_neg_iff.mp (neg_mul_one_sub_pow_mono ht_le hr)
  have hid (k : ℕ) : (1 - t) ^ k * eval x (fConstr j) = γ * (t * (1 - t) ^ k) := by
    dsimp [t]; field_simp [hγ_pos.ne']
  rw [hid (2 * r₂), hid (2 * r₁)]
  exact mul_le_mul_of_nonneg_left hmono hγ_pos.le

private lemma eval_boxBoundaryPenaltyPoly_mono {σ : Type*} [Fintype σ]
    (m : ℕ) {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 < b) (d : ℕ) (x : σ → ℝ)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    eval x (boxBoundaryPenaltyPoly σ m γ b d r₁) ≤
      eval x (boxBoundaryPenaltyPoly σ m γ b d r₂) := by
  rw [eval_boxBoundaryPenaltyPoly_of_ne_zero m γ hb.ne' d r₁ x,
    eval_boxBoundaryPenaltyPoly_of_ne_zero m γ hb.ne' d r₂ x]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  let s : ℝ := (x i / b) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hk : d * (r₁ + 1) ≤ d * (r₂ + 1) := Nat.mul_le_mul_left d (by omega)
  rcases le_or_gt 1 s with hs1 | hs1
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs1 hk) (sub_nonneg.mpr hs1)
  · have hpow : s ^ (d * (r₂ + 1)) ≤ s ^ (d * (r₁ + 1)) := pow_le_pow_of_le_one hs0 hs1.le hk
    have hmul := mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ 1 - s)
    linarith

private lemma single_scaledPenalty_ge_of_inner {σ ι : Type*} [Fintype σ]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b) {d : ℕ}
    {γ : ℝ} (hγ : IsKimKojimaWakiBound f fConstr b d γ) {x : σ → ℝ}
    (hx : x ∈ boxSet σ (Real.sqrt 2 * b)) {r : ℕ} (hr : 1 ≤ r) (j : ι) :
    - (γ / (2 * (r : ℝ))) ≤ - ((1 - eval x (fConstr j) / γ) ^ (2 * r) * eval x (fConstr j)) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ.1
  have hnorm : vecSupNorm x ≤ Real.sqrt 2 * b :=
    (mem_boxSet_iff_vecSupNorm_le (by positivity)).mp hx
  let t : ℝ := eval x (fConstr j) / γ
  rcases lt_or_ge (eval x (fConstr j)) 0 with hneg | hnn
  · have hpow_nn : 0 ≤ (1 - t) ^ (2 * r) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
    have hterm_nn : 0 ≤ - ((1 - t) ^ (2 * r) * eval x (fConstr j)) := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpow_nn hneg.le]
    exact (neg_nonpos.mpr (by positivity)).trans hterm_nn
  · have ht0 : 0 ≤ t := div_nonneg hnn hγ_pos.le
    have ht1 : t ≤ 1 := (le_abs_self t).trans ((hγ.2.1 x hnorm).2 j)
    have hbern := mul_one_sub_pow_le_inv ht0 ht1 (show 1 ≤ 2 * r by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
    have hid : (1 - t) ^ (2 * r) * eval x (fConstr j) = γ * (t * (1 - t) ^ (2 * r)) := by
      dsimp [t]; field_simp [hγ_pos.ne']
    rw [neg_le_neg_iff, hid, ← mul_one_div γ]
    exact mul_le_mul_of_nonneg_left hbern hγ_pos.le

private lemma eval_scaledPenaltyPoly_ge_of_inner {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b) {d : ℕ}
    {γ : ℝ} (hγ : IsKimKojimaWakiBound f fConstr b d γ) {x : σ → ℝ}
    (hx : x ∈ boxSet σ (Real.sqrt 2 * b)) {r : ℕ} (hr : 1 ≤ r) :
    - ((Fintype.card ι : ℝ) * γ / (2 * (r : ℝ))) ≤ eval x (scaledPenaltyPoly fConstr γ r) := by
  rw [eval_scaledPenaltyPoly, ← Finset.sum_neg_distrib]
  calc - ((Fintype.card ι : ℝ) * γ / (2 * (r : ℝ)))
      = ∑ _j : ι, - (γ / (2 * (r : ℝ))) := by simp [mul_div_assoc]
    _ ≤ ∑ j : ι, - ((1 - eval x (fConstr j) / γ) ^ (2 * r) * eval x (fConstr j)) :=
        Finset.sum_le_sum fun j _ ↦ single_scaledPenalty_ge_of_inner hb hγ hx hr j

private lemma single_boxBoundary_ge {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (s : ℝ) (hs0 : 0 ≤ s) :
    - (1 / (r : ℝ)) ≤ s ^ (d * (r + 1)) * (s - 1) := by
  rcases le_or_gt s 1 with hs1 | hs1
  · let u : ℝ := 1 - s
    have hu0 : 0 ≤ u := sub_nonneg.mpr hs1
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hk1 : 1 ≤ d * (r + 1) := Nat.mul_pos (by omega) (by omega)
    have hbern := mul_one_sub_pow_le_inv hu0 hu1 hk1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ge : (r : ℝ) ≤ ((d * (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast (calc r ≤ 1 * (r + 1) := by omega
        _ ≤ d * (r + 1) := Nat.mul_le_mul_right (r + 1) hd)
    have hinv : 1 / ((d * (r + 1) : ℕ) : ℝ) ≤ 1 / (r : ℝ) :=
      one_div_le_one_div_of_le hr_pos hk_ge
    have heq : s ^ (d * (r + 1)) * (s - 1) = - (u * (1 - u) ^ (d * (r + 1))) := by
      dsimp [u]; ring
    rw [heq, neg_le_neg_iff]
    exact hbern.trans hinv
  · have hpos : 0 ≤ s ^ (d * (r + 1)) * (s - 1) :=
      mul_nonneg (pow_nonneg hs0 _) (sub_nonneg.mpr hs1.le)
    exact (neg_nonpos.mpr (by positivity)).trans hpos

private lemma eval_boxBoundaryPenaltyPoly_ge {σ : Type*} [Fintype σ]
    (m : ℕ) {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 < b) {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ)
    {r : ℕ} (hr : 1 ≤ r) (x : σ → ℝ) :
    - ((Fintype.card σ : ℝ) * ((m + 2 : ℝ) * γ) / (r : ℝ)) ≤
      eval x (boxBoundaryPenaltyPoly σ m γ b d r) := by
  rcases hd with hd1 | hEmpty
  · rw [eval_boxBoundaryPenaltyPoly_of_ne_zero m γ hb.ne' d r x]
    have hsum : - (Fintype.card σ : ℝ) * (1 / (r : ℝ)) ≤
        ∑ i : σ, ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) := by
      calc - (Fintype.card σ : ℝ) * (1 / (r : ℝ))
          = ∑ _i : σ, - (1 / (r : ℝ)) := by simp
        _ ≤ ∑ i : σ, ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) :=
            Finset.sum_le_sum fun i _ ↦ single_boxBoundary_ge hd1 hr _ (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((m + 2 : ℝ) * γ))
    linarith [show ((m + 2 : ℝ) * γ) * (- (Fintype.card σ : ℝ) * (1 / (r : ℝ))) =
      - ((Fintype.card σ : ℝ) * ((m + 2 : ℝ) * γ) / (r : ℝ)) by ring]
  · have hzero : eval x (boxBoundaryPenaltyPoly σ m γ b d r) = 0 := by
      rw [eval_boxBoundaryPenaltyPoly, Finset.sum_eq_zero fun i _ ↦ hEmpty.elim i, mul_zero]
    rw [hzero]
    exact neg_nonpos.mpr (by positivity)

private lemma neg_one_le_pow_mul_sub_one (k : ℕ) (s : ℝ) (hs0 : 0 ≤ s) :
    -1 ≤ s ^ k * (s - 1) := by
  rcases le_or_gt 1 s with hs1 | hs1
  · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (mul_nonneg (pow_nonneg hs0 k) (sub_nonneg.mpr hs1))
  · have hle1 : s ^ k * (1 - s) ≤ 1 := by
      have hp : s ^ k ≤ 1 := pow_le_one₀ hs0 hs1.le
      nlinarith [pow_nonneg hs0 k]
    linarith

private lemma eval_boxBoundaryPenaltyPoly_ge_const {σ : Type*} [Fintype σ]
    (m : ℕ) {γ b : ℝ} (hγ : 0 ≤ γ) (hb : 0 < b) (d r : ℕ) (x : σ → ℝ) :
    - ((Fintype.card σ : ℝ) * ((m + 2 : ℝ) * γ)) ≤
      eval x (boxBoundaryPenaltyPoly σ m γ b d r) := by
  rw [eval_boxBoundaryPenaltyPoly_of_ne_zero m γ hb.ne' d r x]
  have hsum : - (Fintype.card σ : ℝ) ≤
      ∑ i : σ, ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) := by
    calc - (Fintype.card σ : ℝ) = ∑ _i : σ, (-1 : ℝ) := by simp
      _ ≤ ∑ i : σ, ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) :=
          Finset.sum_le_sum fun i _ ↦ neg_one_le_pow_mul_sub_one _ _ (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((m + 2 : ℝ) * γ))
  linarith

private lemma eval_scaledPenaltyPoly_ge_of_neg_constr {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b) {d : ℕ}
    {γ : ℝ} (hγ : IsKimKojimaWakiBound f fConstr b d γ) {x : σ → ℝ}
    (hx : x ∈ boxSet σ (Real.sqrt 2 * b)) {j₀ : ι} (hj₀ : eval x (fConstr j₀) < 0)
    {r : ℕ} (hr1 : 1 ≤ r) :
    (2 * (-eval x (fConstr j₀)) ^ 2 / γ) * (r : ℝ) - (Fintype.card ι : ℝ) * γ ≤
      eval x (scaledPenaltyPoly fConstr γ r) := by
  classical
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ.1
  let α : ℝ := -eval x (fConstr j₀)
  have hα_pos : 0 < α := neg_pos.mpr hj₀
  have hbern : 1 + (2 * (r : ℝ)) * (α / γ) ≤ (1 - eval x (fConstr j₀) / γ) ^ (2 * r) := by
    have hbase : 1 - eval x (fConstr j₀) / γ = 1 + α / γ := by dsimp [α]; ring
    rw [hbase]
    have hb0 := one_add_mul_le_pow
      ((by norm_num : (-2 : ℝ) ≤ 0).trans (div_nonneg hα_pos.le hγ_pos.le)) (2 * r)
    rwa [Nat.cast_mul, Nat.cast_ofNat] at hb0
  have hj₀_term : (2 * α ^ 2 / γ) * (r : ℝ) ≤
      - ((1 - eval x (fConstr j₀) / γ) ^ (2 * r) * eval x (fConstr j₀)) := by
    have hmul := mul_le_mul_of_nonneg_left hbern hα_pos.le
    have heq : α * (1 + (2 * (r : ℝ)) * (α / γ)) = α + (2 * α ^ 2 / γ) * (r : ℝ) := by
      field_simp [hγ_pos.ne']
    have hrew : - ((1 - eval x (fConstr j₀) / γ) ^ (2 * r) * eval x (fConstr j₀)) =
        α * (1 - eval x (fConstr j₀) / γ) ^ (2 * r) := by dsimp [α]; ring
    linarith
  have herase : - ((Fintype.card ι : ℝ) * γ) ≤ ∑ j ∈ Finset.univ.erase j₀,
      - ((1 - eval x (fConstr j) / γ) ^ (2 * r) * eval x (fConstr j)) := by
    calc - ((Fintype.card ι : ℝ) * γ)
        ≤ - (((Finset.univ.erase j₀).card : ℝ) * γ) := by
          have hcard : (Finset.univ.erase j₀).card ≤ Fintype.card ι := Finset.card_le_univ _
          nlinarith [(Nat.cast_le (α := ℝ)).mpr hcard]
      _ = ∑ _j ∈ Finset.univ.erase j₀, -γ := by simp
      _ ≤ ∑ j ∈ Finset.univ.erase j₀,
          - ((1 - eval x (fConstr j) / γ) ^ (2 * r) * eval x (fConstr j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h1 := single_scaledPenalty_ge_of_inner hb hγ hx hr1 j
            have h2 : γ / (2 * (r : ℝ)) ≤ γ :=
              div_le_self hγ_pos.le (by exact_mod_cast (show 1 ≤ 2 * r by omega))
            linarith
  rw [eval_scaledPenaltyPoly, ← Finset.sum_neg_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  dsimp [α] at hj₀_term; linarith

private lemma exists_pointwise_pos_on_inner {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b)
    {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ) {γ : ℝ} (hγ : IsKimKojimaWakiBound f fConstr b d γ)
    {ρ : ℝ} (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ)
    {x : σ → ℝ} (hx : x ∈ boxSet σ (Real.sqrt 2 * b)) :
    ∃ r : ℕ, 1 ≤ r ∧ 0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
      boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r) := by
  classical
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ.1
  let m : ℕ := Fintype.card ι
  let n : ℕ := Fintype.card σ
  by_cases hxBox : x ∈ boxSet σ b
  · by_cases hxFeas : x ∈ feasibleSet fConstr
    · have hfx : 0 < eval x f - ρ := hpos x (mem_truncFeasibleSet_iff.mpr ⟨hxBox, hxFeas⟩)
      let C_err : ℝ := (m : ℝ) * γ + (n : ℝ) * ((m + 2 : ℝ) * γ)
      let r : ℕ := ⌈C_err / (eval x f - ρ)⌉₊ + 1
      have hr1 : 1 ≤ r := by omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨r, hr1, ?_⟩
      have hsc := eval_scaledPenaltyPoly_ge_of_inner hb hγ hx hr1
      have hbd := eval_boxBoundaryPenaltyPoly_ge m hγ_pos.le hb hd hr1 x
      have hr_gt : C_err / (eval x f - ρ) < (r : ℝ) := by
        dsimp [r]; push_cast; linarith [Nat.le_ceil (C_err / (eval x f - ρ))]
      have herr_lt : (m : ℝ) * γ / (2 * (r : ℝ)) +
          (n : ℝ) * ((m + 2 : ℝ) * γ) / (r : ℝ) < eval x f - ρ := by
        have h1 : (m : ℝ) * γ / (2 * (r : ℝ)) ≤ (m : ℝ) * γ / (r : ℝ) := by gcongr; linarith
        have h2 : C_err / (r : ℝ) < eval x f - ρ := by
          rw [div_lt_iff₀ hr_pos]; have := (div_lt_iff₀ hfx).mp hr_gt; linarith
        dsimp [C_err] at h2; rw [add_div] at h2; linarith
      rw [map_add, map_add, map_sub, eval_C]; dsimp [m, n] at *; linarith
    · rw [mem_feasibleSet_iff] at hxFeas; push Not at hxFeas
      obtain ⟨j₀, hj₀⟩ := hxFeas
      let slope : ℝ := 2 * (-eval x (fConstr j₀)) ^ 2 / γ
      have hslope_pos : 0 < slope := by
        have : 0 < -eval x (fConstr j₀) := neg_pos.mpr hj₀
        dsimp [slope]; positivity
      let B : ℝ := |eval x f - ρ| + (m : ℝ) * γ + (n : ℝ) * ((m + 2 : ℝ) * γ)
      let r : ℕ := ⌈B / slope⌉₊ + 1
      have hr1 : 1 ≤ r := by omega
      refine ⟨r, hr1, ?_⟩
      have hsc_ge := eval_scaledPenaltyPoly_ge_of_neg_constr hb hγ hx hj₀ hr1
      have hbd_ge := eval_boxBoundaryPenaltyPoly_ge_const m hγ_pos.le hb d r x
      have hr_gt : B < slope * (r : ℝ) := by
        have hlt : B / slope < (r : ℝ) := by
          dsimp [r]; push_cast; linarith [Nat.le_ceil (B / slope)]
        have := (div_lt_iff₀ hslope_pos).mp hlt; linarith
      have hf_ge : - |eval x f - ρ| ≤ eval x f - ρ := neg_abs_le _
      rw [map_add, map_add, map_sub, eval_C]; dsimp [B, slope, m, n] at *; linarith
  · rw [mem_boxSet_iff_abs_le] at hxBox; push Not at hxBox
    obtain ⟨i₀, hi₀⟩ := hxBox
    have hd1 : 1 ≤ d := hd.resolve_right fun hE ↦ hE.elim i₀
    let s₀ : ℝ := (x i₀ / b) ^ 2
    have hs₀_gt : 1 < s₀ := by
      have hdiv : 1 < |x i₀| / b := (one_lt_div hb).mpr hi₀
      have hsq : 1 ^ 2 < (|x i₀| / b) ^ 2 := sq_lt_sq' (by linarith) hdiv
      rwa [one_pow, div_pow, sq_abs, ← div_pow] at hsq
    let δ₀ : ℝ := s₀ - 1
    have hδ₀_pos : 0 < δ₀ := sub_pos.mpr hs₀_gt
    let slope : ℝ := ((m + 2 : ℝ) * γ) * δ₀ ^ 2
    have hslope_pos : 0 < slope := by dsimp [slope]; positivity
    let B : ℝ := |eval x f - ρ| + (m : ℝ) * γ + (n : ℝ) * ((m + 2 : ℝ) * γ)
    let r : ℕ := ⌈B / slope⌉₊ + 1
    have hr1 : 1 ≤ r := by omega
    refine ⟨r, hr1, ?_⟩
    have hi₀_term : (r : ℝ) * δ₀ ^ 2 ≤ s₀ ^ (d * (r + 1)) * (s₀ - 1) := by
      have hs₀_eq : s₀ = 1 + δ₀ := by dsimp [δ₀]; ring
      have hbern := one_add_mul_le_pow ((by norm_num : (-2 : ℝ) ≤ 0).trans hδ₀_pos.le)
        (d * (r + 1))
      have hk_ge : (r : ℝ) ≤ ((d * (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast (calc r ≤ 1 * (r + 1) := by omega
          _ ≤ d * (r + 1) := Nat.mul_le_mul_right (r + 1) hd1)
      have hpow : (r : ℝ) * δ₀ ≤ s₀ ^ (d * (r + 1)) :=
        calc (r : ℝ) * δ₀ ≤ ((d * (r + 1) : ℕ) : ℝ) * δ₀ :=
              mul_le_mul_of_nonneg_right hk_ge hδ₀_pos.le
          _ ≤ 1 + ((d * (r + 1) : ℕ) : ℝ) * δ₀ := by linarith
          _ ≤ (1 + δ₀) ^ (d * (r + 1)) := hbern
          _ = s₀ ^ (d * (r + 1)) := by rw [hs₀_eq]
      calc (r : ℝ) * δ₀ ^ 2 = ((r : ℝ) * δ₀) * δ₀ := by ring
        _ ≤ s₀ ^ (d * (r + 1)) * δ₀ := mul_le_mul_of_nonneg_right hpow hδ₀_pos.le
    have herase : - (n : ℝ) ≤ ∑ i ∈ Finset.univ.erase i₀,
        ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) := by
      calc - (n : ℝ)
          ≤ - ((Finset.univ.erase i₀).card : ℝ) := by
            have hcard : (Finset.univ.erase i₀).card ≤ n := Finset.card_le_univ _
            linarith [(Nat.cast_le (α := ℝ)).mpr hcard]
        _ = ∑ _i ∈ Finset.univ.erase i₀, (-1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.univ.erase i₀,
            ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) :=
            Finset.sum_le_sum fun i _ ↦ neg_one_le_pow_mul_sub_one _ _ (sq_nonneg _)
    have hbd_ge : slope * (r : ℝ) - (n : ℝ) * ((m + 2 : ℝ) * γ) ≤
        eval x (boxBoundaryPenaltyPoly σ m γ b d r) := by
      rw [eval_boxBoundaryPenaltyPoly_of_ne_zero m γ hb.ne' d r x,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hsum_ge : (r : ℝ) * δ₀ ^ 2 - (n : ℝ) ≤
          s₀ ^ (d * (r + 1)) * (s₀ - 1) +
            ∑ i ∈ Finset.univ.erase i₀,
              ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) := by
        dsimp [s₀] at hi₀_term ⊢; linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ ((m + 2 : ℝ) * γ))
      dsimp [slope]; linarith
    have hsc := eval_scaledPenaltyPoly_ge_of_inner hb hγ hx hr1
    have hsc_ge : - ((m : ℝ) * γ) ≤ eval x (scaledPenaltyPoly fConstr γ r) := by
      have hdiv : (m : ℝ) * γ / (2 * (r : ℝ)) ≤ (m : ℝ) * γ :=
        div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2 * r by omega))
      dsimp [m] at hdiv ⊢; linarith
    have hr_gt : B < slope * (r : ℝ) := by
      have hlt : B / slope < (r : ℝ) := by
        dsimp [r]; push_cast; linarith [Nat.le_ceil (B / slope)]
      have := (div_lt_iff₀ hslope_pos).mp hlt; linarith
    have hf_ge : - |eval x f - ρ| ≤ eval x f - ρ := neg_abs_le _
    rw [map_add, map_add, map_sub, eval_C]; dsimp [B, m] at *; linarith

private lemma exists_uniform_pos_on_inner {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b)
    {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ) {γ : ℝ} (hγ : IsKimKojimaWakiBound f fConstr b d γ)
    {ρ : ℝ} (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ rInner : ℕ, 1 ≤ rInner ∧ ∀ r ≥ rInner, ∀ x ∈ boxSet σ (Real.sqrt 2 * b),
      0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
        boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r) := by
  have hγ_nn : 0 ≤ γ := zero_le_one.trans hγ.1
  let G (r : ℕ) : MvPolynomial σ ℝ :=
    f - C ρ + scaledPenaltyPoly fConstr γ r +
      boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r
  let U (k : ℕ) : Set (σ → ℝ) := {x | 0 < eval x (G (k + 1))}
  have hU_open (k : ℕ) : IsOpen (U k) :=
    isOpen_lt continuous_const (MvPolynomial.continuous_eval (G (k + 1)))
  have hcover : boxSet σ (Real.sqrt 2 * b) ⊆ ⋃ k : ℕ, U k := fun x hx ↦ by
    obtain ⟨r, hr1, hrpos⟩ := exists_pointwise_pos_on_inner hb hd hγ hpos hx
    refine Set.mem_iUnion.mpr ⟨r - 1, ?_⟩
    change 0 < eval x (G (r - 1 + 1))
    rwa [Nat.sub_add_cancel hr1]
  obtain ⟨t, ht⟩ :=
    (isCompact_boxSet σ (Real.sqrt 2 * b)).elim_finite_subcover U hU_open hcover
  let rInner : ℕ := max 1 (t.sup fun k ↦ k + 1)
  refine ⟨rInner, le_max_left _ _, fun r hr x hx ↦ ?_⟩
  have hxU := ht hx
  rw [Set.mem_iUnion₂] at hxU
  obtain ⟨k, hkt, hxk⟩ := hxU
  have hk_le : k + 1 ≤ r :=
    ((Finset.le_sup (f := fun k ↦ k + 1) hkt).trans (le_max_right _ _)).trans hr
  have hmono_sc := eval_scaledPenaltyPoly_mono hb hγ hx hk_le
  have hmono_bd :=
    eval_boxBoundaryPenaltyPoly_mono (Fintype.card ι) hγ_nn hb d x hk_le
  change 0 < eval x (G (k + 1)) at hxk
  change 0 < eval x (G r)
  dsimp only [G] at hxk ⊢
  rw [map_add, map_add] at hxk ⊢
  linarith

private lemma exists_uniform_pos_on_outer {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b)
    {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ) {γ : ℝ} (hγ : IsKimKojimaWakiBound f fConstr b d γ)
    (ρ : ℝ) :
    ∃ rOuter : ℕ, 1 ≤ rOuter ∧ ∀ r ≥ rOuter, ∀ x : σ → ℝ, Real.sqrt 2 * b ≤ vecSupNorm x →
      0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
        boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r) := by
  classical
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ.1
  let m : ℕ := Fintype.card ι
  let n : ℕ := Fintype.card σ
  let C_const : ℝ := (n : ℝ) * ((m + 2 : ℝ) * γ) + max 0 ρ
  let rOuter : ℕ := max 1 (⌈C_const / γ⌉₊ + 1)
  refine ⟨rOuter, le_max_left _ _, fun r hr x hx ↦ ?_⟩
  have hne : Nonempty σ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hz : vecSupNorm x = 0 := by
      rw [vecSupNorm_def, show (Finset.univ : Finset σ) = ∅ from Finset.univ_eq_empty,
        Finset.fold_empty]
    have hpos_rhs : 0 < Real.sqrt 2 * b := by positivity
    linarith
  have hd1 : 1 ≤ d := hd.resolve_right fun hE ↦ by rcases hne with ⟨i₀⟩; exact hE.elim i₀
  let M : ℝ := vecSupNorm x / b
  have hM_sqrt2 : Real.sqrt 2 ≤ M := (le_div_iff₀ hb).mpr hx
  have hM1 : 1 ≤ M := one_le_sqrt_two.trans hM_sqrt2
  have hM_nn : 0 ≤ M := zero_le_one.trans hM1
  have hM2 : 2 ≤ M ^ 2 := by
    have hsq : (Real.sqrt 2) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 2) hM_sqrt2 2
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  have hMd1 : 1 ≤ M ^ d := one_le_pow₀ hM1
  have hf_ge : - (γ * M ^ (d * (2 * r + 1))) - max 0 ρ ≤ eval x f - ρ := by
    have habs : |eval x f / γ| ≤ M ^ d := (hγ.2.2 x hx).1
    rw [abs_div, abs_of_pos hγ_pos, div_le_iff₀ hγ_pos] at habs
    have hf_lo : - (M ^ d * γ) ≤ eval x f := (neg_abs_le _).trans' (neg_le_neg habs)
    have hpow : M ^ d ≤ M ^ (d * (2 * r + 1)) :=
      pow_le_pow_right₀ hM1 (Nat.le_mul_of_pos_right d (by omega))
    have hρ_le : ρ ≤ max 0 ρ := le_max_right 0 ρ
    nlinarith
  have hsc_ge : - ((m : ℝ) * γ * M ^ (d * (2 * r + 1))) ≤
      eval x (scaledPenaltyPoly fConstr γ r) := by
    rw [eval_scaledPenaltyPoly, neg_le_neg_iff]
    calc ∑ j : ι, (1 - eval x (fConstr j) / γ) ^ (2 * r) * eval x (fConstr j)
        ≤ ∑ _j : ι, γ * M ^ (d * (2 * r + 1)) := Finset.sum_le_sum fun j _ ↦ by
          rcases lt_or_ge (eval x (fConstr j)) 0 with hneg | hnn
          · have hpow_nn : 0 ≤ (1 - eval x (fConstr j) / γ) ^ (2 * r) := by
              rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
            exact (mul_nonpos_of_nonneg_of_nonpos hpow_nn hneg.le).trans (by positivity)
          · let t : ℝ := eval x (fConstr j) / γ
            have ht0 : 0 ≤ t := div_nonneg hnn hγ_pos.le
            have ht_le : t ≤ M ^ d := (le_abs_self t).trans ((hγ.2.2 x hx).2 j)
            have h1_abs : |1 - t| ≤ M ^ d := abs_le.mpr ⟨by linarith, by linarith⟩
            have hpow_le : (1 - t) ^ (2 * r) ≤ M ^ (d * (2 * r)) := by
              calc (1 - t) ^ (2 * r) = |1 - t| ^ (2 * r) := by
                    rw [pow_mul, pow_mul, sq_abs]
                _ ≤ (M ^ d) ^ (2 * r) := pow_le_pow_left₀ (abs_nonneg _) h1_abs (2 * r)
                _ = M ^ (d * (2 * r)) := (pow_mul M d (2 * r)).symm
            have hfj_le : eval x (fConstr j) ≤ γ * M ^ d := by
              have : eval x (fConstr j) = γ * t := by dsimp [t]; field_simp [hγ_pos.ne']
              rw [this]; exact mul_le_mul_of_nonneg_left ht_le hγ_pos.le
            calc (1 - t) ^ (2 * r) * eval x (fConstr j)
                ≤ M ^ (d * (2 * r)) * (γ * M ^ d) :=
                  mul_le_mul hpow_le hfj_le hnn (pow_nonneg hM_nn _)
              _ = γ * M ^ (d * (2 * r + 1)) := by
                  rw [mul_left_comm, ← pow_add, show d * (2 * r) + d = d * (2 * r + 1) by ring]
      _ = (m : ℝ) * γ * M ^ (d * (2 * r + 1)) := by dsimp [m]; simp [mul_assoc]
  obtain ⟨i₀, hi₀⟩ := exists_abs_eq_vecSupNorm x
  have hbd_ge : ((m + 2 : ℝ) * γ) * M ^ (2 * d * (r + 1)) - (n : ℝ) * ((m + 2 : ℝ) * γ) ≤
      eval x (boxBoundaryPenaltyPoly σ m γ b d r) := by
    rw [eval_boxBoundaryPenaltyPoly_of_ne_zero m γ hb.ne' d r x,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hs_i₀ : (x i₀ / b) ^ 2 = M ^ 2 := by
      dsimp [M]; rw [div_pow, ← sq_abs (x i₀), hi₀, div_pow]
    have hi₀_ge : M ^ (2 * d * (r + 1)) ≤
        ((x i₀ / b) ^ 2) ^ (d * (r + 1)) * ((x i₀ / b) ^ 2 - 1) := by
      rw [hs_i₀, ← pow_mul, show 2 * (d * (r + 1)) = 2 * d * (r + 1) by ring]
      exact le_mul_of_one_le_right (pow_nonneg hM_nn _) (by linarith)
    have herase_ge : - (n : ℝ) ≤ ∑ i ∈ Finset.univ.erase i₀,
        ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) := by
      calc - (n : ℝ)
          ≤ - ((Finset.univ.erase i₀).card : ℝ) := by
            have hcard : (Finset.univ.erase i₀).card ≤ n := Finset.card_le_univ _
            linarith [(Nat.cast_le (α := ℝ)).mpr hcard]
        _ = ∑ _i ∈ Finset.univ.erase i₀, (-1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Finset.univ.erase i₀,
            ((x i / b) ^ 2) ^ (d * (r + 1)) * ((x i / b) ^ 2 - 1) :=
            Finset.sum_le_sum fun i _ ↦ neg_one_le_pow_mul_sub_one _ _ (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hi₀_ge herase_ge)
      (by positivity : 0 ≤ ((m + 2 : ℝ) * γ))
    linarith
  have hM_dom : M ^ (d * (2 * r + 1)) ≤ M ^ (2 * d * (r + 1)) :=
    pow_le_pow_right₀ hM1 (by nlinarith)
  have hM_two : (r : ℝ) + 2 ≤ M ^ (2 * d * (r + 1)) := by
    have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (r + 1)
    have hr2 : (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 1) := by norm_num at hbern; linarith
    have hk : r + 1 ≤ d * (r + 1) := by
      calc r + 1 = 1 * (r + 1) := (Nat.one_mul _).symm
        _ ≤ d * (r + 1) := Nat.mul_le_mul_right (r + 1) hd1
    calc (r : ℝ) + 2 ≤ (2 : ℝ) ^ (r + 1) := hr2
      _ ≤ (2 : ℝ) ^ (d * (r + 1)) := pow_le_pow_right₀ (by norm_num) hk
      _ ≤ (M ^ 2) ^ (d * (r + 1)) := pow_le_pow_left₀ (by norm_num) hM2 _
      _ = M ^ (2 * d * (r + 1)) := by rw [← pow_mul]; ring_nf
  have hr_gt : C_const < γ * ((r : ℝ) + 2) := by
    have h1 : C_const / γ < (⌈C_const / γ⌉₊ + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (C_const / γ)]
    have h2 : ((⌈C_const / γ⌉₊ + 1 : ℕ) : ℝ) ≤ (r : ℝ) :=
      Nat.cast_le.mpr ((le_max_right 1 _).trans hr)
    have h3 : C_const < (r : ℝ) * γ := (div_lt_iff₀ hγ_pos).mp (h1.trans_le h2)
    nlinarith
  have hlead : γ * M ^ (2 * d * (r + 1)) ≤
      ((m + 2 : ℝ) * γ) * M ^ (2 * d * (r + 1)) -
        ((m : ℝ) + 1) * γ * M ^ (d * (2 * r + 1)) := by
    have hdiff : 0 ≤ ((m : ℝ) + 1) * γ * (M ^ (2 * d * (r + 1)) - M ^ (d * (2 * r + 1))) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hM_dom)
    linarith
  have hγM_gt : C_const < γ * M ^ (2 * d * (r + 1)) :=
    hr_gt.trans_le (mul_le_mul_of_nonneg_left hM_two hγ_pos.le)
  rw [map_add, map_add, map_sub, eval_C]
  dsimp [C_const, m] at *; linarith

/-- **Kim–Kojima–Waki Global Positivity on Truncated Feasible Sets** (Proposition 10 remark,
`newSec4.tex:254-260`): if `0 < b`, `1 ≤ d ∨ IsEmpty σ`, `γ` satisfies `IsKimKojimaWakiBound f
fConstr b d γ`, and `eval x f - ρ > 0` on `truncFeasibleSet fConstr b`, then there exists `rTilde ≥
1` such that `f - C ρ + scaledPenaltyPoly fConstr γ r + boxBoundaryPenaltyPoly σ (Fintype.card ι) γ
b d r` is strictly positive at every `x : σ → ℝ` for all `r ≥ rTilde`. -/
theorem exists_global_pos_of_pos_on_truncFeasibleSet
    {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {b : ℝ} (hb : 0 < b) {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ) {γ : ℝ}
    (hγ : IsKimKojimaWakiBound f fConstr b d γ) {ρ : ℝ}
    (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧ ∀ r ≥ rTilde, ∀ x : σ → ℝ,
      0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
        boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r) := by
  obtain ⟨rInner, hrIn1, hIn⟩ := exists_uniform_pos_on_inner hb hd hγ hpos
  obtain ⟨rOuter, _, hOut⟩ := exists_uniform_pos_on_outer hb hd hγ ρ
  refine ⟨max rInner rOuter, hrIn1.trans (le_max_left _ _), fun r hr x ↦ ?_⟩
  rcases le_total (vecSupNorm x) (Real.sqrt 2 * b) with hle | hge
  · exact hIn r ((le_max_left _ _).trans hr) x
      ((mem_boxSet_iff_vecSupNorm_le (by positivity)).mpr hle)
  · exact hOut r ((le_max_right _ _).trans hr) x hge

/-- **Global Positivity under Box Containment** (Proposition 10, `newSec4.tex:254-257`): if `0 < b`,
`feasibleSet fConstr ⊆ boxSet σ b`, `γ` satisfies `IsKimKojimaWakiBound f fConstr b (popMaxDegree f
fConstr) γ`, and `eval x f - ρ > 0` across `feasibleSet fConstr`, then unconditionally (with exact
degree `d = popMaxDegree f fConstr`) there exists `rTilde ≥ 1` such that `f - C ρ +
scaledPenaltyPoly fConstr γ r + boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r` is strictly
positive on `ℝ^σ` for all `r ≥ rTilde`. -/
theorem exists_global_pos_of_subset_box
    {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {b : ℝ} (hb : 0 < b) (hsub : feasibleSet fConstr ⊆ boxSet σ b) {γ : ℝ}
    (hγ : IsKimKojimaWakiBound f fConstr b (popMaxDegree f fConstr) γ) {ρ : ℝ}
    (hpos : ∀ x ∈ feasibleSet fConstr, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧ ∀ r ≥ rTilde, ∀ x : σ → ℝ,
      0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
        boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b (popMaxDegree f fConstr) r) := by
  classical
  let d : ℕ := popMaxDegree f fConstr
  by_cases hd : 1 ≤ d ∨ IsEmpty σ
  · exact exists_global_pos_of_pos_on_truncFeasibleSet hb hd hγ
      fun x hx ↦ hpos x (mem_truncFeasibleSet_iff.mp hx).2
  · push Not at hd
    obtain ⟨hd_lt, hne⟩ := hd
    have hd0 : d = 0 := by omega
    have hf_eq : f = C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero ((totalDegree_obj_le_popMaxDegree f fConstr).trans_eq hd0))
    have hfc_eq (j : ι) : fConstr j = C ((fConstr j).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero ((totalDegree_constr_le_popMaxDegree f fConstr j).trans_eq hd0))
    have hex_neg : ∃ j₀ : ι, (fConstr j₀).coeff 0 < 0 := by
      by_contra! hall
      let y : σ → ℝ := fun _ ↦ 2 * b
      have hy_feas : y ∈ feasibleSet fConstr := mem_feasibleSet_iff.mpr fun j ↦ by
        rw [hfc_eq j, eval_C]; exact hall j
      obtain ⟨i₀⟩ := hne
      have hy_box := mem_boxSet_iff_abs_le.mp (hsub hy_feas) i₀
      dsimp [y] at hy_box; rw [abs_of_pos (by positivity)] at hy_box; linarith
    obtain ⟨j₀, hj₀⟩ := hex_neg
    have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ.1
    let m : ℕ := Fintype.card ι
    let n : ℕ := Fintype.card σ
    let slope : ℝ := 2 * (-(fConstr j₀).coeff 0) ^ 2 / γ
    have hslope_pos : 0 < slope := by
      have : 0 < -(fConstr j₀).coeff 0 := neg_pos.mpr hj₀
      dsimp [slope]; positivity
    let B : ℝ := |f.coeff 0 - ρ| + (m : ℝ) * γ + (n : ℝ) * ((m + 2 : ℝ) * γ)
    let rTilde : ℕ := ⌈B / slope⌉₊ + 1
    refine ⟨rTilde, by omega, fun r hr x ↦ ?_⟩
    have hr1 : 1 ≤ r := by omega
    have h0_box : (0 : σ → ℝ) ∈ boxSet σ (Real.sqrt 2 * b) := zero_mem_boxSet σ (by positivity)
    have hj₀_0 : eval (0 : σ → ℝ) (fConstr j₀) < 0 := by
      rw [show eval (0 : σ → ℝ) (fConstr j₀) = (fConstr j₀).coeff 0 by
        conv_lhs => rw [hfc_eq j₀]; rw [eval_C]]
      exact hj₀
    have hev_sc_eq : eval x (scaledPenaltyPoly fConstr γ r) =
        eval (0 : σ → ℝ) (scaledPenaltyPoly fConstr γ r) := by
      simp only [eval_scaledPenaltyPoly]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfc_eq j, eval_C, eval_C]
    have hsc_0 := eval_scaledPenaltyPoly_ge_of_neg_constr hb hγ h0_box hj₀_0 hr1
    rw [show eval (0 : σ → ℝ) (fConstr j₀) = (fConstr j₀).coeff 0 by
      conv_lhs => rw [hfc_eq j₀]; rw [eval_C], ← hev_sc_eq] at hsc_0
    have hbd_ge := eval_boxBoundaryPenaltyPoly_ge_const m hγ_pos.le hb d r x
    have hr_gt : B < slope * (r : ℝ) := by
      have hlt : B / slope < (rTilde : ℝ) := by
        dsimp [rTilde]; push_cast; linarith [Nat.le_ceil (B / slope)]
      have hle : (rTilde : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      have := (div_lt_iff₀ hslope_pos).mp (hlt.trans_le hle); linarith
    have hf_ge : - |f.coeff 0 - ρ| ≤ eval x f - ρ := by
      rw [show eval x f = f.coeff 0 by conv_lhs => rw [hf_eq]; rw [eval_C]]; exact neg_abs_le _
    rw [map_add, map_add, map_sub, eval_C]; dsimp [B, slope, m, n, d] at *; linarith

end GlobalPositivity

/-! ### 4. Exponential-perturbed SOS theorems and constant-POP counterexample -/

section ExponentialPerturbedSOS

/-- **Lasserre's Exponential-Perturbed SOS Theorem** (Theorem 11, `newSec4.tex:262-268`): if `f :
MvPolynomial σ ℝ` is globally nonnegative on `σ → ℝ`, then for every `ε > 0` there exists `rHat ≥ 1`
such that `f + ε • thetaExpPoly σ r` is a sum of squares for all `r ≥ rHat`. -/
theorem lasserre_exp_perturbed_sos {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) (hf : ∀ x : σ → ℝ, 0 ≤ eval x f) {ε : ℝ} (hε : 0 < ε) :
    ∃ rHat : ℕ, 1 ≤ rHat ∧ ∀ r ≥ rHat, IsSumSq (f + ε • thetaExpPoly σ r) :=
  exists_isSumSq_add_smul_thetaExpPoly f hf hε

/-- **Alternative Perturbed SOS Theorem on Truncated Feasible Sets** (Theorem 12,
`newSec4.tex:272-283`): if `0 < b`, `1 ≤ d ∨ IsEmpty σ`, `γ` satisfies `IsKimKojimaWakiBound f
fConstr b d γ`, and `eval x f - ρ > 0` on `truncFeasibleSet fConstr b`, then there exists `rTilde ≥
1` such that `f - C ρ + scaledPenaltyPoly fConstr γ r + boxBoundaryPenaltyPoly σ (Fintype.card ι) γ
b d r` is globally positive on `ℝ^σ` for all `r ≥ rTilde`, and for every `ε > 0` there exists `rHat
≥ 1` such that adding `ε • thetaExpPoly σ r` yields a sum of squares for all `r ≥ rHat`. -/
theorem another_perturbed_sos {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {b : ℝ} (hb : 0 < b) {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ) {γ : ℝ}
    (hγ : IsKimKojimaWakiBound f fConstr b d γ) {ρ : ℝ}
    (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x : σ → ℝ,
        0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
          boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + scaledPenaltyPoly fConstr γ rTilde +
            boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d rTilde +
            ε • thetaExpPoly σ r) := by
  obtain ⟨rTilde, hr1, hrpos⟩ := exists_global_pos_of_pos_on_truncFeasibleSet hb hd hγ hpos
  refine ⟨rTilde, hr1, hrpos, fun ε hε ↦ ?_⟩
  exact lasserre_exp_perturbed_sos _ (fun x ↦ (hrpos rTilde le_rfl x).le) hε

/-- **Alternative Perturbed SOS Theorem from Positivity on `feasibleSet`** (Theorem 12,
`newSec4.tex:272-283`): specialization of `another_perturbed_sos` when `eval x f - ρ > 0` holds
across `feasibleSet fConstr`. -/
theorem another_perturbed_sos_of_pos_on_feasibleSet {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {b : ℝ} (hb : 0 < b) {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ) {γ : ℝ}
    (hγ : IsKimKojimaWakiBound f fConstr b d γ) {ρ : ℝ}
    (hpos : ∀ x ∈ feasibleSet fConstr, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x : σ → ℝ,
        0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
          boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + scaledPenaltyPoly fConstr γ rTilde +
            boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d rTilde +
            ε • thetaExpPoly σ r) :=
  another_perturbed_sos hb hd hγ fun x hx ↦ hpos x (mem_truncFeasibleSet_iff.mp hx).2

/-- **Alternative Perturbed SOS Theorem under Box Containment** (Theorem 12, `newSec4.tex:272-283`):
when `feasibleSet fConstr ⊆ boxSet σ b` and `0 < b`, both global positivity and
exponential-perturbed SOS membership hold unconditionally for exact degree `d = popMaxDegree f
fConstr`. -/
theorem another_perturbed_sos_of_subset_box {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {b : ℝ} (hb : 0 < b) (hsub : feasibleSet fConstr ⊆ boxSet σ b) {γ : ℝ}
    (hγ : IsKimKojimaWakiBound f fConstr b (popMaxDegree f fConstr) γ) {ρ : ℝ}
    (hpos : ∀ x ∈ feasibleSet fConstr, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x : σ → ℝ,
        0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
          boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b (popMaxDegree f fConstr) r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + scaledPenaltyPoly fConstr γ rTilde +
            boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b (popMaxDegree f fConstr) rTilde +
            ε • thetaExpPoly σ r) := by
  obtain ⟨rTilde, hr1, hrpos⟩ := exists_global_pos_of_subset_box hb hsub hγ hpos
  exact ⟨rTilde, hr1, hrpos, fun ε hε ↦
    lasserre_exp_perturbed_sos _ (fun x ↦ (hrpos rTilde le_rfl x).le) hε⟩

/-- **Alternative Perturbed SOS Theorem at a Global POP Minimizer** (Theorem 12,
`newSec4.tex:272-283`): for any global POP minimizer `xStar`, any strict lower bound `ρ < popOptVal
f fConstr`, and any scaling bound `γ` at box radius `boxBound xStar` and degree `d` (`1 ≤ d ∨
IsEmpty σ`), global positivity and exponential-perturbed SOS membership hold without compactness or
Archimedean hypotheses. -/
theorem another_perturbed_sos_of_isPOPMinimizer {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {d : ℕ} (hd : 1 ≤ d ∨ IsEmpty σ) {γ : ℝ}
    (hγ : IsKimKojimaWakiBound f fConstr (boxBound xStar) d γ)
    {ρ : ℝ} (hρ : ρ < popOptVal f fConstr) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x : σ → ℝ,
        0 < eval x (f - C ρ + scaledPenaltyPoly fConstr γ r +
          boxBoundaryPenaltyPoly σ (Fintype.card ι) γ (boxBound xStar) d r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + scaledPenaltyPoly fConstr γ rTilde +
            boxBoundaryPenaltyPoly σ (Fintype.card ι) γ (boxBound xStar) d rTilde +
            ε • thetaExpPoly σ r) :=
  another_perturbed_sos (boxBound_pos xStar) hd hγ
    fun _ hx ↦ hxStar.sub_pos_of_lt hρ (mem_truncFeasibleSet_iff.mp hx).2

/-- Counterexample showing that `1 ≤ d ∨ IsEmpty σ` cannot be omitted when `K ⊆ B` is dropped in
Theorem 12 (`newSec4.tex:272-283`): on `σ = Fin 1`, `ι = Fin 1`, `f = 1`,
`fConstr = fun _ ↦ 1`, and `xStar = 0`, we have `popMaxDegree f fConstr = 0`, `boxBound xStar = 1`,
`IsPOPMinimizer f fConstr xStar`, `IsKimKojimaWakiBound f fConstr 1 0 1`, and
`∀ x ∈ feasibleSet fConstr, 0 < eval x f - 1 / 2`, yet at `x = 0` the penalized polynomial
evaluates to at most `-5 / 2` for every `r : ℕ` (and adding `(1 : ℝ) • thetaExpPoly (Fin 1) rHat`
never yields a sum of squares). -/
theorem not_another_perturbed_sos_constant_pop :
    let f : MvPolynomial (Fin 1) ℝ := 1
    let fConstr : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
    let xStar : Fin 1 → ℝ := 0
    popMaxDegree f fConstr = 0 ∧
      boxBound xStar = 1 ∧
      IsPOPMinimizer f fConstr xStar ∧
      IsKimKojimaWakiBound f fConstr 1 0 1 ∧
      (∀ x ∈ feasibleSet fConstr, 0 < eval x f - (1 / 2)) ∧
      (∀ r : ℕ, eval (0 : Fin 1 → ℝ)
        (f - C (1 / 2) + scaledPenaltyPoly fConstr 1 r +
          boxBoundaryPenaltyPoly (Fin 1) 1 1 1 0 r) ≤ -5 / 2) ∧
      (∀ r rHat : ℕ, ¬ IsSumSq
        (f - C (1 / 2) + scaledPenaltyPoly fConstr 1 r +
          boxBoundaryPenaltyPoly (Fin 1) 1 1 1 0 r + (1 : ℝ) • thetaExpPoly (Fin 1) rHat)) := by
  intro f fConstr xStar
  have hdeg : popMaxDegree f fConstr = 0 := by
    rw [popMaxDegree_def]; simp [f, fConstr]
  have hbox : boxBound xStar = 1 := le_antisymm
    (by rw [boxBound_def, Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp [xStar]⟩)
    (one_le_boxBound xStar)
  have hmin : IsPOPMinimizer f fConstr xStar := isPOPMinimizer_iff.mpr
    ⟨mem_feasibleSet_iff.mpr fun _ ↦ by simp [fConstr],
      fun _ _ ↦ by simp [f]⟩
  have hkkw : IsKimKojimaWakiBound f fConstr 1 0 1 := by
    refine ⟨le_rfl, fun _ _ ↦ ⟨by simp [f], fun _ ↦ by simp [fConstr]⟩,
      fun _ _ ↦ ⟨by simp [f], fun _ ↦ by simp [fConstr]⟩⟩
  have hpos : ∀ x ∈ feasibleSet fConstr, 0 < eval x f - (1 / 2) := fun _ _ ↦ by
    simp only [f, map_one]; norm_num
  have heval (r : ℕ) : eval (0 : Fin 1 → ℝ)
      (f - C (1 / 2) + scaledPenaltyPoly fConstr 1 r +
        boxBoundaryPenaltyPoly (Fin 1) 1 1 1 0 r) ≤ -5 / 2 := by
    rw [map_add, map_add, map_sub, eval_C, eval_scaledPenaltyPoly, eval_boxBoundaryPenaltyPoly]
    rcases r with _ | r <;> simp only [f, fConstr, map_one, Fin.sum_univ_one, Pi.zero_apply] <;>
      norm_num
  refine ⟨hdeg, hbox, hmin, hkkw, hpos, heval, fun r rHat hsos ↦ ?_⟩
  have hnn := MvPolynomial.isSumSq_eval_nonneg hsos (0 : Fin 1 → ℝ)
  have hθ0 : eval (0 : Fin 1 → ℝ) (thetaExpPoly (Fin 1) rHat) = 1 := by
    rw [eval_thetaExpPoly, Fin.sum_univ_one, Finset.sum_range_succ']
    simp
  rw [map_add, one_smul, hθ0] at hnn
  linarith [heval r]

end ExponentialPerturbedSOS

/-! ### 5. Exponential-perturbed sparse SOS relaxation and two-sided bounds -/

section ExpPerturbedSparseSOS

/-- Feasible set of the exponential-perturbed sparse SOS relaxation Eq. (25)
(`newSec4.tex:286-295`): `f - C η + ε • thetaExpPoly σ r - ∑ j, fConstr j * σm j - ∑ i, (C (b^2) - X
i^2) * μ i = σ₀` with `σ₀ ∈ Σ_r`, `σm j ∈ Σ(rTilde • augSupport (fConstr j))`, and `μ i ∈ Σ({d *
(rTilde + 1) • e_i})`. -/
@[expose]
def expPerturbedSparseSOSFeasibleSet {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (b ε : ℝ) (d rTilde r : ℕ) : Set ℝ :=
  {η | ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ) (μ : σ → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS r σ₀ ∧
    (∀ j, IsSupportedSOS (rTilde • augSupport (fConstr j)) (σm j)) ∧
    (∀ i, IsSupportedSOS {Finsupp.single i (d * (rTilde + 1))} (μ i)) ∧
    f - C η + ε • thetaExpPoly σ r - ∑ j, fConstr j * σm j -
      ∑ i, (C (b ^ 2) - X i ^ 2) * μ i = σ₀}

/-- Definitional formula for `expPerturbedSparseSOSFeasibleSet`. -/
theorem expPerturbedSparseSOSFeasibleSet_def {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (b ε : ℝ) (d rTilde r : ℕ) :
    expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r =
      {η | ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ) (μ : σ → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧
        (∀ j, IsSupportedSOS (rTilde • augSupport (fConstr j)) (σm j)) ∧
        (∀ i, IsSupportedSOS {Finsupp.single i (d * (rTilde + 1))} (μ i)) ∧
        f - C η + ε • thetaExpPoly σ r - ∑ j, fConstr j * σm j -
          ∑ i, (C (b ^ 2) - X i ^ 2) * μ i = σ₀} := rfl

/-- Membership characterization for `expPerturbedSparseSOSFeasibleSet`. -/
@[simp, grind =] theorem mem_expPerturbedSparseSOSFeasibleSet_iff
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {b ε : ℝ} {d rTilde r : ℕ} {η : ℝ} :
    η ∈ expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (σm : ι → MvPolynomial σ ℝ) (μ : σ → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS r σ₀ ∧
        (∀ j, IsSupportedSOS (rTilde • augSupport (fConstr j)) (σm j)) ∧
        (∀ i, IsSupportedSOS {Finsupp.single i (d * (rTilde + 1))} (μ i)) ∧
        f - C η + ε • thetaExpPoly σ r - ∑ j, fConstr j * σm j -
          ∑ i, (C (b ^ 2) - X i ^ 2) * μ i = σ₀ := Iff.rfl

/-- Optimal value `sSup (expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r)` of the
exponential-perturbed sparse SOS relaxation Eq. (25) (`newSec4.tex:286-295`). -/
@[expose]
noncomputable def expPerturbedSparseSOSOptVal
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (b ε : ℝ) (d rTilde r : ℕ) : ℝ :=
  sSup (expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r)

/-- Definitional formula for `expPerturbedSparseSOSOptVal`. -/
theorem expPerturbedSparseSOSOptVal_def
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ)
    (b ε : ℝ) (d rTilde r : ℕ) :
    expPerturbedSparseSOSOptVal f fConstr b ε d rTilde r =
      sSup (expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r) := rfl

/-- Weak-duality upper bound on `expPerturbedSparseSOSFeasibleSet`: at every point
`x ∈ truncFeasibleSet fConstr b`, any feasible `η` satisfies
`η ≤ eval x f + ε * eval x (thetaExpPoly σ r)`. -/
theorem le_eval_add_smul_thetaExpPoly_of_mem_expPerturbedSparseSOSFeasibleSet
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {b ε : ℝ} {d rTilde r : ℕ}
    {η : ℝ} (hη : η ∈ expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r)
    {x : σ → ℝ} (hx : x ∈ truncFeasibleSet fConstr b) :
    η ≤ eval x f + ε * eval x (thetaExpPoly σ r) := by
  obtain ⟨σ₀, σm, μ, hσ₀, hσm, hμ, heq⟩ := hη
  obtain ⟨hxBox, hxFeas⟩ := mem_truncFeasibleSet_iff.mp hx
  have hev := congrArg (eval x) heq
  rw [smul_eq_C_mul] at hev
  simp only [map_sub, map_add, eval_C, map_mul, map_sum, map_pow, eval_X] at hev
  have h0 : 0 ≤ eval x σ₀ := hσ₀.eval_nonneg x
  have hsum_m : 0 ≤ ∑ j : ι, eval x (fConstr j) * eval x (σm j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hxFeas j) ((hσm j).eval_nonneg x)
  have hsum_box : 0 ≤ ∑ i : σ, (b ^ 2 - x i ^ 2) * eval x (μ i) :=
    Finset.sum_nonneg fun i _ ↦ by
      have habs : |x i| ≤ b := mem_boxSet_iff_abs_le.mp hxBox i
      have hb_nn : 0 ≤ b := (abs_nonneg _).trans habs
      have hsq : x i ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x i)]
      exact mul_nonneg (sub_nonneg.mpr hsq) ((hμ i).eval_nonneg x)
  linarith

/-- Whenever `truncFeasibleSet fConstr b` is nonempty, `expPerturbedSparseSOSFeasibleSet` is
bounded above. -/
theorem bddAbove_expPerturbedSparseSOSFeasibleSet_of_nonempty
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ}
    (hne : (truncFeasibleSet fConstr b).Nonempty) (ε : ℝ) (d rTilde r : ℕ) :
    BddAbove (expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r) :=
  let ⟨x₀, hx₀⟩ := hne
  ⟨eval x₀ f + ε * eval x₀ (thetaExpPoly σ r),
    fun _ hη ↦ le_eval_add_smul_thetaExpPoly_of_mem_expPerturbedSparseSOSFeasibleSet hη hx₀⟩

private lemma isSupportedSOS_single_box_mult {σ : Type*} (m : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (b : ℝ) (d rTilde : ℕ) (i : σ) :
    IsSupportedSOS {Finsupp.single i (d * (rTilde + 1))}
      (C (((m + 2 : ℝ) * γ) / b ^ 2) *
        (C b⁻¹ * (X i : MvPolynomial σ ℝ)) ^ (2 * d * (rTilde + 1))) := by
  let k : ℕ := d * (rTilde + 1)
  have hrew : C (((m + 2 : ℝ) * γ) / b ^ 2) *
      (C b⁻¹ * (X i : MvPolynomial σ ℝ)) ^ (2 * d * (rTilde + 1)) =
    (((m + 2 : ℝ) * γ) / b ^ 2) • (monomial (Finsupp.single i k) (b⁻¹ ^ k)) ^ 2 := by
    rw [smul_eq_C_mul, show 2 * d * (rTilde + 1) = k * 2 by dsimp [k]; ring, pow_mul]
    congr 1
    rw [mul_pow, ← map_pow, X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hrew]
  exact (isSupportedSOS_sq MvPolynomial.support_monomial_subset).smul (by positivity)

/-- **Exponential-Perturbed Sparse SOS Two-Sided Approximation Theorem** (Theorem 13,
`newSec4.tex:310-314`, unlabeled in source): without any compactness or Archimedean assumption on
`feasibleSet fConstr`, if `xStar` is a global POP minimizer of `f` on `feasibleSet fConstr`, then
for every `ε > 0` there exist `rTilde, r : ℕ` (with exact degree `d = popMaxDegree f fConstr`)
such that
`popOptVal f fConstr - ε ≤
  expPerturbedSparseSOSOptVal f fConstr (boxBound xStar) ε (popMaxDegree f fConstr) rTilde r` and
`expPerturbedSparseSOSOptVal f fConstr (boxBound xStar) ε (popMaxDegree f fConstr) rTilde r ≤
  popOptVal f fConstr + ε * (Fintype.card σ : ℝ) * Real.exp (boxBound xStar ^ 2)`. -/
theorem exists_expPerturbedSparseSOSOptVal_bounds
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {ε : ℝ} (hε : 0 < ε) :
    ∃ rTilde r : ℕ,
      popOptVal f fConstr - ε ≤
        expPerturbedSparseSOSOptVal f fConstr (boxBound xStar) ε
          (popMaxDegree f fConstr) rTilde r ∧
      expPerturbedSparseSOSOptVal f fConstr (boxBound xStar) ε
        (popMaxDegree f fConstr) rTilde r ≤
        popOptVal f fConstr + ε * (Fintype.card σ : ℝ) * Real.exp (boxBound xStar ^ 2) := by
  let fStar : ℝ := popOptVal f fConstr
  let b : ℝ := boxBound xStar
  let d : ℕ := popMaxDegree f fConstr
  have hxTrunc : xStar ∈ truncFeasibleSet fConstr b :=
    mem_truncFeasibleSet_iff.mpr ⟨mem_boxSet_boxBound xStar, hxStar.mem_feasibleSet⟩
  suffices hfeas_ex : ∃ rTilde r : ℕ,
      fStar - ε ∈ expPerturbedSparseSOSFeasibleSet f fConstr b ε d rTilde r by
    obtain ⟨rTilde, r, hfeas⟩ := hfeas_ex
    refine ⟨rTilde, r, ?_, ?_⟩
    · rw [expPerturbedSparseSOSOptVal_def]
      exact le_csSup
        (bddAbove_expPerturbedSparseSOSFeasibleSet_of_nonempty f ⟨xStar, hxTrunc⟩ ε d rTilde r)
        hfeas
    · rw [expPerturbedSparseSOSOptVal_def]
      refine csSup_le ⟨fStar - ε, hfeas⟩ fun η hη ↦ ?_
      have hev := le_eval_add_smul_thetaExpPoly_of_mem_expPerturbedSparseSOSFeasibleSet hη hxTrunc
      have hθ := eval_thetaExpPoly_le_card_mul_exp r
        (mem_boxSet_iff.mp (mem_boxSet_boxBound xStar))
      rw [← hxStar.popOptVal_eq] at hev
      dsimp [fStar, b] at *; nlinarith
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hf0 : f.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((totalDegree_obj_le_popMaxDegree f fConstr).trans_eq hd0)
    have hf_eq : f = C fStar := by
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf0
      have hev : eval xStar f = f.coeff 0 := by conv_lhs => rw [hc]; rw [eval_C]
      rw [hc, ← hev, ← hxStar.popOptVal_eq]
    refine ⟨1, 1, mem_expPerturbedSparseSOSFeasibleSet_iff.mpr
      ⟨C ε + ε • thetaExpPoly σ 1, 0, 0,
        (isBoundedDegreeSOS_C 1 hε.le).add ((isBoundedDegreeSOS_thetaExpPoly σ 1).smul hε.le),
        fun _ ↦ isSupportedSOS_zero _, fun _ ↦ isSupportedSOS_zero _, ?_⟩⟩
    rw [hf_eq, ← map_sub, show fStar - (fStar - ε) = ε by ring]
    simp
  · obtain ⟨γ, hγ⟩ := exists_isKimKojimaWakiBound f fConstr (boxBound_pos xStar) le_rfl
    have hγ_nn : 0 ≤ γ := zero_le_one.trans hγ.1
    obtain ⟨rTilde, _, _, hrHat_ex⟩ := another_perturbed_sos_of_isPOPMinimizer hxStar
      (Or.inl hd_pos) hγ (by dsimp [fStar]; linarith : fStar - ε < popOptVal f fConstr)
    obtain ⟨rHat, _, hsos⟩ := hrHat_ex ε hε
    let r : ℕ := max rHat (d * (rTilde + 1) + 1)
    have hr_hat : rHat ≤ r := le_max_left _ _
    have hr_deg : d * (rTilde + 1) + 1 ≤ r := le_max_right _ _
    let σ₀ : MvPolynomial σ ℝ :=
      f - C (fStar - ε) + scaledPenaltyPoly fConstr γ rTilde +
        boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d rTilde + ε • thetaExpPoly σ r
    let σm : ι → MvPolynomial σ ℝ := fun j ↦ (1 - C γ⁻¹ * fConstr j) ^ (2 * rTilde)
    let μ : σ → MvPolynomial σ ℝ := fun i ↦
      C ((((Fintype.card ι : ℝ) + 2) * γ) / b ^ 2) * (C b⁻¹ * X i) ^ (2 * d * (rTilde + 1))
    have hσ₀_deg : σ₀.totalDegree ≤ 2 * r := by
      have hf_deg : (f - C (fStar - ε)).totalDegree ≤ 2 * r :=
        (totalDegree_sub_le _ _).trans <| max_le
          ((totalDegree_obj_le_popMaxDegree f fConstr).trans
            (calc d ≤ d * (rTilde + 1) := Nat.le_mul_of_pos_right d (by omega)
              _ ≤ 2 * r := by omega))
          (by rw [totalDegree_C]; exact Nat.zero_le _)
      have hsc_deg : (scaledPenaltyPoly fConstr γ rTilde).totalDegree ≤ 2 * r :=
        (totalDegree_scaledPenaltyPoly_le fConstr γ rTilde
          (totalDegree_constr_le_popMaxDegree f fConstr)).trans
          (calc (2 * rTilde + 1) * d = 2 * d * rTilde + d := by ring
            _ ≤ 2 * d * rTilde + 2 * d := Nat.add_le_add_left (by omega) _
            _ = 2 * (d * (rTilde + 1)) := by ring
            _ ≤ 2 * r := by omega)
      have hbd_deg :
          (boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d rTilde).totalDegree ≤ 2 * r :=
        (totalDegree_boxBoundaryPenaltyPoly_le σ (Fintype.card ι) γ b d rTilde).trans
          (by rw [mul_assoc 2 d (rTilde + 1)]; omega)
      have hθ_deg : (ε • thetaExpPoly σ r).totalDegree ≤ 2 * r :=
        (totalDegree_smul_le _ _).trans (totalDegree_thetaExpPoly_le σ r)
      exact (totalDegree_add _ _).trans <| max_le
        ((totalDegree_add _ _).trans <| max_le
          ((totalDegree_add _ _).trans <| max_le hf_deg hsc_deg) hbd_deg) hθ_deg
    refine ⟨rTilde, r, mem_expPerturbedSparseSOSFeasibleSet_iff.mpr
      ⟨σ₀, σm, μ, isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (hsos r hr_hat) hσ₀_deg,
        fun j ↦ isSupportedSOS_one_sub_C_mul_pow (fConstr j) γ⁻¹ rTilde,
        fun i ↦ isSupportedSOS_single_box_mult (Fintype.card ι) hγ_nn b d rTilde i, ?_⟩⟩
    have hsc_eq : - ∑ j : ι, fConstr j * σm j = scaledPenaltyPoly fConstr γ rTilde := by
      rw [scaledPenaltyPoly_def]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm (fConstr j) (σm j)
    have hbd_eq : - ∑ i : σ, (C (b ^ 2) - X i ^ 2) * μ i =
        boxBoundaryPenaltyPoly σ (Fintype.card ι) γ b d rTilde := by
      rw [boxBoundaryPenaltyPoly_def, neg_mul, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; ring
    dsimp [σ₀]
    rw [sub_eq_add_neg _ (∑ i : σ, _), hbd_eq, sub_eq_add_neg _ (∑ j : ι, _), hsc_eq]
    abel

/-- Arbitrary-precision approximation of `popOptVal f fConstr` by `expPerturbedSparseSOSOptVal`
without compactness or Archimedean hypotheses (Theorem 13, `newSec4.tex:310-314`, unlabeled in
source): for every tolerance `δ > 0`, there exist `ε > 0` and `rTilde, r : ℕ` such that
`|expPerturbedSparseSOSOptVal f fConstr (boxBound xStar) ε (popMaxDegree f fConstr) rTilde r -
  popOptVal f fConstr| ≤ δ`. -/
theorem exists_expPerturbedSparseSOSOptVal_approx
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ rTilde r : ℕ,
      |expPerturbedSparseSOSOptVal f fConstr (boxBound xStar) ε
        (popMaxDegree f fConstr) rTilde r - popOptVal f fConstr| ≤ δ := by
  let denom : ℝ := max 1 ((Fintype.card σ : ℝ) * Real.exp (boxBound xStar ^ 2))
  have hdenom_ge : 1 ≤ denom := le_max_left _ _
  have hdenom_pos : 0 < denom := zero_lt_one.trans_le hdenom_ge
  let ε : ℝ := δ / denom
  have hε_pos : 0 < ε := div_pos hδ hdenom_pos
  obtain ⟨rTilde, r, hlo, hhi⟩ := exists_expPerturbedSparseSOSOptVal_bounds hxStar hε_pos
  have hε_le : ε ≤ δ := div_le_self hδ.le hdenom_ge
  have herr_le : ε * (Fintype.card σ : ℝ) * Real.exp (boxBound xStar ^ 2) ≤ δ :=
    calc ε * (Fintype.card σ : ℝ) * Real.exp (boxBound xStar ^ 2)
        = ε * ((Fintype.card σ : ℝ) * Real.exp (boxBound xStar ^ 2)) := mul_assoc _ _ _
      _ ≤ ε * denom := mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le
      _ = δ := div_mul_cancel₀ δ hdenom_pos.ne'
  exact ⟨ε, hε_pos, rTilde, r, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Concrete non-compact POP verification on `f = X 0 ^ 2` subject to `fConstr 0 = X 0`
(`feasibleSet fConstr = [0, ∞) ⊄ [-1, 1]`): `xStar = 0` is a global minimizer with
`popOptVal = 0`, `boxBound xStar = 1`, and `popMaxDegree = 2`, and for every `ε > 0` there exist
`rTilde, r : ℕ` with
`-ε ≤ expPerturbedSparseSOSOptVal f fConstr 1 ε 2 rTilde r ≤ ε * exp 1`. -/
theorem exists_expPerturbedSparseSOSOptVal_bounds_quadratic_ray :
    let f : MvPolynomial (Fin 1) ℝ := X 0 ^ 2
    let fConstr : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0]
    let xStar : Fin 1 → ℝ := 0
    IsPOPMinimizer f fConstr xStar ∧
      ¬ (feasibleSet fConstr ⊆ boxSet (Fin 1) (boxBound xStar)) ∧
      popOptVal f fConstr = 0 ∧
      popMaxDegree f fConstr = 2 ∧
      ∀ ε : ℝ, 0 < ε → ∃ rTilde r : ℕ,
        -ε ≤ expPerturbedSparseSOSOptVal f fConstr 1 ε 2 rTilde r ∧
          expPerturbedSparseSOSOptVal f fConstr 1 ε 2 rTilde r ≤ ε * Real.exp 1 := by
  intro f fConstr xStar
  have hmin : IsPOPMinimizer f fConstr xStar := isPOPMinimizer_iff.mpr
    ⟨mem_feasibleSet_iff.mpr fun j ↦ by fin_cases j; simp [fConstr, xStar],
      fun _ _ ↦ by simp [f, xStar, sq_nonneg]⟩
  have hbox : boxBound xStar = 1 := le_antisymm
    (by rw [boxBound_def, Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp [xStar]⟩)
    (one_le_boxBound xStar)
  have hnotsub : ¬ (feasibleSet fConstr ⊆ boxSet (Fin 1) (boxBound xStar)) := fun hsub ↦ by
    have hfeas2 : (![2] : Fin 1 → ℝ) ∈ feasibleSet fConstr :=
      mem_feasibleSet_iff.mpr fun j ↦ by fin_cases j; simp [fConstr]
    have hbox2 := mem_boxSet_iff_abs_le.mp (hsub hfeas2) 0
    rw [hbox] at hbox2
    norm_num at hbox2
  have hopt : popOptVal f fConstr = 0 := by
    rw [hmin.popOptVal_eq]; simp [f, xStar]
  have hdeg : popMaxDegree f fConstr = 2 := by
    rw [popMaxDegree_def]
    have hf2 : f.totalDegree = 2 := totalDegree_X_pow 0 2
    have hc1 : ∀ j : Fin 1, (fConstr j).totalDegree = 1 := fun j ↦ by
      fin_cases j; simp [fConstr]
    exact le_antisymm
      ((Finset.fold_max_le 2).mpr ⟨hf2.le, fun j _ ↦ (hc1 j).le.trans (by omega)⟩)
      (hf2 ▸ totalDegree_obj_le_popMaxDegree f fConstr)
  refine ⟨hmin, hnotsub, hopt, hdeg, fun ε hε ↦ ?_⟩
  obtain ⟨rTilde, r, hlo, hhi⟩ := exists_expPerturbedSparseSOSOptVal_bounds hmin hε
  rw [hbox, hopt, hdeg] at hlo hhi
  refine ⟨rTilde, r, by linarith, ?_⟩
  simpa using hhi

end ExpPerturbedSparseSOS

end Papers.arxiv_1304_0065
