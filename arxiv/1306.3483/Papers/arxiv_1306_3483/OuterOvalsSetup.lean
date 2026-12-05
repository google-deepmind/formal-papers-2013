module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_1306_3483.CurveTopology
public import Papers.arxiv_1306_3483.PolynomialRoots
public import Papers.arxiv_1306_3483.SurfaceContact

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Outer-Oval Line Arrangements, Inflexion Locus, Hessian Grouping, and Good Position

Foundational setup and algebraic results for Section 1 (`ovalos-exteriores.tex`) of
`arXiv:1306.3483v1`, formalized under standard Lean axioms.

## Main declarations

1. **Lines in good position (Definition 1)**:
   `InGoodPosition`, `inGoodPosition_def`, `inGoodPosition_iff`.
2. **Outer-oval polynomial family (Theorem `\label{teo1}`)**:
   `outerOvalLines`, `totalDegree_outerOvalLines`, `outerOvalPoly`, `totalDegree_outerOvalPoly`,
   `outerOvalFn`, `outerOvalFn_apply`, `contDiff_outerOvalFn`, `outerOvalQ`,
   `outerOvalRoots`, `outerOvalQ_eq_prod_outerOvalRoots`, `strictMono_outerOvalRoots`,
   `outerOvalRoots_ne_zero`.
3. **Line restrictions and inflexion curve (Remark `\label{lem2}` & Lemma `\label{lem1}`)**:
   `outerOval_line_inflexion_nondegenerate`, `inflexionCurve_outerOvalFn`,
   `outerOvals_zero_zero_inflexionCurve_eq_univ`.
4. **Hessian polynomial grouping (Remark `\label{agrupa-hess}`)**:
   `outerOvalAlpha`, `outerOvalBeta`, `outerOvalBeta_neg`, `hessianFunc_outerOvalFn`,
   `hessianFunc_outerOvalFn_shifted`, `outerOvalAlpha_eval_expanded`,
   `outerOvalBeta_eval_expanded`.
5. **Good-position algebraic characterization & printed-formula comparison**:
   `inGoodPosition_outerOvalLines_iff`, `inGoodPosition_outerOvalLines_iff_aPts_bPts`,
   `outerOval_printedBeta`, `erratum_remark6_printedBeta_counterexample`.

## Source correspondence

- Definition 1 (`ovalos-exteriores.tex:5-10`): `InGoodPosition`.
- Theorem `\label{teo1}` setup (`ovalos-exteriores.tex:12-25`): `outerOvalLines`, `outerOvalPoly`,
  `outerOvalFn`, `outerOvalQ`, `outerOvalRoots`.
- Remark `\label{lem2}` (`ovalos-exteriores.tex:30-33`): `outerOval_line_inflexion_nondegenerate`.
- Lemma `\label{lem1}` (`ovalos-exteriores.tex:35-49`): `inflexionCurve_outerOvalFn`.
- Remark `\label{agrupa-hess}` (`ovalos-exteriores.tex:129-149`): `outerOvalAlpha`, `outerOvalBeta`,
  `hessianFunc_outerOvalFn`, `hessianFunc_outerOvalFn_shifted`, `outerOvalAlpha_eval_expanded`,
  `outerOvalBeta_eval_expanded`.

## Formalization Notes

- Remark `\label{agrupa-hess}` (`ovalos-exteriores.tex:141-145`): the printed expression for
  $\beta(x)$ includes an extra factor $(y - \frac{(a+b)x}{2})^2$ and omits the square on the
  subtracted first-derivative sum. `erratum_remark6_printedBeta_counterexample` shows that this
  printed expression differs from the true coefficient in `hessianFunc` on a good-position
  arrangement, while `outerOvalBeta` and `hessianFunc_outerOvalFn` give the exact grouping.
- Positive-index convention (`1 ≤ m + n`): `outerOvals_zero_zero_inflexionCurve_eq_univ` confirms
  that when `m = 0`, `n = 0`, and `a ≠ b`, the ruled quadric `outerOvalFn a b ![] ![]` satisfies
  `inflexionCurve f = Set.univ ≠ {p | f p = 0}`, explaining why Lemma `\label{lem1}` requires
  `1 ≤ m + n`.
-/

public section

namespace Papers.arxiv_1306_3483

open Filter Polynomial Set WithLp
open scoped ContDiff Matrix Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Lines in good position -/

/-- A finite family of planar polynomials `L : ι → MvPolynomial (Fin 2) ℝ` is in **good position**
when every polynomial has total degree `1` and for each index `i`, the zero locus `L i = 0`
contains no critical point of the cofactor product `∏ j ≠ i, L j`. -/
def InGoodPosition {ι : Type*} [Fintype ι] (L : ι → MvPolynomial (Fin 2) ℝ) : Prop :=
  let _ := Classical.decEq ι
  (∀ i : ι, (L i).totalDegree = 1) ∧
    ∀ (i : ι) (p : ℝ²), MvPolynomial.eval (fun k : Fin 2 ↦ p k) (L i) = 0 →
      fderiv ℝ (fun q : ℝ² ↦
        ∏ j ∈ Finset.univ.erase i, MvPolynomial.eval (fun k : Fin 2 ↦ q k) (L j)) p ≠ 0

/-- Definitional unfolding of `InGoodPosition`. -/
theorem inGoodPosition_def {ι : Type*} [Fintype ι] (L : ι → MvPolynomial (Fin 2) ℝ) :
    InGoodPosition L ↔
      let _ := Classical.decEq ι
      (∀ i : ι, (L i).totalDegree = 1) ∧
        ∀ (i : ι) (p : ℝ²), MvPolynomial.eval (fun k : Fin 2 ↦ p k) (L i) = 0 →
          fderiv ℝ (fun q : ℝ² ↦
            ∏ j ∈ Finset.univ.erase i,
              MvPolynomial.eval (fun k : Fin 2 ↦ q k) (L j)) p ≠ 0 := by rfl

/-- Characterization of `InGoodPosition`. -/
@[simp, grind =] theorem inGoodPosition_iff {ι : Type*} [Fintype ι]
    (L : ι → MvPolynomial (Fin 2) ℝ) :
    InGoodPosition L ↔
      let _ := Classical.decEq ι
      (∀ i : ι, (L i).totalDegree = 1) ∧
        ∀ (i : ι) (p : ℝ²), MvPolynomial.eval (fun k : Fin 2 ↦ p k) (L i) = 0 →
          fderiv ℝ (fun q : ℝ² ↦
            ∏ j ∈ Finset.univ.erase i,
              MvPolynomial.eval (fun k : Fin 2 ↦ q k) (L j)) p ≠ 0 := by rfl

/-! ### 2. Outer-oval polynomial family -/

/-- The family of `(m + 1) + (n + 1)` degree-one bivariate polynomials defining the outer-oval
arrangement: `y - a x`, `x - a_i`, `y - b x`, and `x - b_j`. -/
def outerOvalLines (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    Fin (m + 1) ⊕ Fin (n + 1) → MvPolynomial (Fin 2) ℝ
  | Sum.inl k =>
      Fin.cases (MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0)
        (fun i ↦ MvPolynomial.X 0 - MvPolynomial.C (aPts i)) k
  | Sum.inr k =>
      Fin.cases (MvPolynomial.X 1 - MvPolynomial.C b * MvPolynomial.X 0)
        (fun j ↦ MvPolynomial.X 0 - MvPolynomial.C (bPts j)) k

/-- Definitional unfolding of `outerOvalLines`. -/
theorem outerOvalLines_def (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalLines a b aPts bPts = fun x ↦
      match x with
      | Sum.inl k =>
          Fin.cases (MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0)
            (fun i ↦ MvPolynomial.X 0 - MvPolynomial.C (aPts i)) k
      | Sum.inr k =>
          Fin.cases (MvPolynomial.X 1 - MvPolynomial.C b * MvPolynomial.X 0)
            (fun j ↦ MvPolynomial.X 0 - MvPolynomial.C (bPts j)) k := by
  funext x; cases x <;> rfl

/-- Value of `outerOvalLines` at `Sum.inl 0` (the slanted line `y - a x`). -/
@[simp, grind =] theorem outerOvalLines_inl_zero (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalLines a b aPts bPts (Sum.inl 0) =
      MvPolynomial.X 1 - MvPolynomial.C a * MvPolynomial.X 0 := by rfl

/-- Value of `outerOvalLines` at `Sum.inl i.succ` (the vertical line `x - a_i`). -/
@[simp, grind =] theorem outerOvalLines_inl_succ (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (i : Fin m) :
    outerOvalLines a b aPts bPts (Sum.inl i.succ) =
      MvPolynomial.X 0 - MvPolynomial.C (aPts i) := by rfl

/-- Value of `outerOvalLines` at `Sum.inr 0` (the slanted line `y - b x`). -/
@[simp, grind =] theorem outerOvalLines_inr_zero (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalLines a b aPts bPts (Sum.inr 0) =
      MvPolynomial.X 1 - MvPolynomial.C b * MvPolynomial.X 0 := by rfl

/-- Value of `outerOvalLines` at `Sum.inr j.succ` (the vertical line `x - b_j`). -/
@[simp, grind =] theorem outerOvalLines_inr_succ (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (j : Fin n) :
    outerOvalLines a b aPts bPts (Sum.inr j.succ) =
      MvPolynomial.X 0 - MvPolynomial.C (bPts j) := by rfl

private lemma totalDegree_X_one_sub_C_mul_X_zero (c : ℝ) :
    (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c * MvPolynomial.X 0).totalDegree = 1 := by
  apply le_antisymm
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  · have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have hmem : Finsupp.single (1 : Fin 2) 1 ∈
        (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c * MvPolynomial.X 0).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp [hne]
    simpa using MvPolynomial.le_totalDegree hmem

private lemma totalDegree_X_zero_sub_C (c : ℝ) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c).totalDegree = 1 := by
  apply le_antisymm
  · exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
  · have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ by
      have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈
        (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C]
      simp [hne]
    simpa using MvPolynomial.le_totalDegree hmem

/-- Every polynomial in `outerOvalLines` has total degree `1`. -/
theorem totalDegree_outerOvalLines (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ)
    (k : Fin (m + 1) ⊕ Fin (n + 1)) :
    (outerOvalLines a b aPts bPts k).totalDegree = 1 := by
  rcases k with k | k <;> refine Fin.cases ?_ ?_ k
  · simpa using totalDegree_X_one_sub_C_mul_X_zero a
  · intro i; simpa using totalDegree_X_zero_sub_C (aPts i)
  · simpa using totalDegree_X_one_sub_C_mul_X_zero b
  · intro j; simpa using totalDegree_X_zero_sub_C (bPts j)

/-- The bivariate product polynomial `f(x, y) = ∏ l_i ∏ g_j` of the outer-oval arrangement. -/
def outerOvalPoly (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∏ k, outerOvalLines a b aPts bPts k

/-- Definitional unfolding of `outerOvalPoly`. -/
theorem outerOvalPoly_def (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalPoly a b aPts bPts = ∏ k, outerOvalLines a b aPts bPts k := by rfl

private lemma totalDegree_finset_prod_of_ne_zero {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_ne : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      MvPolynomial.totalDegree_mul_of_isDomain hx_ne (Finset.prod_ne_zero_iff.mpr hs_ne),
      ih hs_ne]

/-- The bivariate polynomial `outerOvalPoly` has exact total degree `m + n + 2`. -/
theorem totalDegree_outerOvalPoly (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    (outerOvalPoly a b aPts bPts).totalDegree = m + n + 2 := by
  rw [outerOvalPoly_def, totalDegree_finset_prod_of_ne_zero]
  · simp_rw [totalDegree_outerOvalLines]; simp [Fintype.card_sum]; omega
  · intro k _ h0
    have hdeg := totalDegree_outerOvalLines a b aPts bPts k
    simp [h0] at hdeg

/-- The planar polynomial function `p ↦ f(p 0, p 1)` associated with `outerOvalPoly`. -/
def outerOvalFn (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) : ℝ :=
  MvPolynomial.eval (fun k : Fin 2 ↦ p k) (outerOvalPoly a b aPts bPts)

/-- Definitional unfolding of `outerOvalFn`. -/
theorem outerOvalFn_def (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    outerOvalFn a b aPts bPts p =
      MvPolynomial.eval (fun k : Fin 2 ↦ p k) (outerOvalPoly a b aPts bPts) := by rfl

/-- Univariate vertical-line factor `Q(x) = ∏_{i} (x - a_i) * ∏_{j} (x - b_j)`. -/
def outerOvalQ {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) : ℝ[X] :=
  (∏ i : Fin m, (X - C (aPts i))) * (∏ j : Fin n, (X - C (bPts j)))

/-- Definitional unfolding of `outerOvalQ`. -/
theorem outerOvalQ_def {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalQ aPts bPts =
      (∏ i : Fin m, (X - C (aPts i))) * (∏ j : Fin n, (X - C (bPts j))) := by rfl

/-- Evaluation formula for `outerOvalQ`. -/
theorem outerOvalQ_eval {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    (outerOvalQ aPts bPts).eval x =
      (∏ i : Fin m, (x - aPts i)) * (∏ j : Fin n, (x - bPts j)) := by
  simp [outerOvalQ_def, eval_mul, eval_prod]

/-- The univariate polynomial `outerOvalQ` is monic. -/
theorem outerOvalQ_monic {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    (outerOvalQ aPts bPts).Monic := by
  rw [outerOvalQ_def]
  exact (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).mul
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)

/-- The univariate polynomial `outerOvalQ` is nonzero. -/
theorem outerOvalQ_ne_zero {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalQ aPts bPts ≠ 0 :=
  (outerOvalQ_monic aPts bPts).ne_zero

/-- The univariate polynomial `outerOvalQ` has degree `m + n`. -/
theorem natDegree_outerOvalQ {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    (outerOvalQ aPts bPts).natDegree = m + n := by
  rw [outerOvalQ_def, (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).natDegree_mul
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _),
    natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _,
    natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _]
  simp

/-- Combined ordered list of vertical-line abscissae
`a_m, ..., a_1, b_1, ..., b_n : Fin (m + n) → ℝ`. -/
def outerOvalRoots {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) : Fin (m + n) → ℝ :=
  Fin.append (fun i : Fin m ↦ aPts i.rev) bPts

/-- Definitional unfolding of `outerOvalRoots`. -/
theorem outerOvalRoots_def {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalRoots aPts bPts = Fin.append (fun i : Fin m ↦ aPts i.rev) bPts := by rfl

/-- Left block of `outerOvalRoots`: `Fin.castAdd n i ↦ aPts i.rev`. -/
@[simp, grind =] theorem outerOvalRoots_castAdd {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (i : Fin m) :
    outerOvalRoots aPts bPts (Fin.castAdd n i) = aPts i.rev := by
  rw [outerOvalRoots_def, Fin.append_left]

/-- Right block of `outerOvalRoots`: `Fin.natAdd m j ↦ bPts j`. -/
@[simp, grind =] theorem outerOvalRoots_natAdd {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (j : Fin n) :
    outerOvalRoots aPts bPts (Fin.natAdd m j) = bPts j := by
  rw [outerOvalRoots_def, Fin.append_right]

/-- Factored evaluation formula for `outerOvalFn`. -/
@[simp] theorem outerOvalFn_apply (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    outerOvalFn a b aPts bPts p =
      (p 1 - a * p 0) * (p 1 - b * p 0) * (outerOvalQ aPts bPts).eval (p 0) := by
  rw [outerOvalFn_def, outerOvalPoly_def, map_prod, Fintype.prod_sum_type,
    Fin.prod_univ_succ, Fin.prod_univ_succ, outerOvalQ_eval]
  simp only [outerOvalLines_inl_zero, outerOvalLines_inl_succ, outerOvalLines_inr_zero,
    outerOvalLines_inr_succ, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring

private lemma contDiff_poly_eval {k : WithTop ℕ∞} (P : ℝ[X]) :
    ContDiff ℝ k (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa [eval_add] using ihp.add ihq
  | monomial n c =>
    have hfun : (fun x : ℝ ↦ (monomial n c).eval x) = fun x : ℝ ↦ c * x ^ n := by
      funext x; simp [eval_monomial]
    rw [hfun]
    exact contDiff_const.mul (contDiff_id.pow n)

/-- The planar polynomial function `outerOvalFn` is smooth of arbitrary order `k`. -/
theorem contDiff_outerOvalFn {k : WithTop ℕ∞} (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    ContDiff ℝ k (outerOvalFn a b aPts bPts) := by
  have hfun : outerOvalFn a b aPts bPts = fun p : ℝ² ↦
      (EuclideanSpace.proj (1 : Fin 2) p - a * EuclideanSpace.proj (0 : Fin 2) p) *
        (EuclideanSpace.proj (1 : Fin 2) p - b * EuclideanSpace.proj (0 : Fin 2) p) *
        (outerOvalQ aPts bPts).eval (EuclideanSpace.proj (0 : Fin 2) p) := by
    funext p; simp [outerOvalFn_apply]
  rw [hfun]
  have h0 : ContDiff ℝ k (EuclideanSpace.proj (0 : Fin 2) : ℝ² → ℝ) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ k (EuclideanSpace.proj (1 : Fin 2) : ℝ² → ℝ) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  exact ((h1.sub (contDiff_const.mul h0)).mul (h1.sub (contDiff_const.mul h0))).mul
    ((contDiff_poly_eval (outerOvalQ aPts bPts)).comp h0)

/-- Factorization of `outerOvalQ` as a single product over `outerOvalRoots`. -/
theorem outerOvalQ_eq_prod_outerOvalRoots {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalQ aPts bPts = ∏ k : Fin (m + n), (X - C (outerOvalRoots aPts bPts k)) := by
  rw [Fin.prod_univ_add]
  simp_rw [outerOvalRoots_castAdd, outerOvalRoots_natAdd]
  rw [outerOvalQ_def]
  congr 1
  symm
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin m ↦ X - C (aPts i))

/-- Under `a_m < ... < a_1 < 0 < b_1 < ... < b_n`, the combined list `outerOvalRoots` is strictly
increasing. -/
theorem strictMono_outerOvalRoots {m n : ℕ} {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    StrictMono (outerOvalRoots aPts bPts) := by
  intro k₁ k₂
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁
  · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ _ ↦ ?_) k₂
    · simp only [outerOvalRoots_castAdd]
      have hlt' : (Fin.castAdd n i₁ : ℕ) < (Fin.castAdd n i₂ : ℕ) := hlt
      simp only [Fin.val_castAdd] at hlt'
      exact ha_anti (Fin.rev_lt_rev.mpr hlt')
    · simp only [outerOvalRoots_castAdd, outerOvalRoots_natAdd]
      exact (ha_neg i₁.rev).trans (hb_pos j₂)
  · refine Fin.addCases (fun i₂ hlt ↦ ?_) (fun j₂ hlt ↦ ?_) k₂
    · exfalso
      have hlt' : (Fin.natAdd m j₁ : ℕ) < (Fin.castAdd n i₂ : ℕ) := hlt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt'
      omega
    · simp only [outerOvalRoots_natAdd]
      have hlt' : (Fin.natAdd m j₁ : ℕ) < (Fin.natAdd m j₂ : ℕ) := hlt
      simp only [Fin.val_natAdd] at hlt'
      exact hb_mono (show (j₁ : ℕ) < (j₂ : ℕ) by omega)

/-- Every abscissa in `outerOvalRoots` is nonzero when `a_i < 0 < b_j`. -/
theorem outerOvalRoots_ne_zero {m n : ℕ} {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_neg : ∀ i, aPts i < 0) (hb_pos : ∀ j, 0 < bPts j) (k : Fin (m + n)) :
    outerOvalRoots aPts bPts k ≠ 0 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [outerOvalRoots_castAdd]; exact ne_of_lt (ha_neg i.rev)
  · simp only [outerOvalRoots_natAdd]; exact ne_of_gt (hb_pos j)

/-! ### 3. Straight-line restrictions and the inflexion curve -/

private lemma card_filter_fin_cons {N : ℕ} (r : ℝ) (α : Fin N → ℝ) (x : ℝ) :
    (Finset.univ.filter (fun i : Fin (N + 1) ↦ Fin.cons (α := fun _ ↦ ℝ) r α i = x)).card =
      (if r = x then 1 else 0) + (Finset.univ.filter (fun k : Fin N ↦ α k = x)).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

private lemma card_filter_eq_le_one_of_injective {N : ℕ} {α : Fin N → ℝ}
    (hinj : Function.Injective α) (x : ℝ) :
    (Finset.univ.filter (fun k : Fin N ↦ α k = x)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  rw [Finset.mem_filter] at hi hj
  exact hinj (hi.2.trans hj.2.symm)

private lemma linear_line_factor {e d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    e + t * d = d * (t - (-e / d)) := by
  field_simp [hd]; ring

private lemma prod_vertical_reparam {N : ℕ} (c : Fin N → ℝ) {x₀ v₀ : ℝ} (hv₀ : v₀ ≠ 0) (t : ℝ) :
    ∏ k : Fin N, (x₀ + t * v₀ - c k) =
      v₀ ^ N * ∏ k : Fin N, (t - (c k - x₀) / v₀) := by
  calc ∏ k : Fin N, (x₀ + t * v₀ - c k)
      = ∏ k : Fin N, (v₀ * (t - (c k - x₀) / v₀)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          field_simp [hv₀]; ring
    _ = (∏ _ : Fin N, v₀) * ∏ k : Fin N, (t - (c k - x₀) / v₀) := Finset.prod_mul_distrib
    _ = v₀ ^ N * ∏ k : Fin N, (t - (c k - x₀) / v₀) := by simp

private lemma outerOval_line_inflexion_of_parallel_slanted {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (hc_inj : Function.Injective (outerOvalRoots aPts bPts))
    {p v : ℝ²} (hv0 : v 0 ≠ 0)
    (hpar : v 1 - a * v 0 = 0) (htrans : v 1 - b * v 0 ≠ 0)
    (hne : ∃ t : ℝ, outerOvalFn a b aPts bPts (p + t • v) ≠ 0) (t₀ : ℝ)
    (h2 : iteratedDeriv 2 (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) t₀ = 0) :
    iteratedDeriv 3 (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) t₀ ≠ 0 := by
  classical
  set c := outerOvalRoots aPts bPts
  set e_a := p 1 - a * p 0
  set e_b := p 1 - b * p 0
  set d_b := v 1 - b * v 0
  have he_a : e_a ≠ 0 := by
    obtain ⟨t, ht⟩ := hne
    intro h0
    apply ht
    rw [outerOvalFn_apply]
    have hfac : (p + t • v) 1 - a * (p + t • v) 0 = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc p 1 + t * v 1 - a * (p 0 + t * v 0)
          = e_a + t * (v 1 - a * v 0) := by dsimp [e_a]; ring
        _ = 0 := by rw [h0, hpar]; ring
    rw [hfac, zero_mul, zero_mul]
  let r_b : ℝ := -e_b / d_b
  let r_c : Fin (m + n) → ℝ := fun k ↦ (c k - p 0) / v 0
  let α : Fin (m + n + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) r_b r_c
  let lead : ℝ := e_a * d_b * v 0 ^ (m + n)
  have hlead : lead ≠ 0 := mul_ne_zero (mul_ne_zero he_a htrans) (pow_ne_zero _ hv0)
  have hfun : (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) =
      fun t : ℝ ↦ (C lead * ∏ i : Fin (m + n + 1), (X - C (α i))).eval t := by
    funext t
    rw [outerOvalFn_apply, outerOvalQ_eq_prod_outerOvalRoots, eval_mul, eval_C, eval_prod,
      eval_prod, Fin.prod_univ_succ]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_sub, eval_X, eval_C,
      α, Fin.cons_zero, Fin.cons_succ]
    have ha_fac : p 1 + t * v 1 - a * (p 0 + t * v 0) = e_a := by
      calc p 1 + t * v 1 - a * (p 0 + t * v 0)
          = e_a + t * (v 1 - a * v 0) := by dsimp [e_a]; ring
        _ = e_a := by rw [hpar]; ring
    have hb_fac : p 1 + t * v 1 - b * (p 0 + t * v 0) = d_b * (t - r_b) := by
      calc p 1 + t * v 1 - b * (p 0 + t * v 0)
          = e_b + t * d_b := by dsimp [e_b, d_b]; ring
        _ = d_b * (t - r_b) := linear_line_factor htrans t
    rw [ha_fac, hb_fac, prod_vertical_reparam c hv0 t]
    dsimp [lead, r_c]; ring
  have hrc_inj : Function.Injective r_c := fun k₁ k₂ h ↦
    hc_inj (by have := (div_left_inj₀ hv0).mp h; linarith)
  have hmult : ∀ x : ℝ, (Finset.univ.filter (fun i : Fin (m + n + 1) ↦ α i = x)).card ≤ 2 := by
    intro x
    rw [card_filter_fin_cons]
    have hle1 := card_filter_eq_le_one_of_injective hrc_inj x
    split_ifs <;> omega
  rw [hfun] at h2 ⊢
  exact iteratedDeriv_three_ne_zero_of_prod_linear_le_two (by omega) hlead hmult t₀ h2

/-- Every inflection point of the restriction of `outerOvalFn` to a straight line not contained in
the zero locus is non-degenerate: if the second derivative vanishes at `t₀`, then the third
derivative is nonzero at `t₀`. -/
theorem outerOval_line_inflexion_nondegenerate {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    {p v : ℝ²} (hv : v ≠ 0)
    (hne : ∃ t : ℝ, outerOvalFn a b aPts bPts (p + t • v) ≠ 0) (t₀ : ℝ)
    (h2 : iteratedDeriv 2 (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) t₀ = 0) :
    iteratedDeriv 3 (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) t₀ ≠ 0 := by
  classical
  have hc_inj := (strictMono_outerOvalRoots ha_anti ha_neg hb_mono hb_pos).injective
  have hc_nz := outerOvalRoots_ne_zero ha_neg hb_pos
  by_cases hv0 : v 0 = 0
  · exfalso
    have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1])
    set q0 := (outerOvalQ aPts bPts).eval (p 0)
    have hq0 : q0 ≠ 0 := by
      obtain ⟨t, ht⟩ := hne
      rw [outerOvalFn_apply, show (p + t • v) 0 = p 0 by simp [hv0]] at ht
      exact right_ne_zero_of_mul ht
    let P : ℝ[X] :=
      C (q0 * v 1 ^ 2) * X ^ 2 +
        C (q0 * v 1 * ((p 1 - a * p 0) + (p 1 - b * p 0))) * X +
        C (q0 * (p 1 - a * p 0) * (p 1 - b * p 0))
    have hfun : (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) = fun t : ℝ ↦ P.eval t := by
      funext t
      rw [outerOvalFn_apply, show (p + t • v) 0 = p 0 by simp [hv0]]
      simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, q0]
      ring
    rw [hfun, iteratedDeriv_eval_poly] at h2
    have hP2 : (Polynomial.derivative^[2] P).eval t₀ = 2 * q0 * v 1 ^ 2 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, P, derivative_add,
        derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, derivative_X,
        mul_one, add_zero, eval_mul, eval_C]
      rw [eval_pow, eval_X]
      norm_num
      ring
    rw [hP2] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hq0) (pow_ne_zero 2 hv1) h2
  · by_cases hda : v 1 - a * v 0 = 0
    · have hdb : v 1 - b * v 0 ≠ 0 := fun h0 ↦
        mul_ne_zero (sub_ne_zero.mpr hab) hv0 (by linarith)
      exact outerOval_line_inflexion_of_parallel_slanted hmn hc_inj hv0 hda hdb hne t₀ h2
    · by_cases hdb : v 1 - b * v 0 = 0
      · have hsymm : outerOvalFn a b aPts bPts = outerOvalFn b a aPts bPts := by
          funext q; simp only [outerOvalFn_apply]; ring
        rw [hsymm] at hne h2 ⊢
        exact outerOval_line_inflexion_of_parallel_slanted hmn hc_inj hv0 hdb hda hne t₀ h2
      · set c := outerOvalRoots aPts bPts
        set e_a := p 1 - a * p 0
        set e_b := p 1 - b * p 0
        set d_a := v 1 - a * v 0
        set d_b := v 1 - b * v 0
        let r_a : ℝ := -e_a / d_a
        let r_b : ℝ := -e_b / d_b
        let r_c : Fin (m + n) → ℝ := fun k ↦ (c k - p 0) / v 0
        let α : Fin (m + n + 2) → ℝ :=
          Fin.cons (α := fun _ ↦ ℝ) r_a (Fin.cons (α := fun _ ↦ ℝ) r_b r_c)
        let lead : ℝ := d_a * d_b * v 0 ^ (m + n)
        have hlead : lead ≠ 0 := mul_ne_zero (mul_ne_zero hda hdb) (pow_ne_zero _ hv0)
        have hfun : (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) =
            fun t : ℝ ↦ (C lead * ∏ i : Fin (m + n + 2), (X - C (α i))).eval t := by
          funext t
          rw [outerOvalFn_apply, outerOvalQ_eq_prod_outerOvalRoots, eval_mul, eval_C, eval_prod,
            eval_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_sub, eval_X, eval_C,
            α, Fin.cons_zero, Fin.cons_succ]
          have ha_fac : p 1 + t * v 1 - a * (p 0 + t * v 0) = d_a * (t - r_a) := by
            calc p 1 + t * v 1 - a * (p 0 + t * v 0)
                = e_a + t * d_a := by dsimp [e_a, d_a]; ring
              _ = d_a * (t - r_a) := linear_line_factor hda t
          have hb_fac : p 1 + t * v 1 - b * (p 0 + t * v 0) = d_b * (t - r_b) := by
            calc p 1 + t * v 1 - b * (p 0 + t * v 0)
                = e_b + t * d_b := by dsimp [e_b, d_b]; ring
              _ = d_b * (t - r_b) := linear_line_factor hdb t
          rw [ha_fac, hb_fac, prod_vertical_reparam c hv0 t]
          dsimp [lead, r_c]; ring
        have hrc_inj : Function.Injective r_c := fun k₁ k₂ h ↦
          hc_inj (by have := (div_left_inj₀ hv0).mp h; linarith)
        have hmult :
            ∀ x : ℝ, (Finset.univ.filter (fun i : Fin (m + n + 2) ↦ α i = x)).card ≤ 2 := by
          intro x
          rw [card_filter_fin_cons, card_filter_fin_cons]
          have hle1 := card_filter_eq_le_one_of_injective hrc_inj x
          by_cases hxa : r_a = x
          · by_cases hxb : r_b = x
            · have hcard0 : (Finset.univ.filter (fun k : Fin (m + n) ↦ r_c k = x)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro k _ hxk
                have hq0 : p 0 + x * v 0 = c k := by
                  have := (div_eq_iff hv0).mp hxk; linarith
                have hqa : p 1 + x * v 1 - a * (p 0 + x * v 0) = 0 := by
                  have := (div_eq_iff hda).mp hxa; dsimp [d_a, e_a] at this; linarith
                have hqb : p 1 + x * v 1 - b * (p 0 + x * v 0) = 0 := by
                  have := (div_eq_iff hdb).mp hxb; dsimp [d_b, e_b] at this; linarith
                exact mul_ne_zero (sub_ne_zero.mpr hab) (hc_nz k) (by rw [← hq0]; linarith)
              simp [hxa, hxb, hcard0]
            · simp [hxa, hxb]; omega
          · by_cases hxb : r_b = x <;> simp [hxa, hxb] <;> omega
        rw [hfun] at h2 ⊢
        exact iteratedDeriv_three_ne_zero_of_prod_linear_le_two (by omega) hlead hmult t₀ h2

/-- The inflexion curve of the graph of `outerOvalFn` coincides with its zero locus `{f = 0}`. -/
theorem inflexionCurve_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    inflexionCurve (outerOvalFn a b aPts bPts) = {p | outerOvalFn a b aPts bPts p = 0} := by
  refine Set.ext fun p ↦ ?_
  rw [mem_inflexionCurve_iff_exists_vec (contDiff_outerOvalFn a b aPts bPts).contDiffAt]
  change _ ↔ outerOvalFn a b aPts bPts p = 0
  constructor
  · rintro ⟨v, hv, hd2, hd3⟩
    by_contra hp_ne
    exact outerOval_line_inflexion_nondegenerate hmn hab ha_anti ha_neg hb_mono hb_pos hv
      ⟨0, by simpa using hp_ne⟩ 0 hd2 hd3
  · intro hp0
    have hof : ∀ v : ℝ², v ≠ 0 →
        (∀ t : ℝ, outerOvalFn a b aPts bPts (p + t • v) = 0) →
        ∃ w : ℝ², w ≠ 0 ∧ iteratedDeriv 2 (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • w)) 0 = 0
          ∧ iteratedDeriv 3 (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • w)) 0 = 0 := by
      intro v hv hzero
      have hfn : (fun t : ℝ ↦ outerOvalFn a b aPts bPts (p + t • v)) = fun _ ↦ 0 := funext hzero
      exact ⟨v, hv, by rw [hfn, iteratedDeriv_const]; norm_num,
        by rw [hfn, iteratedDeriv_const]; norm_num⟩
    rw [outerOvalFn_apply] at hp0
    rcases mul_eq_zero.mp hp0 with hlines | hQ
    · rcases mul_eq_zero.mp hlines with ha0 | hb0
      · refine hof (toLp 2 ![1, a])
          (fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
            (by simpa using congr_arg (fun q : ℝ² ↦ q 0) h)) fun t ↦ ?_
        rw [outerOvalFn_apply]
        have : (p + t • toLp 2 ![1, a]) 1 - a * (p + t • toLp 2 ![1, a]) 0 = 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linarith
        rw [this, zero_mul, zero_mul]
      · refine hof (toLp 2 ![1, b])
          (fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
            (by simpa using congr_arg (fun q : ℝ² ↦ q 0) h)) fun t ↦ ?_
        rw [outerOvalFn_apply]
        have : (p + t • toLp 2 ![1, b]) 1 - b * (p + t • toLp 2 ![1, b]) 0 = 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          linarith
        rw [this, mul_zero, zero_mul]
    · refine hof (toLp 2 ![0, 1])
        (fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
          (by simpa using congr_arg (fun q : ℝ² ↦ q 1) h)) fun t ↦ ?_
      rw [outerOvalFn_apply]
      have h0 : (p + t • (toLp 2 ![0, 1] : ℝ²)) 0 = p 0 := by simp
      rw [h0, hQ, mul_zero]

/-- For `m = 0`, `n = 0`, and `a ≠ b`, the ruled quadric
`f = outerOvalFn a b (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ)` satisfies `inflexionCurve f = Set.univ`
and `inflexionCurve f ≠ {p | f p = 0}`: every point lies on a ruling line `p + t • ![1, a]`
along which `f` is affine, so derivatives of order `≥ 2` vanish, justifying `1 ≤ m + n`. -/
theorem outerOvals_zero_zero_inflexionCurve_eq_univ {a b : ℝ} (hab : a ≠ b) :
    let f := outerOvalFn a b (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ)
    inflexionCurve f = Set.univ ∧ inflexionCurve f ≠ {p | f p = 0} := by
  intro f
  have hQ00 : outerOvalQ (![] : Fin 0 → ℝ) (![] : Fin 0 → ℝ) = 1 := by
    simp [outerOvalQ_def]
  have huniv : inflexionCurve f = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
    rw [mem_inflexionCurve_iff_exists_vec (contDiff_outerOvalFn a b _ _).contDiffAt]
    let v : ℝ² := toLp 2 ![1, a]
    have hv : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [v] using congr_arg (fun q : ℝ² ↦ q 0) h)
    let P : ℝ[X] :=
      C ((p 1 - a * p 0) * (a - b)) * X + C ((p 1 - a * p 0) * (p 1 - b * p 0))
    have hline : (fun t : ℝ ↦ f (p + t • v)) = fun t : ℝ ↦ P.eval t := by
      funext t
      simp only [f, P, outerOvalFn_apply, hQ00, eval_one, mul_one, eval_add, eval_mul, eval_C,
        eval_X, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hP2 : P.derivative.derivative = 0 := by simp [P]
    refine ⟨v, hv, ?_, ?_⟩
    · rw [hline, iteratedDeriv_eval_poly]; simp [hP2]
    · rw [hline, iteratedDeriv_eval_poly]; simp [hP2]
  refine ⟨huniv, fun hEq ↦ ?_⟩
  let p₀ : ℝ² := toLp 2 ![1, (a + b) / 2]
  have hmem : p₀ ∈ ({p | f p = 0} : Set ℝ²) := by
    rw [← hEq, huniv]
    trivial
  have hf_p₀ : f p₀ = -((a - b) ^ 2 / 4) := by
    simp only [f, p₀, outerOvalFn_apply, hQ00, eval_one, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  change f p₀ = 0 at hmem
  rw [hf_p₀] at hmem
  have hsq : (a - b) ^ 2 = 0 := by linarith
  exact hab (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq))

/-! ### 4. Hessian grouping and expanded polynomial formulas -/

/-- Univariate coefficient `α(x) = -((a - b)^2 / 2) * Q(x) * (X^2 * Q)''(x)` in the quadratic
decomposition of `hessianFunc (outerOvalFn a b aPts bPts)`. -/
def outerOvalAlpha (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) : ℝ[X] :=
  -C ((a - b) ^ 2 / 2) * outerOvalQ aPts bPts *
    (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative

/-- Definitional unfolding of `outerOvalAlpha`. -/
theorem outerOvalAlpha_def (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalAlpha a b aPts bPts =
      -C ((a - b) ^ 2 / 2) * outerOvalQ aPts bPts *
        (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative := by rfl

/-- Pointwise evaluation of `outerOvalAlpha`. -/
theorem outerOvalAlpha_eval (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    (outerOvalAlpha a b aPts bPts).eval x =
      -((a - b) ^ 2 / 2) * (outerOvalQ aPts bPts).eval x *
        (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval x := by
  simp [outerOvalAlpha_def]

/-- Univariate leading coefficient `β(x) = 2 * (Q(x) * Q''(x) - 2 * Q'(x)^2)` in the quadratic
decomposition of `hessianFunc (outerOvalFn a b aPts bPts)`. -/
def outerOvalBeta {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) : ℝ[X] :=
  C 2 * (outerOvalQ aPts bPts * (outerOvalQ aPts bPts).derivative.derivative -
    C 2 * (outerOvalQ aPts bPts).derivative ^ 2)

/-- Definitional unfolding of `outerOvalBeta`. -/
theorem outerOvalBeta_def {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    outerOvalBeta aPts bPts =
      C 2 * (outerOvalQ aPts bPts * (outerOvalQ aPts bPts).derivative.derivative -
        C 2 * (outerOvalQ aPts bPts).derivative ^ 2) := by rfl

/-- Pointwise evaluation of `outerOvalBeta`. -/
theorem outerOvalBeta_eval {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    (outerOvalBeta aPts bPts).eval x =
      2 * ((outerOvalQ aPts bPts).eval x * (outerOvalQ aPts bPts).derivative.derivative.eval x -
        2 * ((outerOvalQ aPts bPts).derivative.eval x) ^ 2) := by
  simp [outerOvalBeta_def]

/-- Whenever `1 ≤ m + n` and the roots are ordered `a_m < ... < a_1 < 0 < b_1 < ... < b_n`, the
polynomial `outerOvalBeta` is strictly negative everywhere on `ℝ`. -/
theorem outerOvalBeta_neg {m n : ℕ} (hmn : 1 ≤ m + n)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) (x : ℝ) :
    (outerOvalBeta aPts bPts).eval x < 0 := by
  have hpos := four_mul_derivative_sq_sub_two_mul_pos hmn
    (strictMono_outerOvalRoots ha_anti ha_neg hb_mono hb_pos).injective x
  rw [← outerOvalQ_eq_prod_outerOvalRoots] at hpos
  rw [outerOvalBeta_eval]
  linarith

private lemma differentiable_poly_coord0 (P : ℝ[X]) :
    Differentiable ℝ (fun q : ℝ² ↦ P.eval (q 0)) :=
  P.differentiable.comp (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable

/-- Exact quadratic grouping of the planar Hessian function of `outerOvalFn` around the midline
`y = ((a + b) / 2) * x`. -/
theorem hessianFunc_outerOvalFn (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ)
    (p : ℝ²) :
    hessianFunc (outerOvalFn a b aPts bPts) p =
      (outerOvalBeta aPts bPts).eval (p 0) * (p 1 - (a + b) / 2 * p 0) ^ 2 +
        (outerOvalAlpha a b aPts bPts).eval (p 0) := by
  set s : ℝ := (a + b) / 2
  set d : ℝ := (a - b) / 2
  set Q : ℝ[X] := outerOvalQ aPts bPts
  set R : ℝ[X] := X ^ 2 * Q
  let L : ℝ² ≃ₗ[ℝ] ℝ² :=
    { toFun := fun q ↦ toLp 2 ![q 0, q 1 + s * q 0]
      invFun := fun q ↦ toLp 2 ![q 0, q 1 - s * q 0]
      left_inv := fun q ↦ by ext i; fin_cases i <;> simp
      right_inv := fun q ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
  let T : ℝ² ≃ᵃ[ℝ] ℝ² := L.toAffineEquiv
  have hdet : LinearMap.det T.linear.toLinearMap = 1 := by
    let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hlin : T.linear = L := rfl
    rw [hlin, ← LinearMap.det_toMatrix bas, Matrix.det_fin_two]
    simp [bas, L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hhess := hessianFunc_comp_affineEquiv_div_det
    (contDiff_outerOvalFn (k := 2) a b aPts bPts) T (T.symm p)
  rw [hdet, T.apply_symm_apply] at hhess
  let g : ℝ² → ℝ := fun q ↦ q 1 ^ 2 * Q.eval (q 0) - d ^ 2 * R.eval (q 0)
  have hfg : (fun q : ℝ² ↦ outerOvalFn a b aPts bPts (T q) / 1) = g := by
    funext q
    rw [div_one, outerOvalFn_apply]
    have hT0 : (T q) 0 = q 0 := by simp [T, L]
    have hT1 : (T q) 1 = q 1 + s * q 0 := by simp [T, L]
    rw [hT0, hT1]
    dsimp [g, R, s, d]
    simp only [eval_mul, eval_pow, eval_X]
    ring
  rw [hfg] at hhess
  have hc1 : Differentiable ℝ (fun q : ℝ² ↦ q 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hg_diff : Differentiable ℝ g :=
    ((hc1.pow 2).mul (differentiable_poly_coord0 Q)).sub
      ((differentiable_poly_coord0 R).const_mul (d ^ 2))
  have hgU : WaveFront.partialU g =
      fun q ↦ q 1 ^ 2 * Q.derivative.eval (q 0) - d ^ 2 * R.derivative.eval (q 0) := by
    funext q
    rw [WaveFront.partialU_eq_deriv (hg_diff q)]
    have hslice : (fun u : ℝ ↦ g (toLp 2 ![u, q 1])) =
        fun u : ℝ ↦ q 1 ^ 2 * Q.eval u - d ^ 2 * R.eval u := by funext u; simp [g]
    rw [hslice]
    exact (((Q.hasDerivAt (q 0)).const_mul (q 1 ^ 2)).sub
      ((R.hasDerivAt (q 0)).const_mul (d ^ 2))).deriv
  have hgV : WaveFront.partialV g = fun q ↦ 2 * q 1 * Q.eval (q 0) := by
    funext q
    rw [WaveFront.partialV_eq_deriv (hg_diff q)]
    have hslice : (fun v : ℝ ↦ g (toLp 2 ![q 0, v])) =
        fun v : ℝ ↦ v ^ 2 * Q.eval (q 0) - d ^ 2 * R.eval (q 0) := by funext v; simp [g]
    rw [hslice, (((hasDerivAt_pow 2 (q 1)).mul_const (Q.eval (q 0))).sub_const _).deriv]
    ring
  have hgU_diff : Differentiable ℝ (WaveFront.partialU g) := by
    rw [hgU]
    exact ((hc1.pow 2).mul (differentiable_poly_coord0 Q.derivative)).sub
      ((differentiable_poly_coord0 R.derivative).const_mul (d ^ 2))
  have hgV_diff : Differentiable ℝ (WaveFront.partialV g) := by
    rw [hgV]; exact (hc1.const_mul 2).mul (differentiable_poly_coord0 Q)
  have hgUU : ∀ q : ℝ², WaveFront.partialU (WaveFront.partialU g) q =
      q 1 ^ 2 * Q.derivative.derivative.eval (q 0) -
        d ^ 2 * R.derivative.derivative.eval (q 0) := by
    intro q
    rw [WaveFront.partialU_eq_deriv (hgU_diff q), hgU]
    have hslice : (fun u : ℝ ↦
        (toLp 2 ![u, q 1] : ℝ²) 1 ^ 2 * Q.derivative.eval ((toLp 2 ![u, q 1] : ℝ²) 0) -
          d ^ 2 * R.derivative.eval ((toLp 2 ![u, q 1] : ℝ²) 0)) =
        fun u : ℝ ↦ q 1 ^ 2 * Q.derivative.eval u - d ^ 2 * R.derivative.eval u := by
      funext u; simp
    rw [hslice]
    exact (((Q.derivative.hasDerivAt (q 0)).const_mul (q 1 ^ 2)).sub
      ((R.derivative.hasDerivAt (q 0)).const_mul (d ^ 2))).deriv
  have hgUV : ∀ q : ℝ², WaveFront.partialU (WaveFront.partialV g) q =
      2 * q 1 * Q.derivative.eval (q 0) := by
    intro q
    rw [WaveFront.partialU_eq_deriv (hgV_diff q), hgV]
    have hslice : (fun u : ℝ ↦
        2 * (toLp 2 ![u, q 1] : ℝ²) 1 * Q.eval ((toLp 2 ![u, q 1] : ℝ²) 0)) =
        fun u : ℝ ↦ (2 * q 1) * Q.eval u := by funext u; simp
    rw [hslice]
    exact ((Q.hasDerivAt (q 0)).const_mul (2 * q 1)).deriv
  have hgVV : ∀ q : ℝ², WaveFront.partialV (WaveFront.partialV g) q = 2 * Q.eval (q 0) := by
    intro q
    rw [WaveFront.partialV_eq_deriv (hgV_diff q), hgV]
    have hslice : (fun v : ℝ ↦
        2 * (toLp 2 ![q 0, v] : ℝ²) 1 * Q.eval ((toLp 2 ![q 0, v] : ℝ²) 0)) =
        fun v : ℝ ↦ v * (2 * Q.eval (q 0)) := by funext v; simp; ring
    rw [hslice, ((hasDerivAt_id' (q 1)).mul_const (2 * Q.eval (q 0))).deriv]
    ring
  have hsym : T.symm p = toLp 2 ![p 0, p 1 - s * p 0] := by
    apply T.symm_apply_eq.mpr
    ext i; fin_cases i <;> simp [T, L]
  rw [← hhess, hessianFunc_def, hgUU, hgVV, hgUV, hsym, outerOvalBeta_eval, outerOvalAlpha_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  dsimp [s, d, Q, R]
  ring

/-- Shifted identity for the planar Hessian function of `outerOvalFn`, displaying the restriction
to the two slanted lines `y = a x` and `y = b x` as `-(a - b)^2 * ((X * Q)'(x))^2`. -/
theorem hessianFunc_outerOvalFn_shifted (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    hessianFunc (outerOvalFn a b aPts bPts) p =
      (outerOvalBeta aPts bPts).eval (p 0) *
          ((p 1 - (a + b) / 2 * p 0) ^ 2 - (a - b) ^ 2 / 4 * p 0 ^ 2) -
        (a - b) ^ 2 * ((X * outerOvalQ aPts bPts).derivative.eval (p 0)) ^ 2 := by
  rw [hessianFunc_outerOvalFn, outerOvalBeta_eval, outerOvalAlpha_eval]
  have hR2 := congr_arg (eval (p 0)) (second_derivative_X_sq_mul (outerOvalQ aPts bPts))
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hR2
  have hXQ1 : (X * outerOvalQ aPts bPts).derivative.eval (p 0) =
      (outerOvalQ aPts bPts).eval (p 0) + p 0 * (outerOvalQ aPts bPts).derivative.eval (p 0) := by
    rw [derivative_mul, derivative_X, one_mul]; simp
  rw [hR2, hXQ1]
  ring

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

private lemma eval_derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) (x : ℝ) :
    (∏ i ∈ s, (X - C (c i))).derivative.eval x =
      ∑ l ∈ s, ∏ i ∈ s.erase l, (x - c i) := by
  rw [derivative_prod_finset, eval_sum_poly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [eval_prod]

private lemma eval_second_derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℝ) (x : ℝ) :
    (∏ i ∈ s, (X - C (c i))).derivative.derivative.eval x =
      ∑ l ∈ s, ∑ k ∈ s.erase l, ∏ i ∈ (s.erase l).erase k, (x - c i) := by
  rw [derivative_prod_finset]
  simp_rw [derivative_X_sub_C, mul_one]
  rw [derivative_sum, eval_sum_poly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simpa using eval_derivative_prod_X_sub_C (s.erase l) c x

private lemma eval_derivative_outerOvalQ {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    (outerOvalQ aPts bPts).derivative.eval x =
      (∑ l : Fin m, (∏ i ∈ Finset.univ.erase l, (x - aPts i)) * ∏ j : Fin n, (x - bPts j)) +
        (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (x - bPts j)) * ∏ i : Fin m, (x - aPts i)) := by
  rw [outerOvalQ_def, derivative_mul, eval_add, eval_mul, eval_mul,
    eval_derivative_prod_X_sub_C, eval_derivative_prod_X_sub_C, eval_prod, eval_prod]
  simp only [eval_sub, eval_X, eval_C, ← Finset.sum_mul]
  ring

private lemma eval_second_derivative_outerOvalQ {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    (outerOvalQ aPts bPts).derivative.derivative.eval x =
      (∑ l : Fin m, ∑ s ∈ Finset.univ.erase l,
          (∏ i ∈ (Finset.univ.erase l).erase s, (x - aPts i)) * ∏ j : Fin n, (x - bPts j)) +
        (∑ k : Fin n, ∑ t ∈ Finset.univ.erase k,
          (∏ j ∈ (Finset.univ.erase k).erase t, (x - bPts j)) * ∏ i : Fin m, (x - aPts i)) +
        2 * (∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (x - bPts j)) *
          (∑ l : Fin m, ∏ i ∈ Finset.univ.erase l, (x - aPts i)) := by
  rw [outerOvalQ_def, derivative_mul, derivative_add, derivative_mul, derivative_mul]
  simp only [eval_add, eval_mul, eval_derivative_prod_X_sub_C,
    eval_second_derivative_prod_X_sub_C, eval_prod, eval_sub, eval_X, eval_C, ← Finset.sum_mul]
  ring

/-- Expanded sum-of-products formula for `outerOvalAlpha`. -/
theorem outerOvalAlpha_eval_expanded (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    (outerOvalAlpha a b aPts bPts).eval x =
      -(a - b) ^ 2 * ((∏ i : Fin m, (x - aPts i)) * (∏ j : Fin n, (x - bPts j))) *
        ((∏ i : Fin m, (x - aPts i)) * (∏ j : Fin n, (x - bPts j)) +
          2 * x *
            ((∑ l : Fin m, (∏ i ∈ Finset.univ.erase l, (x - aPts i)) *
                (∏ j : Fin n, (x - bPts j))) +
              (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (x - bPts j)) *
                (∏ i : Fin m, (x - aPts i)))) +
          x ^ 2 / 2 *
            ((∑ l : Fin m, ∑ s ∈ Finset.univ.erase l,
                (∏ i ∈ (Finset.univ.erase l).erase s, (x - aPts i)) *
                  (∏ j : Fin n, (x - bPts j))) +
              (∑ k : Fin n, ∑ t ∈ Finset.univ.erase k,
                (∏ j ∈ (Finset.univ.erase k).erase t, (x - bPts j)) *
                  (∏ i : Fin m, (x - aPts i))) +
              2 * (∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (x - bPts j)) *
                (∑ l : Fin m, ∏ i ∈ Finset.univ.erase l, (x - aPts i)))) := by
  have hR2 := congr_arg (eval x) (second_derivative_X_sq_mul (outerOvalQ aPts bPts))
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hR2
  rw [outerOvalAlpha_eval, hR2, outerOvalQ_eval, eval_derivative_outerOvalQ,
    eval_second_derivative_outerOvalQ]
  ring

/-- Expanded sum-of-products formula for `outerOvalBeta`. -/
theorem outerOvalBeta_eval_expanded {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    (outerOvalBeta aPts bPts).eval x =
      2 * ((∏ i : Fin m, (x - aPts i)) * (∏ j : Fin n, (x - bPts j)) *
            ((∑ l : Fin m, ∑ s ∈ Finset.univ.erase l,
                (∏ i ∈ (Finset.univ.erase l).erase s, (x - aPts i)) *
                  (∏ j : Fin n, (x - bPts j))) +
              (∑ k : Fin n, ∑ t ∈ Finset.univ.erase k,
                (∏ j ∈ (Finset.univ.erase k).erase t, (x - bPts j)) *
                  (∏ i : Fin m, (x - aPts i))) +
              2 * (∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (x - bPts j)) *
                (∑ l : Fin m, ∏ i ∈ Finset.univ.erase l, (x - aPts i))) -
          2 * ((∑ l : Fin m, (∏ i ∈ Finset.univ.erase l, (x - aPts i)) *
                (∏ j : Fin n, (x - bPts j))) +
              (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (x - bPts j)) *
                (∏ i : Fin m, (x - aPts i)))) ^ 2) := by
  rw [outerOvalBeta_eval, outerOvalQ_eval, eval_derivative_outerOvalQ,
    eval_second_derivative_outerOvalQ]

/-! ### 5. Algebraic characterization of good position -/

private lemma prod_erase_sum_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : α ⊕ β → ℝ) (a₀ : α) :
    ∏ x ∈ Finset.univ.erase (Sum.inl a₀), F x =
      (∏ a ∈ Finset.univ.erase a₀, F (Sum.inl a)) * (∏ b : β, F (Sum.inr b)) := by
  have hunion : Finset.univ.erase (Sum.inl a₀) =
      (Finset.univ.erase a₀).map Function.Embedding.inl ∪
        (Finset.univ : Finset β).map Function.Embedding.inr := by
    ext x; rcases x with a | b <;> simp
  have hdisj : Disjoint ((Finset.univ.erase a₀).map Function.Embedding.inl)
      ((Finset.univ : Finset β).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
  rw [hunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl

private lemma prod_erase_sum_inr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (F : α ⊕ β → ℝ) (b₀ : β) :
    ∏ x ∈ Finset.univ.erase (Sum.inr b₀), F x =
      (∏ a : α, F (Sum.inl a)) * (∏ b ∈ Finset.univ.erase b₀, F (Sum.inr b)) := by
  have hunion : Finset.univ.erase (Sum.inr b₀) =
      (Finset.univ : Finset α).map Function.Embedding.inl ∪
        (Finset.univ.erase b₀).map Function.Embedding.inr := by
    ext x; rcases x with a | b <;> simp
  have hdisj : Disjoint ((Finset.univ : Finset α).map Function.Embedding.inl)
      ((Finset.univ.erase b₀).map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hy
    rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩; cases h
  rw [hunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl

private lemma prod_erase_fin_zero {k : ℕ} (G : Fin (k + 1) → ℝ) :
    ∏ i ∈ Finset.univ.erase (0 : Fin (k + 1)), G i = ∏ i : Fin k, G i.succ := by
  have hset : Finset.univ.erase (0 : Fin (k + 1)) =
      (Finset.univ : Finset (Fin k)).map (Fin.succEmb k) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  rw [hset, Finset.prod_map]; rfl

private lemma prod_erase_fin_succ {k : ℕ} (G : Fin (k + 1) → ℝ) (i₀ : Fin k) :
    ∏ i ∈ Finset.univ.erase i₀.succ, G i =
      G 0 * ∏ i ∈ Finset.univ.erase i₀, G i.succ := by
  have hset : Finset.univ.erase i₀.succ =
      insert (0 : Fin (k + 1)) ((Finset.univ.erase i₀).map (Fin.succEmb k)) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [(Fin.succ_ne_zero i₀).symm]
    · simp
  have hnotmem : (0 : Fin (k + 1)) ∉ (Finset.univ.erase i₀).map (Fin.succEmb k) := by simp
  rw [hset, Finset.prod_insert hnotmem, Finset.prod_map]; rfl

private lemma cofactor_slanted_fderiv_ne_zero {m n : ℕ} {c₁ c₂ : ℝ} (hne : c₁ ≠ c₂)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    {p : ℝ²} (hp : p 1 - c₁ * p 0 = 0) :
    fderiv ℝ (fun q : ℝ² ↦ (q 1 - c₂ * q 0) * (outerOvalQ aPts bPts).eval (q 0)) p ≠ 0 := by
  set Q := outerOvalQ aPts bPts
  let h : ℝ² → ℝ := fun q ↦ (q 1 - c₂ * q 0) * Q.eval (q 0)
  have hc0 : Differentiable ℝ (fun q : ℝ² ↦ q 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hc1 : Differentiable ℝ (fun q : ℝ² ↦ q 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hh_diff : Differentiable ℝ h :=
    (hc1.sub (hc0.const_mul c₂)).mul (differentiable_poly_coord0 Q)
  have hV : WaveFront.partialV h p = Q.eval (p 0) := by
    rw [WaveFront.partialV_eq_deriv (hh_diff p)]
    have hslice : (fun v : ℝ ↦ h (toLp 2 ![p 0, v])) =
        fun v : ℝ ↦ (v - c₂ * p 0) * Q.eval (p 0) := by funext v; simp [h]
    rw [hslice, (((hasDerivAt_id' (p 1)).sub_const (c₂ * p 0)).mul_const (Q.eval (p 0))).deriv]
    ring
  have hU : WaveFront.partialU h p =
      -c₂ * Q.eval (p 0) + (p 1 - c₂ * p 0) * Q.derivative.eval (p 0) := by
    rw [WaveFront.partialU_eq_deriv (hh_diff p)]
    have hslice : (fun u : ℝ ↦ h (toLp 2 ![u, p 1])) =
        fun u : ℝ ↦ (p 1 - c₂ * u) * Q.eval u := by funext u; simp [h]
    rw [hslice]
    have hl : HasDerivAt (fun u : ℝ ↦ p 1 - c₂ * u) (-c₂) (p 0) := by
      simpa using ((hasDerivAt_id (p 0)).const_mul c₂).const_sub (p 1)
    exact (hl.fun_mul (Q.hasDerivAt (p 0))).deriv
  rw [WaveFront.fderiv_ne_zero_iff_partialU_or_partialV]
  by_cases hQ0 : Q.eval (p 0) = 0
  · left
    rw [hU, hQ0, mul_zero, zero_add]
    have hc_mono := strictMono_outerOvalRoots ha_anti ha_neg hb_mono hb_pos
    have hc_nz := outerOvalRoots_ne_zero ha_neg hb_pos
    have hQ_eq := outerOvalQ_eq_prod_outerOvalRoots aPts bPts
    have hQ_eval0 : (∏ k : Fin (m + n), (p 0 - outerOvalRoots aPts bPts k)) = 0 := by
      dsimp only [Q] at hQ0
      rw [hQ_eq, eval_prod] at hQ0
      simpa using hQ0
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hQ_eval0
    have hp0_eq : p 0 = outerOvalRoots aPts bPts k := sub_eq_zero.mp hk
    have hQd_ne : Q.derivative.eval (p 0) ≠ 0 := by
      have hQd_eq : Q.derivative.eval (p 0) =
          ∑ l : Fin (m + n), ∏ j ∈ Finset.univ.erase l, (p 0 - outerOvalRoots aPts bPts j) := by
        dsimp [Q]; rw [hQ_eq]
        exact eval_derivative_prod_X_sub_C Finset.univ (outerOvalRoots aPts bPts) (p 0)
      rw [hQd_eq, Finset.sum_eq_single k]
      · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        rw [hp0_eq]
        exact sub_ne_zero.mpr (hc_mono.injective.ne (Finset.ne_of_mem_erase hj).symm)
      · intro l _ hlk
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlk.symm, Finset.mem_univ k⟩) ?_
        rw [hp0_eq, sub_self]
      · intro hk_abs; exact (hk_abs (Finset.mem_univ k)).elim
    have hdiff_ne : p 1 - c₂ * p 0 ≠ 0 := by
      have hp1 : p 1 = c₁ * p 0 := sub_eq_zero.mp hp
      rw [hp1, show c₁ * p 0 - c₂ * p 0 = (c₁ - c₂) * p 0 by ring, hp0_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hne) (hc_nz k)
    exact mul_ne_zero hdiff_ne hQd_ne
  · right; rw [hV]; exact hQ0

private lemma cofactor_vertical_fderiv_ne_zero_iff {a b : ℝ} (hab : a ≠ b)
    {Q Q₀ : ℝ[X]} {x₀ : ℝ} (hfac : Q = (X - C x₀) * Q₀) (hQ₀_ne : Q₀.eval x₀ ≠ 0) :
    (∀ p : ℝ², p 0 - x₀ = 0 →
      fderiv ℝ (fun q : ℝ² ↦ (q 1 - a * q 0) * (q 1 - b * q 0) * Q₀.eval (q 0)) p ≠ 0) ↔
      (X ^ 2 * Q).derivative.derivative.eval x₀ ≠ 0 := by
  let h : ℝ² → ℝ := fun q ↦ (q 1 - a * q 0) * (q 1 - b * q 0) * Q₀.eval (q 0)
  have hc0 : Differentiable ℝ (fun q : ℝ² ↦ q 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hc1 : Differentiable ℝ (fun q : ℝ² ↦ q 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hh_diff : Differentiable ℝ h :=
    ((hc1.sub (hc0.const_mul a)).mul (hc1.sub (hc0.const_mul b))).mul
      (differentiable_poly_coord0 Q₀)
  have hV : ∀ p : ℝ², WaveFront.partialV h p = (2 * p 1 - (a + b) * p 0) * Q₀.eval (p 0) := by
    intro p
    rw [WaveFront.partialV_eq_deriv (hh_diff p)]
    have hslice : (fun v : ℝ ↦ h (toLp 2 ![p 0, v])) =
        fun v : ℝ ↦ ((v - a * p 0) * (v - b * p 0)) * Q₀.eval (p 0) := by funext v; simp [h]
    rw [hslice]
    have hd1 : HasDerivAt (fun v : ℝ ↦ v - a * p 0) 1 (p 1) :=
      (hasDerivAt_id (p 1)).sub_const (a * p 0)
    have hd2 : HasDerivAt (fun v : ℝ ↦ v - b * p 0) 1 (p 1) :=
      (hasDerivAt_id (p 1)).sub_const (b * p 0)
    rw [((hd1.fun_mul hd2).mul_const (Q₀.eval (p 0))).deriv]
    ring
  have hU : ∀ p : ℝ², WaveFront.partialU h p =
      (-a * (p 1 - b * p 0) - b * (p 1 - a * p 0)) * Q₀.eval (p 0) +
        (p 1 - a * p 0) * (p 1 - b * p 0) * Q₀.derivative.eval (p 0) := by
    intro p
    rw [WaveFront.partialU_eq_deriv (hh_diff p)]
    have hslice : (fun u : ℝ ↦ h (toLp 2 ![u, p 1])) =
        fun u : ℝ ↦ ((p 1 - a * u) * (p 1 - b * u)) * Q₀.eval u := by funext u; simp [h]
    rw [hslice]
    have hd1 : HasDerivAt (fun u : ℝ ↦ p 1 - a * u) (-a) (p 0) := by
      simpa using ((hasDerivAt_id (p 0)).const_mul a).const_sub (p 1)
    have hd2 : HasDerivAt (fun u : ℝ ↦ p 1 - b * u) (-b) (p 0) := by
      simpa using ((hasDerivAt_id (p 0)).const_mul b).const_sub (p 1)
    rw [((hd1.fun_mul hd2).fun_mul (Q₀.hasDerivAt (p 0))).deriv]
    ring
  have hR2_eval : (X ^ 2 * Q).derivative.derivative.eval x₀ =
      4 * x₀ * Q₀.eval x₀ + 2 * x₀ ^ 2 * Q₀.derivative.eval x₀ := by
    have hR2 := congr_arg (eval x₀) (second_derivative_X_sq_mul Q)
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at hR2
    have hQ0 : Q.eval x₀ = 0 := by rw [hfac]; simp
    have hQ1 : Q.derivative.eval x₀ = Q₀.eval x₀ := by
      rw [hfac, derivative_mul, derivative_X_sub_C]; simp
    have hQ2 : Q.derivative.derivative.eval x₀ = 2 * Q₀.derivative.eval x₀ := by
      rw [hfac, derivative_mul, derivative_X_sub_C, one_mul, derivative_add, derivative_mul,
        derivative_X_sub_C]
      simp; ring
    rw [hR2, hQ0, hQ1, hQ2]; ring
  have hU_mid : WaveFront.partialU h (toLp 2 ![x₀, (a + b) / 2 * x₀]) =
      -((a - b) ^ 2 / 8) * (X ^ 2 * Q).derivative.derivative.eval x₀ := by
    rw [hU, hR2_eval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  constructor
  · intro hall hR0
    let p₀ : ℝ² := toLp 2 ![x₀, (a + b) / 2 * x₀]
    have hne_p₀ := hall p₀ (by simp [p₀])
    rw [WaveFront.fderiv_ne_zero_iff_partialU_or_partialV] at hne_p₀
    rcases hne_p₀ with hU_ne | hV_ne
    · exact hU_ne (by dsimp [p₀]; rw [hU_mid, hR0, mul_zero])
    · apply hV_ne; rw [hV]
      simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  · intro hR_ne p hp
    have hp0 : p 0 = x₀ := sub_eq_zero.mp hp
    rw [WaveFront.fderiv_ne_zero_iff_partialU_or_partialV]
    by_cases hp1 : p 1 = (a + b) / 2 * x₀
    · left
      have hpeq : p = toLp 2 ![x₀, (a + b) / 2 * x₀] := by
        ext i; fin_cases i <;> simp [hp0, hp1]
      rw [hpeq, hU_mid]
      have hcoeff : -((a - b) ^ 2 / 8) ≠ 0 := fun h0 ↦
        sub_ne_zero.mpr hab (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
      exact mul_ne_zero hcoeff hR_ne
    · right; rw [hV, hp0]; exact mul_ne_zero (fun h0 ↦ hp1 (by linarith)) hQ₀_ne

/-- Algebraic characterization of good position for the outer-oval line arrangement: the lines are
in good position if and only if `(X^2 * outerOvalQ)''` does not vanish at any vertical-line root
`outerOvalRoots aPts bPts k`. -/
theorem inGoodPosition_outerOvalLines_iff {m n : ℕ} {a b : ℝ} (hab : a ≠ b)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    InGoodPosition (outerOvalLines a b aPts bPts) ↔
      ∀ k : Fin (m + n),
        (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval
          (outerOvalRoots aPts bPts k) ≠ 0 := by
  have hfactor_a : ∀ i : Fin m, outerOvalQ aPts bPts = (X - C (aPts i)) *
      ((∏ s ∈ Finset.univ.erase i, (X - C (aPts s))) * ∏ j : Fin n, (X - C (bPts j))) := fun i ↦ by
    rw [outerOvalQ_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
  have hfactor_b : ∀ j : Fin n, outerOvalQ aPts bPts = (X - C (bPts j)) *
      ((∏ i : Fin m, (X - C (aPts i))) * ∏ t ∈ Finset.univ.erase j, (X - C (bPts t))) := fun j ↦ by
    rw [outerOvalQ_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring
  have hQa_ne : ∀ i : Fin m, ((∏ s ∈ Finset.univ.erase i, (X - C (aPts s))) *
      ∏ j : Fin n, (X - C (bPts j))).eval (aPts i) ≠ 0 := fun i ↦ by
    rw [eval_mul, eval_prod, eval_prod]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun s hs ↦ by
        simp [sub_ne_zero.mpr (ha_anti.injective.ne (Finset.ne_of_mem_erase hs).symm)])
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        simp [sub_ne_zero.mpr (ne_of_lt ((ha_neg i).trans (hb_pos j)))])
  have hQb_ne : ∀ j : Fin n, ((∏ i : Fin m, (X - C (aPts i))) *
      ∏ t ∈ Finset.univ.erase j, (X - C (bPts t))).eval (bPts j) ≠ 0 := fun j ↦ by
    rw [eval_mul, eval_prod, eval_prod]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        simp [sub_ne_zero.mpr (ne_of_gt ((ha_neg i).trans (hb_pos j)))])
      (Finset.prod_ne_zero_iff.mpr fun t ht ↦ by
        simp [sub_ne_zero.mpr (hb_mono.injective.ne (Finset.ne_of_mem_erase ht).symm)])
  have herase_eq : ∀ x : Fin (m + 1) ⊕ Fin (n + 1),
      @Finset.erase _ (Classical.decEq _) Finset.univ x = Finset.univ.erase x := fun _ ↦ by
    congr 1; exact Subsingleton.elim _ _
  have hco_inl0 : (fun q : ℝ² ↦
      ∏ j ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (Sum.inl (0 : Fin (m + 1))),
        MvPolynomial.eval (fun r : Fin 2 ↦ q r) (outerOvalLines a b aPts bPts j)) =
      fun q : ℝ² ↦ (q 1 - b * q 0) * (outerOvalQ aPts bPts).eval (q 0) := by
    funext q
    rw [herase_eq, prod_erase_sum_inl, prod_erase_fin_zero, Fin.prod_univ_succ, outerOvalQ_eval]
    simp only [outerOvalLines_inl_succ, outerOvalLines_inr_zero, outerOvalLines_inr_succ,
      map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]; ring
  have hco_inr0 : (fun q : ℝ² ↦
      ∏ j ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (Sum.inr (0 : Fin (n + 1))),
        MvPolynomial.eval (fun r : Fin 2 ↦ q r) (outerOvalLines a b aPts bPts j)) =
      fun q : ℝ² ↦ (q 1 - a * q 0) * (outerOvalQ aPts bPts).eval (q 0) := by
    funext q
    rw [herase_eq, prod_erase_sum_inr, prod_erase_fin_zero, Fin.prod_univ_succ, outerOvalQ_eval]
    simp only [outerOvalLines_inl_zero, outerOvalLines_inl_succ, outerOvalLines_inr_succ,
      map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]; ring
  have hco_inl_succ : ∀ i : Fin m, (fun q : ℝ² ↦
      ∏ j ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (Sum.inl i.succ),
        MvPolynomial.eval (fun r : Fin 2 ↦ q r) (outerOvalLines a b aPts bPts j)) =
      fun q : ℝ² ↦ (q 1 - a * q 0) * (q 1 - b * q 0) *
        ((∏ s ∈ Finset.univ.erase i, (X - C (aPts s))) *
          ∏ j : Fin n, (X - C (bPts j))).eval (q 0) := by
    intro i; funext q
    rw [herase_eq, prod_erase_sum_inl, prod_erase_fin_succ, Fin.prod_univ_succ]
    simp only [outerOvalLines_inl_zero, outerOvalLines_inl_succ, outerOvalLines_inr_zero,
      outerOvalLines_inr_succ, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      eval_mul, eval_prod, eval_sub, eval_X, eval_C]; ring
  have hco_inr_succ : ∀ j : Fin n, (fun q : ℝ² ↦
      ∏ l ∈ @Finset.erase _ (Classical.decEq _) Finset.univ (Sum.inr j.succ),
        MvPolynomial.eval (fun r : Fin 2 ↦ q r) (outerOvalLines a b aPts bPts l)) =
      fun q : ℝ² ↦ (q 1 - a * q 0) * (q 1 - b * q 0) *
        ((∏ i : Fin m, (X - C (aPts i))) *
          ∏ t ∈ Finset.univ.erase j, (X - C (bPts t))).eval (q 0) := by
    intro j; funext q
    rw [herase_eq, prod_erase_sum_inr, Fin.prod_univ_succ, prod_erase_fin_succ]
    simp only [outerOvalLines_inl_zero, outerOvalLines_inl_succ, outerOvalLines_inr_zero,
      outerOvalLines_inr_succ, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      eval_mul, eval_prod, eval_sub, eval_X, eval_C]; ring
  rw [inGoodPosition_iff]
  constructor
  · rintro ⟨-, hgp⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [outerOvalRoots_castAdd]
      refine (cofactor_vertical_fderiv_ne_zero_iff hab (hfactor_a i.rev) (hQa_ne i.rev)).mp ?_
      intro p hp
      have hne := hgp (Sum.inl i.rev.succ) p (by simpa using hp)
      rwa [hco_inl_succ i.rev] at hne
    · simp only [outerOvalRoots_natAdd]
      refine (cofactor_vertical_fderiv_ne_zero_iff hab (hfactor_b j) (hQb_ne j)).mp ?_
      intro p hp
      have hne := hgp (Sum.inr j.succ) p (by simpa using hp)
      rwa [hco_inr_succ j] at hne
  · intro hall
    refine ⟨totalDegree_outerOvalLines a b aPts bPts, fun idx p hp ↦ ?_⟩
    rcases idx with k | k
    · refine Fin.cases (fun hp0 ↦ ?_) (fun i hp0 ↦ ?_) k hp
      · rw [hco_inl0]
        exact cofactor_slanted_fderiv_ne_zero hab ha_anti ha_neg hb_mono hb_pos (by simpa using hp0)
      · rw [hco_inl_succ i]
        have hi := hall (Fin.castAdd n i.rev)
        simp only [outerOvalRoots_castAdd, Fin.rev_rev] at hi
        exact (cofactor_vertical_fderiv_ne_zero_iff hab (hfactor_a i) (hQa_ne i)).mpr hi p
          (by simpa using hp0)
    · refine Fin.cases (fun hp0 ↦ ?_) (fun j hp0 ↦ ?_) k hp
      · rw [hco_inr0]
        exact cofactor_slanted_fderiv_ne_zero hab.symm ha_anti ha_neg hb_mono hb_pos
          (by simpa using hp0)
      · rw [hco_inr_succ j]
        have hj := hall (Fin.natAdd m j)
        simp only [outerOvalRoots_natAdd] at hj
        exact (cofactor_vertical_fderiv_ne_zero_iff hab (hfactor_b j) (hQb_ne j)).mpr hj p
          (by simpa using hp0)

/-- Split-block corollary of `inGoodPosition_outerOvalLines_iff`: good position holds if and only
if `(X^2 * outerOvalQ)''` is nonzero at every `aPts i` and every `bPts j`. -/
theorem inGoodPosition_outerOvalLines_iff_aPts_bPts {m n : ℕ} {a b : ℝ} (hab : a ≠ b)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    InGoodPosition (outerOvalLines a b aPts bPts) ↔
      (∀ i : Fin m, (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval (aPts i) ≠ 0) ∧
        (∀ j : Fin n, (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval (bPts j) ≠ 0) := by
  rw [inGoodPosition_outerOvalLines_iff hab ha_anti ha_neg hb_mono hb_pos]
  constructor
  · intro hall
    exact ⟨fun i ↦ by simpa [Fin.rev_rev] using hall (Fin.castAdd n i.rev),
      fun j ↦ by simpa using hall (Fin.natAdd m j)⟩
  · rintro ⟨ha, hb⟩ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using ha i.rev
    · simpa using hb j

/-! ### 6. Printed-formula counterexample for `β(x)` -/

/-- Verbatim transcription of the printed formula for `β(x)` in the compiled source, including the
extraneous `(y - (a + b) x / 2)^2` prefactor and the unsquared first-derivative sum. -/
def outerOval_printedBeta (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ)
    (p : ℝ²) : ℝ :=
  let x := p 0
  let y := p 1
  2 * (y - (a + b) * x / 2) ^ 2 *
    ((∏ i : Fin m, (x - aPts i)) * (∏ j : Fin n, (x - bPts j)) *
        ((∑ l : Fin m, ∑ s ∈ Finset.univ.erase l,
            (∏ i ∈ (Finset.univ.erase l).erase s, (x - aPts i)) *
              (∏ j : Fin n, (x - bPts j))) +
          (∑ k : Fin n, ∑ t ∈ Finset.univ.erase k,
            (∏ j ∈ (Finset.univ.erase k).erase t, (x - bPts j)) *
              (∏ i : Fin m, (x - aPts i))) +
          2 * (∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (x - bPts j)) *
            (∑ l : Fin m, ∏ i ∈ Finset.univ.erase l, (x - aPts i))) -
      2 * ((∑ l : Fin m, (∏ i ∈ Finset.univ.erase l, (x - aPts i)) *
            (∏ j : Fin n, (x - bPts j))) +
          (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (x - bPts j)) *
            (∏ i : Fin m, (x - aPts i)))))

/-- Definitional unfolding of `outerOval_printedBeta`. -/
theorem outerOval_printedBeta_def (a b : ℝ) {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ)
    (p : ℝ²) :
    outerOval_printedBeta a b aPts bPts p =
      2 * (p 1 - (a + b) * p 0 / 2) ^ 2 *
        ((∏ i : Fin m, (p 0 - aPts i)) * (∏ j : Fin n, (p 0 - bPts j)) *
            ((∑ l : Fin m, ∑ s ∈ Finset.univ.erase l,
                (∏ i ∈ (Finset.univ.erase l).erase s, (p 0 - aPts i)) *
                  (∏ j : Fin n, (p 0 - bPts j))) +
              (∑ k : Fin n, ∑ t ∈ Finset.univ.erase k,
                (∏ j ∈ (Finset.univ.erase k).erase t, (p 0 - bPts j)) *
                  (∏ i : Fin m, (p 0 - aPts i))) +
              2 * (∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (p 0 - bPts j)) *
                (∑ l : Fin m, ∏ i ∈ Finset.univ.erase l, (p 0 - aPts i))) -
          2 * ((∑ l : Fin m, (∏ i ∈ Finset.univ.erase l, (p 0 - aPts i)) *
                (∏ j : Fin n, (p 0 - bPts j))) +
              (∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, (p 0 - bPts j)) *
                (∏ i : Fin m, (p 0 - aPts i))))) := by rfl

/-- Counterexample refuting the printed `β(x)` formula on the good-position outer-oval arrangement
`m = 1, n = 1, a = 1, b = -1, a_1 = -1, b_1 = 1` at the planar point `(1, 1)`. -/
theorem erratum_remark6_printedBeta_counterexample :
    let aPts : Fin 1 → ℝ := ![-1]
    let bPts : Fin 1 → ℝ := ![1]
    let p : ℝ² := toLp 2 ![1, 1]
    1 ≤ 1 + 1 ∧ (1 : ℝ) ≠ -1 ∧ StrictAnti aPts ∧ (∀ i, aPts i < 0) ∧
      StrictMono bPts ∧ (∀ j, 0 < bPts j) ∧
      InGoodPosition (outerOvalLines 1 (-1) aPts bPts) ∧
      hessianFunc (outerOvalFn 1 (-1) aPts bPts) p ≠
        outerOval_printedBeta 1 (-1) aPts bPts p * (p 1 - (1 + -1) / 2 * p 0) ^ 2 +
          (outerOvalAlpha 1 (-1) aPts bPts).eval (p 0) := by
  intro aPts bPts p
  have hab : (1 : ℝ) ≠ -1 := by norm_num
  have ha_anti : StrictAnti aPts := fun i j hij ↦ by omega
  have ha_neg : ∀ i, aPts i < 0 := fun i ↦ by fin_cases i; norm_num [aPts]
  have hb_mono : StrictMono bPts := fun i j hij ↦ by omega
  have hb_pos : ∀ j, 0 < bPts j := fun j ↦ by fin_cases j; norm_num [bPts]
  have hQ_eq : outerOvalQ aPts bPts = (X + 1) * (X - 1) := by
    rw [outerOvalQ_def]; simp [aPts, bPts, sub_neg_eq_add]
  have hQ1 : (outerOvalQ aPts bPts).derivative = C 2 * X := by
    rw [hQ_eq, derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_one]
    have hC2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
    rw [hC2]; ring
  have hQ2 : (outerOvalQ aPts bPts).derivative.derivative = C 2 := by
    rw [hQ1, derivative_C_mul, derivative_X, mul_one]
  have hR2 : ∀ x : ℝ, (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval x =
      12 * x ^ 2 - 2 := by
    intro x
    have h := congr_arg (eval x) (second_derivative_X_sq_mul (outerOvalQ aPts bPts))
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
    rw [h, hQ2, hQ1, hQ_eq]; simp; ring
  have hgp : InGoodPosition (outerOvalLines 1 (-1) aPts bPts) := by
    rw [inGoodPosition_outerOvalLines_iff_aPts_bPts hab ha_anti ha_neg hb_mono hb_pos]
    exact ⟨fun i ↦ by fin_cases i; rw [hR2]; norm_num [aPts],
      fun j ↦ by fin_cases j; rw [hR2]; norm_num [bPts]⟩
  refine ⟨by omega, hab, ha_anti, ha_neg, hb_mono, hb_pos, hgp, ?_⟩
  rw [hessianFunc_outerOvalFn, outerOvalBeta_eval, outerOval_printedBeta_def]
  have hp0 : p 0 = 1 := by simp [p]
  have hp1 : p 1 = 1 := by simp [p]
  rw [hp0, hp1, hQ2, hQ1, hQ_eq]
  simp only [aPts, bPts, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.erase_singleton, Finset.prod_singleton, Finset.sum_singleton, Finset.sum_empty,
    Finset.prod_empty, Matrix.cons_val_zero, eval_mul, eval_add, eval_sub, eval_X, eval_one,
    eval_C]
  norm_num

end

end Papers.arxiv_1306_3483
