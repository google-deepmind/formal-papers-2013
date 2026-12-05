module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisar. A. Rather, Suhail Gulzar, K. A.
   Thakur, "Zygmund-type inequalities for an operator preserving inequalities between
   polynomials", arXiv:1304.0444, https://arxiv.org/abs/1304.0444. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Arestov.Applications
public import PaperLib.Analysis.Polynomial.Arestov.CircleHardyNorm
public import PaperLib.Analysis.Polynomial.Arestov.IntegralInequality
public import PaperLib.Analysis.Polynomial.Arestov.MultiplierMahler
public import Papers.arxiv_1304_0444.PointwiseLemmas

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Integral Lemmas for Zygmund–Rahman Inequalities

This module formalizes the integral and conjugate-symmetrization lemmas of Section 2 of
Nisar A. Rather, Suhail Gulzar, and K. A. Thakur, *"Zygmund-type inequalities for an operator
preserving inequalities between polynomials"* (`arXiv:1304.0444`) on the canonical
`Polynomial.RahmanOperator` carrier:

1. **Arestov's convex-monotone and $L^p$ integral inequalities**: imported from
   `PaperLib.Analysis.Polynomial.Arestov.IntegralInequality` for all $0 \le p < \infty$.
2. **Conjugate-symmetrized two-radius operator (`symmTwoRadiusPoly`, `symmTwoRadiusMultiplier`)**:
   explicit representation of
   $$ e^{i\eta} \bigl(B[P \circ \sigma](z) + \varphi B[P \circ \rho](z)\bigr) +
      \bigl(B[P^* \circ \sigma]^*(z) + \overline{\varphi} B[P^* \circ \rho]^*(z)\bigr) $$
   as a degree-$n$ multiplier operator with exact boundary norm constant
   $\bigl|(R^n + \varphi r^n) \Lambda_n e^{i\eta} +
   (1 + \overline{\varphi})\overline{\lambda_0}\bigr|$.
3. **Admissibility and integral bound for the symmetrized operator**: proof that
   `symmTwoRadiusMultiplier` is an admissible degree-$n$ multiplier in Arestov's sense and
   satisfies the sharp $L^p$ circle integral inequality (`symmTwoRadiusPoly_circleLpNorm_le`,
   `symmTwoRadiusPoly_rpow_integral_le`, `symmTwoRadiusPoly_circleHardyNorm_le`).
4. **Aziz–Rather complex modulus lemma (`aziz_rather_norm_add_le`)**: for real $A, B, C$ with
   $C \ge 0$ and $B + C \le A$, and every $\gamma \in \mathbb{R}$,
   $\bigl|(A - C) e^{i\gamma} + (B + C)\bigr| \le |A e^{i\gamma} + B|$.

## Main declarations

- `Papers.arxiv_1304_0444.symmTwoRadiusMultiplier`,
  `Papers.arxiv_1304_0444.symmTwoRadiusMultiplier_def`,
  `Papers.arxiv_1304_0444.symmTwoRadiusMultiplier_self`,
  `Papers.arxiv_1304_0444.symmTwoRadiusMultiplier_zero`,
  `Papers.arxiv_1304_0444.multiplierNormConst_symmTwoRadiusMultiplier`.
- `Papers.arxiv_1304_0444.symmTwoRadiusPoly`,
  `Papers.arxiv_1304_0444.symmTwoRadiusPoly_def`,
  `Papers.arxiv_1304_0444.symmTwoRadiusPoly_eq_add_conjReverse`,
  `Papers.arxiv_1304_0444.symmTwoRadiusPoly_eq_multiplierOp`.
- `Papers.arxiv_1304_0444.symmTwoRadiusPoly_circleLpNorm_le`,
  `Papers.arxiv_1304_0444.symmTwoRadiusPoly_rpow_integral_le`,
  `Papers.arxiv_1304_0444.symmTwoRadiusPoly_circleHardyNorm_le`.
- `Papers.arxiv_1304_0444.aziz_rather_norm_add_le`.

## Source correspondence

- `main.tex` (`arXiv:1304.0444`):
  - Section 2, Lemma `\label{l5}` and `\eqref{av2}`: proved in
    `PaperLib.Analysis.Polynomial.Arestov.IntegralInequality`
    (`Polynomial.arestov_erealCircleIntegral_le`, `Polynomial.arestov_circleAverage_convex_log_le`,
    `Polynomial.arestov_rpow_integral_le`, `Polynomial.circleLpNorm_multiplierOp_le`,
    `Polynomial.circleHardyNorm_multiplierOp_le`).
  - Section 2, Lemma `\label{l6}`: `symmTwoRadiusPoly_circleLpNorm_le`,
    `symmTwoRadiusPoly_rpow_integral_le`, `symmTwoRadiusPoly_circleHardyNorm_le`.
  - Section 2, Lemma `\label{abc}`: `aziz_rather_norm_add_le`.
-/

public section

noncomputable section

open scoped Polynomial Real Topology
open Polynomial

namespace Papers.arxiv_1304_0444

/-! ### Conjugate-Symmetrized Two-Radius Operator and Multiplier Identity -/

/-- The degree-$n$ multiplier sequence of the conjugate-symmetrized operator
$P \mapsto e^{i\eta}(B[P \circ \sigma] + \varphi B[P \circ \rho]) +
(B[P^* \circ \sigma]^* + \overline{\varphi} B[P^* \circ \rho]^*)$. -/
def symmTwoRadiusMultiplier {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (η : ℝ)
    (k : ℕ) : ℂ :=
  ((R : ℂ) ^ k + φ * (r : ℂ) ^ k) * B.coeffMultiplier k * Complex.exp ((η : ℂ) * Complex.I) +
    ((R : ℂ) ^ (n - k) + starRingEnd ℂ φ * (r : ℂ) ^ (n - k)) *
      starRingEnd ℂ (B.coeffMultiplier (n - k))

/-- Unfolding equation for `symmTwoRadiusMultiplier`. -/
theorem symmTwoRadiusMultiplier_def {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (η : ℝ)
    (k : ℕ) :
    symmTwoRadiusMultiplier B R r φ η k =
      ((R : ℂ) ^ k + φ * (r : ℂ) ^ k) * B.coeffMultiplier k *
          Complex.exp ((η : ℂ) * Complex.I) +
        ((R : ℂ) ^ (n - k) + starRingEnd ℂ φ * (r : ℂ) ^ (n - k)) *
          starRingEnd ℂ (B.coeffMultiplier (n - k)) := by rfl

/-- Value of `symmTwoRadiusMultiplier` at index `k = n`. -/
@[simp, grind =]
theorem symmTwoRadiusMultiplier_self {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (η : ℝ) :
    symmTwoRadiusMultiplier B R r φ η n =
      ((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀ := by
  simp [symmTwoRadiusMultiplier_def]

/-- Value of `symmTwoRadiusMultiplier` at index `k = 0`. -/
@[simp, grind =]
theorem symmTwoRadiusMultiplier_zero {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (η : ℝ) :
    symmTwoRadiusMultiplier B R r φ η 0 =
      (1 + φ) * B.c₀ * Complex.exp ((η : ℂ) * Complex.I) +
        ((R : ℂ) ^ n + starRingEnd ℂ φ * (r : ℂ) ^ n) *
          starRingEnd ℂ (B.charPoly.eval ((n : ℂ) / 2)) := by
  simp [symmTwoRadiusMultiplier_def]

/-- Exact formula for `multiplierNormConst n (symmTwoRadiusMultiplier B R r φ η)`:
both endpoint multipliers `k = 0` and `k = n` have modulus equal to
`‖((R : ℂ)^n + φ * (r : ℂ)^n) * B.charPoly.eval ((n : ℂ) / 2) * Complex.exp (η * Complex.I) +
(1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀‖`. -/
@[simp, grind =]
theorem multiplierNormConst_symmTwoRadiusMultiplier {n : ℕ} (B : RahmanOperator n) (R r : ℝ)
    (φ : ℂ) (η : ℝ) :
    multiplierNormConst n (symmTwoRadiusMultiplier B R r φ η) =
      ‖((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀‖ := by
  rw [multiplierNormConst_def, symmTwoRadiusMultiplier_self, symmTwoRadiusMultiplier_zero]
  have hconj : (1 + φ) * B.c₀ * Complex.exp ((η : ℂ) * Complex.I) +
      ((R : ℂ) ^ n + starRingEnd ℂ φ * (r : ℂ) ^ n) *
        starRingEnd ℂ (B.charPoly.eval ((n : ℂ) / 2)) =
      Complex.exp ((η : ℂ) * Complex.I) *
        starRingEnd ℂ (((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀) := by
    simp only [map_add, map_mul, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply,
      map_pow, Complex.conj_ofReal]
    have hexp : Complex.exp ((η : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((η : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add]
      simp
    calc
      (1 + φ) * B.c₀ * Complex.exp (↑η * Complex.I) +
          (↑R ^ n + (starRingEnd ℂ) φ * ↑r ^ n) *
            (starRingEnd ℂ) (B.charPoly.eval ((n : ℂ) / 2))
          = (1 + φ) * B.c₀ * Complex.exp (↑η * Complex.I) +
              (Complex.exp (↑η * Complex.I) * starRingEnd ℂ (Complex.exp (↑η * Complex.I))) *
                ((↑R ^ n + (starRingEnd ℂ) φ * ↑r ^ n) *
                  (starRingEnd ℂ) (B.charPoly.eval ((n : ℂ) / 2))) := by
              rw [hexp, one_mul]
      _ = Complex.exp (↑η * Complex.I) *
            ((↑R ^ n + (starRingEnd ℂ) φ * ↑r ^ n) *
                (starRingEnd ℂ) (B.charPoly.eval ((n : ℂ) / 2)) *
              starRingEnd ℂ (Complex.exp (↑η * Complex.I)) +
            (1 + φ) * B.c₀) := by ring
  rw [hconj, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj, max_self]

/-- The conjugate-symmetrized two-radius polynomial:
$e^{i\eta}\bigl(B[P \circ \sigma] + \varphi B[P \circ \rho]\bigr) +
\bigl(B[P^* \circ \sigma]^* + \overline{\varphi} B[P^* \circ \rho]^*\bigr)$. -/
def symmTwoRadiusPoly {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (η : ℝ)
    (P : ℂ[X]) : ℂ[X] :=
  C (Complex.exp ((η : ℂ) * Complex.I)) * twoRadiusRahmanOp B R r φ P +
    (twoRadiusRahmanOp B R r φ (P.conjReverse n)).conjReverse n

/-- Unfolding equation for `symmTwoRadiusPoly`. -/
theorem symmTwoRadiusPoly_def {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (η : ℝ)
    (P : ℂ[X]) :
    symmTwoRadiusPoly B R r φ η P =
      C (Complex.exp ((η : ℂ) * Complex.I)) * twoRadiusRahmanOp B R r φ P +
        (twoRadiusRahmanOp B R r φ (P.conjReverse n)).conjReverse n := by rfl

/-- Explicit expansion of `symmTwoRadiusPoly` matching the sum of conjugate-reversed terms:
$(B[P^* \circ \sigma] + \varphi B[P^* \circ \rho])^* =
B[P^* \circ \sigma]^* + \overline{\varphi} B[P^* \circ \rho]^*$. -/
theorem symmTwoRadiusPoly_eq_add_conjReverse {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ)
    (η : ℝ) (P : ℂ[X]) :
    symmTwoRadiusPoly B R r φ η P =
      C (Complex.exp ((η : ℂ) * Complex.I)) * twoRadiusRahmanOp B R r φ P +
        ((B ((P.conjReverse n).comp (C (R : ℂ) * X))).conjReverse n +
          C (starRingEnd ℂ φ) *
            (B ((P.conjReverse n).comp (C (r : ℂ) * X))).conjReverse n) := by
  rw [symmTwoRadiusPoly_def]
  congr 1
  ext k
  by_cases hk : k ≤ n
  · simp [twoRadiusRahmanOp_def, coeff_conjReverse, hk]
  · simp [coeff_conjReverse, hk]

private lemma coeff_twoRadiusRahmanOp {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ)
    (P : ℂ[X]) (k : ℕ) :
    (twoRadiusRahmanOp B R r φ P).coeff k =
      ((R : ℂ) ^ k + φ * (r : ℂ) ^ k) * B.coeffMultiplier k * P.coeff k := by
  rw [twoRadiusRahmanOp_def, coeff_add, coeff_C_mul, B.coeff_apply_eq_coeffMultiplier,
    B.coeff_apply_eq_coeffMultiplier, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
  ring

private lemma degree_twoRadiusRahmanOp_le' {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ)
    {P : ℂ[X]} (hP : P.degree ≤ n) :
    (twoRadiusRahmanOp B R r φ P).degree ≤ n := by
  rw [twoRadiusRahmanOp_def]
  refine (degree_add_le _ _).trans (max_le ?_ ?_)
  · exact (B.degree_apply_le _).trans ((degree_comp_C_mul_X_le P _).trans hP)
  · exact (degree_C_mul_le φ _).trans
      ((B.degree_apply_le _).trans ((degree_comp_C_mul_X_le P _).trans hP))

/-- On every polynomial `P` with `P.natDegree ≤ n`, `symmTwoRadiusPoly` coincides with Arestov's
degree-$n$ multiplier operator `multiplierOp n (symmTwoRadiusMultiplier B R r φ η)`. -/
theorem symmTwoRadiusPoly_eq_multiplierOp {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ)
    (η : ℝ) {P : ℂ[X]} (hP : P.natDegree ≤ n) :
    symmTwoRadiusPoly B R r φ η P = multiplierOp n (symmTwoRadiusMultiplier B R r φ η) P := by
  ext k
  rw [coeff_multiplierOp]
  by_cases hk : k ≤ n
  · simp only [hk, Nat.sub_le n k, ↓reduceIte, symmTwoRadiusPoly_def, coeff_add, coeff_C_mul,
      coeff_conjReverse, coeff_twoRadiusRahmanOp, symmTwoRadiusMultiplier_def, map_mul, map_add,
      map_pow, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
      show n - (n - k) = k by omega]
    ring
  · have hdeg : (symmTwoRadiusPoly B R r φ η P).degree ≤ n :=
      (degree_add_le _ _).trans <| max_le
        ((degree_C_mul_le _ _).trans (degree_twoRadiusRahmanOp_le' B R r φ
          (natDegree_le_iff_degree_le.mp hP)))
        (degree_conjReverse_le n _)
    have hcoeff0 := coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr (by omega : n < k)))
    simp [hk, hcoeff0]

/-! ### Coefficient-Wise Polynomial Convergence in Hardy $L^p$ Norm ($0 < p < \infty$) -/

private lemma tendsto_eval_of_coeff_tendsto {n : ℕ} {F : ℕ → ℂ[X]} {G : ℂ[X]}
    (hF : ∀ k, (F k).natDegree ≤ n) (hG : G.natDegree ≤ n)
    (hcoeff : ∀ j ≤ n, Filter.Tendsto (fun k ↦ (F k).coeff j) Filter.atTop (𝓝 (G.coeff j)))
    (z : ℂ) :
    Filter.Tendsto (fun k ↦ (F k).eval z) Filter.atTop (𝓝 (G.eval z)) := by
  have hF_eq : ∀ k, (F k).eval z = ∑ j ∈ Finset.range (n + 1), (F k).coeff j * z ^ j := by
    intro k
    exact eval_eq_sum_range' (lt_of_le_of_lt (hF k) (Nat.lt_succ_self n)) z
  have hG_eq : G.eval z = ∑ j ∈ Finset.range (n + 1), G.coeff j * z ^ j :=
    eval_eq_sum_range' (lt_of_le_of_lt hG (Nat.lt_succ_self n)) z
  simp_rw [hF_eq]
  rw [hG_eq]
  have hsum : ∀ m ≤ n + 1, Filter.Tendsto
      (fun k ↦ ∑ j ∈ Finset.range m, (F k).coeff j * z ^ j)
      Filter.atTop (𝓝 (∑ j ∈ Finset.range m, G.coeff j * z ^ j)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih (by omega)).add ((hcoeff m (by omega)).mul tendsto_const_nhds)
  exact hsum (n + 1) le_rfl

private lemma tendsto_circleLpNorm_of_coeff_tendsto {n : ℕ} {F : ℕ → ℂ[X]} {G : ℂ[X]}
    (hF : ∀ k, (F k).natDegree ≤ n) (hG : G.natDegree ≤ n)
    (hcoeff : ∀ j ≤ n, Filter.Tendsto (fun k ↦ (F k).coeff j) Filter.atTop (𝓝 (G.coeff j)))
    {q : ℝ} (hq : 0 < q) :
    Filter.Tendsto (fun k ↦ (F k).circleLpNorm q) Filter.atTop (𝓝 (G.circleLpNorm q)) := by
  have hbd_coeff : ∀ j : Fin (n + 1), ∃ M_j : ℝ, 0 ≤ M_j ∧ ∀ k, ‖(F k).coeff j.1‖ ≤ M_j := by
    intro j
    obtain ⟨M_j, hM_j⟩ := ((hcoeff j.1 (Nat.lt_succ_iff.mp j.2)).norm).bddAbove_range
    refine ⟨max M_j 0, le_max_right _ _, fun k ↦ (hM_j ⟨k, rfl⟩).trans (le_max_left _ _)⟩
  choose M_j hM_nonneg hM_le using hbd_coeff
  let M : ℝ := (∑ j : Fin (n + 1), M_j j) + 1
  have hFk_bound : ∀ k (θ : ℝ), ‖(F k).eval (circleMap 0 1 θ)‖ ≤ M := by
    intro k θ
    set z : ℂ := circleMap 0 1 θ
    have hz1 : ‖z‖ = 1 := by rw [norm_circleMap_zero, abs_one]
    rw [eval_eq_sum_range' (lt_of_le_of_lt (hF k) (Nat.lt_succ_self n))]
    calc
      ‖∑ j ∈ Finset.range (n + 1), (F k).coeff j * z ^ j‖
          ≤ ∑ j ∈ Finset.range (n + 1), ‖(F k).coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (n + 1), ‖(F k).coeff j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow, hz1, one_pow, mul_one]
      _ = ∑ j : Fin (n + 1), ‖(F k).coeff j.1‖ := (Fin.sum_univ_eq_sum_range _ (n + 1)).symm
      _ ≤ ∑ j : Fin (n + 1), M_j j := Finset.sum_le_sum fun j _ ↦ hM_le j k
      _ ≤ M := by dsimp only [M]; linarith
  have hint_tendsto : Filter.Tendsto
      (fun k : ℕ ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        ‖(F k).eval (circleMap 0 1 θ)‖ ^ q)
      Filter.atTop
      (𝓝 ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖G.eval (circleMap 0 1 θ)‖ ^ q)) := by
    refine Filter.Tendsto.const_mul (2 * π)⁻¹ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ q)
      ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun k ↦ ?_
      exact ((Real.continuous_rpow_const hq.le).comp
        ((F k).continuous.norm.comp (continuous_circleMap 0 1))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun θ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hFk_bound k θ) hq.le
    · refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      have hev := (tendsto_eval_of_coeff_tendsto hF hG hcoeff (circleMap 0 1 θ)).norm
      exact ((Real.continuous_rpow_const hq.le).continuousAt.tendsto).comp hev
  have h_rpow := hint_tendsto.rpow_const (Or.inr (inv_nonneg.mpr hq.le))
  simpa only [circleLpNorm_def, Real.circleAverage_def, smul_eq_mul] using h_rpow

/-! ### Admissibility and Integral Bound for the Symmetrized Operator -/

private lemma isAdmissibleMultiplier_symmTwoRadiusMultiplier {n : ℕ} (B : RahmanOperator n)
    {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (η : ℝ)
    (hCn : symmTwoRadiusMultiplier B R r (phiParam n R r α β) η n ≠ 0) :
    IsAdmissibleMultiplier n (symmTwoRadiusMultiplier B R r (phiParam n R r α β) η) := by
  set φ : ℂ := phiParam n R r α β
  set Γ : ℕ → ℂ := symmTwoRadiusMultiplier B R r φ η
  refine isAdmissibleMultiplier_of_nonvanishing_ball fun F hF hF_ball z hz hW_zero ↦ ?_
  have hF0 : F ≠ 0 := fun h0 ↦ by simp [h0] at hF
  have hF_nat : F.natDegree = n := natDegree_eq_of_degree_eq_some hF
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hFc : F = C (F.coeff 0) := eq_C_of_degree_eq_zero hF
    have hFc0 : F.coeff 0 ≠ 0 := fun hc0 ↦ hF0 (by rw [hFc, hc0, C_0])
    have hW_eq : multiplierOp 0 Γ F = C (Γ 0 * F.coeff 0) := by
      ext k
      rw [coeff_multiplierOp, coeff_C]
      rcases k with _ | k
      · simp
      · simp
    rw [hW_eq, eval_C, mul_eq_zero] at hW_zero
    exact hW_zero.elim hCn hFc0
  · let Fs : ℕ → ℂ[X] := fun k ↦ F.comp (C ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * X)
    have hFs_no_ball_root : ∀ k : ℕ, ∀ w : ℂ, ‖w‖ < 1 →
        (multiplierOp n Γ (Fs k)).eval w ≠ 0 := by
      intro k w hw hw0
      let s : ℝ := 1 - ((k : ℝ) + 2)⁻¹
      have hs_pos : 0 < s := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hk2
        linarith
      have hs_lt : s < 1 := by
        have : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
        linarith
      have hFs_deg : (Fs k).degree = n := by
        have h1 : (Fs k).degree ≤ n := (degree_comp_C_mul_X_le F _).trans hF.le
        have h2 : (Fs k).coeff n ≠ 0 := by
          simp only [Fs, coeff_comp_C_mul_X]
          exact mul_ne_zero (by rw [← hF_nat]; exact leadingCoeff_ne_zero.mpr hF0)
            (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hs_pos.ne'))
        exact le_antisymm h1 (le_degree_of_ne_zero h2)
      have hFs_nat : (Fs k).natDegree = n := natDegree_eq_of_degree_eq_some hFs_deg
      have hFs_gt : ∀ j > n, (Fs k).coeff j = 0 := fun _ hj ↦
        coeff_eq_zero_of_natDegree_lt (hFs_nat ▸ hj)
      have hFs_roots_gt : ∀ u : ℂ, (Fs k).IsRoot u → 1 < ‖u‖ := by
        intro u hu
        by_contra! hu1
        have hsu : ‖(s : ℂ) * u‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          nlinarith [norm_nonneg u]
        exact hF_ball ((s : ℂ) * u) hsu (by simpa [Fs, s, IsRoot.def, eval_comp] using hu)
      have hFs_nz : ∀ u : ℂ, ‖u‖ < 1 → (Fs k).eval u ≠ 0 := fun u hu hu0 ↦
        (hFs_roots_gt u hu0).not_ge hu.le
      have hFs0 : Fs k ≠ 0 := fun h0 ↦ by simp [h0] at hFs_deg
      have hFs_c0 : (Fs k).coeff 0 ≠ 0 := fun hc0 ↦ by
        have h1 := hFs_roots_gt 0 (by rw [IsRoot.def, ← coeff_zero_eq_eval_zero, hc0])
        norm_num at h1
      set Fstar : ℂ[X] := (Fs k).conjReverse n
      have hFstar_deg : Fstar.degree = n := by
        refine le_antisymm (degree_conjReverse_le n (Fs k)) (le_degree_of_ne_zero ?_)
        simp [Fstar, coeff_conjReverse, hFs_c0]
      have hFstar_roots_lt : ∀ u : ℂ, Fstar.IsRoot u → ‖u‖ < 1 := by
        intro u hu
        by_cases hu0 : u = 0
        · simp [hu0]
        · have h1 := hFs_roots_gt _ ((eval_conjReverse_eq_zero_iff hFs_gt hu0).mp hu)
          rw [norm_inv, Complex.norm_conj] at h1
          simpa [inv_inv] using inv_lt_one_of_one_lt₀ h1
      have hFstar_nat : Fstar.natDegree = n := natDegree_eq_of_degree_eq_some hFstar_deg
      obtain ⟨ζ₀, hζ₀_root⟩ := IsAlgClosed.exists_root Fstar
        (by rw [degree_eq_natDegree (fun h0 ↦ by simp [h0] at hFstar_deg), hFstar_nat]
            exact Nat.cast_ne_zero.mpr hn_pos.ne')
      have hQstar_all := twoRadiusRahmanOp_all_roots_lt_one B hFstar_deg
        (fun ζ hζ ↦ (hFstar_roots_lt ζ hζ).le) ⟨ζ₀, hζ₀_root, hFstar_roots_lt ζ₀ hζ₀_root⟩
        hr hrR hα hβ
      set Q : ℂ[X] := twoRadiusRahmanOp B R r φ (Fs k)
      set Qstar : ℂ[X] := twoRadiusRahmanOp B R r φ Fstar
      set H : ℂ[X] := Qstar.conjReverse n
      have hQstar_nat : Qstar.natDegree = n := natDegree_eq_of_degree_eq_some hQstar_all.1
      have hQstar_gt : ∀ j > n, Qstar.coeff j = 0 := fun _ hj ↦
        coeff_eq_zero_of_natDegree_lt (hQstar_nat ▸ hj)
      have hQstar_cn : Qstar.coeff n ≠ 0 :=
        hQstar_nat ▸ leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hQstar_all)
      have hH_ne_closed : ∀ u : ℂ, ‖u‖ ≤ 1 → H.eval u ≠ 0 := by
        intro u hu hu0
        by_cases hu_z : u = 0
        · rw [hu_z, ← coeff_zero_eq_eval_zero] at hu0
          have hHc0 : H.coeff 0 ≠ 0 := by simp [H, coeff_conjReverse, hQstar_cn]
          exact hHc0 hu0
        · have h1 := hQstar_all.2 _ ((eval_conjReverse_eq_zero_iff hQstar_gt hu_z).mp hu0)
          rw [norm_inv, Complex.norm_conj] at h1
          exact h1.not_ge ((one_le_inv₀ (norm_pos_iff.mpr hu_z)).mpr hu)
      let g : ℂ → ℂ := fun u ↦ Q.eval u / H.eval u
      have hg_diff : DiffContOnCl ℂ g (Metric.ball 0 1) := by
        refine DifferentiableOn.diffContOnCl fun u hu ↦ ?_
        have hu1 : ‖u‖ ≤ 1 := by
          rwa [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hu
        exact (Q.differentiableAt.differentiableWithinAt).div
          (H.differentiableAt.differentiableWithinAt) (hH_ne_closed u hu1)
      have hg_bd : ∀ u ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g u‖ ≤ 1 := by
        intro u hu
        rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hu
        simp only [g, norm_div]
        rw [div_le_one (norm_pos_iff.mpr (hH_ne_closed u hu.le)),
          norm_eval_conjReverse_of_norm_eq_one hQstar_gt hu]
        exact norm_eval_twoRadiusRahmanOp_le_conjReverse B hFs_nat.le hFs_nz hα hβ hr
          hrR.le hu.symm.le
      have hW_split : multiplierOp n Γ (Fs k) = C (Complex.exp ((η : ℂ) * Complex.I)) * Q + H := by
        rw [← symmTwoRadiusPoly_eq_multiplierOp B R r φ η hFs_nat.le, symmTwoRadiusPoly_def]
      have hHw_ne : H.eval w ≠ 0 := hH_ne_closed w hw.le
      have hgw_norm : ‖g w‖ = 1 := by
        have hw_eval : (C (Complex.exp ((η : ℂ) * Complex.I)) * Q + H).eval w = 0 := by
          rw [← hW_split]
          exact hw0
        simp only [eval_add, eval_mul, eval_C] at hw_eval
        have hQw : Q.eval w = -(Complex.exp (-((η : ℂ) * Complex.I)) * H.eval w) := by
          have hexp : Complex.exp (-((η : ℂ) * Complex.I)) *
              Complex.exp ((η : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          calc
            Q.eval w = (Complex.exp (-((η : ℂ) * Complex.I)) *
                Complex.exp ((η : ℂ) * Complex.I)) * Q.eval w := by rw [hexp, one_mul]
            _ = Complex.exp (-((η : ℂ) * Complex.I)) *
                  (Complex.exp ((η : ℂ) * Complex.I) * Q.eval w) := by ring
            _ = Complex.exp (-((η : ℂ) * Complex.I)) * (-H.eval w) := by
                  rw [eq_neg_of_add_eq_zero_left hw_eval]
            _ = -(Complex.exp (-((η : ℂ) * Complex.I)) * H.eval w) := by ring
        have heq_neg : (-((η : ℂ) * Complex.I)) = (((-η : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        simp only [g, norm_div, hQw, norm_neg, norm_mul, heq_neg,
          Complex.norm_exp_ofReal_mul_I, one_mul, div_self (norm_ne_zero_iff.mpr hHw_ne)]
      let ρ : ℝ := (1 - ‖w‖) / 2
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
      have hsub_cl : Metric.closedBall w ρ ⊆ Metric.closedBall 0 1 := by
        intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (u - w) w
        dsimp only [ρ] at hu
        linarith
      have hg_diff_w : DiffContOnCl ℂ g (Metric.ball w ρ) := by
        refine DifferentiableOn.diffContOnCl fun u hu ↦ ?_
        have hu1 : ‖u‖ ≤ 1 := by
          rw [closure_ball w hρ_pos.ne'] at hu
          have hmem := hsub_cl hu
          rwa [Metric.mem_closedBall, dist_zero_right] at hmem
        exact (Q.differentiableAt.differentiableWithinAt).div
          (H.differentiableAt.differentiableWithinAt) (hH_ne_closed u hu1)
      have hg_max : IsMaxOn (norm ∘ g) (Metric.ball w ρ) w := fun u hu ↦ by
        have hu_cl : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
          rw [closure_ball (0 : ℂ) one_ne_zero]
          exact hsub_cl (Metric.ball_subset_closedBall hu)
        have hle1 := Complex.norm_le_of_forall_mem_frontier_norm_le
          Metric.isBounded_ball hg_diff hg_bd hu_cl
        exact hle1.trans_eq hgw_norm.symm
      have hg_const : Set.EqOn g (Function.const ℂ (g w)) (Metric.closedBall w ρ) :=
        Complex.eqOn_closedBall_of_isMaxOn_norm hg_diff_w hg_max
      have hWk_zero : multiplierOp n Γ (Fs k) = 0 := by
        have hinf : Set.Infinite (Metric.closedBall w ρ) := by
          refine Set.infinite_of_injective_forall_mem
            (f := fun m : ℕ ↦ w + ((((m : ℝ) + 2)⁻¹ * ρ : ℝ) : ℂ)) ?_ fun m ↦ ?_
          · intro a b hab
            have h1 : (((a : ℝ) + 2)⁻¹ * ρ : ℝ) = ((b : ℝ) + 2)⁻¹ * ρ :=
              Complex.ofReal_injective (add_left_cancel hab)
            have h2 : ((a : ℝ) + 2)⁻¹ = ((b : ℝ) + 2)⁻¹ := mul_right_cancel₀ hρ_pos.ne' h1
            have h3 : (a : ℝ) + 2 = (b : ℝ) + 2 := inv_inj.mp h2
            exact Nat.cast_injective (by linarith : (a : ℝ) = b)
          · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]
            have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            have hpos : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ * ρ := by positivity
            rw [Real.norm_of_nonneg hpos.le]
            have hinv_le : ((m : ℝ) + 2)⁻¹ ≤ 1 := by
              rw [← one_div]
              exact div_le_one_of_le₀ (by linarith) (by positivity)
            nlinarith
        have hroot_on : ∀ u ∈ Metric.closedBall w ρ,
            (multiplierOp n Γ (Fs k)).eval u = 0 := by
          intro u hu
          have hgu : Q.eval u / H.eval u = Q.eval w / H.eval w := hg_const hu
          have hHu : H.eval u ≠ 0 := by
            have hu1 := hsub_cl hu
            rw [Metric.mem_closedBall, dist_zero_right] at hu1
            exact hH_ne_closed u hu1
          have hQu : Q.eval u = g w * H.eval u := by
            dsimp only [g]
            rw [← hgu, div_mul_cancel₀ _ hHu]
          have hgw_eq : g w = -Complex.exp (-((η : ℂ) * Complex.I)) := by
            have hw_eval : (C (Complex.exp ((η : ℂ) * Complex.I)) * Q + H).eval w = 0 := by
              rw [← hW_split]; exact hw0
            simp only [eval_add, eval_mul, eval_C] at hw_eval
            have hexp : Complex.exp (-((η : ℂ) * Complex.I)) *
                Complex.exp ((η : ℂ) * Complex.I) = 1 := by
              rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
            dsimp only [g]
            rw [div_eq_iff hHw_ne]
            calc
              Q.eval w = (Complex.exp (-((η : ℂ) * Complex.I)) *
                  Complex.exp ((η : ℂ) * Complex.I)) * Q.eval w := by rw [hexp, one_mul]
              _ = Complex.exp (-((η : ℂ) * Complex.I)) *
                    (Complex.exp ((η : ℂ) * Complex.I) * Q.eval w) := by ring
              _ = -Complex.exp (-((η : ℂ) * Complex.I)) * H.eval w := by
                    rw [eq_neg_of_add_eq_zero_left hw_eval]; ring
          have hexp2 : Complex.exp ((η : ℂ) * Complex.I) *
              (-Complex.exp (-((η : ℂ) * Complex.I))) = -1 := by
            rw [mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          rw [hW_split, eval_add, eval_mul, eval_C, hQu, hgw_eq, ← mul_assoc, hexp2]
          ring
        by_contra hWk_ne
        exact hinf ((multiplierOp n Γ (Fs k)).roots.finite_toSet.subset
          fun u hu ↦ (mem_roots hWk_ne).mpr (hroot_on u hu))
      have hWk_cn : (multiplierOp n Γ (Fs k)).coeff n = 0 := by rw [hWk_zero, coeff_zero]
      rw [coeff_multiplierOp, ite_eq_left le_rfl, mul_eq_zero] at hWk_cn
      exact hWk_cn.elim hCn (hFs_nat ▸ leadingCoeff_ne_zero.mpr hFs0)
    let W : ℂ[X] := multiplierOp n Γ F
    have hW_ne : W ≠ 0 := by
      intro h0
      have hc : W.coeff n = 0 := by rw [h0, coeff_zero]
      rw [coeff_multiplierOp, ite_eq_left le_rfl, mul_eq_zero] at hc
      exact hc.elim hCn (hF_nat ▸ leadingCoeff_ne_zero.mpr hF0)
    have hW_deg : W.natDegree ≤ n := natDegree_multiplierOp_le n Γ F
    have hW_coeff_tendsto : ∀ j ≤ n,
        Filter.Tendsto (fun k : ℕ ↦ (multiplierOp n Γ (Fs k)).coeff j)
          Filter.atTop (𝓝 (W.coeff j)) := by
      intro j hj
      simp only [coeff_multiplierOp, hj, ↓reduceIte, Fs, coeff_comp_C_mul_X, W]
      have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹)
          Filter.atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have h0c : Filter.Tendsto (fun k : ℕ ↦ ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ))
          Filter.atTop (𝓝 (1 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto 1).comp h0
      have h1 := (tendsto_const_nhds (x := Γ j)).mul
        ((tendsto_const_nhds (x := F.coeff j)).mul (h0c.pow j))
      simpa using h1
    have hU : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU z
      (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    let S : Finset ℝ := (W.roots.toFinset.erase z).image (fun w ↦ ‖w - z‖)
    let δ : ℝ := min (r₀ / 2) (if hS : S.Nonempty then S.min' hS / 2 else r₀ / 2)
    have hδ_pos : 0 < δ := by
      refine lt_min (half_pos hr₀) ?_
      split_ifs with hS
      · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (S.min'_mem hS)
        rw [← heq]
        exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw)))
      · exact half_pos hr₀
    have hδ_sub : Metric.closedBall z δ ⊆ Metric.ball (0 : ℂ) 1 := by
      intro w hw
      apply hr₀_sub
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      exact hw.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
    have hW_sphere_ne : ∀ w ∈ Metric.sphere z δ, W.eval w ≠ 0 := by
      intro w hw hWw
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have hw_ne : w ≠ z := fun heq ↦ by subst heq; simp at hw; linarith
      have hw_mem : w ∈ W.roots.toFinset.erase z :=
        Finset.mem_erase.mpr ⟨hw_ne, Multiset.mem_toFinset.mpr ((mem_roots hW_ne).mpr hWw)⟩
      have hS_ne : S.Nonempty := ⟨‖w - z‖, Finset.mem_image_of_mem _ hw_mem⟩
      have hmin_le : S.min' hS_ne ≤ ‖w - z‖ := S.min'_le _ (Finset.mem_image_of_mem _ hw_mem)
      have hδ_le : δ ≤ S.min' hS_ne / 2 := by
        simpa only [δ, hS_ne, ↓reduceDIte] using min_le_right (r₀ / 2) (S.min' hS_ne / 2)
      have hmin_pos : 0 < S.min' hS_ne := by linarith
      linarith
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere z δ).exists_isMinOn
      ⟨z + (δ : ℂ), by simp [Real.norm_of_nonneg hδ_pos.le]⟩
      W.continuous.norm.continuousOn
    have hm₀_pos : 0 < ‖W.eval w₀‖ := norm_pos_iff.mpr (hW_sphere_ne w₀ hw₀_mem)
    have hbound : ∃ k : ℕ, ∀ w ∈ Metric.sphere z δ,
        ‖W.eval w - (multiplierOp n Γ (Fs k)).eval w‖ < ‖W.eval w₀‖ := by
      let Rz : ℝ := ‖z‖ + δ + 1
      have hRz_pos : 0 < Rz := by positivity
      have h_each : ∀ j : Fin (n + 1),
          ∃ K_j : ℕ, ∀ k ≥ K_j,
            ‖(multiplierOp n Γ (Fs k)).coeff j.1 - W.coeff j.1‖ * Rz ^ j.1 <
              ‖W.eval w₀‖ / ((n : ℝ) + 1) := by
        intro j
        have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
        have ht0 : Filter.Tendsto
            (fun k ↦ ‖(multiplierOp n Γ (Fs k)).coeff j.1 - W.coeff j.1‖ * Rz ^ j.1)
            Filter.atTop (𝓝 (0 : ℝ)) := by
          have ht1 := ((hW_coeff_tendsto j.1 hj_le).sub
            (tendsto_const_nhds (x := W.coeff j.1))).norm.mul (tendsto_const_nhds (x := Rz ^ j.1))
          simpa [sub_self] using ht1
        obtain ⟨K_j, hK_j⟩ := Metric.tendsto_atTop.mp ht0 (‖W.eval w₀‖ / ((n : ℝ) + 1))
          (by positivity)
        refine ⟨K_j, fun k hk ↦ ?_⟩
        have h := hK_j k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      choose K_j hK_j using h_each
      let K : ℕ := Finset.univ.sup K_j
      refine ⟨K, fun w hw ↦ ?_⟩
      rw [norm_sub_rev]
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      have hw_le : ‖w‖ ≤ Rz := by
        calc
          ‖w‖ = ‖(w - z) + z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ Rz := by dsimp only [Rz]; linarith
      have hwk_deg : (multiplierOp n Γ (Fs K)).natDegree ≤ n := natDegree_multiplierOp_le n Γ _
      rw [eval_eq_sum_range' (lt_of_le_of_lt hwk_deg (Nat.lt_succ_self n)),
        eval_eq_sum_range' (lt_of_le_of_lt hW_deg (Nat.lt_succ_self n)),
        ← Finset.sum_sub_distrib]
      calc
        ‖∑ j ∈ Finset.range (n + 1),
            ((multiplierOp n Γ (Fs K)).coeff j * w ^ j - W.coeff j * w ^ j)‖
            ≤ ∑ j ∈ Finset.range (n + 1),
                ‖((multiplierOp n Γ (Fs K)).coeff j - W.coeff j) * w ^ j‖ := by
                  refine norm_sum_le_of_le _ fun j _ ↦ ?_
                  rw [← sub_mul]
        _ ≤ ∑ j ∈ Finset.range (n + 1),
              ‖(multiplierOp n Γ (Fs K)).coeff j - W.coeff j‖ * Rz ^ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le j)
              (norm_nonneg _)
        _ = ∑ j : Fin (n + 1),
              ‖(multiplierOp n Γ (Fs K)).coeff j.1 - W.coeff j.1‖ * Rz ^ j.1 :=
            (Fin.sum_univ_eq_sum_range _ (n + 1)).symm
        _ < ∑ _j : Fin (n + 1), (‖W.eval w₀‖ / ((n : ℝ) + 1)) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
              hK_j j K (Finset.le_sup (f := K_j) (Finset.mem_univ j))
        _ = ‖W.eval w₀‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
            push_cast
            exact mul_div_cancel₀ _ hn1
    obtain ⟨k, hk⟩ := hbound
    have hrouche := (TauCeti.rouche_exists_eq_zero_iff (f := fun w ↦ W.eval w)
      (g := fun w ↦ (multiplierOp n Γ (Fs k)).eval w) (c := z) (R := δ)
      (fun u _ ↦ W.differentiable.analyticAt u)
      (fun u _ ↦ (multiplierOp n Γ (Fs k)).differentiable.analyticAt u)
      (fun w hw ↦ (hk w hw).trans_le (hw₀_min hw))).mp ⟨z, Metric.mem_ball_self hδ_pos, hW_zero⟩
    obtain ⟨w, hw_ball, hw_root⟩ := hrouche
    have hw_unit : ‖w‖ < 1 := by
      have hmem : w ∈ Metric.ball (0 : ℂ) 1 := hδ_sub (Metric.ball_subset_closedBall hw_ball)
      rwa [Metric.mem_ball, dist_zero_right] at hmem
    exact hFs_no_ball_root k w hw_unit hw_root

private lemma symmTwoRadiusPoly_circleLpNorm_le_of_ne {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP : P.natDegree ≤ n) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) (η : ℝ) {q : ℝ} (hq : 0 < q)
    (hCn : symmTwoRadiusMultiplier B R r (phiParam n R r α β) η n ≠ 0) :
    (symmTwoRadiusPoly B R r (phiParam n R r α β) η P).circleLpNorm q ≤
      ‖((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ (phiParam n R r α β)) * starRingEnd ℂ B.c₀‖ *
        P.circleLpNorm q := by
  set φ : ℂ := phiParam n R r α β
  set Γ : ℕ → ℂ := symmTwoRadiusMultiplier B R r φ η
  have hadm := isAdmissibleMultiplier_symmTwoRadiusMultiplier B hr hrR hα hβ η hCn
  have hmc : multiplierNormConst n Γ =
      ‖((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀‖ :=
    multiplierNormConst_symmTwoRadiusMultiplier B R r φ η
  rw [symmTwoRadiusPoly_eq_multiplierOp B R r φ η hP, ← hmc]
  exact circleLpNorm_multiplierOp_le hadm hP hq

/-- Sharp $L^q$ circle norm bound for the conjugate-symmetrized two-radius Rahman polynomial:
if `B : Polynomial.RahmanOperator n` and $P \in \mathbb{C}[X]$ has degree at most $n$, then for
all $q > 0$, $|\alpha| \le 1$, $|\beta| \le 1$, $R > r \ge 1$, and $\eta \in \mathbb{R}$,
$\bigl\| e^{i\eta}(B[P \circ \sigma] + \phi_n(R, r, \alpha, \beta) B[P \circ \rho]) +
(B[P^* \circ \sigma]^* + \overline{\phi_n(R, r, \alpha, \beta)} B[P^* \circ \rho]^*) \bigr\|_q \le
\bigl| (R^n + \phi_n(R, r, \alpha, \beta) r^n)\Lambda_n e^{i\eta} +
(1 + \overline{\phi_n(R, r, \alpha, \beta)})\overline{\lambda_0} \bigr| \|P\|_q$. -/
theorem symmTwoRadiusPoly_circleLpNorm_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r)
    (hrR : r < R) (η : ℝ) {q : ℝ} (hq : 0 < q) :
    (symmTwoRadiusPoly B R r (phiParam n R r α β) η P).circleLpNorm q ≤
      ‖((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ (phiParam n R r α β)) * starRingEnd ℂ B.c₀‖ *
        P.circleLpNorm q := by
  set φ : ℂ := phiParam n R r α β
  set Cval : ℂ :=
    ((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
      Complex.exp ((η : ℂ) * Complex.I) +
    (1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀
  by_cases hC0 : Cval = 0
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hC0' : symmTwoRadiusMultiplier B R r φ η 0 = 0 := by
        simpa [Cval] using hC0
      have hpoly0 : symmTwoRadiusPoly B R r φ η P = 0 := by
        rw [symmTwoRadiusPoly_eq_multiplierOp B R r φ η hP]
        ext k
        rw [coeff_multiplierOp]
        rcases k with _ | k
        · simp only [Nat.zero_le, ↓reduceIte, hC0', zero_mul, coeff_zero]
        · simp
      rw [hpoly0, circleLpNorm_zero hq, hC0, norm_zero, zero_mul]
    · set L : ℂ := ((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2)
      set K : ℂ := (1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀
      have hL_ne : L ≠ 0 := mul_ne_zero
        (norm_pos_iff.mp (norm_pow_add_phiParam_mul_pow_pos hn_pos hr hrR hα hβ))
        (B.eval_charPoly_half_ne_zero hn_pos)
      let ηs : ℕ → ℝ := fun k ↦ η + ((k : ℝ) + 2)⁻¹
      have hC_ne : ∀ k : ℕ, symmTwoRadiusMultiplier B R r φ (ηs k) n ≠ 0 := by
        intro k hk0
        rw [symmTwoRadiusMultiplier_self] at hk0
        have hK_eq : K = -(L * Complex.exp ((η : ℂ) * Complex.I)) :=
          eq_neg_of_add_eq_zero_right hC0
        have hdiff : L * Complex.exp ((η : ℂ) * Complex.I) *
            (Complex.exp (((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) - 1) = 0 := by
          have hexp_add : Complex.exp ((ηs k : ℂ) * Complex.I) =
              Complex.exp ((η : ℂ) * Complex.I) *
                Complex.exp (((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) := by
            dsimp only [ηs]
            push_cast
            rw [add_mul, Complex.exp_add]
          calc
            L * Complex.exp ((η : ℂ) * Complex.I) *
                (Complex.exp (((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) - 1)
                = L * (Complex.exp ((η : ℂ) * Complex.I) *
                    Complex.exp (((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I)) +
                    -(L * Complex.exp ((η : ℂ) * Complex.I)) := by ring
            _ = L * Complex.exp ((ηs k : ℂ) * Complex.I) + K := by rw [← hexp_add, ← hK_eq]
            _ = 0 := hk0
        have hexp_ne : Complex.exp (((((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) - 1 ≠ 0 := by
          intro h0
          have h1 := sub_eq_zero.mp h0
          have him := congrArg Complex.im h1
          rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
          have ht_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
          have ht_lt_pi : ((k : ℝ) + 2)⁻¹ < π := by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hle : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
              rw [← one_div]
              exact one_div_le_one_div_of_le (by norm_num) hk2
            linarith [Real.pi_gt_three]
          exact (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi).ne' him
        exact mul_ne_zero (mul_ne_zero hL_ne (Complex.exp_ne_zero _)) hexp_ne hdiff
      have hseq : ∀ k : ℕ,
          (symmTwoRadiusPoly B R r φ (ηs k) P).circleLpNorm q ≤
            ‖L * Complex.exp ((ηs k : ℂ) * Complex.I) + K‖ * P.circleLpNorm q := fun k ↦
        symmTwoRadiusPoly_circleLpNorm_le_of_ne B hP hα hβ hr hrR (ηs k) hq (hC_ne k)
      have hηs_tend : Filter.Tendsto ηs Filter.atTop (𝓝 η) := by
        have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [ηs] using (tendsto_const_nhds (x := η)).add h0
      have hexp_tend : Filter.Tendsto (fun k : ℕ ↦ Complex.exp ((ηs k : ℂ) * Complex.I))
          Filter.atTop (𝓝 (Complex.exp ((η : ℂ) * Complex.I))) :=
        ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto).comp hηs_tend
      have hlhs_tend : Filter.Tendsto
          (fun k : ℕ ↦ (symmTwoRadiusPoly B R r φ (ηs k) P).circleLpNorm q)
          Filter.atTop (𝓝 ((symmTwoRadiusPoly B R r φ η P).circleLpNorm q)) := by
        refine tendsto_circleLpNorm_of_coeff_tendsto
          (fun k ↦ by
            rw [symmTwoRadiusPoly_eq_multiplierOp B R r φ (ηs k) hP]
            exact natDegree_multiplierOp_le n _ P)
          (by
            rw [symmTwoRadiusPoly_eq_multiplierOp B R r φ η hP]
            exact natDegree_multiplierOp_le n _ P)
          (fun j hj ↦ ?_) hq
        simp only [symmTwoRadiusPoly_eq_multiplierOp B R r φ _ hP,
          coeff_multiplierOp, hj, ↓reduceIte, symmTwoRadiusMultiplier_def]
        exact ((tendsto_const_nhds.mul hexp_tend).add tendsto_const_nhds).mul tendsto_const_nhds
      have hrhs_tend : Filter.Tendsto
          (fun k : ℕ ↦ ‖L * Complex.exp ((ηs k : ℂ) * Complex.I) + K‖ * P.circleLpNorm q)
          Filter.atTop (𝓝 (‖L * Complex.exp ((η : ℂ) * Complex.I) + K‖ * P.circleLpNorm q)) :=
        (((tendsto_const_nhds.mul hexp_tend).add tendsto_const_nhds).norm).mul tendsto_const_nhds
      exact le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hseq
  · exact symmTwoRadiusPoly_circleLpNorm_le_of_ne B hP hα hβ hr hrR η hq
      (by simpa [Cval, φ] using hC0)

/-- Circle $L^q$-integral form of the conjugate-symmetrized two-radius inequality for $q > 0$:
$\int_0^{2\pi} \bigl|e^{i\eta}(B[P \circ \sigma](e^{i\theta}) + \phi_n B[P \circ \rho](e^{i\theta}))
+ (B[P^* \circ \sigma]^*(e^{i\theta}) + \overline{\phi_n} B[P^* \circ \rho]^*(e^{i\theta}))\bigr|^q
\,d\theta \le \bigl|(R^n + \phi_n r^n)\Lambda_n e^{i\eta} +
(1 + \overline{\phi_n})\overline{\lambda_0}\bigr|^q \int_0^{2\pi} |P(e^{i\theta})|^q \,d\theta$. -/
theorem symmTwoRadiusPoly_rpow_integral_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r)
    (hrR : r < R) (η : ℝ) {q : ℝ} (hq : 0 < q) :
    ∫ θ in (0 : ℝ)..(2 * π),
        ‖(symmTwoRadiusPoly B R r (phiParam n R r α β) η P).eval
          (circleMap 0 1 θ)‖ ^ q ≤
      ‖((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ (phiParam n R r α β)) * starRingEnd ℂ B.c₀‖ ^ q *
        ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q := by
  have hle := symmTwoRadiusPoly_circleLpNorm_le B hP hα hβ hr hrR η hq
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hint_nn : ∀ Q : ℂ[X], 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (circleMap 0 1 θ)‖ ^ q :=
    fun Q ↦ intervalIntegral.integral_nonneg hpi.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hrpow_eq : ∀ Q : ℂ[X], (Q.circleLpNorm q) ^ q =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (circleMap 0 1 θ)‖ ^ q := fun Q ↦ by
    rw [circleLpNorm_def, Real.circleAverage_def, smul_eq_mul,
      ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hpi.le) (hint_nn Q)),
      inv_mul_cancel₀ hq.ne', Real.rpow_one]
  have hpow := Real.rpow_le_rpow (circleLpNorm_nonneg _ q) hle hq.le
  rw [Real.mul_rpow (norm_nonneg _) (circleLpNorm_nonneg P q), hrpow_eq, hrpow_eq] at hpow
  set Cq : ℝ :=
    ‖((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
        Complex.exp ((η : ℂ) * Complex.I) +
      (1 + starRingEnd ℂ (phiParam n R r α β)) * starRingEnd ℂ B.c₀‖ ^ q
  set IP : ℝ := ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q
  have hmul := mul_le_mul_of_nonneg_left hpow hpi.le
  have hlhs_simp :
      2 * π * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        ‖(symmTwoRadiusPoly B R r (phiParam n R r α β) η P).eval
          (circleMap 0 1 θ)‖ ^ q) =
        ∫ θ in (0 : ℝ)..(2 * π),
          ‖(symmTwoRadiusPoly B R r (phiParam n R r α β) η P).eval
            (circleMap 0 1 θ)‖ ^ q := by
    rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
  have hrhs_simp : 2 * π * (Cq * ((2 * π)⁻¹ * IP)) = Cq * IP := by
    field_simp [hpi.ne']
  rwa [hlhs_simp, hrhs_simp] at hmul

/-- Unified Hardy-norm bound for the conjugate-symmetrized two-radius Rahman polynomial for all
$0 \le q < \infty$ (including $q = 0$, the Mahler measure). -/
theorem symmTwoRadiusPoly_circleHardyNorm_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r)
    (hrR : r < R) (η : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (symmTwoRadiusPoly B R r (phiParam n R r α β) η P).circleHardyNorm q ≤
      ‖((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
          Complex.exp ((η : ℂ) * Complex.I) +
        (1 + starRingEnd ℂ (phiParam n R r α β)) * starRingEnd ℂ B.c₀‖ *
        P.circleHardyNorm q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · have h_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (symmTwoRadiusPoly B R r (phiParam n R r α β) η P).circleHardyNorm t ≤
          ‖((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
              Complex.exp ((η : ℂ) * Complex.I) +
            (1 + starRingEnd ℂ (phiParam n R r α β)) * starRingEnd ℂ B.c₀‖ *
            P.circleHardyNorm t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [circleHardyNorm_of_pos _ ht, circleHardyNorm_of_pos _ ht]
      exact symmTwoRadiusPoly_circleLpNorm_le B hP hα hβ hr hrR η ht
    exact le_of_tendsto_of_tendsto
      ((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto
      (tendsto_const_nhds.mul
        ((continuousWithinAt_circleHardyNorm_zero P).mono Set.Ioi_subset_Ici_self).tendsto) h_ev
  · rw [circleHardyNorm_of_pos _ hq_pos, circleHardyNorm_of_pos _ hq_pos]
    exact symmTwoRadiusPoly_circleLpNorm_le B hP hα hβ hr hrR η hq_pos

/-! ### Aziz–Rather Complex Modulus Inequality -/

/-- Complex modulus monotonicity under inward shifting (Lemma `\label{abc}`): for all real
numbers $A, B, C$ with $C \ge 0$ and $B + C \le A$, and every $\gamma \in \mathbb{R}$,
$\bigl|(A - C) e^{i\gamma} + (B + C)\bigr| \le |A e^{i\gamma} + B|$. -/
theorem aziz_rather_norm_add_le {A B C : ℝ} (hC : 0 ≤ C) (hBC : B + C ≤ A) (γ : ℝ) :
    ‖((A - C : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + ((B + C : ℝ) : ℂ)‖ ≤
      ‖(A : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (B : ℂ)‖ := by
  have hsq_diff :
      Complex.normSq ((A : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (B : ℂ)) -
        Complex.normSq (((A - C : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) +
          ((B + C : ℝ) : ℂ)) =
        2 * C * (A - B - C) * (1 - Real.cos γ) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination (2 * A * C - C ^ 2) * Real.cos_sq_add_sin_sq γ
  have hnn : 0 ≤ 2 * C * (A - B - C) * (1 - Real.cos γ) := by
    have hcos : 0 ≤ 1 - Real.cos γ := sub_nonneg.mpr (Real.cos_le_one γ)
    have hABC : 0 ≤ A - B - C := by linarith
    exact mul_nonneg (mul_nonneg (by linarith) hABC) hcos
  have hsq : Complex.normSq (((A - C : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) +
        ((B + C : ℝ) : ℂ)) ≤
      Complex.normSq ((A : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (B : ℂ)) := by
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

end Papers.arxiv_1304_0444

end
