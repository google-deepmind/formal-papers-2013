module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisar. A. Rather, Suhail Gulzar, K. A.
   Thakur, "Zygmund-type inequalities for an operator preserving inequalities between
   polynomials", arXiv:1304.0444, https://arxiv.org/abs/1304.0444. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.CircleModulus
public import PaperLib.Analysis.Polynomial.RahmanOperator

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Operator Definitions, Two-Circle Bounds, and Root Confinement

This module formalizes the core operator and parameter definitions together with the two-circle
ratio bounds and root-confinement lemmas of Nisar A. Rather, Suhail Gulzar, and K. A. Thakur,
*"Zygmund-type inequalities for an operator preserving inequalities between polynomials"*
(`arXiv:1304.0444`) on the canonical carriers `Polynomial.RahmanOperator` and
`Polynomial.circleMinModulus`:

1. **Core definitions**:
   - `Papers.arxiv_1304_0444.phiParam`: the combined dilation–rotation parameter
     $\phi_n(R, r, \alpha, \beta) = \beta \bigl\{ \bigl(\frac{R + 1}{r + 1}\bigr)^n -
     |\alpha| \bigr\} - \alpha$.
   - `Papers.arxiv_1304_0444.twoRadiusRahmanOp`: the two-radius Rahman operator
     $B[P \circ \sigma](z) + \varphi B[P \circ \rho](z)$ with $\sigma(z) = Rz$ and $\rho(z) = rz$,
     for `B : Polynomial.RahmanOperator n`.
   - `Papers.arxiv_1304_0444.azizRatherGap`: the sharpened minimum-modulus deficit
     $\bigl(|R^n + \phi_n r^n| |\Lambda_n| - |1 + \phi_n| |\lambda_0|\bigr) m(P, 1)$, expressed
     using `B.charPoly.eval ((n : ℂ) / 2)`, `B.c₀`, and `P.circleMinModulus 1`.
2. **Two-circle ratio and root-confinement lemmas**:
   - `Papers.arxiv_1304_0444.norm_eval_twoCircle_ge`: two-circle ratio lower bound
     $\bigl(\frac{R + 1}{r + 1}\bigr)^n |P(r z)| \le |P(R z)|$ on $|z| = 1$.
   - `Papers.arxiv_1304_0444.rahmanOperator_roots_norm_le_one`: preservation of root
     confinement to $\{|z| \le 1\}$ under `B : Polynomial.RahmanOperator n`.
   - `Papers.arxiv_1304_0444.norm_pow_add_phiParam_mul_pow_pos`: strict positivity of
     $|R^n + \phi_n(R, r, \alpha, \beta) r^n|$ for $n \ge 1$ and $R > r \ge 1$.
   - `Papers.arxiv_1304_0444.twoRadiusRahmanOp_all_roots_lt_one`: open-disk root confinement
     for $B[f \circ \sigma] + \phi_n(R, r, \alpha, \beta) B[f \circ \rho]$.

## Main declarations

- `Papers.arxiv_1304_0444.phiParam`, `Papers.arxiv_1304_0444.phiParam_def`,
  `Papers.arxiv_1304_0444.phiParam_zero`, `Papers.arxiv_1304_0444.phiParam_zero_zero`,
  `Papers.arxiv_1304_0444.conj_phiParam`.
- `Papers.arxiv_1304_0444.twoRadiusRahmanOp`, `Papers.arxiv_1304_0444.twoRadiusRahmanOp_def`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_add`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_smul`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_X_pow`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_one`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_id`.
- `Papers.arxiv_1304_0444.azizRatherGap`, `Papers.arxiv_1304_0444.azizRatherGap_def`,
  `Papers.arxiv_1304_0444.azizRatherGap_beta_zero`,
  `Papers.arxiv_1304_0444.azizRatherGap_id`.
- `Papers.arxiv_1304_0444.coeff_comp_C_mul_X`,
  `Papers.arxiv_1304_0444.degree_comp_C_mul_X_le`,
  `Papers.arxiv_1304_0444.degree_C_mul_le`.
- `Papers.arxiv_1304_0444.norm_eval_twoCircle_ge`,
  `Papers.arxiv_1304_0444.rahmanOperator_roots_norm_le_one`,
  `Papers.arxiv_1304_0444.norm_pow_add_phiParam_mul_pow_pos`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_all_roots_lt_one`.

## Source correspondence

- `main.tex` (`arXiv:1304.0444`):
  - Section 1: `phiParam`, `twoRadiusRahmanOp`,
    `azizRatherGap` (with $m(P, 1)$ = `P.circleMinModulus 1`, $\Lambda_n$ =
    `B.charPoly.eval ((n : ℂ) / 2)`, $\lambda_0$ = `B.c₀`).
  - Section 2, Lemma `\label{l1}`: `norm_eval_twoCircle_ge`.
  - Section 2, Lemma `\label{l2}`: `rahmanOperator_roots_norm_le_one`.
  - Section 2, root-confinement step of Lemma `\label{l3}`: `norm_pow_add_phiParam_mul_pow_pos`,
    `twoRadiusRahmanOp_all_roots_lt_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Real Topology
open Polynomial

namespace Papers.arxiv_1304_0444

/-! ### Core Definitions and Algebraic Identities -/

/-- The parameter $\phi_n(R, r, \alpha, \beta) :=
\beta \bigl\{ \bigl(\frac{R + 1}{r + 1}\bigr)^n - |\alpha| \bigr\} - \alpha$. -/
def phiParam (n : ℕ) (R r : ℝ) (α β : ℂ) : ℂ :=
  β * (((((R + 1) / (r + 1) : ℝ) ^ n : ℝ) : ℂ) - (‖α‖ : ℂ)) - α

/-- Unfolding equation for `phiParam`. -/
theorem phiParam_def (n : ℕ) (R r : ℝ) (α β : ℂ) :
    phiParam n R r α β =
      β * (((((R + 1) / (r + 1) : ℝ) ^ n : ℝ) : ℂ) - (‖α‖ : ℂ)) - α := by rfl

/-- When $\beta = 0$, `phiParam n R r α 0 = -α`. -/
@[simp, grind =]
theorem phiParam_zero (n : ℕ) (R r : ℝ) (α : ℂ) :
    phiParam n R r α 0 = -α := by
  simp [phiParam_def]

/-- When $\alpha = 0$ and $\beta = 0$, `phiParam n R r 0 0 = 0`. -/
theorem phiParam_zero_zero (n : ℕ) (R r : ℝ) :
    phiParam n R r 0 0 = 0 := by
  simp [phiParam_def]

/-- Complex conjugation identity for `phiParam`:
$\overline{\phi_n(R, r, \alpha, \beta)} = \phi_n(R, r, \overline{\alpha}, \overline{\beta})$. -/
@[simp, grind =]
theorem conj_phiParam (n : ℕ) (R r : ℝ) (α β : ℂ) :
    starRingEnd ℂ (phiParam n R r α β) =
      phiParam n R r (starRingEnd ℂ α) (starRingEnd ℂ β) := by
  simp only [phiParam_def, map_sub, map_mul, Complex.conj_ofReal, Complex.norm_conj]

/-- The two-radius Rahman operator sending $P(z)$ to
$B[P \circ \sigma](z) + \varphi B[P \circ \rho](z)$, where $\sigma(z) = Rz$ and
$\rho(z) = rz$. -/
def twoRadiusRahmanOp {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (P : ℂ[X]) : ℂ[X] :=
  B (P.comp (C (R : ℂ) * X)) + C φ * B (P.comp (C (r : ℂ) * X))

/-- Unfolding equation for `twoRadiusRahmanOp`. -/
theorem twoRadiusRahmanOp_def {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) (P : ℂ[X]) :
    twoRadiusRahmanOp B R r φ P =
      B (P.comp (C (R : ℂ) * X)) + C φ * B (P.comp (C (r : ℂ) * X)) := by rfl

/-- Additivity of `twoRadiusRahmanOp` in the polynomial argument. -/
@[simp, grind =]
theorem twoRadiusRahmanOp_add {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ)
    (P Q : ℂ[X]) :
    twoRadiusRahmanOp B R r φ (P + Q) =
      twoRadiusRahmanOp B R r φ P + twoRadiusRahmanOp B R r φ Q := by
  simp only [twoRadiusRahmanOp_def, add_comp, map_add, mul_add]
  ring

/-- Scalar homogeneity of `twoRadiusRahmanOp` in the polynomial argument. -/
@[simp, grind =]
theorem twoRadiusRahmanOp_smul {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ c : ℂ)
    (P : ℂ[X]) :
    twoRadiusRahmanOp B R r φ (c • P) = c • twoRadiusRahmanOp B R r φ P := by
  simp only [twoRadiusRahmanOp_def, smul_eq_C_mul, mul_comp, C_comp]
  rw [← smul_eq_C_mul c, ← smul_eq_C_mul c, map_smul, map_smul, smul_eq_C_mul, smul_eq_C_mul]
  ring

/-- Action of `twoRadiusRahmanOp` on the monomial $X^n$:
$B[\sigma(z)^n] + \varphi B[\rho(z)^n] = (R^n + \varphi r^n) \Lambda_n z^n$. -/
@[simp, grind =]
theorem twoRadiusRahmanOp_X_pow {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) :
    twoRadiusRahmanOp B R r φ (X ^ n) =
      C (((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2)) * X ^ n := by
  have hpow : ∀ t : ℂ, (X ^ n : ℂ[X]).comp (C t * X) = C (t ^ n) * X ^ n := fun t ↦ by
    rw [pow_comp, X_comp, mul_pow, ← C_pow]
  have hscale : ∀ t : ℂ,
      B (C (t ^ n) * X ^ n) = C (t ^ n * B.charPoly.eval ((n : ℂ) / 2)) * X ^ n := fun t ↦ by
    rw [← smul_eq_C_mul, map_smul, B.apply_X_pow_self, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  rw [twoRadiusRahmanOp_def, hpow (R : ℂ), hpow (r : ℂ), hscale (R : ℂ), hscale (r : ℂ),
    ← mul_assoc, ← C_mul, ← add_mul, ← C_add]
  congr 2
  ring

/-- Action of `twoRadiusRahmanOp` on constants $1 \in \mathbb{C}[X]$:
$B[1] + \varphi B[1] = (1 + \varphi) \lambda_0$. -/
@[simp, grind =]
theorem twoRadiusRahmanOp_one {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (φ : ℂ) :
    twoRadiusRahmanOp B R r φ 1 = C ((1 + φ) * B.c₀) := by
  simp only [twoRadiusRahmanOp_def, one_comp, B.apply_one, ← C_mul, ← C_add]
  congr 1
  ring

/-- Specialization of `twoRadiusRahmanOp` to the identity operator `RahmanOperator.id n`. -/
@[simp, grind =]
theorem twoRadiusRahmanOp_id (n : ℕ) (R r : ℝ) (φ : ℂ) (P : ℂ[X]) :
    twoRadiusRahmanOp (RahmanOperator.id n) R r φ P =
      P.comp (C (R : ℂ) * X) + C φ * P.comp (C (r : ℂ) * X) := by
  simp [twoRadiusRahmanOp_def]

/-- The Aziz–Rather minimum-modulus gap:
$\bigl(|R^n + \phi_n r^n| |\Lambda_n| - |1 + \phi_n| |\lambda_0|\bigr) m(P, 1)$. -/
def azizRatherGap {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (α β : ℂ) (P : ℂ[X]) : ℝ :=
  (‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ * ‖B.charPoly.eval ((n : ℂ) / 2)‖ -
    ‖1 + phiParam n R r α β‖ * ‖B.c₀‖) * P.circleMinModulus 1

/-- Unfolding equation for `azizRatherGap`. -/
theorem azizRatherGap_def {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (α β : ℂ) (P : ℂ[X]) :
    azizRatherGap B R r α β P =
      (‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ * ‖B.charPoly.eval ((n : ℂ) / 2)‖ -
        ‖1 + phiParam n R r α β‖ * ‖B.c₀‖) * P.circleMinModulus 1 := by rfl

/-- When $\beta = 0$, the Aziz–Rather gap simplifies to
$\bigl(|R^n - \alpha r^n| |\Lambda_n| - |1 - \alpha| |\lambda_0|\bigr) m(P, 1)$. -/
theorem azizRatherGap_beta_zero {n : ℕ} (B : RahmanOperator n) (R r : ℝ) (α : ℂ)
    (P : ℂ[X]) :
    azizRatherGap B R r α 0 P =
      (‖(R : ℂ) ^ n - α * (r : ℂ) ^ n‖ * ‖B.charPoly.eval ((n : ℂ) / 2)‖ -
        ‖1 - α‖ * ‖B.c₀‖) * P.circleMinModulus 1 := by
  simp only [azizRatherGap_def, phiParam_zero, neg_mul, ← sub_eq_add_neg]

/-- Specialization of `azizRatherGap` to the identity operator `RahmanOperator.id n`. -/
@[simp, grind =]
theorem azizRatherGap_id (n : ℕ) (R r : ℝ) (α β : ℂ) (P : ℂ[X]) :
    azizRatherGap (RahmanOperator.id n) R r α β P =
      (‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ - ‖1 + phiParam n R r α β‖) *
        P.circleMinModulus 1 := by
  have hev : (RahmanOperator.id n).charPoly.eval ((n : ℂ) / 2) = 1 := by
    simp [RahmanOperator.eval_charPoly]
  simp [azizRatherGap_def, hev]

/-! ### Dilation Coefficient and Degree Lemmas -/

/-- Coefficient formula for scaling a polynomial argument by a complex constant:
`(p.comp (C c * X)).coeff k = p.coeff k * c ^ k`. -/
theorem coeff_comp_C_mul_X (p : ℂ[X]) (c : ℂ) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial m a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul,
      coeff_X_pow, coeff_monomial]
    by_cases h : m = k
    · subst h; simp
    · simp [Ne.symm h]

/-- Scaling the variable by a complex constant does not increase polynomial degree. -/
theorem degree_comp_C_mul_X_le (p : ℂ[X]) (c : ℂ) :
    (p.comp (C c * X)).degree ≤ p.degree := by
  refine (degree_le_iff_coeff_zero _ _).mpr fun k hk ↦ ?_
  rw [coeff_comp_C_mul_X, coeff_eq_zero_of_degree_lt hk, zero_mul]

/-- Multiplication by a constant polynomial does not increase polynomial degree. -/
theorem degree_C_mul_le (c : ℂ) (p : ℂ[X]) : (C c * p).degree ≤ p.degree := by
  rw [← smul_eq_C_mul]
  exact degree_smul_le c p

/-! ### Two-Circle Ratio Bound and Closed-Disk Root Preservation -/

private lemma norm_phiParam_le (n : ℕ) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R)
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ‖phiParam n R r α β‖ ≤ ((R + 1) / (r + 1)) ^ n := by
  have hr1 : 0 < r + 1 := by linarith
  have hge1 : (1 : ℝ) ≤ ((R + 1) / (r + 1)) ^ n := by
    refine one_le_pow₀ ?_
    rw [le_div_iff₀ hr1]
    linarith
  have hsub_nn : 0 ≤ ((R + 1) / (r + 1)) ^ n - ‖α‖ := sub_nonneg.mpr (hα.trans hge1)
  have hsub_eq : ((((((R + 1) / (r + 1) : ℝ) ^ n : ℝ) : ℂ) - (‖α‖ : ℂ))) =
      ((((((R + 1) / (r + 1) : ℝ) ^ n - ‖α‖ : ℝ) : ℂ))) := by
    push_cast; rfl
  calc
    ‖phiParam n R r α β‖
        = ‖β * (((((R + 1) / (r + 1) : ℝ) ^ n : ℝ) : ℂ) - (‖α‖ : ℂ)) + (-α)‖ := by
            simp only [phiParam_def, sub_eq_add_neg]
    _ ≤ ‖β * (((((R + 1) / (r + 1) : ℝ) ^ n : ℝ) : ℂ) - (‖α‖ : ℂ))‖ + ‖-α‖ :=
            norm_add_le _ _
    _ = ‖β‖ * (((R + 1) / (r + 1)) ^ n - ‖α‖) + ‖α‖ := by
            rw [norm_mul, norm_neg, hsub_eq, Complex.norm_real, Real.norm_of_nonneg hsub_nn]
    _ ≤ 1 * (((R + 1) / (r + 1)) ^ n - ‖α‖) + ‖α‖ := by
            gcongr
    _ = ((R + 1) / (r + 1)) ^ n := by ring

/-- Two-circle ratio lower bound (Lemma `\label{l1}`): if $P \in \mathbb{C}[X]$ has degree $n$
and all its zeros in $\{|z| \le 1\}$, then for all $R \ge r \ge 1$ and $|z| = 1$,
$\bigl(\frac{R + 1}{r + 1}\bigr)^n |P(r z)| \le |P(R z)|$. -/
theorem norm_eval_twoCircle_ge {n : ℕ} {P : ℂ[X]} (hP : P.degree = n)
    (hP_roots : ∀ ζ : ℂ, P.IsRoot ζ → ‖ζ‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ((R + 1) / (r + 1)) ^ n * ‖P.eval ((r : ℂ) * z)‖ ≤ ‖P.eval ((R : ℂ) * z)‖ :=
  pow_div_mul_norm_eval_le_norm_eval hP zero_le_one (zero_le_one.trans hr) hrR
    (by nlinarith) (by linarith) hP_roots hz

/-- Closed-disk root preservation for Rahman $\mathcal{B}_n$ operators (Lemma `\label{l2}`):
if `B : Polynomial.RahmanOperator n` with `B.charPoly ≠ 0` (automatic for $n \ge 1$ and equivalent
to `B.c₀ ≠ 0` when $n = 0$), $P \in \mathbb{C}[X]$ has degree $n$, and all zeros of $P$ lie in
$\{|z| \le 1\}$, then all zeros of $B[P]$ also lie in $\{|z| \le 1\}$. -/
theorem rahmanOperator_roots_norm_le_one {n : ℕ} (B : RahmanOperator n)
    (hchar : B.charPoly ≠ 0) {P : ℂ[X]} (hP : P.degree = n)
    (hP_roots : ∀ z : ℂ, P.IsRoot z → ‖z‖ ≤ 1) :
    ∀ z : ℂ, (B P).IsRoot z → ‖z‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro z hz
    have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
    have hPc : P = C (P.coeff 0) := eq_C_of_degree_eq_zero hP
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP0 (by rw [hPc, h, C_0])
    have hBc₀ : B.c₀ ≠ 0 := fun hc ↦ by
      rw [RahmanOperator.charPoly_def, rahmanCharPoly_zero_left, hc, C_0] at hchar
      exact hchar rfl
    rw [hPc, IsRoot.def, B.apply_C, eval_C] at hz
    exact absurd hz (mul_ne_zero hBc₀ hc0)
  · exact fun z hz ↦ B.norm_le_of_eval_apply_eq_zero hn hP hP_roots hz

/-! ### Open-Disk Root Confinement -/

/-- Strict positivity of the leading two-radius combination `‖R^n + φ r^n‖` for `n ≥ 1`,
`R > r ≥ 1`, `‖α‖ ≤ 1`, and `‖β‖ ≤ 1`. -/
theorem norm_pow_add_phiParam_mul_pow_pos {n : ℕ} (hn : 1 ≤ n)
    {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    0 < ‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hR_pos : 0 < R := lt_of_lt_of_le hr_pos hrR.le
  have hratio_lt : (R + 1) / (r + 1) < R / r := by
    rw [div_lt_div_iff₀ (by linarith) hr_pos]
    nlinarith
  have hpow_lt : ((R + 1) / (r + 1)) ^ n < (R / r) ^ n :=
    pow_lt_pow_left₀ hratio_lt (by positivity) (by omega)
  have hphi_lt : ‖phiParam n R r α β‖ * r ^ n < R ^ n := by
    calc
      ‖phiParam n R r α β‖ * r ^ n ≤ ((R + 1) / (r + 1)) ^ n * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_phiParam_le n hr hrR.le hα hβ) (pow_nonneg hr_pos.le n)
      _ < (R / r) ^ n * r ^ n :=
        mul_lt_mul_of_pos_right hpow_lt (pow_pos hr_pos n)
      _ = R ^ n := by rw [div_pow, div_mul_cancel₀ _ (pow_pos hr_pos n).ne']
  have hrev : R ^ n - ‖phiParam n R r α β‖ * r ^ n ≤
      ‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ := by
    calc
      R ^ n - ‖phiParam n R r α β‖ * r ^ n
          = ‖(R : ℂ) ^ n‖ - ‖-(phiParam n R r α β * (r : ℂ) ^ n)‖ := by
              rw [norm_pow, norm_neg, norm_mul, norm_pow, Complex.norm_real,
                Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Real.norm_of_nonneg hr_pos.le]
      _ ≤ ‖(R : ℂ) ^ n - -(phiParam n R r α β * (r : ℂ) ^ n)‖ := norm_sub_norm_le _ _
      _ = ‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ := by rw [sub_neg_eq_add]
  linarith

private lemma twoRadiusBase_all_roots_lt_one {n : ℕ} {f : ℂ[X]} (hf : f.degree = n)
    (hf_roots : ∀ ζ : ℂ, f.IsRoot ζ → ‖ζ‖ ≤ 1) (h_inner : ∃ ζ : ℂ, f.IsRoot ζ ∧ ‖ζ‖ < 1)
    {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    (f.comp (C (R : ℂ) * X) + C (phiParam n R r α β) * f.comp (C (r : ℂ) * X)).degree = n ∧
      ∀ z : ℂ, (f.comp (C (R : ℂ) * X) +
        C (phiParam n R r α β) * f.comp (C (r : ℂ) * X)).IsRoot z → ‖z‖ < 1 := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  have hn_pos : 1 ≤ n := by
    obtain ⟨ζ₀, hζ₀_root, _⟩ := h_inner
    by_contra! hn0
    have hn0' : n = 0 := by omega
    subst hn0'
    have hPc : f = C (f.coeff 0) := eq_C_of_degree_eq_zero hf
    have hc0 : f.coeff 0 ≠ 0 := fun h ↦ hf0 (by rw [hPc, h, C_0])
    rw [hPc, IsRoot.def, eval_C] at hζ₀_root
    exact hc0 hζ₀_root
  set φ : ℂ := phiParam n R r α β
  set T : ℂ[X] := f.comp (C (R : ℂ) * X) + C φ * f.comp (C (r : ℂ) * X)
  have hf_nat : f.natDegree = n := natDegree_eq_of_degree_eq_some hf
  have hT_deg : T.degree = n := by
    have hT_le : T.degree ≤ n :=
      (degree_add_le _ _).trans <| max_le ((degree_comp_C_mul_X_le f _).trans hf.le)
        ((degree_C_mul_le φ _).trans ((degree_comp_C_mul_X_le f _).trans hf.le))
    have hT_coeff : T.coeff n ≠ 0 := by
      rw [coeff_add, coeff_C_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
      have heq : f.coeff n * (R : ℂ) ^ n + φ * (f.coeff n * (r : ℂ) ^ n) =
          f.coeff n * ((R : ℂ) ^ n + φ * (r : ℂ) ^ n) := by ring
      rw [heq, mul_ne_zero_iff]
      refine ⟨by rw [← hf_nat]; exact leadingCoeff_ne_zero.mpr hf0, ?_⟩
      exact norm_pos_iff.mp (norm_pow_add_phiParam_mul_pow_pos hn_pos hr hrR hα hβ)
    exact le_antisymm hT_le (le_degree_of_ne_zero hT_coeff)
  refine ⟨hT_deg, fun z hz ↦ ?_⟩
  by_contra! hz1
  have hstrict := pow_div_mul_norm_eval_lt_norm_eval_of_exists_root_lt_of_one_le_norm hf zero_lt_one
    hr hrR hf_roots h_inner hz1
  rw [add_comm 1 r] at hstrict
  have hφ : ‖φ‖ ≤ ((R + 1) / (r + 1)) ^ n := norm_phiParam_le n hr hrR.le hα hβ
  have hmul : ‖φ * f.eval ((r : ℂ) * z)‖ < ‖f.eval ((R : ℂ) * z)‖ := by
    calc
      ‖φ * f.eval ((r : ℂ) * z)‖ = ‖φ‖ * ‖f.eval ((r : ℂ) * z)‖ := norm_mul _ _
      _ ≤ ((R + 1) / (r + 1)) ^ n * ‖f.eval ((r : ℂ) * z)‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ < ‖f.eval ((R : ℂ) * z)‖ := hstrict
  have hev : T.eval z = 0 := hz
  simp only [T, eval_add, eval_mul, eval_C, eval_comp, eval_X] at hev
  have heq : f.eval ((R : ℂ) * z) = -(φ * f.eval ((r : ℂ) * z)) := eq_neg_of_add_eq_zero_left hev
  have hnorm_eq : ‖f.eval ((R : ℂ) * z)‖ = ‖φ * f.eval ((r : ℂ) * z)‖ := by
    rw [heq, norm_neg]
  linarith

private lemma max_norm_roots_lt_one {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]}
    (hG_deg : G.degree = (n : WithBot ℕ)) (hroots_lt : ∀ w : ℂ, G.eval w = 0 → ‖w‖ < 1) :
    ∃ k₀ : ℝ, k₀ < 1 ∧ ∀ w : ℂ, G.eval w = 0 → ‖w‖ ≤ k₀ := by
  classical
  have hG0 : G ≠ 0 := ne_zero_of_degree_gt (by rw [hG_deg]; exact WithBot.bot_lt_coe n)
  have hcard : 0 < G.roots.card := by
    rw [← (IsAlgClosed.splits G).natDegree_eq_card_roots, natDegree_eq_of_degree_eq_some hG_deg]
    omega
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  let S : Finset ℝ := G.roots.toFinset.image norm
  have hS_ne : S.Nonempty :=
    ⟨‖r₀‖, Finset.mem_image.mpr ⟨r₀, Multiset.mem_toFinset.mpr hr₀, rfl⟩⟩
  refine ⟨S.max' hS_ne, ?_, fun w hw ↦ ?_⟩
  · obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp (S.max'_mem hS_ne)
    rw [← hw_eq]
    exact hroots_lt w ((mem_roots hG0).mp (Multiset.mem_toFinset.mp hw_mem))
  · exact Finset.le_max' S ‖w‖
      (Finset.mem_image.mpr ⟨w, Multiset.mem_toFinset.mpr ((mem_roots hG0).mpr hw), rfl⟩)

/-- If $f \in \mathbb{C}[X]$ has degree $n$, all its zeros in $\{|z| \le 1\}$, and at least one
zero in $\{|z| < 1\}$, then for all $R > r \ge 1$, $|\alpha| \le 1$, $|\beta| \le 1$, and
`B : Polynomial.RahmanOperator n`, all zeros of
$B[f \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[f \circ \rho](z)$ lie in $\{|z| < 1\}$. -/
theorem twoRadiusRahmanOp_all_roots_lt_one {n : ℕ} (B : RahmanOperator n) {f : ℂ[X]}
    (hf : f.degree = n) (hf_roots : ∀ ζ : ℂ, f.IsRoot ζ → ‖ζ‖ ≤ 1)
    (h_inner : ∃ ζ : ℂ, f.IsRoot ζ ∧ ‖ζ‖ < 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R)
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    (twoRadiusRahmanOp B R r (phiParam n R r α β) f).degree = n ∧
      ∀ z : ℂ, (twoRadiusRahmanOp B R r (phiParam n R r α β) f).IsRoot z → ‖z‖ < 1 := by
  have hn_pos : 1 ≤ n := by
    obtain ⟨ζ₀, hζ₀_root, _⟩ := h_inner
    by_contra! hn0
    have hn0' : n = 0 := by omega
    subst hn0'
    have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
    have hPc : f = C (f.coeff 0) := eq_C_of_degree_eq_zero hf
    have hc0 : f.coeff 0 ≠ 0 := fun h ↦ hf0 (by rw [hPc, h, C_0])
    rw [hPc, IsRoot.def, eval_C] at hζ₀_root
    exact hc0 hζ₀_root
  have hT_eq : twoRadiusRahmanOp B R r (phiParam n R r α β) f =
      B (f.comp (C (R : ℂ) * X) + C (phiParam n R r α β) * f.comp (C (r : ℂ) * X)) := by
    simp only [twoRadiusRahmanOp_def, map_add, ← smul_eq_C_mul, map_smul]
  rw [hT_eq]
  obtain ⟨hT_deg, hT_roots⟩ := twoRadiusBase_all_roots_lt_one hf hf_roots h_inner hr hrR hα hβ
  obtain ⟨k₀, hk₀_lt, hk₀_le⟩ := max_norm_roots_lt_one hn_pos hT_deg hT_roots
  exact ⟨B.degree_apply_eq hn_pos hT_deg, fun z hz ↦
    (B.norm_le_of_eval_apply_eq_zero hn_pos hT_deg hk₀_le hz).trans_lt hk₀_lt⟩

end Papers.arxiv_1304_0444

end
