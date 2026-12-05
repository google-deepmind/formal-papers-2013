module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, "From Discrete Time Quantum
   Walk to Continuous Time Quantum Walk in Limit Distribution", arXiv:1307.3384 (v1),
   https://arxiv.org/abs/1307.3384v1, DOI: https://doi.org/10.1166/jctn.2013.3097. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Papers.arxiv_1307_3384.KonnoDensity
public import Papers.arxiv_1307_3384.WalkDefs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Konno Weak Limit Theorem for Homogeneous Quantum Walks

Formalization of Section 3 (Theorem 3.1, Equation (7)) of Yutaka Shikano (`arXiv:1307.3384v1`,
standard Lean axioms only): for any homogeneous `U(2)` coin `C` with `0 < ‖C 0 0‖ < 1` and unit
initial coin state `φ₀`, `X_t / t` converges weakly and in distribution to
`konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀)`. Main declarations: `konnoDetHalf`,
`konnoPhaseShift`, `konnoEigval`, `konnoProj`, `dtqwFourierStep_pow_eq`,
`hasDerivAt_konnoEigval`, `tendsto_charFun_dtqwRealMeasure_div`, `konno_weak_limit`, and
`konno_tendstoInDistribution`.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_1307_3384

/-! ### Normalized Coin Parameters and Phase Shift -/

/-- Square root `δ = exp(i arg(det C) / 2)` of `det C` for `C ∈ U(2)`. -/
def konnoDetHalf (C : Matrix.unitaryGroup (Fin 2) ℂ) : ℂ :=
  Complex.exp (Complex.I * (Complex.arg (C : Matrix (Fin 2) (Fin 2) ℂ).det / 2 : ℂ))

theorem konnoDetHalf_def : konnoDetHalf = fun C : Matrix.unitaryGroup (Fin 2) ℂ =>
    Complex.exp (Complex.I * (Complex.arg (C : Matrix (Fin 2) (Fin 2) ℂ).det / 2 : ℂ)) := by rfl

@[simp] theorem konnoDetHalf_apply (C : Matrix.unitaryGroup (Fin 2) ℂ) : konnoDetHalf C =
    Complex.exp (Complex.I * (Complex.arg (C : Matrix (Fin 2) (Fin 2) ℂ).det / 2 : ℂ)) := by rfl

/-- Angular phase shift `k₀ = arg((C₀₀ / |C₀₀|) * star δ)` normalizing the coin phase. -/
def konnoPhaseShift (C : Matrix.unitaryGroup (Fin 2) ℂ) : ℝ :=
  Complex.arg ((C 0 0 / (‖C 0 0‖ : ℂ)) * star (konnoDetHalf C))

theorem konnoPhaseShift_def : konnoPhaseShift = fun C : Matrix.unitaryGroup (Fin 2) ℂ =>
    Complex.arg ((C 0 0 / (‖C 0 0‖ : ℂ)) * star (konnoDetHalf C)) := by rfl

@[simp] theorem konnoPhaseShift_apply (C : Matrix.unitaryGroup (Fin 2) ℂ) : konnoPhaseShift C =
    Complex.arg ((C 0 0 / (‖C 0 0‖ : ℂ)) * star (konnoDetHalf C)) := by rfl

private lemma norm_konnoDetHalf (C : Matrix.unitaryGroup (Fin 2) ℂ) : ‖konnoDetHalf C‖ = 1 := by
  rw [konnoDetHalf_apply, mul_comm]; simpa [Complex.ofReal_div] using
    Complex.norm_exp_ofReal_mul_I (Complex.arg (C : Matrix (Fin 2) (Fin 2) ℂ).det / 2)

private lemma konnoDetHalf_ne_zero (C : Matrix.unitaryGroup (Fin 2) ℂ) : konnoDetHalf C ≠ 0 := by
  rw [konnoDetHalf_apply]; exact Complex.exp_ne_zero _

private lemma konnoDetHalf_mul_star (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    konnoDetHalf C * star (konnoDetHalf C) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_konnoDetHalf]; norm_num

private lemma konnoDetHalf_sq (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    konnoDetHalf C ^ 2 = (C : Matrix (Fin 2) (Fin 2) ℂ).det := by
  rw [konnoDetHalf_apply, ← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.I *
      (Complex.arg (C : Matrix (Fin 2) (Fin 2) ℂ).det / 2 : ℂ)) =
      (Complex.arg (C : Matrix (Fin 2) (Fin 2) ℂ).det : ℂ) * Complex.I by push_cast; ring]
  have h := Complex.norm_mul_exp_arg_mul_I (C : Matrix (Fin 2) (Fin 2) ℂ).det
  rwa [unitary_finTwo_norm_det, Complex.ofReal_one, one_mul] at h

private lemma star_cexp_I_real (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [RCLike.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]

private lemma exp_I_mul_konnoPhaseShift (C : Matrix.unitaryGroup (Fin 2) ℂ) (ha₀ : 0 < ‖C 0 0‖) :
    Complex.exp (Complex.I * (konnoPhaseShift C : ℂ)) =
      (C 0 0 / (‖C 0 0‖ : ℂ)) * star (konnoDetHalf C) := by
  let w : ℂ := (C 0 0 / (‖C 0 0‖ : ℂ)) * star (konnoDetHalf C)
  have hw : ‖w‖ = 1 := by simp only [w, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha₀, norm_star, norm_konnoDetHalf, mul_one, div_self ha₀.ne']
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at h; simpa [w, mul_comm] using h

private lemma dtqwFourierStep_negOne_zero_zero (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (ha₀ : 0 < ‖C 0 0‖) (k : ℝ) : dtqwFourierStep C (-1) k 0 0 = (‖C 0 0‖ : ℂ) *
    konnoDetHalf C * Complex.exp (Complex.I * ((k + konnoPhaseShift C : ℝ) : ℂ)) := by
  rw [dtqwFourierStep_zero, Complex.ofReal_add, mul_add, Complex.exp_add,
    exp_I_mul_konnoPhaseShift C ha₀]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg, neg_neg]
  have hr : (‖C 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  field_simp [hr]; linear_combination -(C 0 0) * konnoDetHalf_mul_star C

private lemma dtqwFourierStep_negOne_one_one (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (ha₀ : 0 < ‖C 0 0‖) (k : ℝ) : dtqwFourierStep C (-1) k 1 1 = (‖C 0 0‖ : ℂ) *
    konnoDetHalf C * Complex.exp (-(Complex.I * ((k + konnoPhaseShift C : ℝ) : ℂ))) := by
  rw [dtqwFourierStep_one, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add,
    (unitary_finTwo_secondRow C).2, ← konnoDetHalf_sq C]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg]
  have hconj := congrArg star (exp_I_mul_konnoPhaseShift C ha₀)
  rw [star_cexp_I_real, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj, ← Complex.star_def] at hconj
  rw [hconj]; have hr : (‖C 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  field_simp [hr]

/-! ### Eigenvalues and Spectral Projectors of `dtqwFourierStep C (-1) k` -/

/-- Unitary eigenvalue `λ_±(k) = δ (r cos(k + k₀) ± i √(1 - r² cos²(k + k₀)))` of
`dtqwFourierStep C (-1) k`, for sign `sgnSign ∈ {1, -1}`. -/
def konnoEigval (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgnSign k : ℝ) : ℂ :=
  konnoDetHalf C * ((‖C 0 0‖ * Real.cos (k + konnoPhaseShift C) : ℂ) + (sgnSign : ℂ) *
    Complex.I * (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ))

theorem konnoEigval_def : konnoEigval = fun (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (sgnSign k : ℝ) => konnoDetHalf C * ((‖C 0 0‖ * Real.cos (k + konnoPhaseShift C) : ℂ) +
      (sgnSign : ℂ) * Complex.I *
        (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ)) := by rfl

@[simp] theorem konnoEigval_apply (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgnSign k : ℝ) :
    konnoEigval C sgnSign k = konnoDetHalf C * ((‖C 0 0‖ * Real.cos (k + konnoPhaseShift C) : ℂ) +
      (sgnSign : ℂ) * Complex.I *
        (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ)) := by rfl

/-- Orthogonal spectral projector `P_±(k)` onto the `λ_±(k)` eigenspace of
`dtqwFourierStep C (-1) k` without eigenvector denominators. -/
def konnoProj (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgnSign k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * (sgnSign : ℂ) * Complex.I * konnoDetHalf C *
    (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ))⁻¹ •
    ((dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) -
      konnoEigval C (-sgnSign) k • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem konnoProj_def : konnoProj = fun (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgnSign k : ℝ) =>
    (2 * (sgnSign : ℂ) * Complex.I * konnoDetHalf C *
      (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ))⁻¹ •
      ((dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) -
        konnoEigval C (-sgnSign) k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

@[simp] theorem konnoProj_apply (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgnSign k : ℝ) :
    konnoProj C sgnSign k = (2 * (sgnSign : ℂ) * Complex.I * konnoDetHalf C *
      (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ))⁻¹ •
      ((dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) -
        konnoEigval C (-sgnSign) k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

private lemma one_sub_norm_sq_cos_sq_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    0 < 1 - r ^ 2 * Real.cos φ ^ 2 := by
  have : r ^ 2 < 1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left (Real.cos_sq_le_one φ) (sq_nonneg r)]

private lemma cexp_mul_I_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma cexp_neg_mul_I_real (x : ℝ) : Complex.exp (-(Complex.I * (x : ℂ))) =
    (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  rw [show -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    cexp_mul_I_real, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma norm_konnoEigval {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₁ : ‖C 0 0‖ < 1)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) : ‖konnoEigval C ε k‖ = 1 := by
  set φ := k + konnoPhaseShift C
  let u : ℂ := ((‖C 0 0‖ * Real.cos φ : ℝ) : ℂ) +
    ((ε * Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos φ ^ 2) : ℝ) : ℂ) * Complex.I
  have hsq : ‖u‖ ^ 2 = 1 := by
    have hs := Real.sq_sqrt (one_sub_norm_sq_cos_sq_pos (norm_nonneg _) ha₁ φ).le
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [← Complex.normSq_eq_norm_sq]
    simp only [u, Complex.normSq_add_mul_I, mul_pow, hs, hε2, one_mul]; ring
  rw [show konnoEigval C ε k = konnoDetHalf C * u by
      rw [konnoEigval_apply]; dsimp [u, φ]; push_cast; ring,
    norm_mul, norm_konnoDetHalf, one_mul]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])

private lemma star_konnoEigval_mul {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₁ : ‖C 0 0‖ < 1)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) :
    star (konnoEigval C ε k) * konnoEigval C ε k = 1 := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_konnoEigval ha₁ hε k]; norm_num

private lemma konnoEigval_plus_mul_minus {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₁ : ‖C 0 0‖ < 1)
    (k : ℝ) : konnoEigval C 1 k * konnoEigval C (-1) k = (C : Matrix (Fin 2) (Fin 2) ℂ).det := by
  set r := ‖C 0 0‖; set φ := k + konnoPhaseShift C
  have hs_sq : ((Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) : ℝ) : ℂ) ^ 2 =
      1 - (r : ℂ) ^ 2 * (Real.cos φ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (one_sub_norm_sq_cos_sq_pos (norm_nonneg _) ha₁ φ).le
  rw [konnoEigval_apply, konnoEigval_apply, ← konnoDetHalf_sq C]
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul]
  calc _ = konnoDetHalf C ^ 2 * ((r * (Real.cos φ : ℂ)) ^ 2 +
          (Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) : ℂ) ^ 2) := by ring_nf; rw [Complex.I_sq]; ring
    _ = konnoDetHalf C ^ 2 := by rw [hs_sq]; ring

private lemma konnoEigval_plus_add_minus (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (ha₀ : 0 < ‖C 0 0‖) (k : ℝ) : konnoEigval C 1 k + konnoEigval C (-1) k =
    (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 +
      (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
  rw [dtqwFourierStep_negOne_zero_zero C ha₀ k, dtqwFourierStep_negOne_one_one C ha₀ k,
    konnoEigval_apply, konnoEigval_apply, cexp_mul_I_real, cexp_neg_mul_I_real]
  simp only [Complex.ofReal_one, Complex.ofReal_neg]; ring

private lemma dtqwFourierStep_det_entries (C : Matrix.unitaryGroup (Fin 2) ℂ) (k : ℝ) :
    (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
      (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
        (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (C : Matrix (Fin 2) (Fin 2) ℂ).det := by
  rw [dtqwFourierStep_zero, dtqwFourierStep_one, dtqwFourierStep_zero, dtqwFourierStep_one,
    Matrix.det_fin_two]
  linear_combination (C 0 0 * C 1 1 - C 0 1 * C 1 0) *
    (by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] :
      Complex.exp (-(Complex.I * ((-1 : ℝ) * k))) * Complex.exp (Complex.I * ((-1 : ℝ) * k)) = 1)

private lemma mat_sub_smul_comm (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    (M - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (M - b • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (M - b • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (M - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    mul_one, mul_zero, sub_zero] <;> ring

private lemma dtqwFourierStep_cayleyHamilton (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (ha₀ : 0 < ‖C 0 0‖) (ha₁ : ‖C 0 0‖ < 1) (k : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := dtqwFourierStep C (-1) k
    (M - konnoEigval C 1 k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (M - konnoEigval C (-1) k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  intro M; have htr := konnoEigval_plus_add_minus C ha₀ k
  have hdet := (konnoEigval_plus_mul_minus ha₁ k).trans (dtqwFourierStep_det_entries C k).symm
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.zero_apply, smul_eq_mul, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, mul_one, mul_zero, sub_zero]
  · linear_combination -M 0 0 * htr + hdet
  · linear_combination -M 0 1 * htr
  · linear_combination -M 1 0 * htr
  · linear_combination -M 1 1 * htr + hdet

/-- Partition of unity `P₊(k) + P₋(k) = 1`. -/
theorem konnoProj_add (C : Matrix.unitaryGroup (Fin 2) ℂ) (ha₁ : ‖C 0 0‖ < 1) (k : ℝ) :
    konnoProj C 1 k + konnoProj C (-1) k = 1 := by
  set φ := k + konnoPhaseShift C; set s := Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos φ ^ 2)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (one_sub_norm_sq_cos_sq_pos (norm_nonneg _) ha₁ φ)).ne'
  have hden : (2 : ℂ) * Complex.I * konnoDetHalf C * (s : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero) (konnoDetHalf_ne_zero C))
    (Complex.ofReal_ne_zero.mpr hs)
  rw [konnoProj_apply, konnoProj_apply]; simp only [Complex.ofReal_one, Complex.ofReal_neg,
    mul_one, mul_neg, neg_mul, inv_neg, neg_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub,
    sub_sub_sub_cancel_left, ← sub_smul]
  rw [show konnoEigval C 1 k - konnoEigval C (-1) k = 2 * Complex.I * konnoDetHalf C * s by
    rw [konnoEigval_apply, konnoEigval_apply]; simp only [Complex.ofReal_one, Complex.ofReal_neg]
    ring, smul_smul, inv_mul_cancel₀ hden, one_smul]

/-- Mutual orthogonality `P_±(k) * P_∓(k) = 0`. -/
theorem konnoProj_mul_neg {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₀ : 0 < ‖C 0 0‖)
    (ha₁ : ‖C 0 0‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) :
    konnoProj C ε k * konnoProj C (-ε) k = 0 := by
  have hch := dtqwFourierStep_cayleyHamilton C ha₀ ha₁ k
  rw [konnoProj_apply, konnoProj_apply, Matrix.smul_mul, Matrix.mul_smul]
  rcases hε with rfl | rfl
  · simp only [neg_neg, mat_sub_smul_comm _ (konnoEigval C (-1) k) (konnoEigval C 1 k), hch,
      smul_zero]
  · simp only [neg_neg, hch, smul_zero]

/-- Idempotence `P_±(k) * P_±(k) = P_±(k)`. -/
theorem konnoProj_mul_self {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₀ : 0 < ‖C 0 0‖)
    (ha₁ : ‖C 0 0‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) :
    konnoProj C ε k * konnoProj C ε k = konnoProj C ε k := by
  have h1 : konnoProj C ε k + konnoProj C (-ε) k = 1 := by
    rcases hε with rfl | rfl <;> [exact konnoProj_add C ha₁ k;
      (rw [neg_neg, add_comm]; exact konnoProj_add C ha₁ k)]
  rw [← add_zero (konnoProj C ε k * konnoProj C ε k), ← konnoProj_mul_neg ha₀ ha₁ hε k,
    ← Matrix.mul_add, h1, Matrix.mul_one]

/-- Eigenspace action `M(k) * P_±(k) = λ_±(k) • P_±(k)`. -/
theorem dtqwFourierStep_mul_konnoProj {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₀ : 0 < ‖C 0 0‖)
    (ha₁ : ‖C 0 0‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) :
    (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) * konnoProj C ε k =
      konnoEigval C ε k • konnoProj C ε k := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ)
  have hch := dtqwFourierStep_cayleyHamilton C ha₀ ha₁ k
  have hzero : (M - konnoEigval C ε k • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * konnoProj C ε k = 0 := by
    rw [konnoProj_apply, Matrix.mul_smul]
    rcases hε with rfl | rfl
    · change _ • ((M - konnoEigval C 1 k • 1) * (M - konnoEigval C (-1) k • 1)) = 0
      rw [hch, smul_zero]
    · simp only [neg_neg]
      rw [mat_sub_smul_comm _ (konnoEigval C (-1) k) (konnoEigval C 1 k), hch, smul_zero]
  rwa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hzero

/-- Spectral power expansion `M(k)^t = λ₊(k)^t P₊(k) + λ₋(k)^t P₋(k)`. -/
theorem dtqwFourierStep_pow_eq (C : Matrix.unitaryGroup (Fin 2) ℂ) (ha₀ : 0 < ‖C 0 0‖)
    (ha₁ : ‖C 0 0‖ < 1) (k : ℝ) (t : ℕ) :
    ((dtqwFourierStep C (-1) k ^ t : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) =
      konnoEigval C 1 k ^ t • konnoProj C 1 k +
        konnoEigval C (-1) k ^ t • konnoProj C (-1) k := by
  induction t with
  | zero => rw [pow_zero, show ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
      from rfl, pow_zero, pow_zero, one_smul, one_smul, konnoProj_add C ha₁ k]
  | succ t ih =>
    have hpow : ((dtqwFourierStep C (-1) k ^ (t + 1) : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = (dtqwFourierStep C (-1) k : _) *
        ((dtqwFourierStep C (-1) k ^ t : Matrix.unitaryGroup (Fin 2) ℂ) : _) := by
      rw [pow_succ']; rfl
    rw [hpow, ih, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      dtqwFourierStep_mul_konnoProj ha₀ ha₁ (Or.inl rfl) k,
      dtqwFourierStep_mul_konnoProj ha₀ ha₁ (Or.inr rfl) k, smul_smul, smul_smul,
      mul_comm (konnoEigval C 1 k ^ t), mul_comm (konnoEigval C (-1) k ^ t),
      ← pow_succ', ← pow_succ']

private lemma konnoProj_entries {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₀ : 0 < ‖C 0 0‖)
    (ha₁ : ‖C 0 0‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) :
    konnoProj C ε k 0 0 = ((1 + ε * konnoMap ‖C 0 0‖ (k + konnoPhaseShift C)) / 2 : ℂ) ∧
    konnoProj C ε k 1 1 = ((1 - ε * konnoMap ‖C 0 0‖ (k + konnoPhaseShift C)) / 2 : ℂ) ∧
    konnoProj C ε k 0 1 = (star (C 0 0) * C 0 1 / (‖C 0 0‖ : ℂ) ^ 2) *
        ((ε : ℂ) * (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ) / 2) -
      (ε : ℂ) * Complex.I * (star (C 0 0) * C 0 1) * ((Real.cos (k + konnoPhaseShift C) : ℂ) /
        (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ)) /
        (2 * (‖C 0 0‖ : ℂ)) ∧
    konnoProj C ε k 1 0 = (C 0 0 * star (C 0 1) / (‖C 0 0‖ : ℂ) ^ 2) *
        ((ε : ℂ) * (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ) / 2) +
      (ε : ℂ) * Complex.I * (C 0 0 * star (C 0 1)) * ((Real.cos (k + konnoPhaseShift C) : ℂ) /
        (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ)) /
        (2 * (‖C 0 0‖ : ℂ)) := by
  have hs_ne : (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (one_sub_norm_sq_cos_sq_pos (norm_nonneg _) ha₁ _)).ne'
  have hr_ne : (‖C 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hden : (2 * (ε : ℂ) * Complex.I * konnoDetHalf C *
      (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) Complex.I_ne_zero)
      (konnoDetHalf_ne_zero C)) hs_ne
  have ha_sq : C 0 0 * star (C 0 0) = (‖C 0 0‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hexp_k : Complex.exp (Complex.I * (k : ℂ)) = konnoDetHalf C * (star (C 0 0) /
      (‖C 0 0‖ : ℂ)) * Complex.exp (Complex.I * ((k + konnoPhaseShift C : ℝ) : ℂ)) := by
    have h0 := dtqwFourierStep_negOne_zero_zero C ha₀ k; rw [dtqwFourierStep_zero] at h0
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg, neg_neg] at h0
    calc Complex.exp (Complex.I * (k : ℂ)) = (Complex.exp (Complex.I * (k : ℂ)) * C 0 0) *
          star (C 0 0) / (‖C 0 0‖ : ℂ) ^ 2 := by rw [mul_assoc, ha_sq]; field_simp [hr_ne]
      _ = _ := by rw [h0]; field_simp [hr_ne]
  have hexp_neg_k : Complex.exp (-(Complex.I * (k : ℂ))) = star (konnoDetHalf C) *
      (C 0 0 / (‖C 0 0‖ : ℂ)) * Complex.exp (-(Complex.I * ((k + konnoPhaseShift C : ℝ) : ℂ))) := by
    have hst := congrArg star hexp_k
    rw [star_cexp_I_real, star_mul, star_mul, star_cexp_I_real, star_div₀, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj, ← Complex.star_def] at hst
    linear_combination hst
  have hM10 : dtqwFourierStep C (-1) k 1 0 = -konnoDetHalf C * (C 0 0 / (‖C 0 0‖ : ℂ)) *
      ((Real.cos (k + konnoPhaseShift C) : ℂ) -
        Complex.I * (Real.sin (k + konnoPhaseShift C) : ℂ)) * star (C 0 1) := by
    rw [dtqwFourierStep_one, (unitary_finTwo_secondRow C).1, ← konnoDetHalf_sq C]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg]
    rw [hexp_neg_k, cexp_neg_mul_I_real]
    linear_combination -(konnoDetHalf C * (C 0 0 / (‖C 0 0‖ : ℂ)) * ((Real.cos
      (k + konnoPhaseShift C) : ℂ) - Complex.I * (Real.sin (k + konnoPhaseShift C) : ℂ)) *
      star (C 0 1)) * konnoDetHalf_mul_star C
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [konnoProj_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one, mul_zero, sub_zero, smul_eq_mul]
     first
     | rw [dtqwFourierStep_negOne_zero_zero C ha₀ k, konnoEigval_apply, cexp_mul_I_real]
     | rw [dtqwFourierStep_negOne_one_one C ha₀ k, konnoEigval_apply, cexp_neg_mul_I_real]
     | (rw [dtqwFourierStep_zero]
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg, neg_neg]
        rw [hexp_k, cexp_mul_I_real])
     | rw [hM10]
     rw [konnoMap_apply]; simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg]
     field_simp [hden, hs_ne, hr_ne, konnoDetHalf_ne_zero C, hε_ne]
     rcases hε with rfl | rfl <;> simp only [Complex.ofReal_one, Complex.ofReal_neg] <;>
       (ring_nf; first | done | (rw [Complex.I_sq]; ring)))

private lemma star_konnoProj {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₀ : 0 < ‖C 0 0‖)
    (ha₁ : ‖C 0 0‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) :
    star (konnoProj C ε k) = konnoProj C ε k := by
  obtain ⟨h00, h11, h01, h10⟩ := konnoProj_entries ha₀ ha₁ hε k
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [Matrix.star_apply, h00, h11, h01, h10, star_sub,
    star_add, star_mul, star_div₀, star_pow, star_one, star_ofNat, RCLike.star_def,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj] <;> ring

private lemma continuous_konnoEigval {C : Matrix.unitaryGroup (Fin 2) ℂ} (ε : ℝ) :
    Continuous (konnoEigval C ε) := by
  rw [show konnoEigval C ε = _ from funext (konnoEigval_apply C ε)]
  have hc : Continuous fun k : ℝ => (Real.cos (k + konnoPhaseShift C) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.add continuous_const))
  exact continuous_const.mul ((continuous_const.mul hc).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.sqrt (by fun_prop)))))

private lemma continuous_konnoProj {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₁ : ‖C 0 0‖ < 1)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Continuous (konnoProj C ε) := by
  have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hs_ne : ∀ k : ℝ, (2 * (ε : ℂ) * Complex.I * konnoDetHalf C *
      (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ)) ≠ 0 :=
    fun k => mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε_ne)
      Complex.I_ne_zero) (konnoDetHalf_ne_zero C)) (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (one_sub_norm_sq_cos_sq_pos (norm_nonneg _) ha₁ _)).ne')
  have hM : Continuous fun k : ℝ => (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show (fun k : ℝ => (dtqwFourierStep C (-1) k : Matrix (Fin 2) (Fin 2) ℂ)) = fun k =>
        (shiftPhaseMatrix (-1) k : Matrix (Fin 2) (Fin 2) ℂ) * C from
      funext fun k => by rw [dtqwFourierStep_def]; rfl]
    refine Continuous.mul (continuous_matrix fun i j => ?_) continuous_const
    simp only [shiftPhaseMatrix_apply]; split_ifs <;> fun_prop
  rw [show konnoProj C ε = _ from funext (konnoProj_apply C ε)]
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.sqrt
    (by fun_prop)))).inv₀ hs_ne).smul (hM.sub ((continuous_konnoEigval (-ε)).smul continuous_const))

/-! ### Logarithmic Derivative and Eigenvalue Ratio Asymptotics -/

/-- Exact derivative of `konnoEigval C ε` for `ε ∈ {1, -1}` and `‖C 0 0‖ < 1`. -/
theorem hasDerivAt_konnoEigval {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₁ : ‖C 0 0‖ < 1)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) : HasDerivAt (konnoEigval C ε) ((ε : ℂ) * Complex.I *
    (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ) * konnoEigval C ε k) k := by
  let r := ‖C 0 0‖; let k₀ := konnoPhaseShift C; let φ := k + k₀
  let D : ℝ → ℝ := fun x => 1 - r ^ 2 * Real.cos (x + k₀) ^ 2
  have hD_pos : 0 < D k := one_sub_norm_sq_cos_sq_pos (norm_nonneg _) ha₁ φ
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x + k₀)) (-Real.sin φ) k := by
    simpa [φ] using ((hasDerivAt_id' k).add_const k₀).cos
  have hD_deriv : HasDerivAt D (2 * r ^ 2 * Real.cos φ * Real.sin φ) k := by
    convert (hasDerivAt_const k (1 : ℝ)).sub ((hcos.pow 2).const_mul (r ^ 2)) using 1; ring
  have hs_deriv : HasDerivAt (fun x : ℝ => Real.sqrt (D x))
      (r ^ 2 * Real.cos φ * Real.sin φ / Real.sqrt (D k)) k := by
    convert hD_deriv.sqrt hD_pos.ne' using 1; field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
  have hre : HasDerivAt (fun x : ℝ => ((r * Real.cos (x + k₀) : ℝ) : ℂ))
      (((-r * Real.sin φ : ℝ) : ℂ)) k := by
    simpa only [mul_neg, neg_mul] using (hcos.const_mul r).ofReal_comp
  have htot := (hre.fun_add (hs_deriv.ofReal_comp.const_mul ((ε : ℂ) * Complex.I))).const_mul
    (konnoDetHalf C)
  rw [show (fun x : ℝ => konnoDetHalf C * (((r * Real.cos (x + k₀) : ℝ) : ℂ) +
      (ε : ℂ) * Complex.I * ((Real.sqrt (D x) : ℝ) : ℂ))) = konnoEigval C ε by
    ext x; simp [konnoEigval_apply, r, k₀, D]] at htot
  refine htot.congr_deriv ?_; dsimp only [D, φ, k₀, r]
  have hs_ne : (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_pos).ne'
  rw [konnoEigval_apply, konnoMap_apply,
    show (ε : ℂ) * Complex.I * _ * (konnoDetHalf C * _) = konnoDetHalf C * ((ε : ℂ) * Complex.I *
      ((‖C 0 0‖ * Real.sin (k + konnoPhaseShift C) /
        Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℝ) : ℂ) *
      ((‖C 0 0‖ * Real.cos (k + konnoPhaseShift C) : ℂ) + (ε : ℂ) * Complex.I *
        (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ))) by ring]
  congr 1; simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow]; field_simp [hs_ne]
  rcases hε with rfl | rfl <;> simp only [Complex.ofReal_one, Complex.ofReal_neg] <;>
    (ring_nf; rw [Complex.I_sq]; ring)

/-- Exact derivative of the `λ₊` eigenvalue branch. -/
theorem hasDerivAt_konnoEigval_plus {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₁ : ‖C 0 0‖ < 1)
    (k : ℝ) : HasDerivAt (konnoEigval C 1)
    (Complex.I * (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ) * konnoEigval C 1 k) k := by
  simpa using hasDerivAt_konnoEigval ha₁ (Or.inl rfl) k

private lemma tendsto_star_konnoEigval_mul_pow {C : Matrix.unitaryGroup (Fin 2) ℂ}
    (ha₁ : ‖C 0 0‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k τ : ℝ) :
    Tendsto (fun t : ℕ => (star (konnoEigval C ε k)) ^ (t + 1) *
        (konnoEigval C ε (k - τ / (t + 1 : ℝ))) ^ (t + 1))
      atTop (𝓝 (Complex.exp (-(ε : ℂ) * Complex.I * (τ : ℂ) *
        (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ)))) := by
  set f := konnoEigval C ε
  set c : ℂ := (ε : ℂ) * Complex.I * (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ)
  by_cases hτ : τ = 0
  · subst hτ; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, zero_div,
      sub_zero]
    exact tendsto_const_nhds.congr fun t => by
      rw [← mul_pow, star_konnoEigval_mul ha₁ hε k, one_pow]
  · have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_konnoEigval ha₁ hε k)
    let u : ℕ → ℝ := fun n => k - τ / (n : ℝ)
    have hu_tendsto : Tendsto u atTop (𝓝[≠] k) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
      · simpa [u] using (tendsto_const_nhds (x := k)).sub
          ((tendsto_const_nhds (x := τ)).div_atTop tendsto_natCast_atTop_atTop)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u, sub_eq_self]
        exact div_ne_zero hτ (Nat.cast_ne_zero.mpr (by omega))
    let g : ℕ → ℂ := fun n => star (f k) * f (k - τ / (n : ℝ)) - 1
    have hgn : Tendsto (fun n : ℕ => (n : ℂ) * g n) atTop (𝓝 (-(τ : ℂ) * c)) := by
      have hlim := tendsto_const_nhds (x := -(τ : ℂ) * star (f k)) |>.mul (hslope.comp hu_tendsto)
      rw [show -(τ : ℂ) * star (f k) * (c * f k) = -(τ : ℂ) * c by
        linear_combination -(τ : ℂ) * c * star_konnoEigval_mul ha₁ hε k] at hlim
      refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Function.comp_apply, slope_def_module, Complex.real_smul,
        show u n - k = -τ / (n : ℝ) by dsimp only [u]; ring]
      dsimp only [g, u]
      calc _ = (-(τ : ℂ) * ((-τ / (n : ℂ))⁻¹)) *
              (star (f k) * f (k - τ / (n : ℝ)) - star (f k) * f k) := by push_cast; ring
        _ = (n : ℂ) * (star (f k) * f (k - τ / (n : ℝ)) - 1) := by
            rw [star_konnoEigval_mul ha₁ hε k]
            field_simp [Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)),
              Complex.ofReal_ne_zero.mpr hτ]
    have hshift := (Complex.tendsto_one_add_pow_exp_of_tendsto hgn).comp (tendsto_add_atTop_nat 1)
    rw [show -(τ : ℂ) * c = -(ε : ℂ) * Complex.I * (τ : ℂ) *
        (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ) by dsimp only [c]; ring] at hshift
    exact hshift.congr fun t => by
      simp only [Function.comp_apply, g, Nat.cast_add, Nat.cast_one, add_sub_cancel, mul_pow]

/-! ### Inner-Product Weight Computation and Odd `cos` Cancellation -/

private lemma inner_coinState_mulVec_eq (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : CoinState) :
    ⟪WithLp.toLp 2 (A.mulVec x.ofLp), WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℂ =
      ⟪x, WithLp.toLp 2 ((star A * B).mulVec y.ofLp)⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, map_add, map_mul]; ring

private def konnoCrossCoeff (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) : ℂ :=
  (-Complex.I * star (φ₀ 0) * φ₀ 1 * star (C 0 0) * C 0 1 +
    Complex.I * star (φ₀ 1) * φ₀ 0 * C 0 0 * star (C 0 1)) / (2 * (‖C 0 0‖ : ℂ))

private lemma ofReal_re_add_conj_mul (u v : ℂ) :
    ((u * star v + star u * v).re : ℂ) = u * star v + star u * v := by
  have hst : star u * v = star (u * star v) := by simp only [star_mul, star_star]; ring
  rw [show ((u * star v + star u * v).re : ℂ) = ((2 * (u * (starRingEnd ℂ) v).re : ℝ) : ℂ) by
      rw [hst, Complex.add_re, RCLike.star_def, Complex.conj_re, two_mul],
    ← Complex.add_conj (u * (starRingEnd ℂ) v), ← RCLike.star_def, ← hst]

private lemma inner_konnoProj_eq {C : Matrix.unitaryGroup (Fin 2) ℂ} (ha₀ : 0 < ‖C 0 0‖)
    (ha₁ : ‖C 0 0‖ < 1) {φ₀ : CoinState} (hφ : ‖φ₀‖ = 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (k : ℝ) : ⟪φ₀, WithLp.toLp 2 ((konnoProj C ε k).mulVec φ₀.ofLp)⟫_ℂ =
    (1 + (ε : ℂ) * (konnoCoinBias C φ₀ : ℂ) *
        (konnoMap ‖C 0 0‖ (k + konnoPhaseShift C) : ℂ)) / 2 +
      (ε : ℂ) * konnoCrossCoeff C φ₀ * ((Real.cos (k + konnoPhaseShift C) : ℂ) /
        (Real.sqrt (1 - ‖C 0 0‖ ^ 2 * Real.cos (k + konnoPhaseShift C) ^ 2) : ℂ)) := by
  have hr_ne : (‖C 0 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hqC : (‖φ₀ 0‖ : ℂ) ^ 2 + (‖φ₀ 1‖ : ℂ) ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq; exact_mod_cast hsq
  have hq_sq (i : Fin 2) : star (φ₀ i) * φ₀ i = (‖φ₀ i‖ : ℂ) ^ 2 := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsplit (c₀₀ c₀₁ c₁₀ c₁₁ : ℂ) : star (φ₀ 0) * (c₀₀ * φ₀ 0 + c₀₁ * φ₀ 1) +
      star (φ₀ 1) * (c₁₀ * φ₀ 0 + c₁₁ * φ₀ 1) = (star (φ₀ 0) * φ₀ 0) * c₀₀ +
        (star (φ₀ 1) * φ₀ 1) * c₁₁ + star (φ₀ 0) * φ₀ 1 * c₀₁ +
        star (φ₀ 1) * φ₀ 0 * c₁₀ := by ring
  obtain ⟨h00, h11, h01, h10⟩ := konnoProj_entries ha₀ ha₁ hε k
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply', Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, ← RCLike.star_def]
  rw [hsplit, h00, h11, h01, h10, hq_sq 0, hq_sq 1, konnoCoinBias_apply, konnoBias_apply,
    konnoCrossCoeff]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow]
  rw [ofReal_re_add_conj_mul (C 0 0 * φ₀ 0) (C 0 1 * φ₀ 1)]
  simp only [star_mul]; field_simp [hr_ne]; linear_combination ((‖C 0 0‖ : ℂ) ^ 2) * hqC

private def konnoCosRem (r τ : ℝ) (c₀ : ℂ) (φ : ℝ) : ℂ :=
  (Complex.exp (-(Complex.I * (τ : ℂ) * (konnoMap r φ : ℂ))) -
    Complex.exp (Complex.I * (τ : ℂ) * (konnoMap r φ : ℂ))) * c₀ *
    ((Real.cos φ : ℂ) / (Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) : ℂ))

private lemma continuous_konnoCosRem {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (τ : ℝ) (c₀ : ℂ) :
    Continuous (konnoCosRem r τ c₀) := by
  have hk := continuous_konnoMap hr₀ hr₁
  exact (((Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp hk)).neg).sub (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hk)))).mul continuous_const).mul
    ((Complex.continuous_ofReal.comp Real.continuous_cos).div (Complex.continuous_ofReal.comp
      (Continuous.sqrt (by fun_prop))) fun φ => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (one_sub_norm_sq_cos_sq_pos hr₀ hr₁ φ)).ne')

private lemma integral_konno_cos_remainder_eq_zero (r τ : ℝ) (c₀ : ℂ) :
    ∫ φ in (-Real.pi)..Real.pi, konnoCosRem r τ c₀ φ = 0 := by
  have hneg (φ : ℝ) : konnoCosRem r τ c₀ (-φ) = -konnoCosRem r τ c₀ φ := by
    dsimp only [konnoCosRem]; rw [konnoMap_neg, Real.cos_neg]
    simp only [Complex.ofReal_neg, mul_neg, neg_neg]; ring
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (f := konnoCosRem r τ c₀)
  rw [neg_neg] at h
  have h2 : ∫ φ in (-Real.pi)..Real.pi, konnoCosRem r τ c₀ φ =
      -∫ φ in (-Real.pi)..Real.pi, konnoCosRem r τ c₀ φ := by
    nth_rw 1 [← h]; simp_rw [hneg, intervalIntegral.integral_neg]
  exact (mul_eq_zero.mp (by linear_combination h2 :
    (2 : ℂ) * ∫ φ in (-Real.pi)..Real.pi, konnoCosRem r τ c₀ φ = 0)).resolve_left (by norm_num)

/-! ### Characteristic Function Convergence and Konno Weak Limit Theorem -/

/-- Pointwise convergence of the characteristic functions of the rescaled DTQW position measures
`X_{t+1} / (t + 1)` to `charFun (konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀))`. -/
theorem tendsto_charFun_dtqwRealMeasure_div (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (ha₀ : 0 < ‖C 0 0‖) (ha₁ : ‖C 0 0‖ < 1) (τ : ℝ) :
    Tendsto (fun t : ℕ =>
        charFun ((dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1)).map (· / (t + 1 : ℝ))) τ)
      atTop (𝓝 (charFun (konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀)) τ)) := by
  set r := ‖C 0 0‖; set β := konnoCoinBias C φ₀; set k₀ := konnoPhaseShift C
  let f : ℕ → ℝ → ℂ := fun t k =>
    ⟪Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep C (-1) k ^ (t + 1)) φ₀,
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        (dtqwFourierStep C (-1) (k - τ / (t + 1 : ℝ)) ^ (t + 1)) φ₀⟫_ℂ
  let g₀ : ℝ → ℂ := fun φ => let c := (Real.cos φ : ℂ) /
      (Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) : ℂ)
    Complex.exp (-(Complex.I * (τ : ℂ) * (konnoMap r φ : ℂ))) *
        ((1 + (β : ℂ) * (konnoMap r φ : ℂ)) / 2 + konnoCrossCoeff C φ₀ * c) +
      Complex.exp (Complex.I * (τ : ℂ) * (konnoMap r φ : ℂ)) *
        ((1 - (β : ℂ) * (konnoMap r φ : ℂ)) / 2 - konnoCrossCoeff C φ₀ * c)
  let g : ℝ → ℂ := fun k => g₀ (k + k₀)
  let v : ℝ → ℝ → CoinState := fun ε x => WithLp.toLp 2 ((konnoProj C ε x).mulVec φ₀.ofLp)
  have hv_cont {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Continuous (v ε) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (continuous_pi fun i => by
      have hp := continuous_konnoProj ha₁ hε
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (((continuous_apply 0).comp ((continuous_apply i).comp hp)).mul continuous_const).add
        (((continuous_apply 1).comp ((continuous_apply i).comp hp)).mul continuous_const))
  have hspec (t : ℕ) (x : ℝ) :
      Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep C (-1) x ^ (t + 1)) φ₀ =
        (konnoEigval C 1 x ^ (t + 1)) • v 1 x + (konnoEigval C (-1) x ^ (t + 1)) • v (-1) x := by
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, dtqwFourierStep_pow_eq C ha₀ ha₁ x (t + 1),
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]; rfl
  let term : ℝ → ℝ → ℕ → ℝ → ℂ := fun ε₁ ε₂ t k =>
    (star (konnoEigval C ε₁ k) ^ (t + 1) * konnoEigval C ε₂ (k - τ / (t + 1 : ℝ)) ^ (t + 1)) *
      ⟪v ε₁ k, v ε₂ (k - τ / (t + 1 : ℝ))⟫_ℂ
  have hf_expand (t : ℕ) (k : ℝ) :
      f t k = term 1 1 t k + term 1 (-1) t k + term (-1) 1 t k + term (-1) (-1) t k := by
    dsimp only [f, term]; rw [hspec t k, hspec t (k - τ / (t + 1 : ℝ))]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, map_pow,
      ← Complex.star_def]; ring
  have hf_cont (t : ℕ) : Continuous (f t) := by
    have hsh : Continuous fun k : ℝ => k - τ / (t + 1 : ℝ) := continuous_id.sub continuous_const
    have htc {ε₁ ε₂ : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
        Continuous (term ε₁ ε₂ t) :=
      (((continuous_konnoEigval (C := C) ε₁).star.pow _).mul
        (((continuous_konnoEigval (C := C) ε₂).comp hsh).pow _)).mul
        ((hv_cont hε₁).inner ((hv_cont hε₂).comp hsh))
    rw [show f t = _ from funext (hf_expand t)]
    exact (((htc (Or.inl rfl) (Or.inl rfl)).add (htc (Or.inl rfl) (Or.inr rfl))).add
      (htc (Or.inr rfl) (Or.inl rfl))).add (htc (Or.inr rfl) (Or.inr rfl))
  have hchar_eq (t : ℕ) :
      charFun ((dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1)).map (· / (t + 1 : ℝ))) τ =
        (2 * Real.pi : ℂ)⁻¹ * ∫ k in (-Real.pi)..Real.pi, f t k := by
    rw [show (fun x : ℝ => x / (t + 1 : ℝ)) = (((t + 1 : ℝ)⁻¹) * ·) by ext x; ring,
      charFun_map_mul, charFun_dtqwRealMeasureHom C φ₀ hφ (-1) (Or.inr rfl) (t + 1) _]
    congr 1; refine intervalIntegral.integral_congr fun k _ => ?_
    dsimp only [f]; rw [show k + (-1 : ℝ) * ((t + 1 : ℝ)⁻¹ * τ) = k - τ / (t + 1 : ℝ) by ring]
  have hlim_pt (k : ℝ) : Tendsto (fun t : ℕ => f t k) atTop (𝓝 (g k)) := by
    have hk_lim : Tendsto (fun t : ℕ => k - τ / (t + 1 : ℝ)) atTop (𝓝 k) := by
      have h1 : Tendsto (fun t : ℕ => (t + 1 : ℝ)) atTop atTop := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := k)).sub ((tendsto_const_nhds (x := τ)).div_atTop h1)
    have hdiag {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : Tendsto (fun t : ℕ => term ε ε t k) atTop
        (𝓝 (Complex.exp (-(ε : ℂ) * Complex.I * (τ : ℂ) * (konnoMap r (k + k₀) : ℂ)) *
          ⟪φ₀, v ε k⟫_ℂ)) := by
      have hv_self : ⟪v ε k, v ε k⟫_ℂ = ⟪φ₀, v ε k⟫_ℂ := by
        dsimp only [v]; rw [inner_coinState_mulVec_eq, star_konnoProj ha₀ ha₁ hε k,
          konnoProj_mul_self ha₀ ha₁ hε k]
      refine (tendsto_star_konnoEigval_mul_pow ha₁ hε k τ).mul ?_
      rw [← hv_self]; exact (((continuous_const : Continuous fun _ : ℝ => v ε k).inner
        (hv_cont hε)).tendsto k).comp hk_lim
    have hoff {ε₁ ε₂ : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hne : ε₂ = -ε₁) :
        Tendsto (fun t : ℕ => term ε₁ ε₂ t k) atTop (𝓝 0) := by
      have hv0 : ⟪v ε₁ k, v ε₂ k⟫_ℂ = 0 := by
        dsimp only [v]; rw [hne, inner_coinState_mulVec_eq, star_konnoProj ha₀ ha₁ hε₁ k,
          konnoProj_mul_neg ha₀ ha₁ hε₁ k, Matrix.zero_mulVec, WithLp.toLp_zero, inner_zero_right]
      have h2 : Tendsto (fun t : ℕ => ⟪v ε₁ k, v ε₂ (k - τ / (t + 1 : ℝ))⟫_ℂ) atTop (𝓝 0) := by
        rw [← hv0]; exact (((continuous_const : Continuous fun _ : ℝ => v ε₁ k).inner
          (hv_cont hε₂)).tendsto k).comp hk_lim
      rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h2
      simp only [term, norm_mul, norm_pow, norm_star, norm_konnoEigval ha₁ hε₁ k,
        norm_konnoEigval ha₁ hε₂ _, one_pow, one_mul, le_refl]
    have hsum := ((hdiag (Or.inl rfl)).add (hoff (Or.inl rfl) (Or.inr rfl) (by norm_num))).add
      ((hoff (Or.inr rfl) (Or.inl rfl) (by norm_num)).add (hdiag (Or.inr rfl)))
    rw [show (fun t => term 1 1 t k + term 1 (-1) t k + (term (-1) 1 t k + term (-1) (-1) t k)) =
        fun t => f t k from funext fun t => by rw [hf_expand]; ring] at hsum
    rwa [show Complex.exp (-((1 : ℝ) : ℂ) * Complex.I * (τ : ℂ) * (konnoMap r (k + k₀) : ℂ)) *
        ⟪φ₀, v 1 k⟫_ℂ + 0 + (0 + Complex.exp (-((-1 : ℝ) : ℂ) * Complex.I * (τ : ℂ) *
          (konnoMap r (k + k₀) : ℂ)) * ⟪φ₀, v (-1) k⟫_ℂ) = g k by
      dsimp only [v, g, g₀]; rw [inner_konnoProj_eq ha₀ ha₁ hφ (Or.inl rfl) k,
        inner_konnoProj_eq ha₀ ha₁ hφ (Or.inr rfl) k]
      simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_neg, add_zero, zero_add,
        neg_mul]; ring] at hsum
  have hbound (t : ℕ) : ∀ᵐ k ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), ‖f t k‖ ≤ 1 :=
    ae_of_all _ fun k => by calc ‖f t k‖ ≤ _ := norm_inner_le_norm _ _
      _ = 1 := by simp only [LinearIsometryEquiv.norm_map, hφ, one_mul]
  have hint_iv : Tendsto (fun t : ℕ => ∫ k in (-Real.pi)..Real.pi, f t k)
      atTop (𝓝 (∫ k in (-Real.pi)..Real.pi, g k)) := by
    simpa only [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      using tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
        (fun t => (hf_cont t).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbound (ae_of_all _ hlim_pt)
  have hshift_int : ∫ k in (-Real.pi)..Real.pi, g k = ∫ φ in (-Real.pi)..Real.pi, g₀ φ := by
    have hg₀_per : Function.Periodic g₀ (2 * Real.pi) := fun φ => by
      dsimp only [g₀]; have hcos := Real.cos_add_two_pi φ
      rw [show konnoMap r (φ + 2 * Real.pi) = konnoMap r φ by
        rw [konnoMap_apply, konnoMap_apply, Real.sin_add_two_pi, hcos], hcos]
    dsimp only [g]; rw [intervalIntegral.integral_comp_add_right]
    have h1 := hg₀_per.intervalIntegral_add_eq (-Real.pi + k₀) (-Real.pi)
    rwa [show -Real.pi + k₀ + 2 * Real.pi = Real.pi + k₀ by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
  let G_main : ℝ → ℂ := fun φ => Complex.exp (Complex.I * (τ : ℂ) * (konnoMap r φ : ℂ)) *
      ((1 - (β : ℂ) * (konnoMap r φ : ℂ)) / 2) +
    Complex.exp (-(Complex.I * (τ : ℂ) * (konnoMap r φ : ℂ))) *
      ((1 + (β : ℂ) * (konnoMap r φ : ℂ)) / 2)
  have hG_cont : Continuous G_main := by
    have := Complex.continuous_ofReal.comp (continuous_konnoMap ha₀.le ha₁); fun_prop
  have hlim_char : (2 * Real.pi : ℂ)⁻¹ * ∫ k in (-Real.pi)..Real.pi, g k =
      charFun (konnoMeasure r β) τ := by
    rw [hshift_int, show g₀ = fun φ => G_main φ + konnoCosRem r τ (konnoCrossCoeff C φ₀) φ by
        ext φ; dsimp only [g₀, G_main, konnoCosRem]; ring,
      intervalIntegral.integral_add (hG_cont.intervalIntegrable (-Real.pi) Real.pi)
        ((continuous_konnoCosRem ha₀.le ha₁ τ _).intervalIntegrable (-Real.pi) Real.pi),
      integral_konno_cos_remainder_eq_zero r τ (konnoCrossCoeff C φ₀), add_zero]
    exact (charFun_konnoMeasure_eq_circle_integral ha₀ ha₁
      (abs_konnoCoinBias_le_inv ha₀ ha₁ hφ) τ).symm
  simpa only [← hchar_eq, hlim_char] using (tendsto_const_nhds (x := (2 * Real.pi : ℂ)⁻¹)).mul
    hint_iv

/-- **Konno's Weak Limit Theorem** (Theorem 3.1, Equation (7)):
for any homogeneous time-independent `U(2)` coin `C` with `0 < ‖C 0 0‖ < 1` and unit initial
coin state `φ₀`, the rescaled position distribution `X_{t+1} / (t + 1)` converges weakly in
`ProbabilityMeasure ℝ` to `konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀)`. -/
theorem konno_weak_limit (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState)
    (hφ : ‖φ₀‖ = 1) (ha₀ : 0 < ‖C 0 0‖) (ha₁ : ‖C 0 0‖ < 1) :
    let μ₀ : ProbabilityMeasure ℝ :=
      ⟨konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀),
        isProbabilityMeasure_konnoMeasure ha₀ ha₁ (abs_konnoCoinBias_le_inv ha₀ ha₁ hφ)⟩
    Tendsto (fun t : ℕ =>
        let : IsProbabilityMeasure
            ((dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1)).map (· / (t + 1 : ℝ))) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        ((dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1)).map
          (· / (t + 1 : ℝ))).toProbabilityMeasure)
      atTop (𝓝 μ₀) := by
  intro μ₀; rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  exact tendsto_charFun_dtqwRealMeasure_div C φ₀ hφ ha₀ ha₁

/-- **Konno's Limit Theorem in Distribution**: the rescaled walk variables
`ω ↦ ω / (t + 1)` under `dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1)` converge in
distribution to `konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀)`. -/
theorem konno_tendstoInDistribution (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState)
    (hφ : ‖φ₀‖ = 1) (ha₀ : 0 < ‖C 0 0‖) (ha₁ : ‖C 0 0‖ < 1) :
    let : IsProbabilityMeasure (konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀)) :=
      isProbabilityMeasure_konnoMeasure ha₀ ha₁ (abs_konnoCoinBias_le_inv ha₀ ha₁ hφ)
    TendstoInDistribution (fun (t : ℕ) (x : ℝ) => x / (t + 1 : ℝ)) atTop id
      (fun t => dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1))
      (konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀)) := by
  intro _
  refine TendstoInDistribution.of_tendsto_charFun (fun _ => by fun_prop) (by fun_prop) fun τ => ?_
  simpa only [Measure.map_id] using tendsto_charFun_dtqwRealMeasure_div C φ₀ hφ ha₀ ha₁ τ

end Papers.arxiv_1307_3384
