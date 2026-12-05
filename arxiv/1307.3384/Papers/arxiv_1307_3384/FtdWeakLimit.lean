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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_1307_3384.FtdBiasedArcsine
public import Papers.arxiv_1307_3384.FtdQuantumWalk

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# FTD-DTQW Weak Limit Theorem (Theorem 5.4)

Formalization of Theorem 5.4 (`shikano3.tex:733-786`) of Yutaka Shikano, "From Discrete
Time Quantum Walk to Continuous Time Quantum Walk in Limit Distribution" (`arXiv:1307.3384v1`),
proved strictly under standard Lean axioms: assuming `r(n) → 0` (`shikano3.tex:548`) and
`n √r(n) → ∞` (without requiring `n r(n) → 0`), `X_n^{(F)} / (n √r(n))` converges weakly and in
distribution to the biased arcsine law `A^{φ₀}(1)` (`biasedArcsineMeasure`).

## Main declarations

* `Papers.arxiv_1307_3384.tendsto_charFun_ftdCoin_scaled`: pointwise convergence of
  characteristic functions for scaled FTD-DTQWs.
* `Papers.arxiv_1307_3384.ftd_coqcd_scaled_weak_limit`: scaled weak limit theorem in
  `ProbabilityMeasure ℝ` used for the `0 < α < 1` crossover.
* `Papers.arxiv_1307_3384.ftd_coqcd_weak_limit`,
  `Papers.arxiv_1307_3384.ftd_coqcd_tendstoInDistribution`: Theorem 5.4 (Equation (63)).

## Source correspondence

* `shikano3.tex`, Section 5.3 (`shikano3.tex:733-786`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix.Norms.Operator Topology

namespace Papers.arxiv_1307_3384

/-! ### Eigenphase MVT Estimate and Theorem 5.4 (`shikano3.tex:736-786`) -/

private lemma continuous_flipMulVec (c : ℂ) (φ₀ : CoinState) :
    Continuous fun k : ℝ =>
      WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) + c • ftdFlipMatrix k).mulVec φ₀.ofLp) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ftdFlipMatrix_apply, smul_eq_mul]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, add_zero, zero_add, one_mul] <;> fun_prop

private lemma norm_toLp_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : CoinState) :
    ‖WithLp.toLp 2 (A.mulVec φ.ofLp)‖ ≤ 2 * ‖A‖ * ‖φ‖ := by
  have hrow (i : Fin 2) : ‖A.mulVec φ.ofLp i‖ ≤ ‖A‖ * ‖φ‖ := by
    have hsum : ‖A i 0‖ + ‖A i 1‖ ≤ ‖A‖ := by
      rw [Matrix.linfty_opNorm_def]; simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun r => ∑ j : Fin 2, ‖A r j‖₊) (Finset.mem_univ i))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    calc ‖A i 0 * φ.ofLp 0 + A i 1 * φ.ofLp 1‖
        ≤ ‖A i 0‖ * ‖φ.ofLp 0‖ + ‖A i 1‖ * ‖φ.ofLp 1‖ :=
          (norm_add_le (A i 0 * φ.ofLp 0) (A i 1 * φ.ofLp 1)).trans_eq (by simp only [norm_mul])
      _ ≤ ‖A i 0‖ * ‖φ‖ + ‖A i 1‖ * ‖φ‖ := add_le_add
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le φ 0) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le φ 1) (norm_nonneg _))
      _ ≤ ‖A‖ * ‖φ‖ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; nlinarith [pow_le_pow_left₀ (norm_nonneg _)
      (hrow 0) 2, pow_le_pow_left₀ (norm_nonneg _) (hrow 1) 2, sq_nonneg (‖A‖ * ‖φ‖)])

private lemma inner_coinState_mulVec_eq (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : CoinState) :
    ⟪WithLp.toLp 2 (A.mulVec x.ofLp), WithLp.toLp 2 (B.mulVec y.ofLp)⟫_ℂ =
      ⟪x, WithLp.toLp 2 ((star A * B).mulVec y.ofLp)⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, map_add, map_mul]; ring

private lemma abs_ftdAngle_diff_sub_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₂ : r ≤ 1 / 2) (k δ : ℝ) :
    |ftdAngle r (k + δ) - ftdAngle r k - Real.sqrt r * Real.cos k * δ| ≤
      Real.sqrt r * (2 * r + |δ|) * |δ| := by
  have hrlt : r < 1 := lt_of_le_of_lt hr₂ (by norm_num)
  let h : ℝ → ℝ := fun x => ftdAngle r x - Real.sqrt r * Real.cos k * x
  let M : ℝ := Real.sqrt r * (2 * r + |δ|)
  have hM : 0 ≤ M := by positivity
  have hd (x : ℝ) : HasDerivAt h
      (Real.sqrt r * (Real.cos x / Real.sqrt (1 - r * Real.sin x ^ 2) - Real.cos k)) x :=
    ((hasDerivAt_ftdAngle hr₀ hrlt x).sub
      ((hasDerivAt_id x).const_mul (Real.sqrt r * Real.cos k))).congr_deriv (by ring)
  have hbd : ∀ x ∈ Set.uIcc k (k + δ),
      ‖Real.sqrt r * (Real.cos x / Real.sqrt (1 - r * Real.sin x ^ 2) - Real.cos k)‖ ≤ M := by
    intro x hx
    have hx_dist : |x - k| ≤ |δ| := by
      rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
        rcases abs_cases δ with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
    set c : ℝ := Real.sqrt (1 - r * Real.sin x ^ 2)
    have hcsq : 1 / 2 ≤ c ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith [hr₀, Real.sin_sq_le_one x])]
      nlinarith [hr₀, Real.sin_sq_le_one x]
    have hc_pos : 0 < c := by nlinarith [Real.sqrt_nonneg (1 - r * Real.sin x ^ 2)]
    have hc_le : c ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [hr₀, sq_nonneg (Real.sin x)])
    have hc_inv : 0 ≤ c⁻¹ - 1 ∧ c⁻¹ - 1 ≤ 2 * r := by
      have h1mc : 1 - c ^ 2 ≤ r := by
        rw [Real.sq_sqrt (by nlinarith [hr₀, Real.sin_sq_le_one x])]
        nlinarith [hr₀, Real.sin_sq_le_one x]
      have hpos : 0 < c * (1 + c) := mul_pos hc_pos (by linarith)
      have heq : c⁻¹ - 1 = (1 - c ^ 2) / (c * (1 + c)) := by field_simp [hc_pos.ne']; ring
      refine ⟨by rw [heq]; exact div_nonneg (by nlinarith) hpos.le, ?_⟩
      rw [heq]; exact (div_le_div_of_nonneg_right h1mc hpos.le).trans
        (div_le_iff₀ hpos |>.mpr (by nlinarith))
    have hstep : |Real.cos x / c - Real.cos k| ≤ 2 * r + |δ| := by
      have htri : |Real.cos x / c - Real.cos k| ≤
          |Real.cos x * (c⁻¹ - 1)| + |Real.cos x - Real.cos k| := by
        calc |Real.cos x / c - Real.cos k|
            = |Real.cos x * (c⁻¹ - 1) + (Real.cos x - Real.cos k)| := by
              rw [div_eq_mul_inv]; ring_nf
          _ ≤ |Real.cos x * (c⁻¹ - 1)| + |Real.cos x - Real.cos k| := abs_add_le _ _
      have h1 : |Real.cos x * (c⁻¹ - 1)| ≤ 2 * r := by
        rw [abs_mul, abs_of_nonneg hc_inv.1]
        exact (mul_le_mul (Real.abs_cos_le_one x) hc_inv.2 hc_inv.1 zero_le_one).trans_eq
          (one_mul _)
      have h2 : |Real.cos x - Real.cos k| ≤ |δ| := (Real.abs_cos_sub_cos_le x k).trans hx_dist
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
    exact mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg r)
  have hmvt := (convex_uIcc k (k + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hbd (Set.right_mem_uIcc) (Set.left_mem_uIcc)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (h k) (h (k + δ)),
    abs_sub_comm k (k + δ), add_sub_cancel_left] at hmvt
  refine le_trans (le_of_eq ?_) hmvt
  congr 1; dsimp only [h]; ring

private lemma tendsto_nat_mul_ftdAngle_diff {r : ℕ → ℝ} {ξ_seq : ℕ → ℝ} {ξ : ℝ}
    (hr₀ : ∀ n, 0 ≤ r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (ht_top : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop atTop)
    (hξ : Tendsto ξ_seq atTop (𝓝 ξ)) (k : ℝ) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) * (ftdAngle (r n) (k + ξ_seq n / ((n : ℝ) * Real.sqrt (r n))) -
        ftdAngle (r n) k)) atTop (𝓝 (ξ * Real.cos k)) := by
  let t : ℕ → ℝ := fun n => (n : ℝ) * Real.sqrt (r n)
  let err : ℕ → ℝ := fun n => |ξ_seq n| * (2 * r n + |ξ_seq n| / t n)
  have hξ_abs : Tendsto (fun n => |ξ_seq n|) atTop (𝓝 |ξ|) := hξ.abs
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n => |ξ_seq n| / t n) atTop (𝓝 0) :=
      hξ_abs.div_atTop ht_top
    simpa [err] using hξ_abs.mul ((hr_zero.const_mul 2).add hdiv)
  have hdiff_zero : Tendsto (fun n : ℕ =>
      (n : ℝ) * (ftdAngle (r n) (k + ξ_seq n / t n) - ftdAngle (r n) k) -
        ξ_seq n * Real.cos k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ herr_lim)
    filter_upwards [hr_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht_top.eventually_gt_atTop 0] with n hrn htn
    have hrn_ne : Real.sqrt (r n) ≠ 0 := fun h => by
      rw [h, mul_zero] at htn; exact lt_irrefl 0 htn
    have hn_ne : (n : ℝ) ≠ 0 := fun h => by
      rw [h, zero_mul] at htn; exact lt_irrefl 0 htn
    have hbd := abs_ftdAngle_diff_sub_le (hr₀ n) hrn k (ξ_seq n / t n)
    have hm := mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, show (n : ℝ) * (ftdAngle (r n) (k + ξ_seq n / t n) - ftdAngle (r n) k) -
        ξ_seq n * Real.cos k = (n : ℝ) * (ftdAngle (r n) (k + ξ_seq n / t n) - ftdAngle (r n) k -
        Real.sqrt (r n) * Real.cos k * (ξ_seq n / t n)) by
      dsimp only [t]; field_simp [hn_ne, hrn_ne], abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    refine hm.trans_eq ?_
    rw [abs_div, abs_of_pos htn]
    dsimp only [err, t]; field_simp [hn_ne, hrn_ne]
  simpa using hdiff_zero.add (hξ.mul_const (Real.cos k))

private lemma flipProj_mul_eq (sgn₁ sgn₂ : ℂ) (hs₁ : sgn₁ = 1 ∨ sgn₁ = -1)
    (hs₂ : sgn₂ = 1 ∨ sgn₂ = -1) (k : ℝ) :
    star ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + sgn₁ • ftdFlipMatrix k)) *
      ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + sgn₂ • ftdFlipMatrix k)) =
      if sgn₁ = sgn₂ then (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + sgn₁ • ftdFlipMatrix k)
      else 0 := by
  have hVstar : star (ftdFlipMatrix k) = ftdFlipMatrix k := ftdFlipMatrix_conjTranspose k
  have hVsq : ftdFlipMatrix k * ftdFlipMatrix k = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ftdFlipMatrix_apply, ← Complex.exp_add]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ftdFlipMatrix_apply]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ftdFlipMatrix_apply]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ftdFlipMatrix_apply, ← Complex.exp_add]
  have h1 : star ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + sgn₁ • ftdFlipMatrix k)) =
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + sgn₁ • ftdFlipMatrix k) := by
    rcases hs₁ with rfl | rfl <;>
      simp only [star_smul, star_add, star_one, hVstar, star_neg, star_div₀, star_ofNat]
  rw [h1, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · simp only [↓reduceIte, one_smul, add_mul, mul_add, one_mul, mul_one, hVsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  · simp only [show (1 : ℂ) ≠ -1 by norm_num, ↓reduceIte, neg_smul, one_smul, add_mul, mul_add,
      mul_neg, one_mul, mul_one, hVsq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte, neg_smul, one_smul, add_mul, mul_add,
      neg_mul, one_mul, mul_one, hVsq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  · simp only [↓reduceIte, neg_smul, one_smul, add_mul, mul_add, mul_neg, neg_mul,
      one_mul, mul_one, hVsq]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]; ring

private lemma inner_flipProj_eq (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (k : ℝ) :
    ⟪φ₀, WithLp.toLp 2
      (((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (sgn : ℂ) • ftdFlipMatrix k)).mulVec
        φ₀.ofLp)⟫_ℂ =
      (1 + (sgn : ℂ) * ((ftdCoinArcsineBias φ₀ : ℂ) * (Real.cos k : ℂ) +
        Complex.I * (star (φ₀ 1) * φ₀ 0 - star (φ₀ 0) * φ₀ 1) * (Real.sin k : ℂ))) / 2 := by
  have hq : ‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  have hqC : star (φ₀ 0) * φ₀ 0 + star (φ₀ 1) * φ₀ 1 = 1 := by
    have h0 : star (φ₀ 0) * φ₀ 0 = (‖φ₀ 0‖ : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have h1 : star (φ₀ 1) * φ₀ 1 = (‖φ₀ 1‖ : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hqr : ((‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hq, Complex.ofReal_one]
    push_cast at hqr; rw [h0, h1, hqr]
  have hexp_neg : Complex.exp (-Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) - Complex.I * (Real.sin k : ℂ) := by
    rw [show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hexp_pos : Complex.exp (Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) + Complex.I * (Real.sin k : ℂ) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]; ring
  have hbias : ((ftdCoinArcsineBias φ₀ : ℝ) : ℂ) = star (φ₀ 1) * φ₀ 0 + φ₀ 1 * star (φ₀ 0) := by
    have hst : φ₀ 1 * star (φ₀ 0) = star (star (φ₀ 1) * φ₀ 0) := by simp
    rw [ftdCoinArcsineBias_apply, ftdArcsineBias_apply, hst, Complex.add_re, RCLike.star_def,
      Complex.conj_re, ← two_mul]
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re]; ring
    · simp only [Complex.ofReal_im, Complex.add_im, Complex.conj_im]; ring
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, ftdFlipMatrix_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, ← RCLike.star_def, hexp_neg, hexp_pos,
    hbias]
  rcases hsgn with rfl | rfl <;>
    (simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul];
      linear_combination (1 / 2 : ℂ) * hqC)

/-- Pointwise convergence of characteristic functions for scaled FTD-DTQWs (Theorem 5.4). -/
theorem tendsto_charFun_ftdCoin_scaled {r s : ℕ → ℝ} {y : ℝ}
    (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1) (hr_zero : Tendsto r atTop (𝓝 0))
    (ht_top : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop atTop)
    (hs : Tendsto s atTop (𝓝 y)) (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (τ : ℝ) :
    Tendsto (fun n : ℕ =>
      charFun ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
        (fun x => s n * (x / ((n : ℝ) * Real.sqrt (r n))))) τ)
      atTop (𝓝 (charFun (biasedArcsineMeasure y (ftdCoinArcsineBias φ₀)) τ)) := by
  let t : ℕ → ℝ := fun n => (n : ℝ) * Real.sqrt (r n)
  let ξ_seq : ℕ → ℝ := fun n => s n * τ
  have hξ_lim : Tendsto ξ_seq atTop (𝓝 (y * τ)) := hs.mul_const τ
  let C (n : ℕ) := ftdCoin (r n) (hr₀ n) (hr₁ n)
  let f : ℕ → ℝ → ℂ := fun n k =>
    ⟪Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep (C n) 1 k ^ n) φ₀,
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        (dtqwFourierStep (C n) 1 (k + ξ_seq n / t n) ^ n) φ₀⟫_ℂ
  let qVec (sgn : ℂ) (k : ℝ) : CoinState :=
    WithLp.toLp 2 (((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + sgn • ftdFlipMatrix k)).mulVec
      φ₀.ofLp)
  let g : ℝ → ℂ := fun k =>
    Complex.exp (-Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) * ⟪qVec 1 k, qVec 1 k⟫_ℂ +
      Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) * ⟪qVec (-1) k, qVec (-1) k⟫_ℂ
  have hchar_eq (n : ℕ) :
      charFun ((dtqwRealMeasure (fun _ _ => C n) φ₀ hφ n).map (fun x => s n * (x / t n))) τ =
        (2 * Real.pi : ℂ)⁻¹ * ∫ k in (-Real.pi)..Real.pi, f n k := by
    rw [show (fun x : ℝ => s n * (x / t n)) = ((s n * (t n)⁻¹) * ·) by
        ext x; simp only [div_eq_mul_inv]; ring,
      charFun_map_mul, charFun_dtqwRealMeasureHom (C n) φ₀ hφ 1 (Or.inl rfl) n _]
    congr 1; refine intervalIntegral.integral_congr fun k _ => ?_
    dsimp only [f, ξ_seq, t]; rw [one_mul, div_eq_mul_inv]; ring_nf
  have hf_cont (n : ℕ) : Continuous (f n) := by
    have hsh : Continuous fun k : ℝ => k + ξ_seq n / t n := continuous_id.add continuous_const
    have hv : Continuous fun x : ℝ =>
        Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep (C n) 1 x ^ n) φ₀ := by
      have heq : (fun x : ℝ =>
          Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep (C n) 1 x ^ n) φ₀) =
          fun x => walkFourier n 1 (dtqwStateHom (C n) φ₀ n) x :=
        funext fun x => (walkFourier_dtqwStateHom (C n) φ₀ n 1 x).symm
      rw [heq]; simp only [walkFourier_def]; fun_prop
    exact hv.inner (hv.comp hsh)
  have hqVec_cont (sgn : ℂ) : Continuous (qVec sgn) := by
    have heq : qVec sgn = fun k => (1 / 2 : ℂ) •
        WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) + sgn • ftdFlipMatrix k).mulVec φ₀.ofLp) :=
      funext fun k => by dsimp only [qVec]; rw [Matrix.smul_mulVec]; rfl
    rw [heq]
    exact (continuous_flipMulVec sgn φ₀).const_smul (1 / 2 : ℂ)
  have hlim_pt (k : ℝ) : Tendsto (fun n : ℕ => f n k) atTop (𝓝 (g k)) := by
    have hsqrt_zero : Tendsto (fun n : ℕ => Real.sqrt (r n)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hr_zero; rwa [Real.sqrt_zero] at h
    have hshift_lim : Tendsto (fun n : ℕ => k + ξ_seq n / t n) atTop (𝓝 k) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := k)).add (hξ_lim.div_atTop ht_top)
    let vP (n : ℕ) (x : ℝ) : CoinState :=
      WithLp.toLp 2 ((ftdProjPlus (r n) (hr₀ n) (hr₁ n) x).mulVec φ₀.ofLp)
    let vM (n : ℕ) (x : ℝ) : CoinState :=
      WithLp.toLp 2 ((ftdProjMinus (r n) (hr₀ n) (hr₁ n) x).mulVec φ₀.ofLp)
    have hvP_unif (x_seq : ℕ → ℝ) (hx : Tendsto x_seq atTop (𝓝 k)) :
        Tendsto (fun n => vP n (x_seq n)) atTop (𝓝 (qVec 1 k)) := by
      have hdiff_zero : Tendsto (fun n => vP n (x_seq n) - qVec 1 (x_seq n)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (by simpa [mul_zero] using (hsqrt_zero.const_mul 4).mul_const ‖φ₀‖))
        filter_upwards [hr_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hrn
        have hM : ‖ftdProjPlus (r n) (hr₀ n) (hr₁ n) (x_seq n) -
            (1 / 2 : ℂ) • (1 + (1 : ℂ) • ftdFlipMatrix (x_seq n))‖ ≤ 2 * Real.sqrt (r n) := by
          simpa using norm_ftdProjPlus_sub_approx (hr₀ n) (hr₁ n) hrn (x_seq n)
        have hvec := norm_toLp_mulVec_le
          (ftdProjPlus (r n) (hr₀ n) (hr₁ n) (x_seq n) -
            (1 / 2 : ℂ) • (1 + (1 : ℂ) • ftdFlipMatrix (x_seq n))) φ₀
        refine le_trans (le_of_eq ?_) (hvec.trans (by nlinarith [norm_nonneg φ₀]))
        congr 1; ext i; simp [vP, qVec, Matrix.sub_mulVec]
      simpa using hdiff_zero.add ((hqVec_cont 1).continuousAt.tendsto.comp hx)
    have hvM_unif (x_seq : ℕ → ℝ) (hx : Tendsto x_seq atTop (𝓝 k)) :
        Tendsto (fun n => vM n (x_seq n)) atTop (𝓝 (qVec (-1) k)) := by
      have hdiff_zero : Tendsto (fun n => vM n (x_seq n) - qVec (-1) (x_seq n)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (by simpa [mul_zero] using (hsqrt_zero.const_mul 4).mul_const ‖φ₀‖))
        filter_upwards [hr_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hrn
        have hM : ‖ftdProjMinus (r n) (hr₀ n) (hr₁ n) (x_seq n) -
            (1 / 2 : ℂ) • (1 + (-1 : ℂ) • ftdFlipMatrix (x_seq n))‖ ≤ 2 * Real.sqrt (r n) := by
          simpa [sub_eq_add_neg, neg_smul] using
            norm_ftdProjMinus_sub_approx (hr₀ n) (hr₁ n) hrn (x_seq n)
        have hvec := norm_toLp_mulVec_le
          (ftdProjMinus (r n) (hr₀ n) (hr₁ n) (x_seq n) -
            (1 / 2 : ℂ) • (1 + (-1 : ℂ) • ftdFlipMatrix (x_seq n))) φ₀
        refine le_trans (le_of_eq ?_) (hvec.trans (by nlinarith [norm_nonneg φ₀]))
        congr 1; ext i; simp [vM, qVec, Matrix.sub_mulVec]
      simpa using hdiff_zero.add ((hqVec_cont (-1)).continuousAt.tendsto.comp hx)
    have hθ := tendsto_nat_mul_ftdAngle_diff hr₀ hr_zero ht_top hξ_lim k
    have hlamP : Tendsto (fun n : ℕ =>
        star (ftdEigvalPlus (r n) k ^ n) * ftdEigvalPlus (r n) (k + ξ_seq n / t n) ^ n)
        atTop (𝓝 (Complex.exp (-Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k))) := by
      have heq : ∀ n : ℕ, star (ftdEigvalPlus (r n) k ^ n) *
          ftdEigvalPlus (r n) (k + ξ_seq n / t n) ^ n =
          Complex.exp (-Complex.I * (((n : ℝ) *
            (ftdAngle (r n) (k + ξ_seq n / t n) - ftdAngle (r n) k) : ℝ) : ℂ)) := fun n => by
        rw [ftdEigvalPlus_apply, ftdEigvalPlus_apply, ← Complex.exp_nat_mul,
          ← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj, map_mul, map_natCast,
          map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [heq]
      rw [show Complex.exp (-Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) =
          Complex.exp (-Complex.I * ((y * τ * Real.cos k : ℝ) : ℂ)) by
        congr 1; push_cast; ring]
      have hcont : Continuous fun u : ℝ => Complex.exp (-Complex.I * (u : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hcont.continuousAt.tendsto.comp hθ
    have hlamM : Tendsto (fun n : ℕ =>
        star (ftdEigvalMinus (r n) k ^ n) * ftdEigvalMinus (r n) (k + ξ_seq n / t n) ^ n)
        atTop (𝓝 (Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k))) := by
      have heq : ∀ n : ℕ, star (ftdEigvalMinus (r n) k ^ n) *
          ftdEigvalMinus (r n) (k + ξ_seq n / t n) ^ n =
          Complex.exp (Complex.I * (((n : ℝ) *
            (ftdAngle (r n) (k + ξ_seq n / t n) - ftdAngle (r n) k) : ℝ) : ℂ)) := fun n => by
        have hpow (x : ℝ) : ftdEigvalMinus (r n) x ^ n =
            (-1 : ℂ) ^ n * Complex.exp (Complex.I * ((n : ℕ) : ℂ) * (ftdAngle (r n) x : ℂ)) := by
          rw [ftdEigvalMinus_apply, neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
          congr 2; ring
        have hm1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [hpow k, hpow (k + ξ_seq n / t n), star_mul, star_pow,
          show star (-1 : ℂ) = (-1 : ℂ) by norm_num, Complex.star_def, ← Complex.exp_conj,
          map_mul, map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal,
          mul_assoc, ← mul_assoc ((-1 : ℂ) ^ n), hm1, one_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [heq]
      rw [show Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) =
          Complex.exp (Complex.I * ((y * τ * Real.cos k : ℝ) : ℂ)) by
        congr 1; push_cast; ring]
      have hcont : Continuous fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hcont.continuousAt.tendsto.comp hθ
    have hspec (n : ℕ) (hn : r n < 1) (x : ℝ) :
        Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep (C n) 1 x ^ n) φ₀ =
          ftdEigvalPlus (r n) x ^ n • vP n x + ftdEigvalMinus (r n) x ^ n • vM n x := by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      change WithLp.toLp 2 (((dtqwFourierStep (C n) 1 x ^ n : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp) = _
      rw [dtqwFourierStep_ftdCoin_pow (hr₀ n) (hr₁ n) hn x n, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec]; rfl
    have horth₁ : ⟪qVec 1 k, qVec (-1) k⟫_ℂ = 0 := by
      dsimp only [qVec]; rw [inner_coinState_mulVec_eq,
        flipProj_mul_eq 1 (-1) (Or.inl rfl) (Or.inr rfl) k,
        ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : (1 : ℂ) ≠ -1)),
        Matrix.zero_mulVec, WithLp.toLp_zero, inner_zero_right]
    have horth₂ : ⟪qVec (-1) k, qVec 1 k⟫_ℂ = 0 := by
      dsimp only [qVec]; rw [inner_coinState_mulVec_eq,
        flipProj_mul_eq (-1) 1 (Or.inr rfl) (Or.inl rfl) k,
        ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : (-1 : ℂ) ≠ 1)),
        Matrix.zero_mulVec, WithLp.toLp_zero, inner_zero_right]
    have htermPP := hlamP.mul ((hvP_unif _ tendsto_const_nhds).inner (hvP_unif _ hshift_lim))
    have htermMM := hlamM.mul ((hvM_unif _ tendsto_const_nhds).inner (hvM_unif _ hshift_lim))
    have hcrossPM : Tendsto (fun n : ℕ =>
        star (ftdEigvalPlus (r n) k ^ n) * ftdEigvalMinus (r n) (k + ξ_seq n / t n) ^ n *
          ⟪vP n k, vM n (k + ξ_seq n / t n)⟫_ℂ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ⟪vP n k, vM n (k + ξ_seq n / t n)⟫_ℂ) atTop
          (𝓝 ⟪qVec 1 k, qVec (-1) k⟫_ℂ) :=
        (hvP_unif _ tendsto_const_nhds).inner (hvM_unif _ hshift_lim)
      rw [horth₁] at h2; rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
      simp only [norm_mul, norm_pow, norm_star, norm_ftdEigvalPlus, norm_ftdEigvalMinus,
        one_pow, one_mul, le_refl]
    have hcrossMP : Tendsto (fun n : ℕ =>
        star (ftdEigvalMinus (r n) k ^ n) * ftdEigvalPlus (r n) (k + ξ_seq n / t n) ^ n *
          ⟪vM n k, vP n (k + ξ_seq n / t n)⟫_ℂ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => ⟪vM n k, vP n (k + ξ_seq n / t n)⟫_ℂ) atTop
          (𝓝 ⟪qVec (-1) k, qVec 1 k⟫_ℂ) :=
        (hvM_unif _ tendsto_const_nhds).inner (hvP_unif _ hshift_lim)
      rw [horth₂] at h2; rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
      simp only [norm_mul, norm_pow, norm_star, norm_ftdEigvalPlus, norm_ftdEigvalMinus,
        one_pow, one_mul, le_refl]
    have hsum := (htermPP.add hcrossPM).add (hcrossMP.add htermMM)
    simp only [add_zero, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [hr_zero (Iio_mem_nhds one_pos)] with n hrn
    dsimp only [f]
    rw [hspec n hrn k, hspec n hrn (k + ξ_seq n / t n)]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      ← Complex.star_def]
    ring
  have hbound (n : ℕ) : ∀ᵐ k ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), ‖f n k‖ ≤ 1 :=
    ae_of_all _ fun k => (norm_inner_le_norm _ _).trans_eq (by simp [hφ])
  have hint_iv : Tendsto (fun n : ℕ => ∫ k in (-Real.pi)..Real.pi, f n k)
      atTop (𝓝 (∫ k in (-Real.pi)..Real.pi, g k)) := by
    simpa only [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      using tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
        (fun n => (hf_cont n).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbound (ae_of_all _ hlim_pt)
  have hg_split : ∫ k in (-Real.pi)..Real.pi, g k =
      ∫ k in (-Real.pi)..Real.pi,
        (Complex.exp (-Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) *
            ((1 + (ftdCoinArcsineBias φ₀ : ℂ) * Real.cos k) / 2) +
          Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) *
            ((1 - (ftdCoinArcsineBias φ₀ : ℂ) * Real.cos k) / 2)) := by
    let main : ℝ → ℂ := fun k =>
      Complex.exp (-Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) *
          ((1 + (ftdCoinArcsineBias φ₀ : ℂ) * Real.cos k) / 2) +
        Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) *
          ((1 - (ftdCoinArcsineBias φ₀ : ℂ) * Real.cos k) / 2)
    let rem : ℝ → ℂ := fun k =>
      (Complex.exp (-Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k) -
        Complex.exp (Complex.I * ((y * τ : ℝ) : ℂ) * Real.cos k)) *
        (Complex.I * (star (φ₀ 1) * φ₀ 0 - star (φ₀ 0) * φ₀ 1) / 2 * Real.sin k)
    have hrem_zero : ∫ k in (-Real.pi)..Real.pi, rem k = 0 := by
      have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) (f := rem)
      rw [neg_neg] at hneg
      have hsum : ∫ k in (-Real.pi)..Real.pi, rem k = -∫ k in (-Real.pi)..Real.pi, rem k := by
        nth_rw 1 [← hneg]
        simp_rw [show ∀ k : ℝ, rem (-k) = -rem k from fun k => by
          dsimp only [rem]; rw [Real.cos_neg, Real.sin_neg]; push_cast; ring,
          intervalIntegral.integral_neg]
      exact (mul_eq_zero.mp (by linear_combination hsum :
        (2 : ℂ) * ∫ k in (-Real.pi)..Real.pi, rem k = 0)).resolve_left (by norm_num)
    have hmain_cont : Continuous main := by fun_prop
    have hrem_cont : Continuous rem := by fun_prop
    have hg_eq : g = fun k => main k + rem k := funext fun k => by
      have hpp : ⟪qVec 1 k, qVec 1 k⟫_ℂ =
          (1 + ((ftdCoinArcsineBias φ₀ : ℂ) * (Real.cos k : ℂ) +
            Complex.I * (star (φ₀ 1) * φ₀ 0 - star (φ₀ 0) * φ₀ 1) * (Real.sin k : ℂ))) / 2 := by
        have hid := inner_coinState_mulVec_eq
          ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • ftdFlipMatrix k))
          ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • ftdFlipMatrix k)) φ₀ φ₀
        dsimp only [qVec]; rw [hid, flipProj_mul_eq 1 1 (Or.inl rfl) (Or.inl rfl) k]
        simpa using inner_flipProj_eq φ₀ hφ 1 (Or.inl rfl) k
      have hmm : ⟪qVec (-1) k, qVec (-1) k⟫_ℂ =
          (1 - ((ftdCoinArcsineBias φ₀ : ℂ) * (Real.cos k : ℂ) +
            Complex.I * (star (φ₀ 1) * φ₀ 0 - star (φ₀ 0) * φ₀ 1) * (Real.sin k : ℂ))) / 2 := by
        have hid := inner_coinState_mulVec_eq
          ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1 : ℂ) • ftdFlipMatrix k))
          ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1 : ℂ) • ftdFlipMatrix k)) φ₀ φ₀
        dsimp only [qVec]; rw [hid, flipProj_mul_eq (-1) (-1) (Or.inr rfl) (Or.inr rfl) k]
        simpa [sub_eq_add_neg, neg_mul] using inner_flipProj_eq φ₀ hφ (-1) (Or.inr rfl) k
      dsimp only [g, main, rem]; rw [hpp, hmm]; ring
    rw [hg_eq, intervalIntegral.integral_add (hmain_cont.intervalIntegrable _ _)
      (hrem_cont.intervalIntegrable _ _), hrem_zero, add_zero]
  have hchar_fn : (fun n : ℕ =>
      charFun ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
        (fun x => s n * (x / ((n : ℝ) * Real.sqrt (r n))))) τ) =
      fun n : ℕ => (2 * Real.pi : ℂ)⁻¹ * ∫ k in (-Real.pi)..Real.pi, f n k :=
    funext fun n => hchar_eq n
  rw [hchar_fn, charFun_biasedArcsineMeasure,
    charFun_biasedArcsineMeasure_one (abs_ftdCoinArcsineBias_le_one hφ), ← hg_split]
  exact (tendsto_const_nhds (x := (2 * Real.pi : ℂ)⁻¹)).mul hint_iv

/-- Scaled version of Theorem 5.4: for `r n → 0`, `n √(r n) → ∞`, and `s n → y`,
the rescaled FTD-DTQW law converges weakly to `biasedArcsineMeasure y (ftdCoinArcsineBias φ₀)`. -/
theorem ftd_coqcd_scaled_weak_limit {r s : ℕ → ℝ} {y : ℝ}
    (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1) (hr_zero : Tendsto r atTop (𝓝 0))
    (ht_top : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop atTop)
    (hs : Tendsto s atTop (𝓝 y)) (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    let μ₀ : ProbabilityMeasure ℝ :=
      ⟨biasedArcsineMeasure y (ftdCoinArcsineBias φ₀),
        isProbabilityMeasure_biasedArcsineMeasure y (abs_ftdCoinArcsineBias_le_one hφ)⟩
    Tendsto (fun n : ℕ =>
        let : IsProbabilityMeasure
            ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
              (fun x => s n * (x / ((n : ℝ) * Real.sqrt (r n))))) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
          (fun x => s n * (x / ((n : ℝ) * Real.sqrt (r n))))).toProbabilityMeasure)
      atTop (𝓝 μ₀) := by
  intro μ₀; rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  exact tendsto_charFun_ftdCoin_scaled hr₀ hr₁ hr_zero ht_top hs φ₀ hφ

/-- **Theorem 5.4 (`shikano3.tex:736-786`)**: assuming `r(n) → 0` (`shikano3.tex:548`)
and `n √(r(n)) → ∞` (without assuming `n r(n) → 0`), the rescaled FTD-DTQW position
`X_n^{(F)} / (n √r(n))` converges weakly in `ProbabilityMeasure ℝ` to `A^{φ₀}(1)`. -/
theorem ftd_coqcd_weak_limit {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    (hr_zero : Tendsto r atTop (𝓝 0))
    (ht_top : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop atTop)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    let μ₀ : ProbabilityMeasure ℝ :=
      ⟨biasedArcsineMeasure 1 (ftdCoinArcsineBias φ₀),
        isProbabilityMeasure_biasedArcsineMeasure 1 (abs_ftdCoinArcsineBias_le_one hφ)⟩
    Tendsto (fun n : ℕ =>
        let : IsProbabilityMeasure
            ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
              (· / ((n : ℝ) * Real.sqrt (r n)))) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
          (· / ((n : ℝ) * Real.sqrt (r n)))).toProbabilityMeasure)
      atTop (𝓝 μ₀) := by
  simpa only [one_mul] using
    ftd_coqcd_scaled_weak_limit hr₀ hr₁ hr_zero ht_top (tendsto_const_nhds (x := (1 : ℝ))) φ₀ hφ

/-- **`TendstoInDistribution` formulation of Theorem 5.4**:
`X_n^{(F)} / (n √r(n)) ⇒ A^{φ₀}(1)`. -/
theorem ftd_coqcd_tendstoInDistribution {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    (hr_zero : Tendsto r atTop (𝓝 0))
    (ht_top : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop atTop)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    let : IsProbabilityMeasure (biasedArcsineMeasure 1 (ftdCoinArcsineBias φ₀)) :=
      isProbabilityMeasure_biasedArcsineMeasure 1 (abs_ftdCoinArcsineBias_le_one hφ)
    TendstoInDistribution (fun (n : ℕ) (x : ℝ) => x / ((n : ℝ) * Real.sqrt (r n))) atTop id
      (fun n => dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n)
      (biasedArcsineMeasure 1 (ftdCoinArcsineBias φ₀)) := by
  intro _
  refine TendstoInDistribution.of_tendsto_charFun (fun _ => by fun_prop) (by fun_prop) fun τ => ?_
  simpa only [Measure.map_id, one_mul] using
    tendsto_charFun_ftdCoin_scaled hr₀ hr₁ hr_zero ht_top (tendsto_const_nhds (x := (1 : ℝ)))
      φ₀ hφ τ

end Papers.arxiv_1307_3384
