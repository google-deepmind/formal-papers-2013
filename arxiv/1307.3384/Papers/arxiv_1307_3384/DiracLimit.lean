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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_1307_3384.WalkDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Continuum Limit of the 1D DTQW to the (1+1)-Dimensional Dirac Equation

Formalization of Section 4 of Yutaka Shikano, "From Discrete Time Quantum
Walk to Continuous Time Quantum Walk in Limit Distribution" (`arXiv:1307.3384v1`), together with
a formalization note resolving the missing `i` factor in Equations (28) and (29).

## Main declarations

* `Papers.arxiv_1307_3384.pauliX`, `Papers.arxiv_1307_3384.pauliZ`: Pauli matrices `σ_x` and
  `σ_z`.
* `Papers.arxiv_1307_3384.diracCoin`: unitary Dirac coin `C(ε) ∈ U(2)`.
* `Papers.arxiv_1307_3384.diracQ`, `Papers.arxiv_1307_3384.diracP`,
  `Papers.arxiv_1307_3384.diracQ_add_diracP`, `Papers.arxiv_1307_3384.diracStepField`,
  `Papers.arxiv_1307_3384.dtqwStepHom_diracCoin_lattice`: decomposition `C(ε) = Q(ε) + P(ε)`,
  continuum step field, and exact lattice correspondence with `dtqwStepHom (diracCoin ε)`.
* `Papers.arxiv_1307_3384.hasDerivAt_diracQ_zero`,
  `Papers.arxiv_1307_3384.hasDerivAt_diracP_zero`,
  `Papers.arxiv_1307_3384.norm_diracQ_sub_taylor_le`,
  `Papers.arxiv_1307_3384.norm_diracP_sub_taylor_le`: first-order derivatives at `ε = 0` and
  global `O(ε²)` operator-norm remainder bounds.
* `Papers.arxiv_1307_3384.tendsto_diracStepField_sub_div`: convergence of
  `ε⁻¹ (diracStepField ε Ψ x - Ψ x)` to `(-i σ_x + σ_z ∂_x) Ψ(x)` as `ε → 0`.
* `Papers.arxiv_1307_3384.diracHamiltonianFourier`,
  `Papers.arxiv_1307_3384.tendsto_diracFourierStep_pow`,
  `Papers.arxiv_1307_3384.hasDerivAt_diracFourierPropagator`,
  `Papers.arxiv_1307_3384.exp_diracHamiltonianFourier_mem_unitaryGroup`,
  `Papers.arxiv_1307_3384.dirac_planeWave_pde`: Fourier-space generator `-i σ_x + i k σ_z`,
  discrete semigroup convergence `M(t/n)^n → exp(t (-i σ_x + i k σ_z))`, unitary semigroup ODE,
  and `(1+1)`-dimensional Dirac plane-wave PDE.
* `Papers.arxiv_1307_3384.dirac_missing_i_counterexample`: counterexample showing that
  Equations (28)–(29) omit the factor `i` on `σ_z ∂_x`, yielding a non-unitary evolution
  at `k = 2, t = 1`.

## Source correspondence

* `shikano3.tex` (Section 4, Equations (24)–(29), lines 427-461).

## Formalization notes

* Equations (28) and (29) (`shikano3.tex:448-456`) write the generator as
  `-i (σ_x + σ_z ∂_x)` instead of `-i σ_x + σ_z ∂_x = -i (σ_x + i σ_z ∂_x)`. On plane waves
  `e^{ikx}`, the omitted `i` produces `-i σ_x + k σ_z`, which is non-skew-Hermitian for `k ≠ 0`
  and yields a non-unitary propagator (`dirac_missing_i_counterexample`).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_1307_3384

attribute [local instance] Matrix.linftyOpContinuousStar

/-! ### Pauli Matrices and Dirac Coin -/

/-- Pauli matrix `σ_x = [[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

theorem pauliX_def : pauliX = Matrix.of fun i j => if i = j then (0 : ℂ) else 1 := by rfl

@[simp] theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by rfl

/-- Pauli matrix `σ_z = [[1, 0], [0, -1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then (if i = 0 then 1 else -1) else 0

theorem pauliZ_def :
    pauliZ = Matrix.of fun i j => if i = j then (if i = 0 then (1 : ℂ) else -1) else 0 := by rfl

@[simp] theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

@[simp] theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem pauliX_trace : pauliX.trace = 0 := by
  simp [Matrix.trace]

@[simp] theorem pauliZ_trace : pauliZ.trace = 0 := by
  simp [Matrix.trace]

private def diracCoinMat (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = j then (Real.cos ε : ℂ) else -Complex.I * (Real.sin ε : ℂ)

private lemma diracCoinMat_mem_unitary (ε : ℝ) :
    diracCoinMat ε ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hcs : (Real.cos ε : ℂ) ^ 2 + (Real.sin ε : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ε
  fin_cases i <;> fin_cases j <;>
    simp [diracCoinMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
  · linear_combination hcs - (Real.sin ε : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hcs - (Real.sin ε : ℂ) ^ 2 * Complex.I_sq

/-- Unitary Dirac coin `C(ε) = [[cos ε, -i sin ε], [-i sin ε, cos ε]] ∈ U(2)`. -/
def diracCoin (ε : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨diracCoinMat ε, diracCoinMat_mem_unitary ε⟩

theorem diracCoin_def (ε : ℝ) :
    (diracCoin ε : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of fun i j =>
        if i = j then (Real.cos ε : ℂ) else -Complex.I * (Real.sin ε : ℂ) := by rfl

@[simp] theorem diracCoin_apply (ε : ℝ) (i j : Fin 2) :
    diracCoin ε i j =
      if i = j then (Real.cos ε : ℂ) else -Complex.I * (Real.sin ε : ℂ) := by rfl

/-! ### `P(ε)` / `Q(ε)` Decomposition and Lattice Correspondence -/

/-- Left-moving coin projection `Q(ε) = [[0, 0], [-i sin ε, cos ε]]`. -/
def diracQ (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 1 then if j = 0 then -Complex.I * (Real.sin ε : ℂ) else (Real.cos ε : ℂ) else 0

theorem diracQ_def (ε : ℝ) :
    diracQ ε = Matrix.of (fun i j =>
      if i = 1 then if j = 0 then -Complex.I * (Real.sin ε : ℂ) else (Real.cos ε : ℂ)
      else 0) := by rfl

@[simp] theorem diracQ_apply (ε : ℝ) (i j : Fin 2) :
    diracQ ε i j =
      if i = 1 then if j = 0 then -Complex.I * (Real.sin ε : ℂ) else (Real.cos ε : ℂ)
      else 0 := by rfl

/-- Right-moving coin projection `P(ε) = [[cos ε, -i sin ε], [0, 0]]`. -/
def diracP (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then if j = 0 then (Real.cos ε : ℂ) else -Complex.I * (Real.sin ε : ℂ) else 0

theorem diracP_def (ε : ℝ) :
    diracP ε = Matrix.of (fun i j =>
      if i = 0 then if j = 0 then (Real.cos ε : ℂ) else -Complex.I * (Real.sin ε : ℂ)
      else 0) := by rfl

@[simp] theorem diracP_apply (ε : ℝ) (i j : Fin 2) :
    diracP ε i j =
      if i = 0 then if j = 0 then (Real.cos ε : ℂ) else -Complex.I * (Real.sin ε : ℂ)
      else 0 := by rfl

theorem diracQ_add_diracP (ε : ℝ) :
    diracQ ε + diracP ε = (diracCoin ε : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Continuum spatial step operator `Ψ(x) ↦ Q(ε) Ψ(x - ε) + P(ε) Ψ(x + ε)`. -/
def diracStepField (ε : ℝ) (Ψ : ℝ → CoinState) (x : ℝ) : CoinState :=
  WithLp.toLp 2 (diracQ ε *ᵥ (Ψ (x - ε)).ofLp + diracP ε *ᵥ (Ψ (x + ε)).ofLp)

theorem diracStepField_def (ε : ℝ) (Ψ : ℝ → CoinState) (x : ℝ) :
    diracStepField ε Ψ x =
      WithLp.toLp 2 (diracQ ε *ᵥ (Ψ (x - ε)).ofLp + diracP ε *ᵥ (Ψ (x + ε)).ofLp) := by rfl

@[simp] theorem diracStepField_apply (ε : ℝ) (Ψ : ℝ → CoinState) (x : ℝ) (i : Fin 2) :
    diracStepField ε Ψ x i =
      (diracQ ε *ᵥ (Ψ (x - ε)).ofLp + diracP ε *ᵥ (Ψ (x + ε)).ofLp) i := by rfl

theorem diracStepField_apply_zero (ε : ℝ) (Ψ : ℝ → CoinState) (x : ℝ) :
    diracStepField ε Ψ x 0 =
      (Real.cos ε : ℂ) * Ψ (x + ε) 0 + (-Complex.I * (Real.sin ε : ℂ)) * Ψ (x + ε) 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem diracStepField_apply_one (ε : ℝ) (Ψ : ℝ → CoinState) (x : ℝ) :
    diracStepField ε Ψ x 1 =
      (-Complex.I * (Real.sin ε : ℂ)) * Ψ (x - ε) 0 + (Real.cos ε : ℂ) * Ψ (x - ε) 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact componentwise expression for one homogeneous DTQW step with coin `diracCoin ε`. -/
theorem dtqwStepHom_diracCoin_apply (ε : ℝ) (ψ : WalkState) (n : ℤ) :
    dtqwStepHom (diracCoin ε) ψ n =
      WithLp.toLp 2 (diracQ ε *ᵥ (ψ (n - 1)).ofLp + diracP ε *ᵥ (ψ (n + 1)).ofLp) := by
  ext i
  fin_cases i
  · simp [dtqwStepHom_apply, shiftOp_apply_zero, coinOp_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · simp [dtqwStepHom_apply, shiftOp_apply_one, coinOp_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- On a continuum field sampled on the `ε`-spaced lattice `n ↦ Ψ (n * ε)`, one homogeneous DTQW
step with `diracCoin ε` coincides with `diracStepField ε Ψ (n * ε)`. -/
theorem dtqwStepHom_diracCoin_lattice (ε : ℝ) (Ψ : ℝ → CoinState) (ψ : WalkState)
    (hlat : ∀ m : ℤ, ψ m = Ψ ((m : ℝ) * ε)) (n : ℤ) :
    dtqwStepHom (diracCoin ε) ψ n = diracStepField ε Ψ ((n : ℝ) * ε) := by
  rw [dtqwStepHom_diracCoin_apply, diracStepField_def, hlat (n - 1), hlat (n + 1)]
  have hm : ((n - 1 : ℤ) : ℝ) * ε = (n : ℝ) * ε - ε := by push_cast; ring
  have hp : ((n + 1 : ℤ) : ℝ) * ε = (n : ℝ) * ε + ε := by push_cast; ring
  rw [hm, hp]

/-! ### Taylor Expansions of `Q(ε)` and `P(ε)` -/

private lemma abs_cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma sub_sin_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) : x - Real.sin x ≤ x ^ 2 / 2 := by
  have hh_mono : Monotone fun t : ℝ => t - 1 + Real.cos t := by
    refine monotone_of_deriv_nonneg (by fun_prop) fun t => ?_
    have hd : HasDerivAt (fun t : ℝ => t - 1 + Real.cos t) (1 + -Real.sin t) t :=
      ((hasDerivAt_id t).sub_const 1).add (Real.hasDerivAt_cos t)
    rw [hd.deriv]
    linarith [Real.sin_le_one t]
  have hh_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ t - 1 + Real.cos t := fun t ht => by
    simpa using hh_mono ht
  have hg_mono : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - t + Real.sin t) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t := by
      have h1 := (hasDerivAt_pow 2 t).div_const 2
      have h2 : (↑(2 : ℕ) * t ^ (2 - 1) / 2 : ℝ) = t := by norm_num
      rwa [h2] at h1
    have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y + Real.sin y) (t - 1 + Real.cos t) t :=
      (hsq.sub (hasDerivAt_id t)).add (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    exact hh_nonneg t (interior_subset ht)
  have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    Real.sin_zero, add_zero] at h0
  linarith

private lemma abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hx))]
    exact sub_sin_le_sq_div_two hx
  · have hneg : |Real.sin x - x| = |Real.sin (-x) - (-x)| := by
      rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg]
    rw [hneg]
    have hx' : 0 ≤ -x := neg_nonneg.mpr hx
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hx'))]
    simpa [neg_sq] using sub_sin_le_sq_div_two hx'

private lemma matrix_hasDerivAt_of_entries {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {f' : Matrix (Fin 2) (Fin 2) ℂ} {x₀ : ℝ}
    (hf : ∀ i j : Fin 2, HasDerivAt (fun x => f x i j) (f' i j) x₀) :
    HasDerivAt f f' x₀ := by
  have hsum : ∀ x, f x = ∑ i : Fin 2, ∑ j : Fin 2, (f x i j) • Matrix.single i j (1 : ℂ) := by
    intro x; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
  have hsum' : f' = ∑ i : Fin 2, ∑ j : Fin 2, (f' i j) • Matrix.single i j (1 : ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
  rw [show f = fun x => ∑ i : Fin 2, ∑ j : Fin 2, (f x i j) • Matrix.single i j (1 : ℂ) from
    funext hsum, hsum']
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hf i j).smul_const (Matrix.single i j (1 : ℂ))

private lemma hasDerivAt_cexp_zero_cos :
    HasDerivAt (fun ε : ℝ => (Real.cos ε : ℂ)) 0 0 := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cos 0)
  rw [Function.comp_def] at hd
  simpa [Complex.ofRealCLM_apply, -Complex.ofReal_cos] using hd

private lemma hasDerivAt_negI_mul_sin_zero :
    HasDerivAt (fun ε : ℝ => -Complex.I * (Real.sin ε : ℂ)) (-Complex.I) 0 := by
  have hd :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_sin 0)).const_mul
      (-Complex.I)
  simpa [-Complex.ofReal_sin] using hd

/-- First-order derivative of `Q(ε)` at `ε = 0` (`Q'(0) = -i [[0, 0], [1, 0]]`). -/
theorem hasDerivAt_diracQ_zero :
    HasDerivAt diracQ (-Complex.I • Matrix.single (1 : Fin 2) 0 (1 : ℂ)) 0 := by
  refine matrix_hasDerivAt_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [diracQ_apply, Matrix.smul_apply, Matrix.single_apply, Fin.isValue, smul_eq_mul]
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa using hasDerivAt_negI_mul_sin_zero
  · simpa using hasDerivAt_cexp_zero_cos

/-- First-order derivative of `P(ε)` at `ε = 0` (`P'(0) = -i [[0, 1], [0, 0]]`). -/
theorem hasDerivAt_diracP_zero :
    HasDerivAt diracP (-Complex.I • Matrix.single (0 : Fin 2) 1 (1 : ℂ)) 0 := by
  refine matrix_hasDerivAt_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [diracP_apply, Matrix.smul_apply, Matrix.single_apply, Fin.isValue, smul_eq_mul]
  · simpa using hasDerivAt_cexp_zero_cos
  · simpa using hasDerivAt_negI_mul_sin_zero
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)

/-- Global `O(ε²)` operator-norm remainder bound for `Q(ε)` around
`[[0, 0], [0, 1]] - i ε [[0, 0], [1, 0]]`. -/
theorem norm_diracQ_sub_taylor_le (ε : ℝ) :
    ‖diracQ ε - (Matrix.single (1 : Fin 2) 1 (1 : ℂ) -
        (Complex.I * (ε : ℂ)) • Matrix.single (1 : Fin 2) 0 (1 : ℂ))‖ ≤ ε ^ 2 := by
  rw [Matrix.linfty_opNorm_def]
  refine (NNReal.coe_le_coe.mpr ?_).trans_eq (Real.coe_toNNReal _ (sq_nonneg ε))
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg ε)]
  push_cast
  fin_cases i
  · simpa using sq_nonneg ε
  · have h10 : ‖-(Complex.I * (Real.sin ε : ℂ)) + Complex.I * (ε : ℂ)‖ ≤ ε ^ 2 / 2 := by
      have heq : -(Complex.I * (Real.sin ε : ℂ)) + Complex.I * (ε : ℂ) =
          -Complex.I * ((Real.sin ε - ε : ℝ) : ℂ) := by push_cast; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_sin_sub_le ε
    have h11 : ‖(Real.cos ε : ℂ) - 1‖ ≤ ε ^ 2 / 2 := by
      have heq : (Real.cos ε : ℂ) - 1 = ((Real.cos ε - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      exact abs_cos_sub_one_le ε
    simp [Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linarith

/-- Global `O(ε²)` operator-norm remainder bound for `P(ε)` around
`[[1, 0], [0, 0]] - i ε [[0, 1], [0, 0]]`. -/
theorem norm_diracP_sub_taylor_le (ε : ℝ) :
    ‖diracP ε - (Matrix.single (0 : Fin 2) 0 (1 : ℂ) -
        (Complex.I * (ε : ℂ)) • Matrix.single (0 : Fin 2) 1 (1 : ℂ))‖ ≤ ε ^ 2 := by
  rw [Matrix.linfty_opNorm_def]
  refine (NNReal.coe_le_coe.mpr ?_).trans_eq (Real.coe_toNNReal _ (sq_nonneg ε))
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sq_nonneg ε)]
  push_cast
  fin_cases i
  · have h00 : ‖(Real.cos ε : ℂ) - 1‖ ≤ ε ^ 2 / 2 := by
      have heq : (Real.cos ε : ℂ) - 1 = ((Real.cos ε - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      exact abs_cos_sub_one_le ε
    have h01 : ‖-(Complex.I * (Real.sin ε : ℂ)) + Complex.I * (ε : ℂ)‖ ≤ ε ^ 2 / 2 := by
      have heq : -(Complex.I * (Real.sin ε : ℂ)) + Complex.I * (ε : ℂ) =
          -Complex.I * ((Real.sin ε - ε : ℝ) : ℂ) := by push_cast; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact abs_sin_sub_le ε
    simp [Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linarith
  · simpa using sq_nonneg ε

/-! ### Generator Limit to the `(1+1)`-Dimensional Dirac Operator -/

private lemma tendsto_cos_sub_one_div_nhdsNE_zero :
    Tendsto (fun ε : ℝ => (((Real.cos ε - 1 : ℝ) / ε : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  have hre : Tendsto (fun ε : ℝ => (Real.cos ε - 1) / ε) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => -((1 - Real.cos ε) / ε)) (𝓝[≠] 0) (𝓝 (-0)) :=
      Real.tendsto_one_sub_cos_div_nhdsNE_zero.neg
    refine (h1.congr' (Eventually.of_forall fun ε => by ring)).trans_eq (by simp)
  exact ((Complex.continuous_ofReal.continuousAt.tendsto).comp hre).trans_eq (by simp)

private lemma tendsto_sin_div_nhdsNE_zero :
    Tendsto (fun ε : ℝ => ((Real.sin ε / ε : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
  have hre : Tendsto (fun ε : ℝ => Real.sin ε / ε) (𝓝[≠] 0) (𝓝 1) := by
    have hsl := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
    refine (hsl.congr' (Eventually.of_forall fun ε => ?_)).trans_eq (by simp)
    simp [slope_def_field]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto).comp hre).trans_eq (by simp)

private lemma hasDerivAt_coord {Ψ : ℝ → CoinState} {dΨ : CoinState} {x : ℝ}
    (hΨ : HasDerivAt Ψ dΨ x) (i : Fin 2) :
    HasDerivAt (fun y : ℝ => Ψ y i) (dΨ i) x := by
  let proj : CoinState →L[ℝ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) i).restrictScalars ℝ
  exact proj.hasFDerivAt.comp_hasDerivAt x hΨ

/-- Dirac generator limit theorem: for any differentiable spinor field `Ψ` with derivative `dΨ`
at `x`, the difference quotient `ε⁻¹ (diracStepField ε Ψ x - Ψ x)` converges to
`(-i σ_x + σ_z ∂_x) Ψ(x) = -i (σ_x + i σ_z ∂_x) Ψ(x)` as `ε → 0`. -/
theorem tendsto_diracStepField_sub_div (Ψ : ℝ → CoinState) (dΨ : CoinState) (x : ℝ)
    (hΨ : HasDerivAt Ψ dΨ x) :
    Tendsto (fun ε : ℝ => (ε⁻¹ : ℂ) • (diracStepField ε Ψ x - Ψ x)) (𝓝[≠] 0)
      (𝓝 (WithLp.toLp 2 (-Complex.I • (pauliX *ᵥ (Ψ x).ofLp) + pauliZ *ᵥ dΨ.ofLp))) := by
  let target : CoinState :=
    WithLp.toLp 2 (-Complex.I • (pauliX *ᵥ (Ψ x).ofLp) + pauliZ *ᵥ dΨ.ofLp)
  have hcont : ContinuousAt Ψ x := hΨ.continuousAt
  have hp : Tendsto (fun ε : ℝ => Ψ (x + ε)) (𝓝[≠] 0) (𝓝 (Ψ x)) := by
    refine hcont.tendsto.comp ?_
    have hadd : Tendsto (fun ε : ℝ => x + ε) (𝓝 (0 : ℝ)) (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa using hadd.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε : ℝ => Ψ (x - ε)) (𝓝[≠] 0) (𝓝 (Ψ x)) := by
    refine hcont.tendsto.comp ?_
    have hsub : Tendsto (fun ε : ℝ => x - ε) (𝓝 (0 : ℝ)) (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using hsub.mono_left nhdsWithin_le_nhds
  have hcomp : ∀ i : Fin 2,
      Tendsto (fun ε : ℝ => ((ε⁻¹ : ℂ) • (diracStepField ε Ψ x - Ψ x)).ofLp i)
        (𝓝[≠] 0) (𝓝 (target.ofLp i)) := by
    intro i
    fin_cases i
    · have hΨ0 : Tendsto (fun ε : ℝ => Ψ (x + ε) 0) (𝓝[≠] 0) (𝓝 (Ψ x 0)) :=
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0).continuous.continuousAt.tendsto).comp hp
      have hΨ1 : Tendsto (fun ε : ℝ => Ψ (x + ε) 1) (𝓝[≠] 0) (𝓝 (Ψ x 1)) :=
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1).continuous.continuousAt.tendsto).comp hp
      have hd0 :
          Tendsto (fun ε : ℝ => (ε⁻¹ : ℂ) * (Ψ (x + ε) 0 - Ψ x 0)) (𝓝[≠] 0) (𝓝 (dΨ 0)) := by
        have hadd : HasDerivAt (fun ε : ℝ => x + ε) 1 0 := by
          have h := (hasDerivAt_const (0 : ℝ) x).add (hasDerivAt_id (0 : ℝ))
          rwa [zero_add] at h
        have hcoord : HasDerivAt (fun y : ℝ => Ψ y 0) (dΨ 0) (x + 0) := by
          rw [add_zero]
          exact hasDerivAt_coord hΨ 0
        have hsl := hasDerivAt_iff_tendsto_slope.mp (hcoord.scomp (0 : ℝ) hadd)
        rw [one_smul] at hsl
        refine hsl.congr' (Eventually.of_forall fun ε => ?_)
        simp [slope, vsub_eq_sub, Complex.real_smul, add_zero, sub_zero]
      have hlim : Tendsto (fun ε : ℝ =>
          (((Real.cos ε - 1 : ℝ) / ε : ℝ) : ℂ) * Ψ (x + ε) 0 +
            (-Complex.I) * ((Real.sin ε / ε : ℝ) : ℂ) * Ψ (x + ε) 1 +
            (ε⁻¹ : ℂ) * (Ψ (x + ε) 0 - Ψ x 0))
          (𝓝[≠] 0) (𝓝 (0 * Ψ x 0 + (-Complex.I) * 1 * Ψ x 1 + dΨ 0)) :=
        ((tendsto_cos_sub_one_div_nhdsNE_zero.mul hΨ0).add
          ((tendsto_const_nhds.mul tendsto_sin_div_nhdsNE_zero).mul hΨ1)).add hd0
      have hev : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
          ((ε⁻¹ : ℂ) • (diracStepField ε Ψ x - Ψ x)).ofLp 0 =
            (((Real.cos ε - 1 : ℝ) / ε : ℝ) : ℂ) * Ψ (x + ε) 0 +
              (-Complex.I) * ((Real.sin ε / ε : ℝ) : ℂ) * Ψ (x + ε) 1 +
              (ε⁻¹ : ℂ) * (Ψ (x + ε) 0 - Ψ x 0) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
        change (ε⁻¹ : ℂ) * (diracStepField ε Ψ x 0 - Ψ x 0) = _
        rw [diracStepField_apply_zero]
        push_cast
        field_simp [hεc]
        ring
      refine (hlim.congr' (hev.mono fun _ h => h.symm)).trans_eq ?_
      simp [target, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have hΨ0 : Tendsto (fun ε : ℝ => Ψ (x - ε) 0) (𝓝[≠] 0) (𝓝 (Ψ x 0)) :=
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0).continuous.continuousAt.tendsto).comp hm
      have hΨ1 : Tendsto (fun ε : ℝ => Ψ (x - ε) 1) (𝓝[≠] 0) (𝓝 (Ψ x 1)) :=
        ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1).continuous.continuousAt.tendsto).comp hm
      have hd1 : Tendsto (fun ε : ℝ => (ε⁻¹ : ℂ) * (Ψ (x - ε) 1 - Ψ x 1))
          (𝓝[≠] 0) (𝓝 (-dΨ 1)) := by
        have hsub : HasDerivAt (fun ε : ℝ => x - ε) (-1) 0 := by
          have h := (hasDerivAt_const (0 : ℝ) x).sub (hasDerivAt_id (0 : ℝ))
          rwa [zero_sub] at h
        have hcoord : HasDerivAt (fun y : ℝ => Ψ y 1) (dΨ 1) (x - 0) := by
          rw [sub_zero]
          exact hasDerivAt_coord hΨ 1
        have hsl := hasDerivAt_iff_tendsto_slope.mp (hcoord.scomp (0 : ℝ) hsub)
        rw [show ((-1 : ℝ) • dΨ 1) = -dΨ 1 by simp] at hsl
        refine hsl.congr' (Eventually.of_forall fun ε => ?_)
        simp [slope, vsub_eq_sub, Complex.real_smul, sub_zero]
      have hlim : Tendsto (fun ε : ℝ =>
          (-Complex.I) * ((Real.sin ε / ε : ℝ) : ℂ) * Ψ (x - ε) 0 +
            (((Real.cos ε - 1 : ℝ) / ε : ℝ) : ℂ) * Ψ (x - ε) 1 +
            (ε⁻¹ : ℂ) * (Ψ (x - ε) 1 - Ψ x 1))
          (𝓝[≠] 0) (𝓝 ((-Complex.I) * 1 * Ψ x 0 + 0 * Ψ x 1 + (-dΨ 1))) :=
        (((tendsto_const_nhds.mul tendsto_sin_div_nhdsNE_zero).mul hΨ0).add
          (tendsto_cos_sub_one_div_nhdsNE_zero.mul hΨ1)).add hd1
      have hev : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
          ((ε⁻¹ : ℂ) • (diracStepField ε Ψ x - Ψ x)).ofLp 1 =
            (-Complex.I) * ((Real.sin ε / ε : ℝ) : ℂ) * Ψ (x - ε) 0 +
              (((Real.cos ε - 1 : ℝ) / ε : ℝ) : ℂ) * Ψ (x - ε) 1 +
              (ε⁻¹ : ℂ) * (Ψ (x - ε) 1 - Ψ x 1) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
        change (ε⁻¹ : ℂ) * (diracStepField ε Ψ x 1 - Ψ x 1) = _
        rw [diracStepField_apply_one]
        push_cast
        field_simp [hεc]
        ring
      refine (hlim.congr' (hev.mono fun _ h => h.symm)).trans_eq ?_
      simp [target, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpi := tendsto_pi_nhds.mpr hcomp
  have htoLp := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto).comp hpi
  simpa only [Function.comp_def, WithLp.toLp_ofLp] using htoLp

/-! ### Fourier-Space Generator, Semigroup Convergence, and Dirac PDE -/

/-- Fourier-space Dirac Hamiltonian `-i σ_x + i k σ_z` for momentum `k : ℝ`. -/
def diracHamiltonianFourier (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -Complex.I • pauliX + (Complex.I * (k : ℂ)) • pauliZ

theorem diracHamiltonianFourier_def (k : ℝ) :
    diracHamiltonianFourier k = -Complex.I • pauliX + (Complex.I * (k : ℂ)) • pauliZ := by rfl

@[simp] theorem diracHamiltonianFourier_apply (k : ℝ) (i j : Fin 2) :
    diracHamiltonianFourier k i j =
      if i = j then (if i = 0 then Complex.I * k else -(Complex.I * k)) else -Complex.I := by
  fin_cases i <;> fin_cases j <;> simp [diracHamiltonianFourier]

theorem diracHamiltonianFourier_conjTranspose (k : ℝ) :
    (diracHamiltonianFourier k)ᴴ = -diracHamiltonianFourier k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem diracHamiltonianFourier_trace (k : ℝ) :
    (diracHamiltonianFourier k).trace = 0 := by
  simp [Matrix.trace]

private lemma norm_cexp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    have hsplit : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
        ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      push_cast
      ring
    rw [hsplit, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hid : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
      have hcs := Real.cos_sq_add_sin_sq θ
      linear_combination hcs
    rw [hid, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_cexp_mul_I_sub_linear_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ))‖ ≤ θ ^ 2 := by
  have hsplit : Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ)) =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ - θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_cos_sub_one_le θ, abs_sin_sub_le θ]

private lemma norm_diracFourierStep_sub_linear_le (ε k : ℝ) :
    ‖(dtqwFourierStep (diracCoin ε) (-1) (ε * k) : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 + ε • diracHamiltonianFourier k)‖ ≤ (1 + |k| + k ^ 2) * ε ^ 2 := by
  rw [Matrix.linfty_opNorm_def]
  refine (NNReal.coe_le_coe.mpr ?_).trans_eq (Real.coe_toNNReal _ (by positivity))
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  push_cast
  have hnorm_pos : ‖Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_neg : ‖Complex.exp (Complex.I * ((-(ε * k) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h00 : ‖Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) * (Real.cos ε : ℂ) -
      (1 + (ε : ℂ) * (Complex.I * (k : ℂ)))‖ ≤ (1 / 2 + k ^ 2) * ε ^ 2 := by
    have heq : Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) * (Real.cos ε : ℂ) -
        (1 + (ε : ℂ) * (Complex.I * (k : ℂ))) =
        Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) * ((Real.cos ε - 1 : ℝ) : ℂ) +
          (Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) -
            (1 + Complex.I * ((ε * k : ℝ) : ℂ))) := by
      push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnorm_pos, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_cos_sub_one_le ε
    have h2 := norm_cexp_mul_I_sub_linear_le (ε * k)
    linarith [show (ε * k) ^ 2 = k ^ 2 * ε ^ 2 by ring]
  have h01 : ‖Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) * (-Complex.I * (Real.sin ε : ℂ)) -
      (ε : ℂ) * (-Complex.I)‖ ≤ (1 / 2 + |k|) * ε ^ 2 := by
    have heq : Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) * (-Complex.I * (Real.sin ε : ℂ)) -
        (ε : ℂ) * (-Complex.I) =
        Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) * (-Complex.I) *
          ((Real.sin ε - ε : ℝ) : ℂ) +
          (-Complex.I) * (ε : ℂ) * (Complex.exp (Complex.I * ((ε * k : ℝ) : ℂ)) - 1) := by
      push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnorm_pos, one_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_sin_sub_le ε
    have h2 := mul_le_mul_of_nonneg_left (norm_cexp_mul_I_sub_one_le (ε * k)) (abs_nonneg ε)
    have hab : |ε| * |ε * k| = |k| * ε ^ 2 := by
      rw [abs_mul, ← mul_assoc, abs_mul_abs_self]; ring
    linarith
  have h10 : ‖Complex.exp (-(Complex.I * ((ε * k : ℝ) : ℂ))) * (-Complex.I * (Real.sin ε : ℂ)) -
      (ε : ℂ) * (-Complex.I)‖ ≤ (1 / 2 + |k|) * ε ^ 2 := by
    have heq : Complex.exp (-(Complex.I * ((ε * k : ℝ) : ℂ))) * (-Complex.I * (Real.sin ε : ℂ)) -
        (ε : ℂ) * (-Complex.I) =
        Complex.exp (Complex.I * ((-(ε * k) : ℝ) : ℂ)) * (-Complex.I) *
          ((Real.sin ε - ε : ℝ) : ℂ) +
          (-Complex.I) * (ε : ℂ) * (Complex.exp (Complex.I * ((-(ε * k) : ℝ) : ℂ)) - 1) := by
      have hexp : -(Complex.I * ((ε * k : ℝ) : ℂ)) = Complex.I * ((-(ε * k) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp]
      push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hnorm_neg, one_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_sin_sub_le ε
    have h2 := mul_le_mul_of_nonneg_left (norm_cexp_mul_I_sub_one_le (-(ε * k))) (abs_nonneg ε)
    have hab : |ε| * |-(ε * k)| = |k| * ε ^ 2 := by
      rw [abs_neg, abs_mul, ← mul_assoc, abs_mul_abs_self]; ring
    linarith
  have h11 : ‖Complex.exp (-(Complex.I * ((ε * k : ℝ) : ℂ))) * (Real.cos ε : ℂ) -
      (1 + (ε : ℂ) * -(Complex.I * (k : ℂ)))‖ ≤ (1 / 2 + k ^ 2) * ε ^ 2 := by
    have heq : Complex.exp (-(Complex.I * ((ε * k : ℝ) : ℂ))) * (Real.cos ε : ℂ) -
        (1 + (ε : ℂ) * -(Complex.I * (k : ℂ))) =
        Complex.exp (Complex.I * ((-(ε * k) : ℝ) : ℂ)) * ((Real.cos ε - 1 : ℝ) : ℂ) +
          (Complex.exp (Complex.I * ((-(ε * k) : ℝ) : ℂ)) -
            (1 + Complex.I * ((-(ε * k) : ℝ) : ℂ))) := by
      have hexp : -(Complex.I * ((ε * k : ℝ) : ℂ)) = Complex.I * ((-(ε * k) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp]
      push_cast; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnorm_neg, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_cos_sub_one_le ε
    have h2 := norm_cexp_mul_I_sub_linear_le (-(ε * k))
    linarith [show (-(ε * k)) ^ 2 = k ^ 2 * ε ^ 2 by ring]
  fin_cases i
  · have h00' : ‖Complex.exp (Complex.I * ((ε : ℂ) * (k : ℂ))) * (Real.cos ε : ℂ) -
        (1 + (ε : ℂ) * (Complex.I * (k : ℂ)))‖ ≤ (1 / 2 + k ^ 2) * ε ^ 2 := by
      convert h00 using 2; push_cast; ring
    have h01' : ‖-(Complex.exp (Complex.I * ((ε : ℂ) * (k : ℂ))) *
        (Complex.I * (Real.sin ε : ℂ))) + (ε : ℂ) * Complex.I‖ ≤ (1 / 2 + |k|) * ε ^ 2 := by
      convert h01 using 2; push_cast; ring
    simp [Fin.sum_univ_two, Matrix.smul_apply, Complex.real_smul,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    linarith
  · have h10' : ‖-(Complex.exp (-(Complex.I * ((ε : ℂ) * (k : ℂ)))) *
        (Complex.I * (Real.sin ε : ℂ))) + (ε : ℂ) * Complex.I‖ ≤ (1 / 2 + |k|) * ε ^ 2 := by
      convert h10 using 2; push_cast; ring
    have h11' : ‖Complex.exp (-(Complex.I * ((ε : ℂ) * (k : ℂ)))) * (Real.cos ε : ℂ) -
        (1 + -((ε : ℂ) * (Complex.I * (k : ℂ))))‖ ≤ (1 / 2 + k ^ 2) * ε ^ 2 := by
      convert h11 using 2; push_cast; ring
    simp [Fin.sum_univ_two, Matrix.smul_apply, Complex.real_smul,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    linarith

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) x]
  have hs : Summable fun m : ℕ => (((m.factorial : ℝ)⁻¹) • x ^ m) := by
    simpa using NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hsplit : (∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • x ^ m) =
      (∑ m ∈ Finset.range 2, ((m.factorial : ℝ)⁻¹) • x ^ m) +
        ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • x ^ (k + 2) := by
    simpa [Finset.sum_range_succ] using (hs.sum_add_tsum_nat_add 2).symm
  have h01 : (∑ m ∈ Finset.range 2, ((m.factorial : ℝ)⁻¹) • x ^ m) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsplit, h01, add_sub_cancel_left]
  have hsum : HasSum (fun k : ℕ => ‖x‖ ^ 2 * ((k.factorial : ℝ)⁻¹ • ‖x‖ ^ k))
      (‖x‖ ^ 2 * Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ 2)
  refine tsum_of_norm_bounded hsum fun k => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  have hfac : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2))
  have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ 2 * ‖x‖ ^ k := by
    rw [add_comm k 2, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le x 2) (norm_pow_le x k)
      (norm_nonneg _) (by positivity))
  calc (((k + 2).factorial : ℝ)⁻¹) * ‖x ^ (k + 2)‖
      ≤ (k.factorial : ℝ)⁻¹ * (‖x‖ ^ 2 * ‖x‖ ^ k) :=
        mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖x‖ ^ k) := by ring

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (X Y : R) (n : ℕ) :
    X ^ n - Y ^ n = ∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, pow_succ, Nat.succ_sub_one, Nat.sub_self, pow_zero,
      mul_one]
    have hsum : (∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - j)) =
        (∑ j ∈ Finset.range n, X ^ j * (X - Y) * Y ^ (n - 1 - j)) * Y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hpow : Y ^ (n - j) = Y ^ (n - 1 - j) * Y := by
        rw [← pow_succ, show n - 1 - j + 1 = n - j by omega]
      rw [hpow, ← mul_assoc]
    rw [hsum, ← ih]
    noncomm_ring

private lemma tendsto_pow_of_sub_one_add_div_le {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    (M : ℕ → 𝔸) (A : 𝔸) (t C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ n : ℕ, 1 ≤ n → ‖M n - (1 + (t / n : ℝ) • A)‖ ≤ C / (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => M n ^ n) atTop (𝓝 (NormedSpace.exp (t • A))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let D : ℝ := |t| * ‖A‖ + C
  have hD : 0 ≤ D := by positivity
  let K : ℝ := Real.exp D * (C + t ^ 2 * ‖A‖ ^ 2 * Real.exp (|t| * ‖A‖)) *
    Real.exp (|t| * ‖A‖)
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ n : ℕ, 1 ≤ n → ‖M n ^ n - NormedSpace.exp (t • A)‖ ≤ K / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    let x : 𝔸 := (t / n : ℝ) • A
    let Y : 𝔸 := NormedSpace.exp x
    have hYn : Y ^ n = NormedSpace.exp (t • A) := by
      rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ n x, smul_smul,
        mul_div_cancel₀ _ hn_ne]
    rw [← hYn, pow_sub_pow_eq_sum (M n) Y n]
    have hnorm_x : ‖x‖ = |t| * ‖A‖ / n := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_mul_eq_mul_div]
    have hXY : ‖M n - Y‖ ≤ (C + t ^ 2 * ‖A‖ ^ 2 * Real.exp (|t| * ‖A‖)) / (n : ℝ) ^ 2 := by
      have h1 := hM n hn
      have h2 := norm_exp_sub_one_sub_le x
      have hexp_le : Real.exp ‖x‖ ≤ Real.exp (|t| * ‖A‖) := by
        rw [Real.exp_le_exp, hnorm_x]
        exact div_le_self (by positivity) (by exact_mod_cast hn)
      have hnorm_sq : ‖x‖ ^ 2 = t ^ 2 * ‖A‖ ^ 2 / (n : ℝ) ^ 2 := by
        rw [hnorm_x, div_pow, mul_pow, sq_abs]
      have h2' : ‖Y - (1 + x)‖ ≤ t ^ 2 * ‖A‖ ^ 2 * Real.exp (|t| * ‖A‖) / (n : ℝ) ^ 2 := by
        calc ‖Y - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := h2
          _ ≤ (t ^ 2 * ‖A‖ ^ 2 / (n : ℝ) ^ 2) * Real.exp (|t| * ‖A‖) := by
              rw [hnorm_sq]; gcongr
          _ = t ^ 2 * ‖A‖ ^ 2 * Real.exp (|t| * ‖A‖) / (n : ℝ) ^ 2 := by ring
      have htri : ‖M n - Y‖ ≤ ‖M n - (1 + x)‖ + ‖Y - (1 + x)‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (M n - (1 + x)) (Y - (1 + x))
      linarith [show (C + t ^ 2 * ‖A‖ ^ 2 * Real.exp (|t| * ‖A‖)) / (n : ℝ) ^ 2 =
        C / (n : ℝ) ^ 2 + t ^ 2 * ‖A‖ ^ 2 * Real.exp (|t| * ‖A‖) / (n : ℝ) ^ 2 by ring]
    have hMn_le : ‖M n‖ ≤ 1 + D / n := by
      have h1 := hM n hn
      have hMn1 : ‖M n‖ ≤ ‖1 + x‖ + ‖M n - (1 + x)‖ := by
        simpa using norm_add_le (1 + x) (M n - (1 + x))
      have h1x : ‖1 + x‖ ≤ 1 + |t| * ‖A‖ / n := by
        refine (norm_add_le 1 x).trans ?_
        rw [norm_one, hnorm_x]
      have hCn : C / (n : ℝ) ^ 2 ≤ C / n := by
        gcongr
        exact le_self_pow₀ (by exact_mod_cast hn) (by omega)
      linarith [show D / n = |t| * ‖A‖ / n + C / n by simp [D, add_div]]
    have hY_le : ‖Y‖ ≤ Real.exp (|t| * ‖A‖ / n) := by
      rw [← hnorm_x]
      have hpow : ∀ m : ℕ, ‖x ^ m‖ ≤ 1 * ‖x‖ ^ m := fun m => by
        rw [one_mul]; exact norm_pow_le x m
      simpa using TauCeti.norm_exp_le_mul_exp_of_norm_pow_le hpow
    have hterm : ∀ j ∈ Finset.range n,
        ‖M n ^ j * (M n - Y) * Y ^ (n - 1 - j)‖ ≤ K / (n : ℝ) ^ 2 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hMj : ‖M n ^ j‖ ≤ Real.exp D := by
        refine (norm_pow_le (M n) j).trans ?_
        have hpow_j : ‖M n‖ ^ j ≤ (1 + D / n) ^ j := pow_le_pow_left₀ (norm_nonneg _) hMn_le j
        have h1D : 1 + D / n ≤ Real.exp (D / n) := by linarith [Real.add_one_le_exp (D / n)]
        have hpow_exp : (1 + D / n) ^ j ≤ Real.exp (j * (D / n)) := by
          calc (1 + D / n) ^ j ≤ Real.exp (D / n) ^ j := pow_le_pow_left₀ (by positivity) h1D j
            _ = Real.exp (j * (D / n)) := (Real.exp_nat_mul _ j).symm
        have hj_le : (j : ℝ) * (D / n) ≤ D := by
          rw [mul_div_assoc', div_le_iff₀ hn_pos]
          nlinarith [show (j : ℝ) ≤ n by exact_mod_cast hj.le]
        exact hpow_j.trans (hpow_exp.trans (Real.exp_le_exp.mpr hj_le))
      have hYj : ‖Y ^ (n - 1 - j)‖ ≤ Real.exp (|t| * ‖A‖) := by
        refine (norm_pow_le Y _).trans ?_
        have hpow_y : ‖Y‖ ^ (n - 1 - j) ≤ Real.exp ((n - 1 - j : ℕ) * (|t| * ‖A‖ / n)) := by
          calc ‖Y‖ ^ (n - 1 - j) ≤ Real.exp (|t| * ‖A‖ / n) ^ (n - 1 - j) :=
              pow_le_pow_left₀ (norm_nonneg _) hY_le _
            _ = Real.exp ((n - 1 - j : ℕ) * (|t| * ‖A‖ / n)) := (Real.exp_nat_mul _ _).symm
        have hn_le : ((n - 1 - j : ℕ) : ℝ) * (|t| * ‖A‖ / n) ≤ |t| * ‖A‖ := by
          rw [mul_div_assoc', div_le_iff₀ hn_pos]
          have hsub : ((n - 1 - j : ℕ) : ℝ) ≤ n :=
            by exact_mod_cast (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
          nlinarith [mul_nonneg (abs_nonneg t) (norm_nonneg A), hsub]
        exact hpow_y.trans (Real.exp_le_exp.mpr hn_le)
      have hmul : ‖M n ^ j * (M n - Y) * Y ^ (n - 1 - j)‖ ≤
          ‖M n ^ j‖ * ‖M n - Y‖ * ‖Y ^ (n - 1 - j)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      calc ‖M n ^ j * (M n - Y) * Y ^ (n - 1 - j)‖
          ≤ ‖M n ^ j‖ * ‖M n - Y‖ * ‖Y ^ (n - 1 - j)‖ := hmul
        _ ≤ Real.exp D * ((C + t ^ 2 * ‖A‖ ^ 2 * Real.exp (|t| * ‖A‖)) / (n : ℝ) ^ 2) *
              Real.exp (|t| * ‖A‖) :=
            mul_le_mul (mul_le_mul hMj hXY (norm_nonneg _) (Real.exp_pos _).le) hYj
              (norm_nonneg _) (by positivity)
        _ = K / (n : ℝ) ^ 2 := by simp [K]; ring
    calc ‖∑ j ∈ Finset.range n, M n ^ j * (M n - Y) * Y ^ (n - 1 - j)‖
        ≤ ∑ j ∈ Finset.range n, ‖M n ^ j * (M n - Y) * Y ^ (n - 1 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, K / (n : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = (n : ℝ) * (K / (n : ℝ) ^ 2) := by simp
      _ = K / (n : ℝ) := by field_simp [hn_ne]
  refine squeeze_zero' (g := fun n : ℕ => K / (n : ℝ))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact hbound n hn
  · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Fourier-space semigroup convergence: the `n`-step discrete Fourier walk with lattice spacing
`ε = t / n` converges to `exp(t (-i σ_x + i k σ_z))`. -/
theorem tendsto_diracFourierStep_pow (t k : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (dtqwFourierStep (diracCoin (t / n)) (-1) ((t / n) * k) : Matrix (Fin 2) (Fin 2) ℂ) ^ n)
      atTop (𝓝 (NormedSpace.exp (t • diracHamiltonianFourier k))) := by
  refine tendsto_pow_of_sub_one_add_div_le
    (fun n => (dtqwFourierStep (diracCoin (t / n)) (-1) ((t / n) * k) : Matrix (Fin 2) (Fin 2) ℂ))
    (diracHamiltonianFourier k) t ((1 + |k| + k ^ 2) * t ^ 2) (by positivity) fun n _ => ?_
  have h := norm_diracFourierStep_sub_linear_le (t / n) k
  convert h using 1
  ring

/-- Unitarity of the Fourier-space Dirac propagator `exp (t (-i σ_x + i k σ_z))` in `U(2)`. -/
theorem exp_diracHamiltonianFourier_mem_unitaryGroup (k t : ℝ) :
    NormedSpace.exp (t • diracHamiltonianFourier k) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
    diracHamiltonianFourier_conjTranspose, smul_neg]

/-- Norm preservation of `exp (t (-i σ_x + i k σ_z))` acting on `CoinState`. -/
theorem norm_exp_diracHamiltonianFourier_mulVec (k t : ℝ) (v : CoinState) :
    ‖WithLp.toLp 2 (NormedSpace.exp (t • diracHamiltonianFourier k) *ᵥ v.ofLp)‖ = ‖v‖ := by
  let U : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨NormedSpace.exp (t • diracHamiltonianFourier k),
      exp_diracHamiltonianFourier_mem_unitaryGroup k t⟩
  simpa [U, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
    (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map v

/-- Initial value and ODE for the Fourier-space Dirac propagator:
`U(0) = 1` and `d/dt U(t) = (-i σ_x + i k σ_z) U(t)`. -/
theorem hasDerivAt_diracFourierPropagator (k t : ℝ) :
    NormedSpace.exp ((0 : ℝ) • diracHamiltonianFourier k) = 1 ∧
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • diracHamiltonianFourier k))
        (diracHamiltonianFourier k * NormedSpace.exp (t • diracHamiltonianFourier k)) t :=
  ⟨by simp, hasDerivAt_exp_smul_const' (diracHamiltonianFourier k) t⟩

/-- Plane-wave spinor `Ψ(t, x) = e^{ikx} exp(t (-i σ_x + i k σ_z)) v`. -/
def diracPlaneWave (k : ℝ) (v : CoinState) (t x : ℝ) : CoinState :=
  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) •
    WithLp.toLp 2 (NormedSpace.exp (t • diracHamiltonianFourier k) *ᵥ v.ofLp)

theorem diracPlaneWave_def (k : ℝ) (v : CoinState) (t x : ℝ) :
    diracPlaneWave k v t x =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) •
        WithLp.toLp 2 (NormedSpace.exp (t • diracHamiltonianFourier k) *ᵥ v.ofLp) := by rfl

@[simp] theorem diracPlaneWave_apply (k : ℝ) (v : CoinState) (t x : ℝ) (i : Fin 2) :
    diracPlaneWave k v t x i =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        (NormedSpace.exp (t • diracHamiltonianFourier k) *ᵥ v.ofLp) i := by rfl

private lemma hasDerivAt_planeWave_spatial (k : ℝ) (v : CoinState) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => diracPlaneWave k v t y)
      ((Complex.I * (k : ℂ)) • diracPlaneWave k v t x) x := by
  have harg :
      HasDerivAt (fun y : ℝ => Complex.I * (k : ℂ) * (y : ℂ)) (Complex.I * (k : ℂ)) x := by
    have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa using hid.const_mul (Complex.I * (k : ℂ))
  have hexp : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) x :=
    (Complex.hasDerivAt_exp _).comp x harg
  have hsmul : HasDerivAt
      (fun y : ℝ => Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) •
        WithLp.toLp 2 (NormedSpace.exp (t • diracHamiltonianFourier k) *ᵥ v.ofLp))
      ((Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) •
        WithLp.toLp 2 (NormedSpace.exp (t • diracHamiltonianFourier k) *ᵥ v.ofLp)) x :=
    hexp.smul_const _
  have hfn : (fun y : ℝ => diracPlaneWave k v t y) =
      fun y : ℝ => Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) •
        WithLp.toLp 2 (NormedSpace.exp (t • diracHamiltonianFourier k) *ᵥ v.ofLp) := by
    funext y; exact diracPlaneWave_def k v t y
  rw [hfn]
  convert hsmul using 1
  ext i
  simp [diracPlaneWave_apply]
  ring

private lemma norm_toLp_mulVec_le (M : Matrix (Fin 2) (Fin 2) ℂ) (v : CoinState) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ 2 * ‖M‖ * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ^ 2 ≤ (2 * ‖M‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin 2, ‖(M *ᵥ v.ofLp) i‖ ≤ ‖M‖ * ‖v‖ := by
      intro i
      have hsum : (∑ j : Fin 2, ‖M i j‖) ≤ ‖M‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hle := NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun r : Fin 2 => ∑ j : Fin 2, ‖M r j‖₊) (Finset.mem_univ i))
        simpa using hle
      calc ‖(M *ᵥ v.ofLp) i‖
          = ‖∑ j : Fin 2, M i j * v.ofLp j‖ := by rfl
        _ ≤ ∑ j : Fin 2, ‖M i j * v.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j : Fin 2, ‖M i j‖ * ‖v.ofLp j‖ := by simp
        _ ≤ ∑ j : Fin 2, ‖M i j‖ * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)
        _ = (∑ j : Fin 2, ‖M i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ ‖M‖ * ‖v‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    calc ∑ i : Fin 2, ‖(WithLp.toLp 2 (M *ᵥ v.ofLp)) i‖ ^ 2
        = ∑ i : Fin 2, ‖(M *ᵥ v.ofLp) i‖ ^ 2 := by rfl
      _ ≤ ∑ _i : Fin 2, (‖M‖ * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_le_sq' (by
            linarith [norm_nonneg ((M *ᵥ v.ofLp) i), mul_nonneg (norm_nonneg M) (norm_nonneg v)])
            (hrow i)
      _ = 2 * (‖M‖ * ‖v‖) ^ 2 := by simp
      _ ≤ (2 * ‖M‖ * ‖v‖) ^ 2 := by
          have hnn : 0 ≤ (‖M‖ * ‖v‖) ^ 2 := by positivity
          nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma hasDerivAt_planeWave_time (k : ℝ) (v : CoinState) (t x : ℝ) :
    HasDerivAt (fun s : ℝ => diracPlaneWave k v s x)
      (WithLp.toLp 2
        (-Complex.I • (pauliX *ᵥ (diracPlaneWave k v t x).ofLp) +
          pauliZ *ᵥ ((Complex.I * (k : ℂ)) • diracPlaneWave k v t x).ofLp)) t := by
  let c : ℂ := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let A : Matrix (Fin 2) (Fin 2) ℂ := diracHamiltonianFourier k
  let E : Matrix (Fin 2) (Fin 2) ℂ := NormedSpace.exp (t • A)
  have hdpw : ∀ u : ℝ, diracPlaneWave k v u x =
      c • WithLp.toLp 2 (NormedSpace.exp (u • A) *ᵥ v.ofLp) :=
    fun u => diracPlaneWave_def k v u x
  have hE : NormedSpace.exp (t • A) = E := rfl
  have htarget :
      WithLp.toLp 2
          (-Complex.I • (pauliX *ᵥ (diracPlaneWave k v t x).ofLp) +
            pauliZ *ᵥ ((Complex.I * (k : ℂ)) • diracPlaneWave k v t x).ofLp) =
        c • WithLp.toLp 2 ((A * E) *ᵥ v.ofLp) := by
    ext i
    rw [hdpw t, hE, ← Matrix.mulVec_mulVec]
    set w : Fin 2 → ℂ := E *ᵥ v.ofLp
    fin_cases i <;>
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  rw [htarget, hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hU : Tendsto (fun s : ℝ =>
      ‖slope (fun u : ℝ => NormedSpace.exp (u • A)) t s - A * E‖) (𝓝[≠] t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_diracFourierPropagator k t).2)
  have hmul : Tendsto (fun s : ℝ =>
      (‖c‖ * 2 * ‖v‖) *
        ‖slope (fun u : ℝ => NormedSpace.exp (u • A)) t s - A * E‖) (𝓝[≠] t) (𝓝 0) := by
    simpa using hU.const_mul (‖c‖ * 2 * ‖v‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmul
  filter_upwards [self_mem_nhdsWithin] with s _hs
  have hdiff :
      slope (fun u : ℝ => diracPlaneWave k v u x) t s -
          c • WithLp.toLp 2 ((A * E) *ᵥ v.ofLp) =
        c • WithLp.toLp 2
          ((slope (fun u : ℝ => NormedSpace.exp (u • A)) t s - A * E) *ᵥ v.ofLp) := by
    ext i
    simp [slope, vsub_eq_sub, hdpw, hE, Complex.real_smul, Matrix.sub_mulVec, Matrix.smul_mulVec]
    ring
  rw [hdiff, norm_smul]
  have hbound := norm_toLp_mulVec_le
    (slope (fun u : ℝ => NormedSpace.exp (u • A)) t s - A * E) v
  nlinarith [norm_nonneg c]

/-- Exact `(1+1)`-dimensional Dirac PDE for plane waves:
`∂_t Ψ(t, x) = (-i σ_x + σ_z ∂_x) Ψ(t, x)` with spatial derivative `∂_x Ψ(t, x) = i k Ψ(t, x)`. -/
theorem dirac_planeWave_pde (k : ℝ) (v : CoinState) (t x : ℝ) :
    HasDerivAt (fun y : ℝ => diracPlaneWave k v t y)
        ((Complex.I * (k : ℂ)) • diracPlaneWave k v t x) x ∧
      HasDerivAt (fun s : ℝ => diracPlaneWave k v s x)
        (WithLp.toLp 2
          (-Complex.I • (pauliX *ᵥ (diracPlaneWave k v t x).ofLp) +
            pauliZ *ᵥ ((Complex.I * (k : ℂ)) • diracPlaneWave k v t x).ofLp)) t :=
  ⟨hasDerivAt_planeWave_spatial k v t x, hasDerivAt_planeWave_time k v t x⟩

/-! ### Discrepancy Note: Missing `i` Factor in Equations (28)–(29) -/

/-- Shikano's formal operator `-i (σ_x + σ_z ∂_x)` in Fourier space (`∂_x ↦ i k`):
`-i σ_x + k σ_z` (note `-i * (i k) = +k`, rather than `+i k`). -/
def shikanoDiracFourierOp (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -Complex.I • pauliX + (k : ℂ) • pauliZ

theorem shikanoDiracFourierOp_def (k : ℝ) :
    shikanoDiracFourierOp k = -Complex.I • pauliX + (k : ℂ) • pauliZ := by rfl

@[simp] theorem shikanoDiracFourierOp_apply (k : ℝ) (i j : Fin 2) :
    shikanoDiracFourierOp k i j =
      if i = j then (if i = 0 then (k : ℂ) else -(k : ℂ)) else -Complex.I := by
  fin_cases i <;> fin_cases j <;> simp [shikanoDiracFourierOp]

theorem shikanoDiracFourierOp_eq (k : ℝ) :
    -Complex.I • (pauliX + (Complex.I * (k : ℂ)) • pauliZ) = shikanoDiracFourierOp k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shikanoDiracFourierOp] <;>
    · ring_nf; simp [Complex.I_sq]

private lemma norm_exp_shikanoDiracTwo_zero_zero_gt_one :
    let U := NormedSpace.exp ((1 : ℂ) • (-Complex.I • pauliX + (2 : ℂ) • pauliZ))
    1 < ‖U 0 0‖ := by
  intro U
  let A : Matrix (Fin 2) (Fin 2) ℂ := -Complex.I • pauliX + (2 : ℂ) • pauliZ
  let r : ℝ := Real.sqrt 3
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_gt1 : 1 < r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_lt2 : r < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrc_sq : (r : ℂ) ^ 2 = 3 := by exact_mod_cast hr_sq
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then 2 + (r : ℂ) else 2 - (r : ℂ)) else -Complex.I
  let D : Fin 2 → ℂ := fun i => if i = 0 then (r : ℂ) else -(r : ℂ)
  have hPdet : P.det = -(2 * Complex.I * (r : ℂ)) := by
    simp only [Matrix.det_fin_two, P, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hPdet_ne : P.det ≠ 0 := by
    rw [hPdet]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
  have hPunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hPdet_ne.isUnit
  have hAP : A * P = P * Matrix.diagonal D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, P, D, Matrix.mul_apply, Fin.sum_univ_two]
    · ring_nf; rw [hrc_sq]; ring
    · ring_nf; rw [hrc_sq]; ring
    · ring
    · ring
  have hA_conj : A = P * Matrix.diagonal D * P⁻¹ := by
    rw [← hAP, mul_assoc, Matrix.mul_nonsing_inv P hPdet_ne.isUnit, mul_one]
  have hU_eq : U = P * Matrix.diagonal (fun i => Complex.exp (D i)) * P⁻¹ := by
    change NormedSpace.exp ((1 : ℂ) • A) = _
    rw [one_smul, hA_conj, Matrix.exp_conj P (Matrix.diagonal D) hPunit, Matrix.exp_diagonal]
    congr 2
    simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hPinv00 : P⁻¹ 0 0 = 1 / (2 * (r : ℂ)) := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, hPdet,
      Ring.inverse_eq_inv]
    simp only [P, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, smul_eq_mul]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hr_ne, Complex.I_ne_zero]
  have hPinv10 : P⁻¹ 1 0 = -(1 / (2 * (r : ℂ))) := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, hPdet,
      Ring.inverse_eq_inv]
    simp only [P, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hr_ne, Complex.I_ne_zero]
  let val : ℝ := ((2 + r) * Real.exp r - (2 - r) * Real.exp (-r)) / (2 * r)
  have hU00 : U 0 0 = (val : ℂ) := by
    rw [hU_eq, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, hPinv00, hPinv10, P, D,
      Matrix.of_apply]
    push_cast [val]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hr_ne]
    ring
  have hval_gt : 1 < val := by
    have hexp_gt : r + 1 < Real.exp r := Real.add_one_lt_exp hr_pos.ne'
    have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_pos)
    have hnum : 2 * r < (2 + r) * Real.exp r - (2 - r) * Real.exp (-r) := by
      have h1 : (2 + r) * (r + 1) < (2 + r) * Real.exp r := by gcongr
      have h2 : (2 - r) * Real.exp (-r) < (2 - r) * 1 := by gcongr
      nlinarith [hr_sq]
    rw [show val = ((2 + r) * Real.exp r - (2 - r) * Real.exp (-r)) / (2 * r) by rfl,
      lt_div_iff₀ (by positivity)]
    linarith
  rw [hU00, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact hval_gt

/-- Counterexample for Equations (28)–(29): the omitted-`i` operator `-i (σ_x + σ_z ∂_x)`
disagrees with the true Dirac Fourier generator `-i σ_x + i k σ_z` whenever `k ≠ 0`, and its
exponential at `k = 2, t = 1` is non-unitary (`U ∉ U(2)` and `‖U |L⟩‖ ≠ 1`). -/
theorem dirac_missing_i_counterexample :
    (∀ {k : ℝ}, k ≠ 0 →
      -Complex.I • pauliX + (k : ℂ) • pauliZ ≠ diracHamiltonianFourier k) ∧
      (let U := NormedSpace.exp ((1 : ℂ) • (-Complex.I • pauliX + (2 : ℂ) • pauliZ))
       U ∉ Matrix.unitaryGroup (Fin 2) ℂ ∧ ‖WithLp.toLp 2 (U *ᵥ ketL.ofLp)‖ ≠ 1) := by
  refine ⟨fun {k} hk heq => ?_, ?_⟩
  · have h00 : (-Complex.I • pauliX + (k : ℂ) • pauliZ) 0 0 =
        diracHamiltonianFourier k 0 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
    have hk_eq : (k : ℂ) = Complex.I * (k : ℂ) := by
      simpa [diracHamiltonianFourier_apply] using h00
    have him := congrArg Complex.im hk_eq
    have hk0 : k = 0 := by simpa using him.symm
    exact hk hk0
  · intro U
    have h00 : 1 < ‖U 0 0‖ := norm_exp_shikanoDiracTwo_zero_zero_gt_one
    refine ⟨fun hmem => ?_, fun hnorm => ?_⟩
    · have hcol := unitary_finTwo_col0_normSq ⟨U, hmem⟩
      have hsq : 1 < ‖U 0 0‖ ^ 2 := by nlinarith [norm_nonneg (U 0 0)]
      nlinarith [sq_nonneg ‖U 1 0‖]
    · have hle : ‖WithLp.toLp 2 (U *ᵥ ketL.ofLp) 0‖ ≤ ‖WithLp.toLp 2 (U *ᵥ ketL.ofLp)‖ :=
        PiLp.norm_apply_le _ 0
      have he0 : WithLp.toLp 2 (U *ᵥ ketL.ofLp) 0 = U 0 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [he0, hnorm] at hle
      linarith

end Papers.arxiv_1307_3384
