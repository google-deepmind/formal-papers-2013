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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete Time Quantum Walk Definitions and Basic Properties

Core Hilbert-space, unitary coin/shift, Born position-measure, and spatial Fourier-transform
machinery for one-dimensional two-state discrete time quantum walks (DTQWs) on `ℤ`, following
Section 2 of Yutaka Shikano, "From Discrete Time Quantum Walk to Continuous Time Quantum Walk in
Limit Distribution" (`arXiv:1307.3384v1`).

## Main declarations

* `Papers.arxiv_1307_3384.CoinState`, `Papers.arxiv_1307_3384.WalkState`: the two-dimensional
  coin Hilbert space `EuclideanSpace ℂ (Fin 2)` and full position-coin Hilbert space `ℓ²(ℤ, ℂ²)`.
* `Papers.arxiv_1307_3384.unitary_finTwo_col0_normSq`,
  `Papers.arxiv_1307_3384.unitary_finTwo_row0_normSq`,
  `Papers.arxiv_1307_3384.unitary_finTwo_orthog`,
  `Papers.arxiv_1307_3384.unitary_finTwo_norm_det`,
  `Papers.arxiv_1307_3384.unitary_finTwo_secondRow`: Section 2 `U(2)` coin entry identities.
* `Papers.arxiv_1307_3384.coinOp`, `Papers.arxiv_1307_3384.shiftOp`,
  `Papers.arxiv_1307_3384.dtqwStep`: unitary coin, conditional shift, and one-step DTQW
  evolution operators on `WalkState`.
* `Papers.arxiv_1307_3384.dtqwStateSeq`, `Papers.arxiv_1307_3384.dtqwStateHom`: general and
  homogeneous time-independent `t`-step DTQW state evolution from the localized origin state.
* `Papers.arxiv_1307_3384.hadamardCoin`, `Papers.arxiv_1307_3384.hadamard_step_three_probs`:
  the Hadamard coin and explicit 3-step probability verification (`[1/8, 5/8, 1/8, 1/8]`).
* `Papers.arxiv_1307_3384.walkPMF`, `Papers.arxiv_1307_3384.dtqwRealMeasure`: Born position
  probability mass function on `ℤ` and induced real Borel probability measure.
* `Papers.arxiv_1307_3384.dtqwStateSeq_eq_zero_of_abs_gt`,
  `Papers.arxiv_1307_3384.dtqwStateSeq_eq_zero_of_odd_add`: finite propagation speed and
  parity conservation on `ℤ`.
* `Papers.arxiv_1307_3384.walkFourier`, `Papers.arxiv_1307_3384.dtqwFourierStep`,
  `Papers.arxiv_1307_3384.walkFourier_dtqwStateHom`,
  `Papers.arxiv_1307_3384.charFun_walkRealMeasure_eq_integral`,
  `Papers.arxiv_1307_3384.charFun_dtqwRealMeasureHom`: exact spatial Fourier transform,
  momentum-space matrix power bridge, and characteristic-function Parseval identities.

## Source correspondence

* `shikano3.tex` (Section 2): Equations (1), (2), and (4), and
  Figure 3.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_1307_3384

/-! ### Coin and Position-Coin Hilbert Spaces -/

/-- The two-dimensional quantum coin Hilbert space `ℂ²`. -/
abbrev CoinState : Type := EuclideanSpace ℂ (Fin 2)

/-- The full position-coin Hilbert space `ℓ²(ℤ, ℂ²)`. -/
abbrev WalkState : Type := lp (fun _ : ℤ => CoinState) 2

/-- Left basis coin state `|L⟩ = (1, 0)ᵀ`. -/
def ketL : CoinState := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

/-- Right basis coin state `|R⟩ = (0, 1)ᵀ`. -/
def ketR : CoinState := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

/-- Unfolding formula for `ketL`. -/
theorem ketL_def : ketL = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by rfl

/-- Unfolding formula for `ketR`. -/
theorem ketR_def : ketR = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by rfl

@[simp] theorem ketL_zero : ketL 0 = 1 := by simp [ketL_def]
@[simp] theorem ketL_one : ketL 1 = 0 := by simp [ketL_def]
@[simp] theorem ketR_zero : ketR 0 = 0 := by simp [ketR_def]
@[simp] theorem ketR_one : ketR 1 = 1 := by simp [ketR_def]

@[simp] theorem norm_ketL : ‖ketL‖ = 1 := by
  rw [ketL_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

@[simp] theorem norm_ketR : ‖ketR‖ = 1 := by
  rw [ketR_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Construct a coin state `qL |L⟩ + qR |R⟩`. -/
def coinVec (qL qR : ℂ) : CoinState :=
  WithLp.toLp 2 fun i : Fin 2 => if i = 0 then qL else qR

/-- Unfolding formula for `coinVec`. -/
theorem coinVec_def (qL qR : ℂ) :
    coinVec qL qR = WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then qL else qR) := by rfl

theorem coinVec_zero (qL qR : ℂ) : coinVec qL qR 0 = qL := by
  simp [coinVec_def]

theorem coinVec_one (qL qR : ℂ) : coinVec qL qR 1 = qR := by
  simp [coinVec_def]

@[simp] theorem coinVec_apply (qL qR : ℂ) (i : Fin 2) :
    coinVec qL qR i = if i = 0 then qL else qR := by
  simp [coinVec_def]

theorem coinVec_eq_add_smul (qL qR : ℂ) :
    coinVec qL qR = qL • ketL + qR • ketR := by
  ext i
  fin_cases i <;> simp

@[simp] theorem norm_sq_coinVec (qL qR : ℂ) :
    ‖coinVec qL qR‖ ^ 2 = ‖qL‖ ^ 2 + ‖qR‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

theorem norm_coinVec_eq_one_iff (qL qR : ℂ) :
    ‖coinVec qL qR‖ = 1 ↔ ‖qL‖ ^ 2 + ‖qR‖ ^ 2 = 1 := by
  rw [← norm_sq_coinVec qL qR]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    rcases sq_eq_one_iff.mp h with h1 | h1
    · exact h1
    · linarith [norm_nonneg (coinVec qL qR)]

/-- Localized state `|n⟩ ⊗ φ` in `WalkState`. -/
def ketState (n : ℤ) (φ : CoinState) : WalkState := lp.single 2 n φ

/-- Unfolding formula for `ketState`. -/
theorem ketState_def (n : ℤ) (φ : CoinState) : ketState n φ = lp.single 2 n φ := by rfl

@[simp] theorem ketState_apply_self (n : ℤ) (φ : CoinState) :
    ketState n φ n = φ := by
  simp [ketState_def]

@[simp] theorem ketState_apply_ne {n m : ℤ} (h : m ≠ n) (φ : CoinState) :
    ketState n φ m = 0 := by
  simp [ketState_def, Pi.single_eq_of_ne h]

@[simp] theorem norm_ketState (n : ℤ) (φ : CoinState) :
    ‖ketState n φ‖ = ‖φ‖ := by
  simp [ketState_def, lp.norm_single]

/-! ### Unitary 2×2 Coin Matrices -/

section UnitaryTwo

private lemma unitary_col_normSq (C : Matrix.unitaryGroup (Fin 2) ℂ) (j : Fin 2) :
    ∑ i : Fin 2, ‖C i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self C) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma unitary_row_normSq (C : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ∑ j : Fin 2, ‖C i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp C.2) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply_eq] at h
  have hre := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- First column normalization `|a|² + |c|² = 1` for `C ∈ U(2)`. -/
theorem unitary_finTwo_col0_normSq (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖C 0 0‖ ^ 2 + ‖C 1 0‖ ^ 2 = 1 := by
  simpa [Fin.sum_univ_two] using unitary_col_normSq C 0

/-- First row normalization `|a|² + |b|² = 1` for `C ∈ U(2)`. -/
theorem unitary_finTwo_row0_normSq (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖C 0 0‖ ^ 2 + ‖C 0 1‖ ^ 2 = 1 := by
  simpa [Fin.sum_univ_two] using unitary_row_normSq C 0

/-- Column orthogonality `a * star b + c * star d = 0` for `C ∈ U(2)`. -/
theorem unitary_finTwo_orthog (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    C 0 0 * star (C 0 1) + C 1 0 * star (C 1 1) = 0 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self C) 0) 1
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h
  have hs := congrArg star h
  simpa [star_add, star_mul, star_zero, mul_comm] using hs

/-- Unitarity of the determinant `‖det C‖ = 1` for `C ∈ U(2)`. -/
theorem unitary_finTwo_norm_det (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖(C : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
  have h := Matrix.det_of_mem_unitary C.2
  rw [Unitary.mem_iff] at h
  have hnorm : ‖(C : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h.1
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
    exact hre
  rcases sq_eq_one_iff.mp hnorm with h1 | h1
  · exact h1
  · linarith [norm_nonneg (C : Matrix (Fin 2) (Fin 2) ℂ).det]

/-- Second-row parameterization `c = -det C * star b` and `d = det C * star a` for `C ∈ U(2)`. -/
theorem unitary_finTwo_secondRow (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    let Δ := (C : Matrix (Fin 2) (Fin 2) ℂ).det
    C 1 0 = -Δ * star (C 0 1) ∧ C 1 1 = Δ * star (C 0 0) := by
  intro Δ
  have hadj : (C : Matrix (Fin 2) (Fin 2) ℂ).adjugate =
      Δ • star (C : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 := Matrix.mul_adjugate (C : Matrix (Fin 2) (Fin 2) ℂ)
    have h2 := congrArg (star (C : Matrix (Fin 2) (Fin 2) ℂ) * ·) h1
    rw [← Matrix.mul_assoc, Matrix.UnitaryGroup.star_mul_self C, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at h2
    exact h2
  have h10 := congrFun (congrFun hadj 1) 0
  have h00 := congrFun (congrFun hadj 0) 0
  rw [Matrix.adjugate_fin_two] at h10 h00
  change -C 1 0 = Δ * star (C 0 1) at h10
  change C 1 1 = Δ * star (C 0 0) at h00
  exact ⟨by linear_combination -h10, h00⟩

end UnitaryTwo

/-! ### Unitary Coin and Shift Operators on `WalkState` -/

private lemma summable_coin_apply (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (ψ : WalkState) :
    Summable fun n : ℤ =>
      ‖Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ n)‖ ^ (2 : ℝ≥0∞).toReal := by
  have hnorm : ∀ n : ℤ,
      ‖Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ n)‖ ^ (2 : ℝ≥0∞).toReal =
        ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal := fun n => by
    rw [LinearIsometryEquiv.norm_map]
  simp_rw [hnorm]
  exact (lp.memℓp ψ).summable (by norm_num)

private def coinOpRaw (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (ψ : WalkState) : WalkState :=
  ⟨fun n => Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ n),
    memℓp_gen (summable_coin_apply C ψ)⟩

/-- Site-dependent unitary coin operator `C_t = ∑_n |n⟩⟨n| ⊗ C_{n,t}` on `WalkState`. -/
def coinOp (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) : WalkState ≃ₗᵢ[ℂ] WalkState where
  toFun := coinOpRaw C
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext
    funext n
    change Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) ((ψ₁ + ψ₂) n) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ₁ n) +
        Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ₂ n)
    rw [lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' c ψ := by
    apply Subtype.ext
    funext n
    change Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) ((c • ψ) n) =
      c • Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ n)
    simp
  invFun := coinOpRaw (fun n => (C n)⁻¹)
  left_inv ψ := by
    apply Subtype.ext
    funext n
    change Matrix.UnitaryGroup.toLinearIsometryEquiv (C n)⁻¹
      (Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ n)) = ψ n
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, inv_mul_cancel]
    simp
  right_inv ψ := by
    apply Subtype.ext
    funext n
    change Matrix.UnitaryGroup.toLinearIsometryEquiv (C n)
      (Matrix.UnitaryGroup.toLinearIsometryEquiv (C n)⁻¹ (ψ n)) = ψ n
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, mul_inv_cancel]
    simp
  norm_map' ψ := by
    have hsq : ‖coinOpRaw C ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have h1 : ‖coinOpRaw C ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' n : ℤ, ‖coinOpRaw C ψ n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (coinOpRaw C ψ)
      have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' n : ℤ, ‖ψ n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
      rw [h1, h2]
      refine tsum_congr fun n => ?_
      change ‖Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ n)‖ ^ 2 = ‖ψ n‖ ^ 2
      rw [LinearIsometryEquiv.norm_map]
    change ‖coinOpRaw C ψ‖ = ‖ψ‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem coinOp_apply (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (ψ : WalkState) (n : ℤ) :
    coinOp C ψ n = Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) (ψ n) := by
  change (coinOpRaw C ψ) n = _
  rfl

@[simp] theorem coinOp_symm_apply (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (ψ : WalkState)
    (n : ℤ) :
    (coinOp C).symm ψ n = Matrix.UnitaryGroup.toLinearIsometryEquiv (C n)⁻¹ (ψ n) := by
  change (coinOpRaw (fun m => (C m)⁻¹) ψ) n = _
  rfl

@[simp] theorem coinOp_ketState (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (n : ℤ)
    (φ : CoinState) :
    coinOp C (ketState n φ) = ketState n (Matrix.UnitaryGroup.toLinearIsometryEquiv (C n) φ) := by
  ext m i
  by_cases hm : m = n
  · subst hm; simp
  · simp [hm]

private def shiftFun (ψ : ℤ → CoinState) (n : ℤ) : CoinState :=
  coinVec (ψ (n + 1) 0) (ψ (n - 1) 1)

private def shiftInvFun (ψ : ℤ → CoinState) (n : ℤ) : CoinState :=
  coinVec (ψ (n - 1) 0) (ψ (n + 1) 1)

private lemma summable_shiftFun (ψ : WalkState) :
    Summable fun n : ℤ => ‖shiftFun ψ n‖ ^ (2 : ℝ≥0∞).toReal := by
  have hψ : Summable fun n : ℤ => ‖ψ n‖ ^ 2 := by
    simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h0 : Summable fun n : ℤ => ‖ψ (n + 1) 0‖ ^ 2 := by
    have hcomp : Summable (fun m : ℤ => ‖ψ (m + 1)‖ ^ 2) :=
      (Equiv.addRight (1 : ℤ)).summable_iff (f := fun m : ℤ => ‖ψ m‖ ^ 2) |>.mpr hψ
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hcomp
    have hsq : ‖ψ (n + 1)‖ ^ 2 = ‖ψ (n + 1) 0‖ ^ 2 + ‖ψ (n + 1) 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_nonneg ‖ψ (n + 1) 1‖]
  have h1 : Summable fun n : ℤ => ‖ψ (n - 1) 1‖ ^ 2 := by
    have hcomp : Summable (fun m : ℤ => ‖ψ (m - 1)‖ ^ 2) :=
      (Equiv.subRight (1 : ℤ)).summable_iff (f := fun m : ℤ => ‖ψ m‖ ^ 2) |>.mpr hψ
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hcomp
    have hsq : ‖ψ (n - 1)‖ ^ 2 = ‖ψ (n - 1) 0‖ ^ 2 + ‖ψ (n - 1) 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_nonneg ‖ψ (n - 1) 0‖]
  simpa [shiftFun, Real.rpow_two] using h0.add h1

private def shiftOpRaw (ψ : WalkState) : WalkState :=
  ⟨shiftFun ψ, memℓp_gen (summable_shiftFun ψ)⟩

private lemma summable_shiftInvFun (ψ : WalkState) :
    Summable fun n : ℤ => ‖shiftInvFun ψ n‖ ^ (2 : ℝ≥0∞).toReal := by
  have hψ : Summable fun n : ℤ => ‖ψ n‖ ^ 2 := by
    simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h0 : Summable fun n : ℤ => ‖ψ (n - 1) 0‖ ^ 2 := by
    have hcomp : Summable (fun m : ℤ => ‖ψ (m - 1)‖ ^ 2) :=
      (Equiv.subRight (1 : ℤ)).summable_iff (f := fun m : ℤ => ‖ψ m‖ ^ 2) |>.mpr hψ
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hcomp
    have hsq : ‖ψ (n - 1)‖ ^ 2 = ‖ψ (n - 1) 0‖ ^ 2 + ‖ψ (n - 1) 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_nonneg ‖ψ (n - 1) 1‖]
  have h1 : Summable fun n : ℤ => ‖ψ (n + 1) 1‖ ^ 2 := by
    have hcomp : Summable (fun m : ℤ => ‖ψ (m + 1)‖ ^ 2) :=
      (Equiv.addRight (1 : ℤ)).summable_iff (f := fun m : ℤ => ‖ψ m‖ ^ 2) |>.mpr hψ
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hcomp
    have hsq : ‖ψ (n + 1)‖ ^ 2 = ‖ψ (n + 1) 0‖ ^ 2 + ‖ψ (n + 1) 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_nonneg ‖ψ (n + 1) 0‖]
  simpa [shiftInvFun, Real.rpow_two] using h0.add h1

private def shiftInvRaw (ψ : WalkState) : WalkState :=
  ⟨shiftInvFun ψ, memℓp_gen (summable_shiftInvFun ψ)⟩

/-- Conditional shift operator `W = ∑_n (|n-1, L⟩⟨n, L| + |n+1, R⟩⟨n, R|)` on `WalkState`. -/
def shiftOp : WalkState ≃ₗᵢ[ℂ] WalkState where
  toFun := shiftOpRaw
  map_add' ψ₁ ψ₂ := by
    ext n i
    change shiftFun (ψ₁ + ψ₂) n i = (shiftOpRaw ψ₁ n + shiftOpRaw ψ₂ n) i
    fin_cases i <;> simp [shiftOpRaw, shiftFun, PiLp.add_apply]
  map_smul' c ψ := by
    ext n i
    change shiftFun (c • ψ) n i = (c • shiftOpRaw ψ n) i
    fin_cases i <;> simp [shiftOpRaw, shiftFun, PiLp.smul_apply]
  invFun := shiftInvRaw
  left_inv ψ := by
    ext n i
    fin_cases i <;> simp [shiftOpRaw, shiftInvRaw, shiftFun, shiftInvFun]
  right_inv ψ := by
    ext n i
    fin_cases i <;> simp [shiftOpRaw, shiftInvRaw, shiftFun, shiftInvFun]
  norm_map' ψ := by
    have hψ : Summable fun n : ℤ => ‖ψ n‖ ^ 2 := by
      simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h0 : Summable fun n : ℤ => ‖ψ n 0‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hψ
      have hsq : ‖ψ n‖ ^ 2 = ‖ψ n 0‖ ^ 2 + ‖ψ n 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg ‖ψ n 1‖]
    have h1 : Summable fun n : ℤ => ‖ψ n 1‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hψ
      have hsq : ‖ψ n‖ ^ 2 = ‖ψ n 0‖ ^ 2 + ‖ψ n 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      linarith [sq_nonneg ‖ψ n 0‖]
    have h0s : Summable fun n : ℤ => ‖ψ (n + 1) 0‖ ^ 2 :=
      (Equiv.addRight (1 : ℤ)).summable_iff (f := fun m : ℤ => ‖ψ m 0‖ ^ 2) |>.mpr h0
    have h1s : Summable fun n : ℤ => ‖ψ (n - 1) 1‖ ^ 2 :=
      (Equiv.subRight (1 : ℤ)).summable_iff (f := fun m : ℤ => ‖ψ m 1‖ ^ 2) |>.mpr h1
    have hsq : ‖shiftOpRaw ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hn1 : ‖shiftOpRaw ψ‖ ^ 2 = ∑' n : ℤ, ‖shiftOpRaw ψ n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (shiftOpRaw ψ)
      have hn2 : ‖ψ‖ ^ 2 = ∑' n : ℤ, ‖ψ n‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
      rw [hn1, hn2]
      calc
        ∑' n : ℤ, ‖shiftOpRaw ψ n‖ ^ 2
            = ∑' n : ℤ, (‖ψ (n + 1) 0‖ ^ 2 + ‖ψ (n - 1) 1‖ ^ 2) := by
              refine tsum_congr fun n => ?_
              change ‖coinVec (ψ (n + 1) 0) (ψ (n - 1) 1)‖ ^ 2 = _
              simp
        _ = (∑' n : ℤ, ‖ψ (n + 1) 0‖ ^ 2) + ∑' n : ℤ, ‖ψ (n - 1) 1‖ ^ 2 := h0s.tsum_add h1s
        _ = (∑' n : ℤ, ‖ψ n 0‖ ^ 2) + ∑' n : ℤ, ‖ψ n 1‖ ^ 2 := by
              congr 1
              · exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ => ‖ψ m 0‖ ^ 2)
              · exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun m : ℤ => ‖ψ m 1‖ ^ 2)
        _ = ∑' n : ℤ, (‖ψ n 0‖ ^ 2 + ‖ψ n 1‖ ^ 2) := (h0.tsum_add h1).symm
        _ = ∑' n : ℤ, ‖ψ n‖ ^ 2 := by
              refine tsum_congr fun n => ?_; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖shiftOpRaw ψ‖ = ‖ψ‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem shiftOp_apply_zero (ψ : WalkState) (n : ℤ) :
    shiftOp ψ n 0 = ψ (n + 1) 0 := by
  change (shiftOpRaw ψ n) 0 = _
  simp [shiftOpRaw, shiftFun]

@[simp] theorem shiftOp_apply_one (ψ : WalkState) (n : ℤ) :
    shiftOp ψ n 1 = ψ (n - 1) 1 := by
  change (shiftOpRaw ψ n) 1 = _
  simp [shiftOpRaw, shiftFun]

theorem shiftOp_ketState_ketL (n : ℤ) :
    shiftOp (ketState n ketL) = ketState (n - 1) ketL := by
  ext m i
  fin_cases i
  · by_cases hm : m = n - 1
    · subst hm; simp
    · have hm1 : m + 1 ≠ n := by omega
      simp [hm, hm1]
  · by_cases hm : m = n - 1
    · subst hm
      have hm1 : n - 1 - 1 ≠ n := by omega
      simp [hm1]
    · by_cases hm1 : m - 1 = n
      · subst hm1; simp [hm]
      · simp [hm, hm1]

theorem shiftOp_ketState_ketR (n : ℤ) :
    shiftOp (ketState n ketR) = ketState (n + 1) ketR := by
  ext m i
  fin_cases i
  · by_cases hm : m = n + 1
    · subst hm
      have hm1 : n + 1 + 1 ≠ n := by omega
      simp [hm1]
    · by_cases hm1 : m + 1 = n
      · subst hm1; simp [hm]
      · simp [hm, hm1]
  · by_cases hm : m = n + 1
    · subst hm; simp
    · have hm1 : m - 1 ≠ n := by omega
      simp [hm, hm1]

/-- One-step unitary DTQW operator `U_t = W C_t` on `WalkState`. -/
def dtqwStep (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) : WalkState ≃ₗᵢ[ℂ] WalkState :=
  (coinOp C).trans shiftOp

theorem dtqwStep_def (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) :
    dtqwStep C = (coinOp C).trans shiftOp := by rfl

@[simp] theorem dtqwStep_apply (C : ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (ψ : WalkState) :
    dtqwStep C ψ = shiftOp (coinOp C ψ) := by rfl

/-- Homogeneous one-step DTQW operator `U = W C` on `WalkState`. -/
def dtqwStepHom (C : Matrix.unitaryGroup (Fin 2) ℂ) : WalkState ≃ₗᵢ[ℂ] WalkState :=
  dtqwStep (fun _ => C)

theorem dtqwStepHom_def (C : Matrix.unitaryGroup (Fin 2) ℂ) :
    dtqwStepHom C = dtqwStep (fun _ => C) := by rfl

@[simp] theorem dtqwStepHom_apply (C : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : WalkState) :
    dtqwStepHom C ψ = shiftOp (coinOp (fun _ => C) ψ) := by
  simp [dtqwStepHom_def]

/-- General time- and position-dependent `t`-step DTQW state starting from `|0⟩ ⊗ φ₀`. -/
def dtqwStateSeq (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) :
    ℕ → WalkState
  | 0 => ketState 0 φ₀
  | t + 1 => dtqwStep (C t) (dtqwStateSeq C φ₀ t)

@[simp] theorem dtqwStateSeq_zero (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) : dtqwStateSeq C φ₀ 0 = ketState 0 φ₀ := by rfl

@[simp] theorem dtqwStateSeq_succ (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (t : ℕ) :
    dtqwStateSeq C φ₀ (t + 1) = dtqwStep (C t) (dtqwStateSeq C φ₀ t) := by rfl

/-- Homogeneous and time-independent `t`-step DTQW state starting from `|0⟩ ⊗ φ₀`. -/
def dtqwStateHom (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) (t : ℕ) : WalkState :=
  dtqwStateSeq (fun _ _ => C) φ₀ t

theorem dtqwStateHom_def (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) (t : ℕ) :
    dtqwStateHom C φ₀ t = dtqwStateSeq (fun _ _ => C) φ₀ t := by rfl

@[simp] theorem dtqwStateHom_zero (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) :
    dtqwStateHom C φ₀ 0 = ketState 0 φ₀ := by
  simp [dtqwStateHom_def]

@[simp] theorem dtqwStateHom_succ (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) (t : ℕ) :
    dtqwStateHom C φ₀ (t + 1) = dtqwStepHom C (dtqwStateHom C φ₀ t) := by
  simp [dtqwStateHom_def, dtqwStepHom_def]

@[simp] theorem norm_dtqwStateSeq (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (t : ℕ) : ‖dtqwStateSeq C φ₀ t‖ = ‖φ₀‖ := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

@[simp] theorem norm_dtqwStateHom (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (t : ℕ) : ‖dtqwStateHom C φ₀ t‖ = ‖φ₀‖ :=
  norm_dtqwStateSeq _ φ₀ t

/-! ### Finite Propagation Speed and Parity Conservation -/

/-- The DTQW state at time `t` vanishes strictly outside `[-t, t]`. -/
theorem dtqwStateSeq_eq_zero_of_abs_gt (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (t : ℕ) {n : ℤ} (hn : (t : ℤ) < |n|) :
    dtqwStateSeq C φ₀ t n = 0 := by
  induction t generalizing n with
  | zero =>
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    simp [hn0]
  | succ t ih =>
    ext i
    have hbound : (t : ℤ) + 1 < |n| := by simpa using hn
    fin_cases i
    · have hgt : (t : ℤ) < |n + 1| := by
        rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (n + 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      simp [ih hgt]
    · have hgt : (t : ℤ) < |n - 1| := by
        rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (n - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      simp [ih hgt]

/-- Homogeneous DTQW state at time `t` vanishes strictly outside `[-t, t]`. -/
theorem dtqwStateHom_eq_zero_of_abs_gt (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (t : ℕ) {n : ℤ} (hn : (t : ℤ) < |n|) :
    dtqwStateHom C φ₀ t n = 0 :=
  dtqwStateSeq_eq_zero_of_abs_gt _ φ₀ t hn

/-- Parity conservation: if `t + n` is odd then the DTQW amplitude at `(t, n)` vanishes. -/
theorem dtqwStateSeq_eq_zero_of_odd_add (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (t : ℕ) {n : ℤ} (hodd : Odd ((t : ℤ) + n)) :
    dtqwStateSeq C φ₀ t n = 0 := by
  induction t generalizing n with
  | zero =>
    have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
    simp [hn0]
  | succ t ih =>
    have h1 : Odd ((t : ℤ) + (n + 1)) := by
      simpa [add_assoc, add_comm, add_left_comm] using hodd
    have h2 : Odd ((t : ℤ) + (n - 1)) := by
      have : (t : ℤ) + (n - 1) = ((t + 1 : ℕ) : ℤ) + n - 2 := by push_cast; ring
      rw [this]
      exact hodd.sub_even (by simp)
    ext i
    fin_cases i
    · simp [ih h1]
    · simp [ih h2]

/-- Parity conservation for the homogeneous DTQW state. -/
theorem dtqwStateHom_eq_zero_of_odd_add (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (t : ℕ) {n : ℤ} (hodd : Odd ((t : ℤ) + n)) :
    dtqwStateHom C φ₀ t n = 0 :=
  dtqwStateSeq_eq_zero_of_odd_add _ φ₀ t hodd

/-! ### Born Position Probability Measure -/

private lemma hasSum_walk_normSq (ψ : WalkState) (hψ : ‖ψ‖ = 1) :
    HasSum (fun n : ℤ => ENNReal.ofReal (‖ψ n‖ ^ 2)) 1 := by
  have hreal : HasSum (fun n : ℤ => ‖ψ n‖ ^ 2) 1 := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
    simpa [hψ, ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hnn : HasSum (fun n : ℤ => (‖ψ n‖ ^ 2).toNNReal) 1 := by
    rw [← NNReal.hasSum_coe]
    simpa only [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_one] using hreal
  simpa only [ENNReal.ofReal, ENNReal.coe_one] using ENNReal.hasSum_coe.mpr hnn

/-- Position probability mass function on `ℤ` induced by a normalized `WalkState`. -/
def walkPMF (ψ : WalkState) (hψ : ‖ψ‖ = 1) : PMF ℤ :=
  ⟨fun n => ENNReal.ofReal (‖ψ n‖ ^ 2), hasSum_walk_normSq ψ hψ⟩

@[simp] theorem walkPMF_apply (ψ : WalkState) (hψ : ‖ψ‖ = 1) (n : ℤ) :
    walkPMF ψ hψ n = ENNReal.ofReal (‖ψ n‖ ^ 2) := by rfl

/-- Real Borel probability measure of the walker's position on `ℝ` for a unit `WalkState`. -/
def walkRealMeasure (ψ : WalkState) (hψ : ‖ψ‖ = 1) : Measure ℝ :=
  (walkPMF ψ hψ).toMeasure.map Int.cast

theorem walkRealMeasure_def (ψ : WalkState) (hψ : ‖ψ‖ = 1) :
    walkRealMeasure ψ hψ = (walkPMF ψ hψ).toMeasure.map Int.cast := by rfl

instance isProbabilityMeasure_walkRealMeasure (ψ : WalkState) (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (walkRealMeasure ψ hψ) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Real Borel probability measure of the `t`-step DTQW position. -/
def dtqwRealMeasure (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState)
    (hφ : ‖φ₀‖ = 1) (t : ℕ) : Measure ℝ :=
  walkRealMeasure (dtqwStateSeq C φ₀ t) (by simp [hφ])

theorem dtqwRealMeasure_def (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState)
    (hφ : ‖φ₀‖ = 1) (t : ℕ) :
    dtqwRealMeasure C φ₀ hφ t = walkRealMeasure (dtqwStateSeq C φ₀ t) (by simp [hφ]) := by rfl

instance isProbabilityMeasure_dtqwRealMeasure (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (t : ℕ) :
    IsProbabilityMeasure (dtqwRealMeasure C φ₀ hφ t) :=
  isProbabilityMeasure_walkRealMeasure _ _

theorem dtqwRealMeasure_singleton_int (C : ℕ → ℤ → Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (t : ℕ) (n : ℤ) :
    (dtqwRealMeasure C φ₀ hφ t).real {(n : ℝ)} = ‖dtqwStateSeq C φ₀ t n‖ ^ 2 := by
  rw [dtqwRealMeasure_def, walkRealMeasure_def, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (n : ℝ))]
  have hpre : (Int.cast : ℤ → ℝ) ⁻¹' {(n : ℝ)} = {n} := by
    ext m; simp
  rw [hpre, PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n), walkPMF_apply,
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Probability at site `n` expressed as `∑_ξ |⟨n, ξ | ψ⟩|²`. -/
theorem norm_sq_walkState_eq_sum (ψ : WalkState) (n : ℤ) :
    ‖ψ n‖ ^ 2 = ‖ψ n 0‖ ^ 2 + ‖ψ n 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-! ### Hadamard Coin and 3-Step Verification (Fig. 3) -/

private lemma hadamard_matrix_mem_unitary :
    Matrix.of (fun i j : Fin 2 =>
      if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have hs2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    exact_mod_cast this
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * 2 = 1 := by
    rw [inv_pow, hs2]
    norm_num
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] <;>
    linear_combination hinv

/-- The Hadamard quantum coin `H = (1 / √2) [[1, 1], [1, -1]]`. -/
def hadamardCoin : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of (fun i j : Fin 2 =>
    if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ)),
    hadamard_matrix_mem_unitary⟩

@[simp] theorem hadamardCoin_apply (i j : Fin 2) :
    hadamardCoin i j =
      if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2 : ℂ) else (1 / Real.sqrt 2 : ℂ) := by rfl

private lemma one_div_sqrt2_cube_sq :
    ‖(1 / (Real.sqrt 2 : ℂ)) ^ 3‖ ^ 2 = (1 / 8 : ℝ) := by
  have hs : ‖(1 / (Real.sqrt 2 : ℂ))‖ = 1 / Real.sqrt 2 := by
    rw [one_div, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
  rw [norm_pow, hs, ← pow_mul, div_pow, one_pow,
    show (3 * 2 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Verification of Fig. 3 (`dqo_fig`): 3-step Hadamard DTQW from `|0⟩|L⟩` has site
probabilities `1/8`, `5/8`, `1/8`, `1/8` at positions `-3`, `-1`, `1`, `3`. -/
theorem hadamard_step_three_probs :
    let μ := dtqwRealMeasure (fun _ _ => hadamardCoin) ketL (by simp) 3
    μ.real {(-3 : ℝ)} = 1 / 8 ∧ μ.real {(-1 : ℝ)} = 5 / 8 ∧
      μ.real {(1 : ℝ)} = 1 / 8 ∧ μ.real {(3 : ℝ)} = 1 / 8 := by
  intro μ
  have hs0 (t : ℕ) (n : ℤ) :
      dtqwStateSeq (fun _ _ => hadamardCoin) ketL (t + 1) n 0 =
        (1 / Real.sqrt 2 : ℂ) *
          (dtqwStateSeq (fun _ _ => hadamardCoin) ketL t (n + 1) 0 +
            dtqwStateSeq (fun _ _ => hadamardCoin) ketL t (n + 1) 1) := by
    rw [dtqwStateSeq_succ, dtqwStep_apply, shiftOp_apply_zero, coinOp_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    simp only [hadamardCoin_apply]
    norm_num
    ring
  have hs1 (t : ℕ) (n : ℤ) :
      dtqwStateSeq (fun _ _ => hadamardCoin) ketL (t + 1) n 1 =
        (1 / Real.sqrt 2 : ℂ) *
          (dtqwStateSeq (fun _ _ => hadamardCoin) ketL t (n - 1) 0 -
            dtqwStateSeq (fun _ _ => hadamardCoin) ketL t (n - 1) 1) := by
    rw [dtqwStateSeq_succ, dtqwStep_apply, shiftOp_apply_one, coinOp_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
    simp only [hadamardCoin_apply]
    norm_num
    ring
  have step0 : ∀ m : ℤ, ∀ i : Fin 2,
      dtqwStateSeq (fun _ _ => hadamardCoin) ketL 0 m i =
        if m = 0 ∧ i = 0 then 1 else 0 := fun m i => by
    by_cases hm : m = 0 <;> fin_cases i <;> simp [hm]
  let c : ℂ := 1 / (Real.sqrt 2 : ℂ)
  have hsq : ∀ k : ℤ, ‖(k : ℂ) * c ^ 3‖ ^ 2 = (k : ℝ) ^ 2 / 8 := fun k => by
    rw [norm_mul, mul_pow, one_div_sqrt2_cube_sq, Complex.norm_intCast, sq_abs]
    ring
  have a_neg3 : dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 (-3) 0 = (1 : ℤ) * c ^ 3 ∧
      dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 (-3) 1 = 0 := by
    simp only [hs0, hs1, step0, c]; norm_num; ring
  have a_neg1 : dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 (-1) 0 = (2 : ℤ) * c ^ 3 ∧
      dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 (-1) 1 = (1 : ℤ) * c ^ 3 := by
    simp only [hs0, hs1, step0, c]; norm_num; constructor <;> ring
  have a_pos1 : dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 1 0 = (-1 : ℤ) * c ^ 3 ∧
      dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 1 1 = 0 := by
    simp only [hs0, hs1, step0, c]; norm_num; ring
  have a_pos3 : dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 3 0 = 0 ∧
      dtqwStateSeq (fun _ _ => hadamardCoin) ketL 3 3 1 = (1 : ℤ) * c ^ 3 := by
    simp only [hs0, hs1, step0, c]; norm_num; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hμ := dtqwRealMeasure_singleton_int (fun _ _ => hadamardCoin) ketL (by simp) 3 (-3)
    rw [norm_sq_walkState_eq_sum, a_neg3.1, a_neg3.2, hsq 1] at hμ
    norm_num at hμ; exact hμ
  · have hμ := dtqwRealMeasure_singleton_int (fun _ _ => hadamardCoin) ketL (by simp) 3 (-1)
    rw [norm_sq_walkState_eq_sum, a_neg1.1, a_neg1.2, hsq 2, hsq 1] at hμ
    norm_num at hμ; exact hμ
  · have hμ := dtqwRealMeasure_singleton_int (fun _ _ => hadamardCoin) ketL (by simp) 3 1
    rw [norm_sq_walkState_eq_sum, a_pos1.1, a_pos1.2, hsq (-1)] at hμ
    norm_num at hμ; exact hμ
  · have hμ := dtqwRealMeasure_singleton_int (fun _ _ => hadamardCoin) ketL (by simp) 3 3
    rw [norm_sq_walkState_eq_sum, a_pos3.1, a_pos3.2, hsq 1] at hμ
    norm_num at hμ; exact hμ

/-! ### Finite-Support Spatial Fourier Transform and Parseval Identity -/

/-- Finite spatial Fourier transform `∑_{n = -N}^N exp(sgn * i * k * n) • ψ(n)` of a walk state
supported on `[-N, N]`, with sign `sgn ∈ ℝ` (`-1` for Section 3, `+1` for Section 5). -/
def walkFourier (N : ℕ) (sgn : ℝ) (ψ : WalkState) (k : ℝ) : CoinState :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * (sgn * k * n)) • ψ n

theorem walkFourier_def (N : ℕ) (sgn : ℝ) (ψ : WalkState) (k : ℝ) :
    walkFourier N sgn ψ k =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, Complex.exp (Complex.I * (sgn * k * n)) • ψ n := by rfl

theorem walkFourier_eq_of_le {N M : ℕ} (hNM : N ≤ M) (sgn : ℝ) (ψ : WalkState)
    (hsupp : ∀ n : ℤ, (N : ℤ) < |n| → ψ n = 0) (k : ℝ) :
    walkFourier M sgn ψ k = walkFourier N sgn ψ k := by
  rw [walkFourier_def, walkFourier_def]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n _ hn => ?_
  have hgt : (N : ℤ) < |n| := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  simp [hsupp n hgt]

private lemma phaseDiag_mem_unitary (θ₀ θ₁ : ℝ) :
    Matrix.diagonal (fun i : Fin 2 =>
      if i = 0 then Complex.exp (Complex.I * (θ₀ : ℂ))
      else Complex.exp (Complex.I * (θ₁ : ℂ))) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> ext i <;> fin_cases i <;>
    simp [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]

/-- Diagonal shift phase matrix `diag(exp(-sgn * i * k), exp(sgn * i * k)) ∈ U(2)`. -/
def shiftPhaseMatrix (sgn k : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal (fun i : Fin 2 =>
      if i = 0 then Complex.exp (Complex.I * ((-sgn * k : ℝ) : ℂ))
      else Complex.exp (Complex.I * ((sgn * k : ℝ) : ℂ))),
    phaseDiag_mem_unitary (-sgn * k) (sgn * k)⟩

@[simp] theorem shiftPhaseMatrix_apply (sgn k : ℝ) (i j : Fin 2) :
    shiftPhaseMatrix sgn k i j =
      if i = j then
        if i = 0 then Complex.exp (-(Complex.I * (sgn * k)))
        else Complex.exp (Complex.I * (sgn * k))
      else 0 := by
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> simp [shiftPhaseMatrix]
  · simp [shiftPhaseMatrix, hij]

/-- Momentum-space one-step unitary matrix `M(k) = diag(e^{-sgn i k}, e^{sgn i k}) C ∈ U(2)`. -/
def dtqwFourierStep (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgn k : ℝ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  shiftPhaseMatrix sgn k * C

theorem dtqwFourierStep_def (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgn k : ℝ) :
    dtqwFourierStep C sgn k = shiftPhaseMatrix sgn k * C := by rfl

@[simp] theorem dtqwFourierStep_zero (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgn k : ℝ) (j : Fin 2) :
    dtqwFourierStep C sgn k 0 j = Complex.exp (-(Complex.I * (sgn * k))) * C 0 j := by
  rw [dtqwFourierStep_def, Matrix.UnitaryGroup.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp

@[simp] theorem dtqwFourierStep_one (C : Matrix.unitaryGroup (Fin 2) ℂ) (sgn k : ℝ) (j : Fin 2) :
    dtqwFourierStep C sgn k 1 j = Complex.exp (Complex.I * (sgn * k)) * C 1 j := by
  rw [dtqwFourierStep_def, Matrix.UnitaryGroup.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp

private lemma coinState_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CoinState) (i : Fin 2) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- A one-step shift-coin update turns into multiplication by `dtqwFourierStep` in Fourier space. -/
theorem walkFourier_dtqwStepHom (C : Matrix.unitaryGroup (Fin 2) ℂ) (N : ℕ) (sgn : ℝ)
    (ψ : WalkState) (hsupp : ∀ n : ℤ, (N : ℤ) < |n| → ψ n = 0) (k : ℝ) :
    walkFourier (N + 1) sgn (dtqwStepHom C ψ) k =
      Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep C sgn k)
        (walkFourier N sgn ψ k) := by
  ext i
  rw [walkFourier_def, coinState_sum_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]
  simp only [PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · change (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
        Complex.exp (Complex.I * (sgn * k * n)) * dtqwStepHom C ψ n 0) =
      (dtqwFourierStep C sgn k : Matrix (Fin 2) (Fin 2) ℂ).mulVec
        (walkFourier N sgn ψ k).ofLp 0
    have hshift :
        (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
            Complex.exp (Complex.I * (sgn * k * n)) * dtqwStepHom C ψ n 0) =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            Complex.exp (Complex.I * (sgn * k * (m - 1))) *
              (C 0 0 * ψ m 0 + C 0 1 * ψ m 1) := by
      have hre :
          (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
              Complex.exp (Complex.I * (sgn * k * n)) * dtqwStepHom C ψ n 0) =
            ∑ m ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + 2),
              Complex.exp (Complex.I * (sgn * k * (m - 1))) *
                (C 0 0 * ψ m 0 + C 0 1 * ψ m 1) := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Icc] at hn ⊢
          omega
        · intro a₁ _ a₂ _ h
          omega
        · intro m hm
          refine ⟨m - 1, ?_, by ring⟩
          simp only [Finset.mem_Icc] at hm ⊢
          omega
        · intro n _
          simp only [dtqwStepHom_apply, shiftOp_apply_zero, coinOp_apply,
            Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
          simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right]
      rw [hre]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hmn => ?_
      have hgt : (N : ℤ) < |m| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hm hmn
        rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      simp [hsupp m hgt]
    refine hshift.trans ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [dtqwFourierStep_zero, walkFourier_def, coinState_sum_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hexp : Complex.exp (Complex.I * ((sgn : ℂ) * (k : ℂ) * ((m : ℂ) - 1))) =
        Complex.exp (-(Complex.I * (sgn * k))) * Complex.exp (Complex.I * (sgn * k * m)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  · change (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
        Complex.exp (Complex.I * (sgn * k * n)) * dtqwStepHom C ψ n 1) =
      (dtqwFourierStep C sgn k : Matrix (Fin 2) (Fin 2) ℂ).mulVec
        (walkFourier N sgn ψ k).ofLp 1
    have hshift :
        (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
            Complex.exp (Complex.I * (sgn * k * n)) * dtqwStepHom C ψ n 1) =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
            Complex.exp (Complex.I * (sgn * k * (m + 1))) *
              (C 1 0 * ψ m 0 + C 1 1 * ψ m 1) := by
      have hre :
          (∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ),
              Complex.exp (Complex.I * (sgn * k * n)) * dtqwStepHom C ψ n 1) =
            ∑ m ∈ Finset.Icc (-((N : ℤ) + 2)) N,
              Complex.exp (Complex.I * (sgn * k * (m + 1))) *
                (C 1 0 * ψ m 0 + C 1 1 * ψ m 1) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Icc] at hn ⊢
          omega
        · intro a₁ _ a₂ _ h
          omega
        · intro m hm
          refine ⟨m + 1, ?_, by ring⟩
          simp only [Finset.mem_Icc] at hm ⊢
          omega
        · intro n _
          simp only [dtqwStepHom_apply, shiftOp_apply_one, coinOp_apply,
            Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
            Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
          simp only [Int.cast_sub, Int.cast_one, sub_add_cancel]
      rw [hre]
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun m hm hmn => ?_
      have hgt : (N : ℤ) < |m| := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hm hmn
        rcases abs_cases m with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      simp [hsupp m hgt]
    refine hshift.trans ?_
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [dtqwFourierStep_one, walkFourier_def, coinState_sum_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hexp : Complex.exp (Complex.I * ((sgn : ℂ) * (k : ℂ) * ((m : ℂ) + 1))) =
        Complex.exp (Complex.I * (sgn * k)) * Complex.exp (Complex.I * (sgn * k * m)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    ring

/-- Spatial Fourier transform of the `t`-step homogeneous DTQW state equals `M(k)^t φ₀`. -/
theorem walkFourier_dtqwStateHom (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState)
    (t : ℕ) (sgn k : ℝ) :
    walkFourier t sgn (dtqwStateHom C φ₀ t) k =
      Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep C sgn k ^ t) φ₀ := by
  induction t with
  | zero =>
    simp [walkFourier_def]
  | succ t ih =>
    rw [dtqwStateHom_succ, walkFourier_dtqwStepHom C t sgn (dtqwStateHom C φ₀ t)
      (fun _ hn => dtqwStateHom_eq_zero_of_abs_gt C φ₀ t hn) k, ih, pow_succ',
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]

private lemma integral_cexp_int_mul (m : ℤ) :
    ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * k) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [two_mul]
  · have hm0 : (Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have h := integral_exp_mul_complex hm0 (a := -Real.pi) (b := Real.pi)
    have hper : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (-Real.pi : ℂ)) := by
      have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * (-Real.pi : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, hdiff⟩
    rw [h, Complex.ofReal_neg, hper, sub_self, zero_div]

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ k in a..b, ∑ i ∈ s, f i k = ∑ i ∈ s, ∫ k in a..b, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hadd : ∀ k, (∑ x ∈ insert i s, f x k) = f i k + ∑ x ∈ s, f x k :=
      fun k => Finset.sum_insert hi
    have hpi : (fun k => ∑ x ∈ s, f x k) = ∑ x ∈ s, f x := by
      ext k; simp
    have hs : IntervalIntegrable (fun k => ∑ x ∈ s, f x k) volume a b := by
      rw [hpi]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [hadd]
    rw [Finset.sum_insert hi,
      intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Parseval characteristic-function identity for a unit `WalkState` supported on `[-N, N]`.
For any `ξ : ℝ` and `sgn ∈ {1, -1}`, `charFun (walkRealMeasure ψ hψ) ξ` equals the circle
average of `⟪walkFourier N sgn ψ k, walkFourier N sgn ψ (k + sgn * ξ)⟫`. -/
theorem charFun_walkRealMeasure_eq_integral (N : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (ψ : WalkState) (hψ : ‖ψ‖ = 1) (hsupp : ∀ n : ℤ, (N : ℤ) < |n| → ψ n = 0) (ξ : ℝ) :
    charFun (walkRealMeasure ψ hψ) ξ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ k in (-Real.pi)..Real.pi,
          ⟪walkFourier N sgn ψ k, walkFourier N sgn ψ (k + sgn * ξ)⟫_ℂ := by
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let sgnZ : ℤ := if sgn = 1 then 1 else -1
  have hsgnZ_cast : (sgnZ : ℝ) = sgn := by
    rcases hsgn with rfl | rfl
    · norm_num [sgnZ]
    · norm_num [sgnZ]
  have hsgnZ_ne : sgnZ ≠ 0 := by
    rcases hsgn with rfl | rfl <;> norm_num [sgnZ]
  have hsgn_sq : sgn * sgn = 1 := by
    rcases hsgn with rfl | rfl <;> norm_num
  have hchar : charFun (walkRealMeasure ψ hψ) ξ =
      ∑ n ∈ S, Complex.exp (Complex.I * (ξ : ℂ) * n) * (‖ψ n‖ ^ 2 : ℂ) := by
    rw [walkRealMeasure_def, charFun_apply_real,
      integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_intCast]
    have hint : Integrable (fun n : ℤ => Complex.exp (((ξ : ℂ) * (n : ℂ)) * Complex.I))
        (walkPMF ψ hψ).toMeasure :=
      Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
        (ae_of_all _ fun n => by
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    rw [PMF.integral_eq_tsum _ _ hint]
    have hsum : (∑' n : ℤ, (walkPMF ψ hψ n).toReal •
          Complex.exp ((ξ : ℂ) * (n : ℂ) * Complex.I)) =
        ∑ n ∈ S, Complex.exp (Complex.I * (ξ : ℂ) * n) * (‖ψ n‖ ^ 2 : ℂ) := by
      rw [tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [walkPMF_apply, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_comm]
        simp only [Complex.ofReal_pow]
        congr 2
        ring
      · intro n hn
        have hgt : (N : ℤ) < |n| := by
          simp only [S, Finset.mem_Icc, not_and_or, not_le] at hn
          rcases abs_cases n with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        simp [hsupp n hgt]
    exact hsum
  have hint_eq : (∫ k in (-Real.pi)..Real.pi,
        ⟪walkFourier N sgn ψ k, walkFourier N sgn ψ (k + sgn * ξ)⟫_ℂ) =
      ∑ n ∈ S, (2 * Real.pi : ℂ) *
        (Complex.exp (Complex.I * (ξ : ℂ) * n) * (‖ψ n‖ ^ 2 : ℂ)) := by
    have hexpand : ∀ k : ℝ,
        ⟪walkFourier N sgn ψ k, walkFourier N sgn ψ (k + sgn * ξ)⟫_ℂ =
          ∑ n ∈ S, ∑ m ∈ S,
            Complex.exp (Complex.I * ((sgnZ * (m - n) : ℤ) : ℂ) * k) *
              (Complex.exp (Complex.I * ((ξ : ℂ) * (m : ℂ))) * ⟪ψ n, ψ m⟫_ℂ) := by
      intro k
      rw [walkFourier_def, walkFourier_def, sum_inner]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_smul_left, inner_smul_right]
      push_cast
      have hconj : (starRingEnd ℂ)
            (Complex.exp (Complex.I * ((sgn : ℂ) * (k : ℂ) * (n : ℂ)))) =
          Complex.exp (-(Complex.I * ((sgn : ℂ) * (k : ℂ) * (n : ℂ)))) := by
        rw [← Complex.exp_conj]
        simp [Complex.conj_I]
      rw [hconj, ← mul_assoc, ← Complex.exp_add]
      have harg : -(Complex.I * ((sgn : ℂ) * (k : ℂ) * (n : ℂ))) +
          Complex.I * ((sgn : ℂ) * ((k : ℂ) + (sgn : ℂ) * (ξ : ℂ)) * (m : ℂ)) =
          Complex.I * (((sgnZ : ℂ) * ((m : ℂ) - (n : ℂ)))) * (k : ℂ) +
            Complex.I * ((ξ : ℂ) * (m : ℂ)) := by
        have hs1 : ((sgn : ℂ)) = (sgnZ : ℂ) := by exact_mod_cast hsgnZ_cast.symm
        have hs2 : ((sgn : ℂ)) * ((sgn : ℂ)) = 1 := by exact_mod_cast hsgn_sq
        linear_combination (Complex.I * (m : ℂ) * (ξ : ℂ)) * hs2 +
          (Complex.I * ((m : ℂ) - (n : ℂ)) * (k : ℂ)) * hs1
      rw [harg, Complex.exp_add]
      ring
    simp_rw [hexpand]
    have hcont : ∀ n ∈ S, IntervalIntegrable
        (fun k : ℝ => ∑ m ∈ S,
          Complex.exp (Complex.I * ((sgnZ * (m - n) : ℤ) : ℂ) * k) *
            (Complex.exp (Complex.I * ((ξ : ℂ) * (m : ℂ))) * ⟪ψ n, ψ m⟫_ℂ))
        volume (-Real.pi) Real.pi :=
      fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral_finset_sum_complex S _ hcont]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hcontm : ∀ m ∈ S, IntervalIntegrable
        (fun k : ℝ => Complex.exp (Complex.I * ((sgnZ * (m - n) : ℤ) : ℂ) * k) *
          (Complex.exp (Complex.I * ((ξ : ℂ) * (m : ℂ))) * ⟪ψ n, ψ m⟫_ℂ))
        volume (-Real.pi) Real.pi :=
      fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral_finset_sum_complex S _ hcontm]
    have hdiag : ∀ m ∈ S,
        (∫ k in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * ((sgnZ * (m - n) : ℤ) : ℂ) * k) *
            (Complex.exp (Complex.I * ((ξ : ℂ) * (m : ℂ))) * ⟪ψ n, ψ m⟫_ℂ)) =
          if m = n then
            (2 * Real.pi : ℂ) *
              (Complex.exp (Complex.I * (ξ : ℂ) * n) * (‖ψ n‖ ^ 2 : ℂ))
          else 0 := by
      intro m _
      rw [intervalIntegral.integral_mul_const, integral_cexp_int_mul (sgnZ * (m - n))]
      by_cases hm : m = n
      · subst hm
        have hm0 : sgnZ * (m - m) = 0 := by simp
        simp only [hm0, ↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
          mul_assoc]
      · have hm0 : sgnZ * (m - n) ≠ 0 := mul_ne_zero hsgnZ_ne (sub_ne_zero.mpr hm)
        simp [hm, hm0]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' S n,
      ite_eq_left_iff.mpr (fun h => absurd hn h)]
  rw [hchar, hint_eq, ← Finset.mul_sum]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- Exact Parseval characteristic-function integral for the `t`-step homogeneous DTQW. -/
theorem charFun_dtqwRealMeasureHom (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState)
    (hφ : ‖φ₀‖ = 1) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (t : ℕ) (ξ : ℝ) :
    charFun (dtqwRealMeasure (fun _ _ => C) φ₀ hφ t) ξ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ k in (-Real.pi)..Real.pi,
          ⟪Matrix.UnitaryGroup.toLinearIsometryEquiv (dtqwFourierStep C sgn k ^ t) φ₀,
            Matrix.UnitaryGroup.toLinearIsometryEquiv
              (dtqwFourierStep C sgn (k + sgn * ξ) ^ t) φ₀⟫_ℂ := by
  rw [dtqwRealMeasure_def, charFun_walkRealMeasure_eq_integral t sgn hsgn
    (dtqwStateSeq (fun _ _ => C) φ₀ t) (by simp [hφ])
    (fun _ hn => dtqwStateSeq_eq_zero_of_abs_gt _ φ₀ t hn) ξ]
  simp only [← dtqwStateHom_def, walkFourier_dtqwStateHom]

end Papers.arxiv_1307_3384
