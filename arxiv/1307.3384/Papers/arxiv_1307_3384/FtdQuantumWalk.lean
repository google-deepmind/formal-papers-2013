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

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1307_3384.ContinuousWalk
public import Papers.arxiv_1307_3384.WalkDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Final-Time Dependent Quantum Walk and CTQW Asymptotics

Formalization of Section 5.3 (`shikano3.tex:636-732`) of Yutaka Shikano (`arXiv:1307.3384v1`),
proved under standard Lean axioms: FTD coin (Equation (50)), spectral decomposition, Lemma
5.2 (repaired `γ = ±i` CTQW Equation (52), initial-condition discrepancy in Equation (53)), and
Theorem 5.3.

## Main declarations

* `Papers.arxiv_1307_3384.ftdCoin`, `Papers.arxiv_1307_3384.ftdFlipMatrix`,
  `Papers.arxiv_1307_3384.ftdAngle`, `Papers.arxiv_1307_3384.ftdEigvalPlus`,
  `Papers.arxiv_1307_3384.ftdEigvalMinus`, `Papers.arxiv_1307_3384.ftdProjPlus`,
  `Papers.arxiv_1307_3384.ftdProjMinus`, `Papers.arxiv_1307_3384.dtqwFourierStep_ftdCoin_pow`:
  FTD unitary coin (Equation (50)) and exact spectral decomposition in momentum space.
* `Papers.arxiv_1307_3384.norm_ftdProjPlus_sub_approx`,
  `Papers.arxiv_1307_3384.norm_ftdProjMinus_sub_approx`,
  `Papers.arxiv_1307_3384.hasDerivAt_ftdAngle`,
  `Papers.arxiv_1307_3384.abs_ftdAngle_sub_le`: uniform `O(√r)` projector bounds, exact
  eigenphase derivative, and `O(r √r)` phase error estimate.
* `Papers.arxiv_1307_3384.ftdApproxIC`, `Papers.arxiv_1307_3384.ftdApproxState`,
  `Papers.arxiv_1307_3384.ftdApproxState_pde`,
  `Papers.arxiv_1307_3384.norm_dtqwStateHom_ftdCoin_sub_approx_le`,
  `Papers.arxiv_1307_3384.ftd_dtoC_state_asymp`: repaired `γ = ±i` CTQW system (Equation (52))
  and Lemma 5.2.
* `Papers.arxiv_1307_3384.ftdPrintedIC`, `Papers.arxiv_1307_3384.ftdPrintedState`,
  `Papers.arxiv_1307_3384.ftd_dtoC_printed_ic_counterexample`: counterexample
  for the swapped `δ_{x, 1}` / `δ_{x, -1}` initial conditions in Equation (53).
* `Papers.arxiv_1307_3384.kamakuraKernel`, `Papers.arxiv_1307_3384.ftd_kamakura_asymp`:
  Bessel kernel `\mathcal{J}(x; t)` (Equation (61)) and Theorem 5.3 (Equation (60)).

## Source correspondence

* `shikano3.tex`, Section 5.3 (`shikano3.tex:636-732`).
-/

public section
noncomputable section
open Complex MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Operator Topology
namespace Papers.arxiv_1307_3384

/-! ### FTD Coin (Equation (50)) and Flip Matrix `V_{σ_x}(k)` -/

private lemma ftdCoin_mem_unitary {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Matrix.of (fun i j : Fin 2 =>
      if i = 0 then (if j = 0 then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ))
      else (if j = 0 then (Real.sqrt (1 - r) : ℂ) else -(Real.sqrt r : ℂ))) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  have hs0 : (Real.sqrt r : ℂ) ^ 2 = r := by exact_mod_cast Real.sq_sqrt hr₀
  have hs1 : (Real.sqrt (1 - r) : ℂ) ^ 2 = 1 - r := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hr₁)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Fin.sum_univ_two]
  · linear_combination hs0 + hs1
  · ring
  · ring
  · linear_combination hs1 + hs0

/-- Final-time dependent unitary coin `C_n = [[√r, √(1-r)], [√(1-r), -√r]]` (Equation (50)). -/
def ftdCoin (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 =>
    if i = 0 then (if j = 0 then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ))
    else (if j = 0 then (Real.sqrt (1 - r) : ℂ) else -(Real.sqrt r : ℂ)),
    ftdCoin_mem_unitary hr₀ hr₁⟩
theorem ftdCoin_def (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    (ftdCoin r hr₀ hr₁ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun i j : Fin 2 =>
      if i = 0 then (if j = 0 then (Real.sqrt r : ℂ) else (Real.sqrt (1 - r) : ℂ))
      else (if j = 0 then (Real.sqrt (1 - r) : ℂ) else -(Real.sqrt r : ℂ)) := by rfl
@[simp] theorem ftdCoin_apply (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (i j : Fin 2) :
    ftdCoin r hr₀ hr₁ i j = if i = 0 then (if j = 0 then (Real.sqrt r : ℂ) else
      (Real.sqrt (1 - r) : ℂ)) else (if j = 0 then (Real.sqrt (1 - r) : ℂ) else
      -(Real.sqrt r : ℂ)) := by rfl

/-- Fourier flip operator `V_{σ_x}(k) = [[0, e^{-ik}], [e^{ik}, 0]]` (`shikano3.tex:681`). -/
def ftdFlipMatrix (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 =>
  if i = j then 0 else if i = 0 then Complex.exp (-Complex.I * (k : ℂ))
  else Complex.exp (Complex.I * (k : ℂ))
theorem ftdFlipMatrix_def : ftdFlipMatrix = fun k : ℝ => Matrix.of fun i j : Fin 2 =>
    if i = j then 0 else if i = 0 then Complex.exp (-Complex.I * (k : ℂ))
    else Complex.exp (Complex.I * (k : ℂ)) := by rfl
@[simp] theorem ftdFlipMatrix_apply (k : ℝ) (i j : Fin 2) : ftdFlipMatrix k i j =
    if i = j then 0 else if i = 0 then Complex.exp (-Complex.I * (k : ℂ))
    else Complex.exp (Complex.I * (k : ℂ)) := by rfl

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

@[simp] theorem ftdFlipMatrix_sq (k : ℝ) : ftdFlipMatrix k * ftdFlipMatrix k = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

@[simp] theorem ftdFlipMatrix_conjTranspose (k : ℝ) : star (ftdFlipMatrix k) = ftdFlipMatrix k := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.star_apply, RCLike.star_def, ← Complex.exp_conj, Complex.conj_I]

theorem ftdFlipMatrix_pow (k : ℝ) (n : ℕ) :
    ftdFlipMatrix k ^ n = if Even n then 1 else ftdFlipMatrix k := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ, ih]; by_cases hn : Even n <;> simp [hn, Nat.even_add_one, ftdFlipMatrix_sq]

theorem dtqwFourierStep_ftdCoin_zero (hr₀ : (0 : ℝ) ≤ 0) (hr₁ : (0 : ℝ) ≤ 1) (k : ℝ) :
    (dtqwFourierStep (ftdCoin 0 hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ) = ftdFlipMatrix k := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [ftdCoin_apply, ftdFlipMatrix_apply]

/-! ### Exact Spectral Decomposition of `dtqwFourierStep (ftdCoin r) 1 k` -/

/-- Spectral angle `ω(r, k) = arcsin(√r sin k)` of the FTD Fourier step matrix. -/
def ftdAngle (r k : ℝ) : ℝ := Real.arcsin (Real.sqrt r * Real.sin k)
theorem ftdAngle_def : ftdAngle = fun r k => Real.arcsin (Real.sqrt r * Real.sin k) := by rfl
@[simp] theorem ftdAngle_apply (r k : ℝ) :
    ftdAngle r k = Real.arcsin (Real.sqrt r * Real.sin k) := by rfl

/-- First eigenvalue `λ₊(r, k) = exp(-i ω(r, k))` of `dtqwFourierStep (ftdCoin r) 1 k`. -/
def ftdEigvalPlus (r k : ℝ) : ℂ := Complex.exp (-Complex.I * (ftdAngle r k : ℂ))
theorem ftdEigvalPlus_def :
    ftdEigvalPlus = fun r k => Complex.exp (-Complex.I * (ftdAngle r k : ℂ)) := by rfl
@[simp] theorem ftdEigvalPlus_apply (r k : ℝ) :
    ftdEigvalPlus r k = Complex.exp (-Complex.I * (ftdAngle r k : ℂ)) := by rfl

/-- Second eigenvalue `λ₋(r, k) = -exp(i ω(r, k))` of `dtqwFourierStep (ftdCoin r) 1 k`. -/
def ftdEigvalMinus (r k : ℝ) : ℂ := -Complex.exp (Complex.I * (ftdAngle r k : ℂ))
theorem ftdEigvalMinus_def :
    ftdEigvalMinus = fun r k => -Complex.exp (Complex.I * (ftdAngle r k : ℂ)) := by rfl
@[simp] theorem ftdEigvalMinus_apply (r k : ℝ) :
    ftdEigvalMinus r k = -Complex.exp (Complex.I * (ftdAngle r k : ℂ)) := by rfl

/-- Orthogonal spectral projector `P₊(r, k)` onto the `λ₊(r, k)` eigenspace. -/
def ftdProjPlus (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * Real.sqrt (1 - r * Real.sin k ^ 2) : ℝ) : ℂ)⁻¹ • ((dtqwFourierStep (ftdCoin r hr₀ hr₁)
    1 k : Matrix (Fin 2) (Fin 2) ℂ) - ftdEigvalMinus r k • 1)
theorem ftdProjPlus_def (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) : ftdProjPlus r hr₀ hr₁ k =
    ((2 * Real.sqrt (1 - r * Real.sin k ^ 2) : ℝ) : ℂ)⁻¹ • ((dtqwFourierStep (ftdCoin r hr₀ hr₁)
      1 k : Matrix (Fin 2) (Fin 2) ℂ) - ftdEigvalMinus r k • 1) := by rfl
@[simp] theorem ftdProjPlus_apply (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    ftdProjPlus r hr₀ hr₁ k = ((2 * Real.sqrt (1 - r * Real.sin k ^ 2) : ℝ) : ℂ)⁻¹ •
      ((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ) -
        ftdEigvalMinus r k • 1) := by rfl

/-- Orthogonal spectral projector `P₋(r, k)` onto the `λ₋(r, k)` eigenspace. -/
def ftdProjMinus (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * Real.sqrt (1 - r * Real.sin k ^ 2) : ℝ) : ℂ)⁻¹ • (ftdEigvalPlus r k • 1 -
    (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ))
theorem ftdProjMinus_def (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) : ftdProjMinus r hr₀ hr₁ k =
    ((2 * Real.sqrt (1 - r * Real.sin k ^ 2) : ℝ) : ℂ)⁻¹ • (ftdEigvalPlus r k • 1 -
      (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl
@[simp] theorem ftdProjMinus_apply (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    ftdProjMinus r hr₀ hr₁ k = ((2 * Real.sqrt (1 - r * Real.sin k ^ 2) : ℝ) : ℂ)⁻¹ •
      (ftdEigvalPlus r k • 1 -
        (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

private lemma sin_ftdAngle {r : ℝ} (hr₁ : r ≤ 1) (k : ℝ) :
    Real.sin (ftdAngle r k) = Real.sqrt r * Real.sin k := by
  have h : |Real.sqrt r * Real.sin k| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
    exact (mul_le_mul (Real.sqrt_le_one.mpr hr₁) (Real.abs_sin_le_one k)
      (abs_nonneg _) zero_le_one).trans (by norm_num)
  exact Real.sin_arcsin (abs_le.mp h).1 (abs_le.mp h).2

private lemma cexp_mul_I_real (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma norm_cexp_neg_I_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem ftdEigvalPlus_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) : ftdEigvalPlus r k =
    (Real.sqrt (1 - r * Real.sin k ^ 2) : ℂ) - Complex.I * (Real.sqrt r * Real.sin k : ℂ) := by
  rw [ftdEigvalPlus_apply, show -Complex.I * (ftdAngle r k : ℂ) = Complex.I *
      ((-ftdAngle r k : ℝ) : ℂ) by push_cast; ring, cexp_mul_I_real, Real.cos_neg, Real.sin_neg,
    ftdAngle_apply, Real.cos_arcsin, mul_pow, Real.sq_sqrt hr₀, ← ftdAngle_apply,
    sin_ftdAngle hr₁ k]; push_cast; ring

theorem ftdEigvalMinus_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) : ftdEigvalMinus r k =
    -(Real.sqrt (1 - r * Real.sin k ^ 2) : ℂ) - Complex.I * (Real.sqrt r * Real.sin k : ℂ) := by
  rw [ftdEigvalMinus_apply, cexp_mul_I_real, ftdAngle_apply, Real.cos_arcsin, mul_pow,
    Real.sq_sqrt hr₀, ← ftdAngle_apply, sin_ftdAngle hr₁ k]; push_cast; ring

theorem norm_ftdEigvalPlus (r k : ℝ) : ‖ftdEigvalPlus r k‖ = 1 := by
  rw [ftdEigvalPlus_apply]; exact norm_cexp_neg_I_ofReal _

theorem norm_ftdEigvalMinus (r k : ℝ) : ‖ftdEigvalMinus r k‖ = 1 := by
  rw [ftdEigvalMinus_apply, norm_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma dtqwFourierStep_ftdCoin_entries {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k) 0 0 =
      Complex.exp (-Complex.I * (k : ℂ)) * (Real.sqrt r : ℂ) ∧
    (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k) 0 1 =
      Complex.exp (-Complex.I * (k : ℂ)) * (Real.sqrt (1 - r) : ℂ) ∧
    (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k) 1 0 =
      Complex.exp (Complex.I * (k : ℂ)) * (Real.sqrt (1 - r) : ℂ) ∧
    (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k) 1 1 =
      -(Complex.exp (Complex.I * (k : ℂ)) * (Real.sqrt r : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [dtqwFourierStep_zero]; rw [dtqwFourierStep_zero];
    rw [dtqwFourierStep_one]; rw [dtqwFourierStep_one]] <;> simp [ftdCoin_apply, neg_mul]

private lemma mat_sub_smul_comm (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) :
    (M - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (M - b • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      (M - b • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (M - a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]; rw [mul_comm b a]; abel

private lemma dtqwFourierStep_ftdCoin_cayleyHamilton {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (k : ℝ) : let M : Matrix (Fin 2) (Fin 2) ℂ := dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k
    (M - ftdEigvalPlus r k • 1) * (M - ftdEigvalMinus r k • 1) = 0 := by
  intro M; obtain ⟨h00, h01, h10, h11⟩ := dtqwFourierStep_ftdCoin_entries hr₀ hr₁ k
  have htr : ftdEigvalPlus r k + ftdEigvalMinus r k = M 0 0 + M 1 1 := by
    dsimp only [M]; rw [ftdEigvalPlus_eq hr₀ hr₁ k, ftdEigvalMinus_eq hr₀ hr₁ k, h00, h11,
      show -Complex.I * (k : ℂ) = Complex.I * ((-k : ℝ) : ℂ) by push_cast; ring,
      cexp_mul_I_real, cexp_mul_I_real, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hdet : ftdEigvalPlus r k * ftdEigvalMinus r k = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    have hsq {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x : ℂ) ^ 2 = x := by exact_mod_cast Real.sq_sqrt hx
    have hexp : Complex.exp (-Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    dsimp only [M]; rw [ftdEigvalPlus_eq hr₀ hr₁ k, ftdEigvalMinus_eq hr₀ hr₁ k, h00, h01, h10, h11]
    calc _ = -((Real.sqrt (1 - r * Real.sin k ^ 2) : ℂ) ^ 2 + (Real.sqrt r : ℂ) ^ 2 *
          (Real.sin k : ℂ) ^ 2) := by ring_nf; rw [Complex.I_sq]; ring
      _ = -(Complex.exp (-Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) *
          ((Real.sqrt r : ℂ) ^ 2 + (Real.sqrt (1 - r) : ℂ) ^ 2)) := by
          rw [hsq (by nlinarith [Real.sin_sq_le_one k]), hsq hr₀, hexp, hsq (sub_nonneg.mpr hr₁)]
          push_cast; ring
      _ = _ := by ring
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.zero_apply, smul_eq_mul, ↓reduceIte, Fin.isValue,
    Fin.reduceEq, mul_one, mul_zero, sub_zero]
  · linear_combination -M 0 0 * htr + hdet
  · linear_combination -M 0 1 * htr
  · linear_combination -M 1 0 * htr
  · linear_combination -M 1 1 * htr + hdet

private lemma ftdProj_add_eq_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ)
    (hc0 : 1 - r * Real.sin k ^ 2 ≠ 0) :
    ftdProjPlus r hr₀ hr₁ k + ftdProjMinus r hr₀ hr₁ k = 1 := by
  have hc : Real.sqrt (1 - r * Real.sin k ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by nlinarith [Real.sin_sq_le_one k]) hc0.symm)).ne'
  rw [ftdProjPlus_apply, ftdProjMinus_apply, ← smul_add, sub_add_sub_cancel', ← sub_smul,
    ftdEigvalPlus_eq hr₀ hr₁ k, ftdEigvalMinus_eq hr₀ hr₁ k, show ((Real.sqrt (1 - r *
      Real.sin k ^ 2) : ℂ) - Complex.I * (Real.sqrt r * Real.sin k : ℂ)) - (-(Real.sqrt (1 - r *
      Real.sin k ^ 2) : ℂ) - Complex.I * (Real.sqrt r * Real.sin k : ℂ)) = ((2 * Real.sqrt (1 -
      r * Real.sin k ^ 2) : ℝ) : ℂ) by push_cast; ring, smul_smul, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hc)), one_smul]

theorem ftdProjPlus_add_minus {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hrlt : r < 1) (k : ℝ) :
    ftdProjPlus r hr₀ hr₁ k + ftdProjMinus r hr₀ hr₁ k = 1 :=
  ftdProj_add_eq_one hr₀ hr₁ k (by nlinarith [Real.sin_sq_le_one k, sq_nonneg (Real.sin k)])

theorem ftdProjPlus_mul_minus {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    ftdProjPlus r hr₀ hr₁ k * ftdProjMinus r hr₀ hr₁ k = 0 := by
  rw [ftdProjPlus_apply, ftdProjMinus_apply, Matrix.smul_mul, Matrix.mul_smul,
    show ftdEigvalPlus r k • (1 : Matrix (Fin 2) (Fin 2) ℂ) - _ =
      -(dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k - ftdEigvalPlus r k • 1) by abel,
    Matrix.mul_neg, mat_sub_smul_comm, dtqwFourierStep_ftdCoin_cayleyHamilton, neg_zero, smul_zero,
    smul_zero]

theorem ftdProjMinus_mul_plus {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    ftdProjMinus r hr₀ hr₁ k * ftdProjPlus r hr₀ hr₁ k = 0 := by
  rw [ftdProjPlus_apply, ftdProjMinus_apply, Matrix.smul_mul, Matrix.mul_smul,
    show ftdEigvalPlus r k • (1 : Matrix (Fin 2) (Fin 2) ℂ) - _ =
      -(dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k - ftdEigvalPlus r k • 1) by abel,
    Matrix.neg_mul, dtqwFourierStep_ftdCoin_cayleyHamilton, neg_zero, smul_zero, smul_zero]

theorem ftdProjPlus_idem {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hrlt : r < 1) (k : ℝ) :
    ftdProjPlus r hr₀ hr₁ k * ftdProjPlus r hr₀ hr₁ k = ftdProjPlus r hr₀ hr₁ k := by
  have h := congrArg (ftdProjPlus r hr₀ hr₁ k * ·) (ftdProjPlus_add_minus hr₀ hr₁ hrlt k)
  rwa [Matrix.mul_add, ftdProjPlus_mul_minus, add_zero, Matrix.mul_one] at h

theorem ftdProjMinus_idem {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hrlt : r < 1) (k : ℝ) :
    ftdProjMinus r hr₀ hr₁ k * ftdProjMinus r hr₀ hr₁ k = ftdProjMinus r hr₀ hr₁ k := by
  have h := congrArg (ftdProjMinus r hr₀ hr₁ k * ·) (ftdProjPlus_add_minus hr₀ hr₁ hrlt k)
  rwa [Matrix.mul_add, ftdProjMinus_mul_plus, zero_add, Matrix.mul_one] at h

private lemma ftdProjPlus_numer_entries {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    let N : Matrix (Fin 2) (Fin 2) ℂ := (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k :
      Matrix (Fin 2) (Fin 2) ℂ) - ftdEigvalMinus r k • 1
    let c : ℝ := Real.sqrt (1 - r * Real.sin k ^ 2)
    N 0 0 = ((c + Real.sqrt r * Real.cos k : ℝ) : ℂ) ∧
    N 1 1 = ((c - Real.sqrt r * Real.cos k : ℝ) : ℂ) ∧
    N 0 1 = Complex.exp (-Complex.I * (k : ℂ)) * (Real.sqrt (1 - r) : ℂ) ∧
    N 1 0 = Complex.exp (Complex.I * (k : ℂ)) * (Real.sqrt (1 - r) : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := dtqwFourierStep_ftdCoin_entries hr₀ hr₁ k
  refine ⟨?_, ?_, by simp [Matrix.sub_apply, h01], by simp [Matrix.sub_apply, h10]⟩
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [h00, ftdEigvalMinus_eq hr₀ hr₁ k, show -Complex.I * (k : ℂ) = Complex.I * ((-k : ℝ) : ℂ)
      by push_cast; ring, cexp_mul_I_real, Real.cos_neg, Real.sin_neg]; push_cast; ring
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [h11, ftdEigvalMinus_eq hr₀ hr₁ k, cexp_mul_I_real]; push_cast; ring

theorem ftdProjPlus_herm {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    star (ftdProjPlus r hr₀ hr₁ k) = ftdProjPlus r hr₀ hr₁ k := by
  obtain ⟨h00, h11, h01, h10⟩ := ftdProjPlus_numer_entries hr₀ hr₁ k
  have hM : star ((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ) -
      ftdEigvalMinus r k • 1) = (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k :
      Matrix (Fin 2) (Fin 2) ℂ) - ftdEigvalMinus r k • 1 := by
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp only [Matrix.star_apply, h00, h11, h01, h10, star_mul,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, neg_neg,
      Complex.conj_I, mul_comm]
  rw [ftdProjPlus_apply, star_smul, hM, RCLike.star_def, map_inv₀, Complex.conj_ofReal]

theorem ftdProjMinus_herm {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    star (ftdProjMinus r hr₀ hr₁ k) = ftdProjMinus r hr₀ hr₁ k := by
  by_cases hc : 1 - r * Real.sin k ^ 2 = 0
  · simp [ftdProjMinus_apply, hc]
  · rw [eq_sub_of_add_eq' (ftdProj_add_eq_one hr₀ hr₁ k hc), star_sub, star_one,
      ftdProjPlus_herm hr₀ hr₁ k]

theorem dtqwFourierStep_mul_ftdProjPlus {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ) *
        ftdProjPlus r hr₀ hr₁ k = ftdEigvalPlus r k • ftdProjPlus r hr₀ hr₁ k := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k
  have hz : (M - ftdEigvalPlus r k • 1) * ftdProjPlus r hr₀ hr₁ k = 0 := by
    rw [ftdProjPlus_apply, Matrix.mul_smul]; change _ • ((M - _) * (M - _)) = 0
    rw [dtqwFourierStep_ftdCoin_cayleyHamilton hr₀ hr₁ k, smul_zero]
  rwa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hz

theorem dtqwFourierStep_mul_ftdProjMinus {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : ℝ) :
    (dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ) *
        ftdProjMinus r hr₀ hr₁ k = ftdEigvalMinus r k • ftdProjMinus r hr₀ hr₁ k := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k
  have hz : (M - ftdEigvalMinus r k • 1) * ftdProjMinus r hr₀ hr₁ k = 0 := by
    rw [ftdProjMinus_apply, Matrix.mul_smul, show ftdEigvalPlus r k •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) - M = -(M - ftdEigvalPlus r k • 1) by abel,
      Matrix.mul_neg, mat_sub_smul_comm, dtqwFourierStep_ftdCoin_cayleyHamilton, neg_zero,
      smul_zero]
  rwa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at hz

/-- Spectral power decomposition `M_r(k)^n = λ₊(r, k)^n P₊ + λ₋(r, k)^n P₋` for `r < 1`. -/
theorem dtqwFourierStep_ftdCoin_pow {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hrlt : r < 1)
    (k : ℝ) (n : ℕ) :
    ((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k ^ n : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = ftdEigvalPlus r k ^ n • ftdProjPlus r hr₀ hr₁ k +
      ftdEigvalMinus r k ^ n • ftdProjMinus r hr₀ hr₁ k := by
  induction n with
  | zero => rw [pow_zero, show ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      1 from rfl, pow_zero, pow_zero, one_smul, one_smul, ftdProjPlus_add_minus hr₀ hr₁ hrlt k]
  | succ n ih =>
    have hpow : ((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k ^ (n + 1) :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (dtqwFourierStep (ftdCoin r
        hr₀ hr₁) 1 k : Matrix (Fin 2) (Fin 2) ℂ) * ((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k ^ n :
        Matrix.unitaryGroup (Fin 2) ℂ) : _) := by rw [pow_succ']; rfl
    rw [hpow, ih, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      dtqwFourierStep_mul_ftdProjPlus, dtqwFourierStep_mul_ftdProjMinus, smul_smul, smul_smul,
      mul_comm (ftdEigvalPlus r k ^ n), mul_comm (ftdEigvalMinus r k ^ n),
      ← pow_succ', ← pow_succ']

/-! ### Projector and Eigenvalue-Phase Error Bounds -/

private lemma entry_norm_ftdProjPlus_sub_approx_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hr₂ : r ≤ 1 / 2) (k : ℝ) (i j : Fin 2) :
    ‖(ftdProjPlus r hr₀ hr₁ k - (1 / 2 : ℂ) • (1 + ftdFlipMatrix k)) i j‖ ≤ Real.sqrt r := by
  set c := Real.sqrt (1 - r * Real.sin k ^ 2)
  have hcsq : 1 / 2 ≤ c ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [Real.sin_sq_le_one k])]; nlinarith [Real.sin_sq_le_one k]
  have hcpos : 0 < c := by nlinarith [Real.sqrt_nonneg (1 - r * Real.sin k ^ 2)]
  have hinv : ‖((2 * c : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hdiff : |Real.sqrt (1 - r) - c| ≤ Real.sqrt r := by
    have hle := Real.sqrt_le_sqrt
      (by nlinarith [Real.sin_sq_le_one k] : 1 - r ≤ 1 - r * Real.sin k ^ 2)
    have hc1 : c ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (Real.sin k)])
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    nlinarith [Real.sqrt_nonneg (1 - r), Real.sq_sqrt (sub_nonneg.mpr hr₁),
      Real.le_sqrt_of_sq_le (by nlinarith : r ^ 2 ≤ r)]
  have hden : ((2 * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  obtain ⟨h00, h11, h01, h10⟩ := ftdProjPlus_numer_entries hr₀ hr₁ k
  have hdiag (ε : ℝ) (hε : |ε| = 1) : ‖((2 * c : ℝ) : ℂ)⁻¹ *
      ((c + ε * Real.sqrt r * Real.cos k : ℝ) : ℂ) - 1 / 2‖ ≤ Real.sqrt r := by
    rw [show ((2 * c : ℝ) : ℂ)⁻¹ * ((c + ε * Real.sqrt r * Real.cos k : ℝ) : ℂ) - 1 / 2 =
        ((2 * c : ℝ) : ℂ)⁻¹ * ((ε * Real.sqrt r * Real.cos k : ℝ) : ℂ) by
        field_simp [hden]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_mul, hε, one_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
    exact (mul_le_mul hinv (mul_le_of_le_one_right (Real.sqrt_nonneg r) (Real.abs_cos_le_one k))
      (by positivity) zero_le_one).trans (by simp)
  have hoff (z : ℂ) (hz : ‖z‖ = 1) :
      ‖((2 * c : ℝ) : ℂ)⁻¹ * (z * (Real.sqrt (1 - r) : ℂ)) - 1 / 2 * z‖ ≤ Real.sqrt r := by
    rw [show ((2 * c : ℝ) : ℂ)⁻¹ * (z * (Real.sqrt (1 - r) : ℂ)) - 1 / 2 * z =
        ((2 * c : ℝ) : ℂ)⁻¹ * z * ((Real.sqrt (1 - r) - c : ℝ) : ℂ) by
        field_simp [hden]; push_cast; ring, norm_mul, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_mul hinv hdiff (abs_nonneg _) zero_le_one).trans (by simp)
  rw [Matrix.sub_apply, Matrix.smul_apply, ftdProjPlus_apply, Matrix.smul_apply]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [Matrix.add_apply, Matrix.one_apply, ftdFlipMatrix_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, smul_eq_mul, add_zero, zero_add, mul_one]
  · rw [h00]; simpa [c, one_mul] using hdiag 1 (by norm_num)
  · rw [h01]; exact hoff _ (norm_cexp_neg_I_ofReal k)
  · rw [h10]; exact hoff _ (by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  · rw [h11]; simpa [c, neg_mul, sub_eq_add_neg] using hdiag (-1) (by norm_num)

/-- Operator-norm `O(√r)` bound for `P₊(r, k) - (1/2)(1 + V_{σ_x}(k))` when `0 ≤ r ≤ 1/2`. -/
theorem norm_ftdProjPlus_sub_approx {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hr₂ : r ≤ 1 / 2)
    (k : ℝ) :
    ‖ftdProjPlus r hr₀ hr₁ k - (1 / 2 : ℂ) • (1 + ftdFlipMatrix k)‖ ≤ 2 * Real.sqrt r := by
  rw [Matrix.linfty_opNorm_def]
  refine (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => ?_)).trans_eq
    (Real.coe_toNNReal _ (by positivity))
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Fin.sum_univ_two]; push_cast
  linarith [entry_norm_ftdProjPlus_sub_approx_le hr₀ hr₁ hr₂ k i 0,
    entry_norm_ftdProjPlus_sub_approx_le hr₀ hr₁ hr₂ k i 1]

/-- Operator-norm `O(√r)` bound for `P₋(r, k) - (1/2)(1 - V_{σ_x}(k))` when `0 ≤ r ≤ 1/2`. -/
theorem norm_ftdProjMinus_sub_approx {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hr₂ : r ≤ 1 / 2)
    (k : ℝ) :
    ‖ftdProjMinus r hr₀ hr₁ k - (1 / 2 : ℂ) • (1 - ftdFlipMatrix k)‖ ≤ 2 * Real.sqrt r := by
  have h1 := ftdProjPlus_add_minus hr₀ hr₁ (lt_of_le_of_lt hr₂ (by norm_num)) k
  have h2 : (1 / 2 : ℂ) • (1 + ftdFlipMatrix k) + (1 / 2 : ℂ) • (1 - ftdFlipMatrix k) = 1 := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
  rw [show ftdProjMinus r hr₀ hr₁ k - (1 / 2 : ℂ) • (1 - ftdFlipMatrix k) =
      -(ftdProjPlus r hr₀ hr₁ k - (1 / 2 : ℂ) • (1 + ftdFlipMatrix k)) by
    rw [← sub_eq_zero, sub_neg_eq_add, sub_add_sub_comm, add_comm (ftdProjMinus r hr₀ hr₁ k),
      h1, add_comm ((1 / 2 : ℂ) • (1 - ftdFlipMatrix k)), h2, sub_self], norm_neg]
  exact norm_ftdProjPlus_sub_approx hr₀ hr₁ hr₂ k

private lemma norm_toLp_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℂ) (φ : CoinState) :
    ‖WithLp.toLp 2 (A.mulVec φ.ofLp)‖ ≤ 2 * ‖A‖ * ‖φ‖ := by
  have hrow (i : Fin 2) : ‖A.mulVec φ.ofLp i‖ ≤ ‖A‖ * ‖φ‖ := by
    have hsum : ‖A i 0‖ + ‖A i 1‖ ≤ ‖A‖ := by
      rw [Matrix.linfty_opNorm_def]; simpa [Fin.sum_univ_two] using NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i => ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ i))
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

/-- Exact momentum derivative of `ftdAngle r` for `0 ≤ r < 1`. -/
theorem hasDerivAt_ftdAngle {r : ℝ} (hr₀ : 0 ≤ r) (hrlt : r < 1) (k : ℝ) :
    HasDerivAt (ftdAngle r)
      (Real.sqrt r * Real.cos k / Real.sqrt (1 - r * Real.sin k ^ 2)) k := by
  have hs_lt : (Real.sqrt r * Real.sin k) ^ 2 < 1 := by
    rw [mul_pow, Real.sq_sqrt hr₀]; nlinarith [Real.sin_sq_le_one k, sq_nonneg (Real.sin k)]
  refine ((Real.hasDerivAt_arcsin (fun h => by rw [h] at hs_lt; norm_num at hs_lt)
    (fun h => by rw [h] at hs_lt; norm_num at hs_lt)).comp k
    ((Real.hasDerivAt_sin k).const_mul (Real.sqrt r))).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt hr₀]; ring

private lemma abs_arcsin_sub_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₂ : u ^ 2 ≤ 1 / 2) :
    0 ≤ Real.arcsin u - u ∧ Real.arcsin u - u ≤ u ^ 3 := by
  rcases eq_or_lt_of_le hu₀ with rfl | hu; · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => Real.arcsin x - x)
    (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2) - 1) hu
    (Real.continuous_arcsin.sub continuous_id).continuousOn fun t ht => by
      have ht2 : t ^ 2 ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
      exact (Real.hasDerivAt_arcsin (fun h => by rw [h] at ht2; norm_num at ht2)
        (fun h => by rw [h] at ht2; norm_num at ht2)).sub (hasDerivAt_id t)
  have hc2 : c ^ 2 ≤ 1 / 2 := by nlinarith [hc.1, hc.2]
  let a := Real.sqrt (1 - c ^ 2); have ha_sq : a ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hval : 1 / a - 1 = c ^ 2 / (a * (1 + a)) := by field_simp [ha_pos.ne']; linarith [ha_sq]
  have h1 : 1 / a - 1 ≤ u ^ 2 := by
    rw [hval]; exact (div_le_self (sq_nonneg c) (by nlinarith)).trans (by nlinarith [hc.1, hc.2])
  change 1 / a - 1 = (Real.arcsin u - u - (Real.arcsin 0 - 0)) / (u - 0) at hslope
  simp only [Real.arcsin_zero, sub_zero] at hslope
  rw [show Real.arcsin u - u = (1 / a - 1) * u by rw [hslope, div_mul_cancel₀ _ hu.ne']]
  exact ⟨mul_nonneg (by rw [hval]; positivity) hu₀, by nlinarith⟩

/-- Cubic phase error bound `|ω(r, k) - √r sin k| ≤ r √r` for `0 ≤ r ≤ 1/2`. -/
theorem abs_ftdAngle_sub_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₂ : r ≤ 1 / 2) (k : ℝ) :
    |ftdAngle r k - Real.sqrt r * Real.sin k| ≤ r * Real.sqrt r := by
  set u := Real.sqrt r * Real.sin k
  have hu_sq : u ^ 2 ≤ 1 / 2 := by rw [mul_pow, Real.sq_sqrt hr₀]; nlinarith [Real.sin_sq_le_one k]
  have habs_u : |u| ≤ Real.sqrt r := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg r)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg r) (Real.abs_sin_le_one k)
  have hcube : |u| ^ 3 ≤ r * Real.sqrt r := by
    have h := pow_le_pow_left₀ (abs_nonneg _) habs_u 3
    rwa [show Real.sqrt r ^ 3 = Real.sqrt r ^ 2 * Real.sqrt r by ring, Real.sq_sqrt hr₀] at h
  rcases le_total 0 u with hu | hu
  · obtain ⟨h0, _⟩ := abs_arcsin_sub_le hu hu_sq
    rw [ftdAngle_apply, abs_of_nonneg h0]; rw [abs_of_nonneg hu] at hcube; linarith
  · obtain ⟨h0, _⟩ := abs_arcsin_sub_le (neg_nonneg.mpr hu) (by simpa [neg_sq] using hu_sq)
    rw [ftdAngle_apply, abs_sub_comm, show u - Real.arcsin u = Real.arcsin (-u) - -u by
      rw [Real.arcsin_neg]; ring, abs_of_nonneg h0]; rw [abs_of_nonpos hu] at hcube; linarith

private lemma norm_cexp_I_pow_sub (n : ℕ) (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) ^ n - Complex.exp (Complex.I * (b : ℂ)) ^ n‖ ≤
      (n : ℝ) * |a - b| := by
  let f : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
  have hd (x : ℝ) : HasDerivAt f (Complex.I * f x) x := by
    have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [f, mul_comm] using (hid.const_mul Complex.I).cexp
  have hle := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (fun x _ => (hd x).hasDerivWithinAt) (C := (1 : ℝ)) (fun x _ => by
      simp [f, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]) (Set.mem_univ ((n : ℝ) * b))
    (Set.mem_univ ((n : ℝ) * a))
  rw [Real.norm_eq_abs, one_mul, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  simpa [f, ← Complex.exp_nat_mul, mul_left_comm] using hle

private lemma norm_ftdEigval_pow_sub_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₂ : r ≤ 1 / 2) (k : ℝ) (n : ℕ) :
    ‖ftdEigvalPlus r k ^ n - Complex.exp (-Complex.I * ((n : ℝ) * Real.sqrt r * Real.sin k))‖ ≤
      (n : ℝ) * r * Real.sqrt r ∧
    ‖ftdEigvalMinus r k ^ n - (-1 : ℂ) ^ n *
        Complex.exp (Complex.I * ((n : ℝ) * Real.sqrt r * Real.sin k))‖ ≤
      (n : ℝ) * r * Real.sqrt r := by
  have hbd := mul_le_mul_of_nonneg_left (abs_ftdAngle_sub_le hr₀ hr₂ k) (Nat.cast_nonneg n)
  constructor
  · rw [ftdEigvalPlus_apply, show -Complex.I * (ftdAngle r k : ℂ) =
        Complex.I * ((-ftdAngle r k : ℝ) : ℂ) by push_cast; ring,
      show Complex.exp (-Complex.I * ((n : ℝ) * Real.sqrt r * Real.sin k)) =
        Complex.exp (Complex.I * ((-(Real.sqrt r * Real.sin k) : ℝ) : ℂ)) ^ n by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    refine (norm_cexp_I_pow_sub n (-ftdAngle r k) (-(Real.sqrt r * Real.sin k))).trans ?_
    simpa [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm, mul_assoc] using hbd
  · rw [ftdEigvalMinus_apply, neg_eq_neg_one_mul, mul_pow, ← mul_sub, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul,
      show Complex.exp (Complex.I * ((n : ℝ) * Real.sqrt r * Real.sin k)) =
        Complex.exp (Complex.I * ((Real.sqrt r * Real.sin k : ℝ) : ℂ)) ^ n by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    exact (norm_cexp_I_pow_sub n (ftdAngle r k) (Real.sqrt r * Real.sin k)).trans
      (by simpa [mul_assoc] using hbd)

/-! ### Repaired `γ = ± i` CTQW System (Equation (52)) and Lemma 5.2 -/

/-- Repaired initial coin state `Ψ_0^{(±)}(x)` (Equation (53)). -/
def ftdApproxIC (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) : CoinState :=
  coinVec ((if x = 0 then φ₀ 0 else 0) + (sgn : ℂ) * (if x = -1 then φ₀ 1 else 0))
    ((if x = 0 then φ₀ 1 else 0) + (sgn : ℂ) * (if x = 1 then φ₀ 0 else 0))
theorem ftdApproxIC_def : ftdApproxIC = fun (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) =>
    coinVec ((if x = 0 then φ₀ 0 else 0) + (sgn : ℂ) * (if x = -1 then φ₀ 1 else 0))
      ((if x = 0 then φ₀ 1 else 0) + (sgn : ℂ) * (if x = 1 then φ₀ 0 else 0)) := by rfl
@[simp] theorem ftdApproxIC_apply (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) (i : Fin 2) :
    ftdApproxIC sgn φ₀ x i =
      if i = 0 then (if x = 0 then φ₀ 0 else 0) + (sgn : ℂ) * (if x = -1 then φ₀ 1 else 0)
      else (if x = 0 then φ₀ 1 else 0) + (sgn : ℂ) * (if x = 1 then φ₀ 0 else 0) := by
  simp [ftdApproxIC_def]

/-- Exact `γ = ±i` CTQW state `Ψ_s^{(±)}(x)` solving Equation (52) with `ftdApproxIC`. -/
def ftdApproxState (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) : CoinState :=
  coinVec (φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
      (sgn : ℂ) * φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x + 1))
    (φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
      (sgn : ℂ) * φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x - 1))
theorem ftdApproxState_def : ftdApproxState = fun (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) =>
    coinVec (φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x + 1))
      (φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x - 1)) := by rfl
@[simp] theorem ftdApproxState_apply (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) (i : Fin 2) :
    ftdApproxState sgn φ₀ s x i =
      if i = 0 then φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x + 1)
      else φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x - 1) := by
  simp [ftdApproxState_def]

theorem ftdApproxState_zero (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) :
    ftdApproxState sgn φ₀ 0 x = ftdApproxIC sgn φ₀ x := by
  ext i; fin_cases i <;> simp only [ftdApproxState_apply, ftdApproxIC_apply, ctqwAmp_zero,
    show x + 1 = 0 ↔ x = -1 by omega, show x - 1 = 0 ↔ x = 1 by omega] <;> split_ifs <;> simp

theorem hasDerivAt_ftdApproxState (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) (i : Fin 2) :
    HasDerivAt (fun τ : ℝ => ftdApproxState sgn φ₀ τ x i) (((sgn : ℂ) / 2) *
      (-ftdApproxState sgn φ₀ s (x - 1) i + ftdApproxState sgn φ₀ s (x + 1) i)) s := by
  have hct (m : ℤ) : HasDerivAt (fun τ : ℝ => ctqwAmp ((sgn : ℂ) * Complex.I) τ m)
      (((sgn : ℂ) / 2) * (-ctqwAmp ((sgn : ℂ) * Complex.I) s (m - 1) +
        ctqwAmp ((sgn : ℂ) * Complex.I) s (m + 1))) s := by
    refine (hasDerivAt_ctqwAmp ((sgn : ℂ) * Complex.I) s m).congr_deriv ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring_nf
    rw [Complex.I_sq]; ring
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · convert ((hct x).const_mul (φ₀ 0)).add ((hct (x + 1)).const_mul ((sgn : ℂ) * φ₀ 1)) using 1
    · ext τ; simp [ftdApproxState_apply]
    · simp only [ftdApproxState_apply, ↓reduceIte, show x - 1 + 1 = x by omega,
        show x + 1 - 1 = x by omega]; ring
  · convert ((hct x).const_mul (φ₀ 1)).add ((hct (x - 1)).const_mul ((sgn : ℂ) * φ₀ 0)) using 1
    · ext τ; simp [ftdApproxState_apply]
    · simp only [ftdApproxState_apply, Fin.reduceEq, ↓reduceIte, show x - 1 + 1 = x by omega,
        show x + 1 - 1 = x by omega]; ring

theorem ftdApproxState_pde (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) (i : Fin 2) :
    -Complex.I * deriv (fun τ : ℝ => ftdApproxState sgn φ₀ τ x i) s =
      ((sgn : ℂ) / 2) * (Complex.I * ftdApproxState sgn φ₀ s (x - 1) i -
        Complex.I * ftdApproxState sgn φ₀ s (x + 1) i) := by
  rw [(hasDerivAt_ftdApproxState sgn φ₀ s x i).deriv]; ring

private lemma coin_integral_apply {f : ℝ → CoinState} (hf : Continuous f) (a b : ℝ) (i : Fin 2) :
    (∫ k in a..b, f k) i = ∫ k in a..b, f k i :=
  (({ toFun := fun v : CoinState => v i, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl,
      cont := continuous_iff_continuousAt.mpr fun v => tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ => norm_nonneg _) (fun w => PiLp.norm_apply_le (w - v) i)
          (tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id) } : CoinState →L[ℝ] ℂ
    ).intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm

private lemma coinState_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CoinState) (i : Fin 2) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]

private lemma continuous_flipMulVec (c : ℂ) (φ₀ : CoinState) :
    Continuous fun k : ℝ =>
      WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) + c • ftdFlipMatrix k).mulVec φ₀.ofLp) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, ftdFlipMatrix_apply, smul_eq_mul]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp only [Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, add_zero, zero_add, one_mul] <;> fun_prop

private lemma continuous_ftdTerm (sgn : ℝ) (t : ℝ) (φ₀ : CoinState) (x : ℤ) :
    Continuous fun k : ℝ =>
      (Complex.exp (-(sgn : ℂ) * Complex.I * (t : ℂ) * (Real.sin k : ℂ)) *
        Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))) • WithLp.toLp 2
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) + (sgn : ℂ) • ftdFlipMatrix k).mulVec φ₀.ofLp) :=
  (by fun_prop : Continuous fun k : ℝ => Complex.exp (-(sgn : ℂ) * Complex.I * (t : ℂ) *
    (Real.sin k : ℂ)) * Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))).smul
    (continuous_flipMulVec _ φ₀)

private lemma ftd_fourier_bessel (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (s : ℝ) (m : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ k in (-Real.pi)..Real.pi,
      Complex.exp (-(sgn : ℂ) * Complex.I * (s : ℂ) * (Real.sin k : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (k : ℂ)) =
      ctqwAmp ((sgn : ℂ) * Complex.I) s m := by
  rw [← ctqwAmp_eq_fourierIntegral ((sgn : ℂ) * Complex.I) s m]
  congr 1; refine intervalIntegral.integral_congr fun k _ => ?_
  rw [ctqwFourier_apply, ← Complex.exp_add, ← Complex.exp_add]
  rcases hsgn with rfl | rfl
  · rw [Complex.ofReal_one, one_mul, Complex.norm_I, Complex.arg_I,
      Real.cos_add_pi_div_two]; congr 1; push_cast; ring
  · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, norm_neg,
      Complex.norm_I, Complex.arg_neg_I, show k + -(Real.pi / 2) = k - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]; congr 1; push_cast; ring

/-- Inverse Fourier integral representation of `ftdApproxState sgn φ₀ s x` for `sgn = ±1`. -/
theorem ftdApproxState_eq_fourierIntegral {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (φ₀ : CoinState) (s : ℝ) (x : ℤ) :
    ftdApproxState sgn φ₀ s x = (2 * Real.pi : ℂ)⁻¹ • ∫ k in (-Real.pi)..Real.pi,
      (Complex.exp (-(sgn : ℂ) * Complex.I * (s : ℂ) * (Real.sin k : ℂ)) *
        Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))) • WithLp.toLp 2
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) + (sgn : ℂ) • ftdFlipMatrix k).mulVec φ₀.ofLp) := by
  let e : ℤ → ℝ → ℂ := fun m k => Complex.exp (-(sgn : ℂ) * Complex.I * (s : ℂ) *
    (Real.sin k : ℂ)) * Complex.exp (-Complex.I * (m : ℂ) * (k : ℂ))
  have hker (m₁ m₂ : ℤ) (c₁ c₂ : ℂ) (g : ℝ → ℂ) (hg : ∀ k, g k = c₁ * e m₁ k + c₂ * e m₂ k) :
      c₁ * ctqwAmp ((sgn : ℂ) * Complex.I) s m₁ + c₂ * ctqwAmp ((sgn : ℂ) * Complex.I) s m₂ =
        (2 * Real.pi : ℂ)⁻¹ * ∫ k in (-Real.pi)..Real.pi, g k := by
    simp_rw [hg]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun k => c₁ * e m₁ k).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun k => c₂ * e m₂ k).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add,
      ← mul_assoc (2 * Real.pi : ℂ)⁻¹, mul_comm (2 * Real.pi : ℂ)⁻¹ c₁,
      ← mul_assoc (2 * Real.pi : ℂ)⁻¹, mul_comm (2 * Real.pi : ℂ)⁻¹ c₂,
      mul_assoc c₁, mul_assoc c₂, ftd_fourier_bessel sgn hsgn s, ftd_fourier_bessel sgn hsgn s]
  have he (d : ℤ) (k : ℝ) : Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
      Complex.exp (Complex.I * (d : ℂ) * (k : ℂ)) =
      Complex.exp (-Complex.I * ((x - d : ℤ) : ℂ) * (k : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  ext i; conv_rhs => rw [PiLp.smul_apply, smul_eq_mul,
    coin_integral_apply (continuous_ftdTerm sgn s φ₀ x)]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [ftdApproxState_apply]; simp only [Fin.isValue, ↓reduceIte]
    refine hker x (x + 1) (φ₀ 0) ((sgn : ℂ) * φ₀ 1) _ fun k => ?_
    have hk : Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ)) =
        Complex.exp (-Complex.I * ((x + 1 : ℤ) : ℂ) * (k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ftdFlipMatrix_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, zero_add, add_zero, one_mul, mul_zero]
    linear_combination ((sgn : ℂ) * Complex.exp (-(sgn : ℂ) * Complex.I * (s : ℂ) *
      (Real.sin k : ℂ)) * φ₀ 1) * hk
  · rw [ftdApproxState_apply]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine hker x (x - 1) (φ₀ 1) ((sgn : ℂ) * φ₀ 0) _ fun k => ?_
    have hk := he 1 k; simp only [Int.cast_one, mul_one] at hk
    simp only [e, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ftdFlipMatrix_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, zero_add, add_zero, one_mul, mul_zero]
    linear_combination ((sgn : ℂ) * Complex.exp (-(sgn : ℂ) * Complex.I * (s : ℂ) *
      (Real.sin k : ℂ)) * φ₀ 0) * hk

private lemma integral_cexp_int_mul (m : ℤ) :
    ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * k) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp [two_mul]
  · rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)),
      Complex.ofReal_neg, show Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (-Real.pi : ℂ)) from
        Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, by ring⟩, sub_self, zero_div]

private lemma continuous_dtqwFourierStep_pow_mulVec (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (n : ℕ) :
    Continuous fun k : ℝ => WithLp.toLp 2 (((dtqwFourierStep C 1 k ^ n :
      Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp) := by
  have heq : (fun k : ℝ => WithLp.toLp 2 (((dtqwFourierStep C 1 k ^ n :
      Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp)) =
      fun k => walkFourier n 1 (dtqwStateHom C φ₀ n) k := by
    ext k i; rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, ← walkFourier_dtqwStateHom]
  rw [heq]; simp only [walkFourier_def]; fun_prop

private lemma dtqwStateHom_eq_fourierIntegral (C : Matrix.unitaryGroup (Fin 2) ℂ)
    (φ₀ : CoinState) (n : ℕ) (x : ℤ) :
    dtqwStateHom C φ₀ n x = (2 * Real.pi : ℂ)⁻¹ • ∫ k in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) • WithLp.toLp 2
        (((dtqwFourierStep C 1 k ^ n : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp) := by
  have hint : Continuous fun k : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) •
      WithLp.toLp 2 (((dtqwFourierStep C 1 k ^ n : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp) :=
    (by fun_prop : Continuous fun k : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))).smul
      (continuous_dtqwFourierStep_pow_mulVec C φ₀ n)
  ext i; conv_rhs => rw [PiLp.smul_apply, smul_eq_mul, coin_integral_apply hint]
  have hsum_int : (∫ k in (-Real.pi)..Real.pi, (Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) •
        WithLp.toLp 2 (((dtqwFourierStep C 1 k ^ n : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp)) i) =
      ∫ k in (-Real.pi)..Real.pi, ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        Complex.exp (Complex.I * ((m - x : ℤ) : ℂ) * (k : ℂ)) * dtqwStateHom C φ₀ n m i :=
    intervalIntegral.integral_congr fun k _ => by
      have hwf := congrArg (fun v : CoinState => v i) (walkFourier_dtqwStateHom C φ₀ n 1 k)
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] at hwf
      rw [PiLp.smul_apply, smul_eq_mul, ← hwf, walkFourier_def, coinState_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hsum_int, intervalIntegral.integral_finsetSum fun m _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _,
    Finset.sum_congr rfl fun m _ => by
      rw [intervalIntegral.integral_mul_const, integral_cexp_int_mul (m - x)]]
  simp only [sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
  by_cases hx : -(n : ℤ) ≤ x ∧ x ≤ n
  · rw [ite_eq_left_iff.mpr fun h => absurd hx h, ← mul_assoc, inv_mul_cancel₀
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hx, mul_zero,
      dtqwStateHom_eq_zero_of_abs_gt C φ₀ n (by rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)]
    simp

private lemma norm_proj_mulVec_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hrlt : r < 1)
    (k : ℝ) (φ₀ : CoinState) :
    ‖WithLp.toLp 2 ((ftdProjPlus r hr₀ hr₁ k).mulVec φ₀.ofLp)‖ ≤ ‖φ₀‖ ∧
    ‖WithLp.toLp 2 ((ftdProjMinus r hr₀ hr₁ k).mulVec φ₀.ofLp)‖ ≤ ‖φ₀‖ := by
  let vP := WithLp.toLp 2 ((ftdProjPlus r hr₀ hr₁ k).mulVec φ₀.ofLp)
  let vM := WithLp.toLp 2 ((ftdProjMinus r hr₀ hr₁ k).mulVec φ₀.ofLp)
  have hsum : vP + vM = φ₀ := by
    ext i; simpa [vP, vM, Matrix.add_mulVec, Matrix.one_mulVec] using congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M.mulVec φ₀.ofLp) i)
      (ftdProjPlus_add_minus hr₀ hr₁ hrlt k)
  have horth : ⟪vP, vM⟫_ℂ = 0 := by
    have hz : star (ftdProjPlus r hr₀ hr₁ k) * ftdProjMinus r hr₀ hr₁ k = 0 := by
      rw [ftdProjPlus_herm, ftdProjPlus_mul_minus]
    have h := fun a b => congrFun (congrFun hz a) b
    simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.zero_apply,
      Fin.sum_univ_two] at h
    simp only [vP, vM, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, map_add, map_mul]
    linear_combination (starRingEnd ℂ (φ₀ 0) * φ₀ 0) * h 0 0 +
      (starRingEnd ℂ (φ₀ 0) * φ₀ 1) * h 0 1 + (starRingEnd ℂ (φ₀ 1) * φ₀ 0) * h 1 0 +
      (starRingEnd ℂ (φ₀ 1) * φ₀ 1) * h 1 1
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero vP vM horth
  simp only [← sq, hsum] at hsq
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖vM‖]),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖vP‖])⟩

private def ftdCombFourier (n : ℕ) (t : ℝ) (φ₀ : CoinState) (k : ℝ) : CoinState :=
  (1 / 2 : ℂ) • (Complex.exp (-Complex.I * (t : ℂ) * (Real.sin k : ℂ)) •
      WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • ftdFlipMatrix k).mulVec φ₀.ofLp) +
    (-1 : ℂ) ^ n • (Complex.exp (Complex.I * (t : ℂ) * (Real.sin k : ℂ)) •
      WithLp.toLp 2 (((1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1 : ℂ) • ftdFlipMatrix k).mulVec φ₀.ofLp)))

private lemma ftd_fourier_step_sub_approx_norm {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hr₂ : r ≤ 1 / 2) (φ₀ : CoinState) (n : ℕ) (k : ℝ) :
    ‖WithLp.toLp 2 (((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k ^ n : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp) -
      ftdCombFourier n ((n : ℝ) * Real.sqrt r) φ₀ k‖ ≤
      (8 * Real.sqrt r + 2 * (n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ := by
  have hrlt : r < 1 := lt_of_le_of_lt hr₂ (by norm_num)
  let t := (n : ℝ) * Real.sqrt r; let Qp := (1 / 2 : ℂ) • (1 + ftdFlipMatrix k)
  let Qm := (1 / 2 : ℂ) • (1 - ftdFlipMatrix k)
  let mp := Complex.exp (-Complex.I * (t : ℂ) * (Real.sin k : ℂ))
  let mm := (-1 : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (Real.sin k : ℂ))
  have hdiff : WithLp.toLp 2 (((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k ^ n :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp) -
        ftdCombFourier n t φ₀ k =
      (ftdEigvalPlus r k ^ n - mp) • WithLp.toLp 2 ((ftdProjPlus r hr₀ hr₁ k).mulVec φ₀.ofLp) +
      mp • WithLp.toLp 2 ((ftdProjPlus r hr₀ hr₁ k - Qp).mulVec φ₀.ofLp) +
      ((ftdEigvalMinus r k ^ n - mm) •
        WithLp.toLp 2 ((ftdProjMinus r hr₀ hr₁ k).mulVec φ₀.ofLp) +
      mm • WithLp.toLp 2 ((ftdProjMinus r hr₀ hr₁ k - Qm).mulVec φ₀.ofLp)) := by
    have hM := dtqwFourierStep_ftdCoin_pow hr₀ hr₁ hrlt k n
    ext i; have hMi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M.mulVec φ₀.ofLp) i) hM
    simp only [ftdCombFourier, Qp, Qm, mp, mm, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hMi, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec]; ring
  obtain ⟨hvP, hvM⟩ := norm_proj_mulVec_le hr₀ hr₁ hrlt k φ₀
  obtain ⟨hlp, hlm⟩ := norm_ftdEigval_pow_sub_le hr₀ hr₂ k n
  have hmp : ‖mp‖ = 1 := by
    dsimp [mp]; rw [show -Complex.I * (t : ℂ) * (Real.sin k : ℂ) =
      ((-t * Real.sin k : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hmm : ‖mm‖ = 1 := by
    dsimp [mm]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, show Complex.I *
      (t : ℂ) * (Real.sin k : ℂ) = ((t * Real.sin k : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hbd (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ‖A‖ ≤ 2 * Real.sqrt r) :
      ‖WithLp.toLp 2 (A.mulVec φ₀.ofLp)‖ ≤ 4 * Real.sqrt r * ‖φ₀‖ :=
    (norm_toLp_mulVec_le A φ₀).trans (by nlinarith [norm_nonneg φ₀])
  rw [hdiff]
  calc ‖_‖ ≤ ‖(ftdEigvalPlus r k ^ n - mp) • _‖ + ‖mp • _‖ +
        (‖(ftdEigvalMinus r k ^ n - mm) • _‖ + ‖mm • _‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ((n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ + 1 * (4 * Real.sqrt r * ‖φ₀‖) +
        (((n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ + 1 * (4 * Real.sqrt r * ‖φ₀‖)) := by
        simp only [norm_smul, hmp, hmm]
        exact add_le_add (add_le_add (mul_le_mul (by simpa [mp, t, mul_assoc] using hlp) hvP
              (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left (hbd _ (norm_ftdProjPlus_sub_approx hr₀ hr₁ hr₂ k))
              zero_le_one))
          (add_le_add (mul_le_mul (by simpa [mm, t, mul_assoc] using hlm) hvM
              (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left (hbd _ (norm_ftdProjMinus_sub_approx hr₀ hr₁ hr₂ k))
              zero_le_one))
    _ = (8 * Real.sqrt r + 2 * (n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ := by ring

/-- Non-asymptotic uniform error bound for Lemma 5.2 when `0 ≤ r ≤ 1/2`. -/
theorem norm_dtqwStateHom_ftdCoin_sub_approx_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hr₂ : r ≤ 1 / 2) (φ₀ : CoinState) (n : ℕ) (x : ℤ) :
    let t := (n : ℝ) * Real.sqrt r
    ‖dtqwStateHom (ftdCoin r hr₀ hr₁) φ₀ n x -
        (1 / 2 : ℂ) • (ftdApproxState 1 φ₀ t x + (-1 : ℂ) ^ n • ftdApproxState (-1) φ₀ t x)‖ ≤
      (8 * Real.sqrt r + 2 * (n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ := by
  intro t
  have hcexp_cont : Continuous fun k : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) := by
    fun_prop
  have hV_cont : Continuous (ftdCombFourier n t φ₀) :=
    (((by fun_prop : Continuous fun k : ℝ => Complex.exp (-Complex.I * (t : ℂ) *
      (Real.sin k : ℂ))).smul (continuous_flipMulVec 1 φ₀)).add (((by fun_prop : Continuous fun k :
      ℝ => Complex.exp (Complex.I * (t : ℂ) * (Real.sin k : ℂ))).smul
      (continuous_flipMulVec (-1) φ₀)).const_smul ((-1 : ℂ) ^ n))).const_smul (1 / 2 : ℂ)
  let F (sgn : ℝ) (k : ℝ) : CoinState :=
    (Complex.exp (-(sgn : ℂ) * Complex.I * (t : ℂ) * (Real.sin k : ℂ)) *
      Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ))) • WithLp.toLp 2
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) + (sgn : ℂ) • ftdFlipMatrix k).mulVec φ₀.ofLp)
  have h1 : IntervalIntegrable (F 1) volume (-Real.pi) Real.pi :=
    (continuous_ftdTerm 1 t φ₀ x).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun k => (-1 : ℂ) ^ n • F (-1) k) volume (-Real.pi) Real.pi :=
    ((continuous_ftdTerm (-1) t φ₀ x).const_smul ((-1 : ℂ) ^ n)).intervalIntegrable _ _
  have happrox_eq : (1 / 2 : ℂ) •
      (ftdApproxState 1 φ₀ t x + (-1 : ℂ) ^ n • ftdApproxState (-1) φ₀ t x) =
      (2 * Real.pi : ℂ)⁻¹ • ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) • ftdCombFourier n t φ₀ k := by
    rw [ftdApproxState_eq_fourierIntegral (Or.inl rfl) φ₀ t x,
      ftdApproxState_eq_fourierIntegral (Or.inr rfl) φ₀ t x,
      smul_comm ((-1 : ℂ) ^ n) (2 * Real.pi : ℂ)⁻¹, ← smul_add,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_add h1 h2,
      smul_smul, mul_comm (1 / 2 : ℂ), ← smul_smul, ← intervalIntegral.integral_smul]
    congr 1; refine intervalIntegral.integral_congr fun k _ => ?_
    ext i; fin_cases i <;> simp [F, ftdCombFourier] <;> ring
  let f : ℝ → CoinState := fun k => Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) •
    WithLp.toLp 2 (((dtqwFourierStep (ftdCoin r hr₀ hr₁) 1 k ^ n :
      Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).mulVec φ₀.ofLp)
  let g : ℝ → CoinState := fun k =>
    Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ)) • ftdCombFourier n t φ₀ k
  have hpt : ∀ k ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖f k - g k‖ ≤ (8 * Real.sqrt r + 2 * (n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ := fun k _ => by
    dsimp [f, g]; rw [← smul_sub, norm_smul, show -Complex.I * (x : ℂ) * (k : ℂ) =
        ((-(x * k) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact ftd_fourier_step_sub_approx_norm hr₀ hr₁ hr₂ φ₀ n k
  rw [dtqwStateHom_eq_fourierIntegral (ftdCoin r hr₀ hr₁) φ₀ n x, happrox_eq, ← smul_sub]
  change ‖(2 * Real.pi : ℂ)⁻¹ • ((∫ k in (-Real.pi)..Real.pi, f k) -
      ∫ k in (-Real.pi)..Real.pi, g k)‖ ≤ _
  rw [← intervalIntegral.integral_sub (f := f) (g := g)
      ((hcexp_cont.smul (continuous_dtqwFourierStep_pow_mulVec _ φ₀ n)).intervalIntegrable _ _)
      ((hcexp_cont.smul hV_cont).intervalIntegrable _ _),
    norm_smul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [sub_neg_eq_add,
    abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi + Real.pi)] at hle
  calc (2 * Real.pi)⁻¹ * ‖∫ k in (-Real.pi)..Real.pi, f k - g k‖
      ≤ (2 * Real.pi)⁻¹ * ((8 * Real.sqrt r + 2 * (n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ *
          (Real.pi + Real.pi)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (8 * Real.sqrt r + 2 * (n : ℝ) * r * Real.sqrt r) * ‖φ₀‖ := by
        field_simp [Real.pi_ne_zero]; ring

/-- Uniform-in-`x` version of Lemma 5.2. -/
theorem ftd_dtoC_state_uniform {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    (hr_lim : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0)) (φ₀ : CoinState) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : ℤ,
      ‖dtqwStateHom (ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ n x -
        (1 / 2 : ℂ) • (ftdApproxState 1 φ₀ ((n : ℝ) * Real.sqrt (r n)) x +
          (-1 : ℂ) ^ n • ftdApproxState (-1) φ₀ ((n : ℝ) * Real.sqrt (r n)) x)‖ < ε := by
  intro ε hε
  have hr_zero : Tendsto r atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hr_lim (Eventually.of_forall hr₀) (eventually_atTop.mpr ⟨1, fun n hn => by
      simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (1 : ℝ) ≤ n) (hr₀ n)⟩)
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (r n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hr_zero; rwa [Real.sqrt_zero] at h
  have herr : Tendsto (fun n : ℕ =>
      (8 * Real.sqrt (r n) + 2 * (n : ℝ) * r n * Real.sqrt (r n)) * ‖φ₀‖) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul, mul_assoc] using
      ((hsqrt.const_mul 8).add ((hr_lim.const_mul 2).mul hsqrt)).mul_const ‖φ₀‖
  filter_upwards [hr_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    herr (Iio_mem_nhds hε)] with n hn hbound x
  exact (norm_dtqwStateHom_ftdCoin_sub_approx_le (hr₀ n) (hr₁ n) hn φ₀ n x).trans_lt hbound

/-- **Lemma 5.2 (`shikano3.tex:658-673`)**: convergence of `Ψ_n^{(F)}(x)` to
`(1/2)(Ψ_t^{(+)}(x) + (-1)^n Ψ_t^{(-)}(x))` with `t = n √r(n)` when `n r(n) → 0`. -/
theorem ftd_dtoC_state_asymp {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    (hr_lim : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0)) (φ₀ : CoinState) (x : ℤ) :
    Tendsto (fun n : ℕ =>
      ‖dtqwStateHom (ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ n x -
        (1 / 2 : ℂ) • (ftdApproxState 1 φ₀ ((n : ℝ) * Real.sqrt (r n)) x +
          (-1 : ℂ) ^ n • ftdApproxState (-1) φ₀ ((n : ℝ) * Real.sqrt (r n)) x)‖)
      atTop (𝓝 0) :=
  Metric.tendsto_atTop.mpr fun ε hε => eventually_atTop.mp <| by
    filter_upwards [ftd_dtoC_state_uniform hr₀ hr₁ hr_lim φ₀ ε hε] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hn x

/-! ### Counterexample for Printed Equation (53) Initial Conditions -/

/-- Printed initial condition Equation (53) (`shikano3.tex:669-670`). -/
def ftdPrintedIC (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) : CoinState :=
  coinVec ((if x = 0 then φ₀ 0 else 0) + (sgn : ℂ) * (if x = 1 then φ₀ 1 else 0))
    ((if x = 0 then φ₀ 1 else 0) + (sgn : ℂ) * (if x = -1 then φ₀ 0 else 0))
theorem ftdPrintedIC_def : ftdPrintedIC = fun (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) =>
    coinVec ((if x = 0 then φ₀ 0 else 0) + (sgn : ℂ) * (if x = 1 then φ₀ 1 else 0))
      ((if x = 0 then φ₀ 1 else 0) + (sgn : ℂ) * (if x = -1 then φ₀ 0 else 0)) := by rfl
@[simp] theorem ftdPrintedIC_apply (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) (i : Fin 2) :
    ftdPrintedIC sgn φ₀ x i =
      if i = 0 then (if x = 0 then φ₀ 0 else 0) + (sgn : ℂ) * (if x = 1 then φ₀ 1 else 0)
      else (if x = 0 then φ₀ 1 else 0) + (sgn : ℂ) * (if x = -1 then φ₀ 0 else 0) := by
  simp [ftdPrintedIC_def]

/-- Exact `γ = ±i` CTQW state solving Equation (52) with printed initial condition Equation (53). -/
def ftdPrintedState (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) : CoinState :=
  coinVec (φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
      (sgn : ℂ) * φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x - 1))
    (φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
      (sgn : ℂ) * φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x + 1))
theorem ftdPrintedState_def : ftdPrintedState = fun (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) =>
    coinVec (φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x - 1))
      (φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x + 1)) := by rfl
@[simp] theorem ftdPrintedState_apply (sgn : ℝ) (φ₀ : CoinState) (s : ℝ) (x : ℤ) (i : Fin 2) :
    ftdPrintedState sgn φ₀ s x i =
      if i = 0 then φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x - 1)
      else φ₀ 1 * ctqwAmp ((sgn : ℂ) * Complex.I) s x +
        (sgn : ℂ) * φ₀ 0 * ctqwAmp ((sgn : ℂ) * Complex.I) s (x + 1) := by
  simp [ftdPrintedState_def]

@[simp] theorem ftdPrintedState_zero (sgn : ℝ) (φ₀ : CoinState) (x : ℤ) :
    ftdPrintedState sgn φ₀ 0 x = ftdPrintedIC sgn φ₀ x := by
  ext i; fin_cases i <;>
    simp only [ftdPrintedState_apply, ftdPrintedIC_apply, ctqwAmp_zero,
      show x - 1 = 0 ↔ x = 1 by omega, show x + 1 = 0 ↔ x = -1 by omega] <;> split_ifs <;> simp

private lemma tendsto_coinVec_ctqwAmp {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (γ : ℂ)
    (a b c d : ℂ) (m₁ m₂ m₃ m₄ : ℤ) :
    Tendsto (fun k => coinVec (a * ctqwAmp γ (t k) m₁ + b * ctqwAmp γ (t k) m₂)
        (c * ctqwAmp γ (t k) m₃ + d * ctqwAmp γ (t k) m₄)) atTop
      (𝓝 (coinVec (a * ctqwAmp γ 0 m₁ + b * ctqwAmp γ 0 m₂)
        (c * ctqwAmp γ 0 m₃ + d * ctqwAmp γ 0 m₄))) := by
  have h (m : ℤ) : Tendsto (fun k => ctqwAmp γ (t k) m) atTop (𝓝 (ctqwAmp γ 0 m)) := by
    simp_rw [ctqwAmp_def]
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_besselJ_natCast m.natAbs).comp
        (continuous_const.mul continuous_id)))).tendsto 0).comp ht
  simp_rw [coinVec_eq_add_smul]
  exact (((((h m₁).const_mul a).add ((h m₂).const_mul b)).smul tendsto_const_nhds).add
    ((((h m₃).const_mul c).add ((h m₄).const_mul d)).smul tendsto_const_nhds))

/-- **Counterexample for printed Equation (53) (`shikano3.tex:669-670`)**. -/
theorem ftd_dtoC_printed_ic_counterexample :
    let printed := fun n s x => (1 / 2 : ℂ) •
      (ftdPrintedState 1 ketL s x + (-1 : ℂ) ^ n • ftdPrintedState (-1) ketL s x)
    (dtqwStateHom (ftdCoin 0 le_rfl zero_le_one) ketL 1 1 = ketR ∧
      dtqwStateHom (ftdCoin 0 le_rfl zero_le_one) ketL 1 (-1) = 0 ∧
      printed 1 0 1 = 0 ∧ printed 1 0 (-1) = ketR ∧
      ‖dtqwStateHom (ftdCoin 0 le_rfl zero_le_one) ketL 1 1 - printed 1 0 1‖ = 1 ∧
      ‖dtqwStateHom (ftdCoin 0 le_rfl zero_le_one) ketL 1 (-1) - printed 1 0 (-1)‖ = 1) ∧
    (let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 4
     ∀ (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1),
      (∀ n, 0 < r n) ∧ Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ => ‖dtqwStateHom (ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _))
          ketL (2 * m + 1) 1 -
        printed (2 * m + 1) (((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (r (2 * m + 1))) 1‖)
        atTop (𝓝 1) ∧
      Tendsto (fun m : ℕ => ‖dtqwStateHom (ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _))
          ketL (2 * m + 1) (-1) -
        printed (2 * m + 1) (((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (r (2 * m + 1))) (-1)‖)
        atTop (𝓝 1)) := by
  intro printed
  have hwalk1 : dtqwStateHom (ftdCoin 0 le_rfl zero_le_one) ketL 1 = ketState 1 ketR := by
    have hc : Matrix.UnitaryGroup.toLinearIsometryEquiv (ftdCoin 0 le_rfl zero_le_one) ketL =
        ketR := by ext i; fin_cases i <;> simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, ftdCoin_apply]
    rw [dtqwStateHom_succ, dtqwStateHom_zero, dtqwStepHom_apply, coinOp_ketState, hc,
      shiftOp_ketState_ketR]; rfl
  have hp1 : printed 1 0 1 = 0 := by ext i; fin_cases i <;> simp [printed]
  have hpn1 : printed 1 0 (-1) = ketR := by
    ext i; fin_cases i; · simp [printed]
    · simp [printed]; norm_num
  refine ⟨⟨by rw [hwalk1, ketState_apply_self], by rw [hwalk1, ketState_apply_ne (by decide)],
    hp1, hpn1, by rw [hwalk1, ketState_apply_self, hp1, sub_zero, norm_ketR],
    by rw [hwalk1, ketState_apply_ne (by decide), hpn1, zero_sub, norm_neg, norm_ketR]⟩, ?_⟩
  intro r hr₀ hr₁
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq_r (n : ℕ) : Real.sqrt (r n) = 1 / ((n : ℝ) + 1) ^ 2 := by
    dsimp [r]; rw [one_div, Real.sqrt_inv, show ((n : ℝ) + 1) ^ 4 = (((n : ℝ) + 1) ^ 2) ^ 2 by
      ring, Real.sqrt_sq (by positivity), one_div]
  have hnat_mul : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (hr₀ n)) (fun n => by
      calc (n : ℝ) * r n ≤ ((n : ℝ) + 1) * r n := by gcongr; linarith
        _ = ((n : ℝ) + 1)⁻¹ ^ 3 := by dsimp [r]; rw [one_div, inv_pow]; field_simp)
      (by simpa using hinv.pow 3)
  have ht_lim : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _)) (fun n => by
      have hn : (n : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [hsq_r, mul_one_div]; refine hn.trans_eq (by field_simp)) hinv
  have hodd_tend : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
  let t (m : ℕ) : ℝ := ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt (r (2 * m + 1))
  have ht_odd : Tendsto t atTop (𝓝 0) := ht_lim.comp hodd_tend
  have hodd_pow (m : ℕ) : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  have happrox_lim (x : ℤ) : Tendsto (fun m : ℕ => (1 / 2 : ℂ) •
      (ftdApproxState 1 ketL (t m) x + (-1 : ℂ) ^ (2 * m + 1) • ftdApproxState (-1) ketL (t m) x))
      atTop (𝓝 ((1 / 2 : ℂ) • (ftdApproxIC 1 ketL x - ftdApproxIC (-1) ketL x))) := by
    have hl (s : ℝ) : Tendsto (fun m => ftdApproxState s ketL (t m) x) atTop
        (𝓝 (ftdApproxIC s ketL x)) := by
      rw [← ftdApproxState_zero]; simp_rw [ftdApproxState_def]
      exact tendsto_coinVec_ctqwAmp ht_odd _ _ _ _ _ _ _ _ _
    exact (((hl 1).sub (hl (-1))).const_smul (1 / 2 : ℂ)).congr fun m => by
      simp only [hodd_pow, neg_one_smul, sub_eq_add_neg]
  have hprinted_lim (x : ℤ) : Tendsto (fun m : ℕ => printed (2 * m + 1) (t m) x)
      atTop (𝓝 ((1 / 2 : ℂ) • (ftdPrintedIC 1 ketL x - ftdPrintedIC (-1) ketL x))) := by
    have hl (s : ℝ) : Tendsto (fun m => ftdPrintedState s ketL (t m) x) atTop
        (𝓝 (ftdPrintedIC s ketL x)) := by
      rw [← ftdPrintedState_zero]; simp_rw [ftdPrintedState_def]
      exact tendsto_coinVec_ctqwAmp ht_odd _ _ _ _ _ _ _ _ _
    exact (((hl 1).sub (hl (-1))).const_smul (1 / 2 : ℂ)).congr fun m => by
      simp only [printed, hodd_pow, neg_one_smul, sub_eq_add_neg]
  have hwalk_lim (x : ℤ) (v : CoinState)
      (hv : (1 / 2 : ℂ) • (ftdApproxIC 1 ketL x - ftdApproxIC (-1) ketL x) = v) :
      Tendsto (fun m : ℕ =>
        dtqwStateHom (ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) ketL (2 * m + 1) x)
        atTop (𝓝 v) := by
    have hsum := (tendsto_zero_iff_norm_tendsto_zero.mpr
      ((ftd_dtoC_state_asymp hr₀ hr₁ hnat_mul ketL x).comp hodd_tend)).add (happrox_lim x)
    rw [zero_add] at hsum; rw [← hv]; exact hsum.congr fun m => by dsimp [t]; rw [sub_add_cancel]
  have hva1 : (1 / 2 : ℂ) • (ftdApproxIC 1 ketL 1 - ftdApproxIC (-1) ketL 1) = ketR := by
    ext i; fin_cases i; · simp
    · simp; norm_num
  have hvp_n1 : (1 / 2 : ℂ) • (ftdPrintedIC 1 ketL (-1) - ftdPrintedIC (-1) ketL (-1)) = ketR := by
    ext i; fin_cases i; · simp
    · simp; norm_num
  refine ⟨fun n => by dsimp [r]; positivity, hnat_mul, ?_, ?_⟩
  · have hlim := ((hwalk_lim 1 ketR hva1).sub (hprinted_lim 1)).norm
    rwa [show (1 / 2 : ℂ) • (ftdPrintedIC 1 ketL 1 - ftdPrintedIC (-1) ketL 1) = 0 from by
      ext i; fin_cases i <;> simp, sub_zero, norm_ketR] at hlim
  · have hlim := ((hwalk_lim (-1) 0 (by ext i; fin_cases i <;> simp)).sub
      (hprinted_lim (-1))).norm
    rwa [hvp_n1, zero_sub, norm_neg, norm_ketR] at hlim

/-! ### Theorem 5.3: Asymptotic Bessel Position Distribution -/

/-- Bessel kernel `\mathcal{J}(x; t)` (Theorem 5.3, Equation (61), `shikano3.tex:725-726`). -/
def kamakuraKernel (qL qR : ℂ) (x : ℤ) (t : ℝ) : ℝ :=
  Real.besselJ x t ^ 2 - (star qR * qL + qR * star qL).re *
    (Real.besselJ (x - 1 : ℤ) t + Real.besselJ (x + 1 : ℤ) t) * Real.besselJ x t +
    ‖qL‖ ^ 2 * Real.besselJ (x - 1 : ℤ) t ^ 2 + ‖qR‖ ^ 2 * Real.besselJ (x + 1 : ℤ) t ^ 2
theorem kamakuraKernel_def : kamakuraKernel = fun (qL qR : ℂ) (x : ℤ) (t : ℝ) =>
    Real.besselJ x t ^ 2 - (star qR * qL + qR * star qL).re *
      (Real.besselJ (x - 1 : ℤ) t + Real.besselJ (x + 1 : ℤ) t) * Real.besselJ x t +
      ‖qL‖ ^ 2 * Real.besselJ (x - 1 : ℤ) t ^ 2 +
      ‖qR‖ ^ 2 * Real.besselJ (x + 1 : ℤ) t ^ 2 := by rfl
@[simp] theorem kamakuraKernel_apply (qL qR : ℂ) (x : ℤ) (t : ℝ) :
    kamakuraKernel qL qR x t = Real.besselJ x t ^ 2 - (star qR * qL + qR * star qL).re *
      (Real.besselJ (x - 1 : ℤ) t + Real.besselJ (x + 1 : ℤ) t) * Real.besselJ x t +
      ‖qL‖ ^ 2 * Real.besselJ (x - 1 : ℤ) t ^ 2 +
      ‖qR‖ ^ 2 * Real.besselJ (x + 1 : ℤ) t ^ 2 := by rfl

theorem kamakuraKernel_eq_of_ne_zero (qL qR : ℂ) (x : ℤ) {t : ℝ} (ht : t ≠ 0) :
    kamakuraKernel qL qR x t =
      (1 - (star qR * qL + qR * star qL).re * (2 * (x : ℝ) / t)) * Real.besselJ x t ^ 2 +
        ‖qL‖ ^ 2 * Real.besselJ (x - 1 : ℤ) t ^ 2 +
        ‖qR‖ ^ 2 * Real.besselJ (x + 1 : ℤ) t ^ 2 := by
  have hsum : Real.besselJ ((x - 1 : ℤ) : ℝ) t + Real.besselJ ((x + 1 : ℤ) : ℝ) t =
      (2 * (x : ℝ) / t) * Real.besselJ x t := by
    push_cast; field_simp [ht]; linarith [Real.two_mul_self_mul_besselJ (x : ℝ) t]
  rw [kamakuraKernel_apply, hsum]; ring

theorem kamakuraKernel_zero (qL qR : ℂ) (x : ℤ) :
    kamakuraKernel qL qR x 0 =
      if x = 0 then 1 else if x = 1 then ‖qL‖ ^ 2 else if x = -1 then ‖qR‖ ^ 2 else 0 := by
  have hz (m : ℤ) : Real.besselJ (m : ℝ) 0 = if m = 0 then 1 else 0 := by
    rw [Real.besselJ_zero]; by_cases hm : m = 0 <;> simp [hm]
  rw [kamakuraKernel_apply, hz x, hz (x - 1), hz (x + 1)]
  rcases eq_or_ne x 0 with rfl | hx0; · simp
  rcases eq_or_ne x 1 with rfl | hx1; · simp
  rcases eq_or_ne x (-1) with rfl | hxm1; · simp
  simp [hx0, hx1, hxm1, show x - 1 ≠ 0 by omega, show x + 1 ≠ 0 by omega]

private lemma ctqwAmp_sgn_I {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (t : ℝ) (m : ℤ) :
    ctqwAmp ((sgn : ℂ) * Complex.I) t m =
      (if sgn = 1 then (-1 : ℂ) ^ m else 1) * (Real.besselJ (m : ℝ) t : ℂ) := by
  rw [← ftd_fourier_bessel sgn hsgn t m]
  rcases hsgn with rfl | rfl
  · simp only [Complex.ofReal_one, neg_one_mul, ↓reduceIte]
    rw [show (∫ k in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (t : ℂ) * (Real.sin k : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * k)) = ∫ k in (-Real.pi)..Real.pi, Complex.exp
        (Complex.I * (((-t : ℝ) : ℂ) * (Real.sin k : ℂ) - (m : ℂ) * k)) from
        intervalIntegral.integral_congr fun k _ => by
          rw [← Complex.exp_add]; congr 1; push_cast; ring,
      ← Complex.besselJ_int_eq_integral m ((-t : ℝ) : ℂ), ← Real.ofReal_besselJ_intCast m (-t),
      Real.besselJ_int_neg m t]; push_cast; rfl
  · simp only [Complex.ofReal_neg, Complex.ofReal_one, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte,
      neg_neg, one_mul]
    rw [show (∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (t : ℂ) * (Real.sin k : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * k)) = ∫ k in (-Real.pi)..Real.pi, Complex.exp
        (Complex.I * ((t : ℂ) * (Real.sin k : ℂ) - (m : ℂ) * k)) from
        intervalIntegral.integral_congr fun k _ => by rw [← Complex.exp_add]; congr 1; ring,
      ← Complex.besselJ_int_eq_integral m (t : ℂ), ← Real.ofReal_besselJ_intCast m t]

private lemma norm_sq_approx_parity_factor (n : ℕ) (x : ℤ) :
    ‖((-1 : ℂ) ^ x + (-1 : ℂ) ^ n) / 2‖ ^ 2 = (1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2 := by
  have hpow : (-1 : ℂ) ^ x = (-1 : ℂ) ^ n * (-1 : ℂ) ^ ((n : ℤ) + x) := by
    rw [← zpow_natCast (-1 : ℂ) n, ← zpow_add₀ (by norm_num),
      show (n : ℤ) + ((n : ℤ) + x) = 2 * (n : ℤ) + x by ring, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  rw [hpow, show ((-1 : ℂ) ^ n * (-1 : ℂ) ^ ((n : ℤ) + x) + (-1 : ℂ) ^ n) / 2 =
      (-1 : ℂ) ^ n * ((1 + (-1 : ℂ) ^ ((n : ℤ) + x)) / 2) by ring, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  rcases Int.even_or_odd ((n : ℤ) + x) with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp [hk, ← two_mul, zpow_mul]
  · simp [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_mul]

private lemma norm_sq_sub_ofReal (z w : ℂ) (a b : ℝ) :
    ‖z * (a : ℂ) - w * (b : ℂ)‖ ^ 2 =
      ‖z‖ ^ 2 * a ^ 2 + ‖w‖ ^ 2 * b ^ 2 - 2 * (z * (starRingEnd ℂ) w).re * (a * b) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, map_mul, Complex.conj_ofReal, show z * (a : ℂ) * ((starRingEnd ℂ) w *
      (b : ℂ)) = (z * (starRingEnd ℂ) w) * ((a * b : ℝ) : ℂ) by push_cast; ring, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring

private lemma norm_sq_ftdApproxState_comb {φ₀ : CoinState} (hφ : ‖φ₀‖ = 1) (n : ℕ) (x : ℤ)
    (t : ℝ) :
    ‖(1 / 2 : ℂ) • (ftdApproxState 1 φ₀ t x + (-1 : ℂ) ^ n • ftdApproxState (-1) φ₀ t x)‖ ^ 2 =
      ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) * kamakuraKernel (φ₀ 0) (φ₀ 1) x t := by
  let S := (1 / 2 : ℂ) • (ftdApproxState 1 φ₀ t x + (-1 : ℂ) ^ n • ftdApproxState (-1) φ₀ t x)
  let p : ℂ := ((-1 : ℂ) ^ x + (-1 : ℂ) ^ n) / 2
  have hp1 : (-1 : ℂ) ^ (x + 1) = -(-1 : ℂ) ^ x := by rw [zpow_add₀ (by norm_num)]; norm_num
  have hm1 : (-1 : ℂ) ^ (x - 1) = -(-1 : ℂ) ^ x := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]; norm_num
  have hI := ctqwAmp_sgn_I (Or.inl rfl) t; have hnI := ctqwAmp_sgn_I (Or.inr rfl) t
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
    show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hI hnI
  have hS0 : S 0 =
      p * (φ₀ 0 * (Real.besselJ x t : ℂ) - φ₀ 1 * (Real.besselJ (x + 1 : ℤ) t : ℂ)) := by
    simp only [S, p, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ftdApproxState_apply,
      ↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, hI, hnI, hp1]
    push_cast; ring
  have hS1 : S 1 =
      p * (φ₀ 1 * (Real.besselJ x t : ℂ) - φ₀ 0 * (Real.besselJ (x - 1 : ℤ) t : ℂ)) := by
    simp only [S, p, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ftdApproxState_apply,
      Fin.reduceEq, ↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, hI, hnI,
      hm1]
    push_cast; ring
  have hq : ‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  have hswap : (φ₀ 1 * (starRingEnd ℂ) (φ₀ 0)).re = (φ₀ 0 * (starRingEnd ℂ) (φ₀ 1)).re := by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  have hre : (star (φ₀ 1) * φ₀ 0 + φ₀ 1 * star (φ₀ 0)).re =
      2 * (φ₀ 0 * (starRingEnd ℂ) (φ₀ 1)).re := by
    rw [Complex.add_re, RCLike.star_def, mul_comm ((starRingEnd ℂ) (φ₀ 1)), hswap, two_mul]
  change ‖S‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hS0, hS1, norm_mul, norm_mul, mul_pow, mul_pow,
    ← mul_add, norm_sq_sub_ofReal, norm_sq_sub_ofReal, hswap, norm_sq_approx_parity_factor]
  congr 1; rw [kamakuraKernel_apply, hre]; linear_combination Real.besselJ x t ^ 2 * hq

/-- **Theorem 5.3 (Equation (60), `shikano3.tex:716-732`)**: for `t_n = n √r(n)` with `n r(n) → 0`,
`Pr(X_n^{(F)} = x) - ((1 + (-1)^{n + x}) / 2) * \mathcal{J}(x; t_n) → 0`. -/
theorem ftd_kamakura_asymp {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    (hr_lim : Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0)) (φ₀ : CoinState)
    (hφ : ‖φ₀‖ = 1) (x : ℤ) :
    Tendsto (fun n : ℕ =>
      (dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).real {(x : ℝ)} -
        ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) *
          kamakuraKernel (φ₀ 0) (φ₀ 1) x ((n : ℝ) * Real.sqrt (r n)))
      atTop (𝓝 0) := by
  let ψ (n : ℕ) := dtqwStateHom (ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ n x
  let S (n : ℕ) := (1 / 2 : ℂ) • (ftdApproxState 1 φ₀ ((n : ℝ) * Real.sqrt (r n)) x +
    (-1 : ℂ) ^ n • ftdApproxState (-1) φ₀ ((n : ℝ) * Real.sqrt (r n)) x)
  simp_rw [show ∀ n, (dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).real
      {(x : ℝ)} - ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) * kamakuraKernel (φ₀ 0) (φ₀ 1) x
      ((n : ℝ) * Real.sqrt (r n)) = ‖ψ n‖ ^ 2 - ‖S n‖ ^ 2 from fun n => by
      rw [dtqwRealMeasure_singleton_int, ← dtqwStateHom_def, norm_sq_ftdApproxState_comb hφ n x _]]
  have hψ_le (n : ℕ) : ‖ψ n‖ ≤ 1 := (lp.norm_apply_le_norm (by norm_num) _ x).trans_eq
    (by rw [norm_dtqwStateHom, hφ])
  have hbound (n : ℕ) : ‖‖ψ n‖ ^ 2 - ‖S n‖ ^ 2‖ ≤ ‖ψ n - S n‖ * (2 + ‖ψ n - S n‖) := by
    have hS_le : ‖S n‖ ≤ 1 + ‖ψ n - S n‖ := by
      have htri : ‖S n‖ ≤ ‖ψ n‖ + ‖ψ n - S n‖ := by
        calc ‖S n‖ = ‖ψ n - (ψ n - S n)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖ψ n‖ + ‖ψ n - S n‖ := norm_sub_le _ _
      linarith [hψ_le n]
    rw [Real.norm_eq_abs, show ‖ψ n‖ ^ 2 - ‖S n‖ ^ 2 = (‖ψ n‖ - ‖S n‖) * (‖ψ n‖ + ‖S n‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (abs_norm_sub_norm_le (ψ n) (S n)) (by linarith [hψ_le n, hS_le])
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hlim : Tendsto (fun n : ℕ => ‖ψ n - S n‖ * (2 + ‖ψ n - S n‖)) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using (ftd_dtoC_state_asymp hr₀ hr₁ hr_lim φ₀ x).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add (ftd_dtoC_state_asymp hr₀ hr₁ hr_lim φ₀ x))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound hlim)

end Papers.arxiv_1307_3384
