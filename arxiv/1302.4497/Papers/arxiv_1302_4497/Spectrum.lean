module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Jimenez, Nelson Vanegas,
   "Calculation of the determinant in the Wheeler-De Witt equation", arXiv:1302.4497,
   https://arxiv.org/abs/1302.4497. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Torus Spectrum, Heat Kernel, and Spectral Zeta Function

Section 1 of Jimenez and Vanegas, *Calculation of the determinant in the Wheeler-De Witt equation*:
torus spectrum, metric matrices, coercivity, summability, Mellin transform, and `SL(2, ℤ)`
invariance under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1302_4497

open Complex Matrix MeasureTheory
open scoped MatrixGroups UpperHalfPlane

/-! ### Eigenvalues, quadratic form, and metric matrices -/

/-- Eigenvalue `l_{mn} = (4 π² / τ₂) |n - m τ|² + V₀` of the torus scalar operator. -/
noncomputable def torusEigenvalue (τ : ℍ) (V₀ : ℝ) (m n : ℤ) : ℝ :=
  4 * Real.pi ^ 2 / τ.im * ‖(n : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 + V₀

theorem torusEigenvalue_def (τ : ℍ) (V₀ : ℝ) (m n : ℤ) :
    torusEigenvalue τ V₀ m n =
      4 * Real.pi ^ 2 / τ.im * ‖(n : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 + V₀ := by
  rw [torusEigenvalue]

theorem torusEigenvalue_pos {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) (m n : ℤ) :
    0 < torusEigenvalue τ V₀ m n := by
  rw [torusEigenvalue_def]; have him : 0 < τ.im := τ.im_pos; positivity

theorem le_torusEigenvalue (τ : ℍ) (V₀ : ℝ) (m n : ℤ) :
    V₀ ≤ torusEigenvalue τ V₀ m n := by
  rw [torusEigenvalue_def]
  have him : 0 < τ.im := τ.im_pos
  have hnonneg : 0 ≤ 4 * Real.pi ^ 2 / τ.im * ‖(n : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 := by positivity
  linarith

/-- Quadratic form `A_{mn} = (n - m τ₁)² + m² τ₂² = |n - m τ|²`. -/
noncomputable def quadFormA (τ : ℍ) (m n : ℤ) : ℝ :=
  ((n : ℝ) - (m : ℝ) * τ.re) ^ 2 + (m : ℝ) ^ 2 * τ.im ^ 2

theorem quadFormA_def (τ : ℍ) (m n : ℤ) :
    quadFormA τ m n = ((n : ℝ) - (m : ℝ) * τ.re) ^ 2 + (m : ℝ) ^ 2 * τ.im ^ 2 := by
  rw [quadFormA]

theorem quadFormA_nonneg (τ : ℍ) (m n : ℤ) : 0 ≤ quadFormA τ m n := by
  rw [quadFormA_def]; positivity

theorem quadFormA_eq_normSq (τ : ℍ) (m n : ℤ) :
    quadFormA τ m n = ‖(n : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 := by
  rw [quadFormA_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, zero_mul,
    sub_zero, UpperHalfPlane.coe_re, Complex.sub_im, Complex.mul_im, UpperHalfPlane.coe_im,
    zero_sub]
  ring

theorem quadFormA_eq_expanded (τ : ℍ) (m n : ℤ) :
    quadFormA τ m n =
      (n : ℝ) ^ 2 - 2 * (n : ℝ) * (m : ℝ) * τ.re + (m : ℝ) ^ 2 * (τ.re ^ 2 + τ.im ^ 2) := by
  rw [quadFormA_def]; ring

theorem torusEigenvalue_eq_quadFormA (τ : ℍ) (V₀ : ℝ) (m n : ℤ) :
    torusEigenvalue τ V₀ m n = 4 * Real.pi ^ 2 / τ.im * quadFormA τ m n + V₀ := by
  rw [torusEigenvalue_def, quadFormA_eq_normSq]

/-- Unit-determinant torus metric matrix `τ₂⁻¹ [[1, τ₁], [τ₁, τ₁² + τ₂²]]`. -/
noncomputable def torusMetricMatrix (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  τ.im⁻¹ • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else τ.re) else (if j = 0 then τ.re else τ.re ^ 2 + τ.im ^ 2)

theorem torusMetricMatrix_def (τ : ℍ) :
    torusMetricMatrix τ = τ.im⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else τ.re)
      else (if j = 0 then τ.re else τ.re ^ 2 + τ.im ^ 2) := by
  rw [torusMetricMatrix]

theorem det_torusMetricMatrix (τ : ℍ) : (torusMetricMatrix τ).det = 1 := by
  rw [torusMetricMatrix_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  have him : τ.im ≠ 0 := τ.im_ne_zero; field_simp; ring

theorem inv_torusMetricMatrix (τ : ℍ) :
    (torusMetricMatrix τ)⁻¹ = τ.im⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then τ.re ^ 2 + τ.im ^ 2 else -τ.re)
      else (if j = 0 then -τ.re else 1) := by
  rw [Matrix.inv_def, det_torusMetricMatrix, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [torusMetricMatrix_def]

/-- Matrix `Ω' = [[1, -τ₁], [-τ₁, τ₁² + τ₂²]]` representing `|n - m τ|²`. -/
noncomputable def omegaPrime (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else -τ.re)
    else (if j = 0 then -τ.re else τ.re ^ 2 + τ.im ^ 2)

theorem omegaPrime_def (τ : ℍ) :
    omegaPrime τ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else -τ.re)
      else (if j = 0 then -τ.re else τ.re ^ 2 + τ.im ^ 2) := by
  rw [omegaPrime]

theorem det_omegaPrime (τ : ℍ) : (omegaPrime τ).det = τ.im ^ 2 := by
  rw [omegaPrime_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  ring

/-- Normalized unit-determinant quadratic form matrix `Ω = τ₂⁻¹ Ω'`. -/
noncomputable def omegaMatrix (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  τ.im⁻¹ • omegaPrime τ

theorem omegaMatrix_def (τ : ℍ) : omegaMatrix τ = τ.im⁻¹ • omegaPrime τ := by rw [omegaMatrix]

theorem det_omegaMatrix (τ : ℍ) : (omegaMatrix τ).det = 1 := by
  rw [omegaMatrix_def, Matrix.det_smul, Fintype.card_fin, det_omegaPrime]
  have him : τ.im ≠ 0 := τ.im_ne_zero; field_simp

theorem quadFormA_eq_dotProduct_omegaPrime (τ : ℍ) (m n : ℤ) :
    quadFormA τ m n =
      ![(n : ℝ), (m : ℝ)] ⬝ᵥ (omegaPrime τ *ᵥ ![(n : ℝ), (m : ℝ)]) := by
  rw [quadFormA_eq_expanded, omegaPrime_def]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-! ### Torus eigenstates and differential operator -/

/-- Plane-wave eigenstate `|m n⟩ = exp (2 π i (m x + n y))`. -/
noncomputable def torusEigenstate (m n : ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * x + (n : ℂ) * y))

theorem torusEigenstate_def (m n : ℤ) (x y : ℝ) :
    torusEigenstate m n x y =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * x + (n : ℂ) * y)) := by
  rw [torusEigenstate]

/-- Second-order elliptic operator `-Δ_τ + V₀` associated with `torusMetricMatrix τ`. -/
noncomputable def torusOperator (τ : ℍ) (V₀ : ℝ) (u : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -((((torusMetricMatrix τ)⁻¹ 0 0 : ℝ) : ℂ) *
      deriv (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ u x'' y) x') x +
    2 * (((torusMetricMatrix τ)⁻¹ 0 1 : ℝ) : ℂ) *
      deriv (fun x' : ℝ ↦ deriv (fun y' : ℝ ↦ u x' y') y) x +
    (((torusMetricMatrix τ)⁻¹ 1 1 : ℝ) : ℂ) *
      deriv (fun y' : ℝ ↦ deriv (fun y'' : ℝ ↦ u x y'') y') y) +
  (V₀ : ℂ) * u x y

theorem torusOperator_def (τ : ℍ) (V₀ : ℝ) (u : ℝ → ℝ → ℂ) (x y : ℝ) :
    torusOperator τ V₀ u x y =
      -((((torusMetricMatrix τ)⁻¹ 0 0 : ℝ) : ℂ) *
          deriv (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ u x'' y) x') x +
        2 * (((torusMetricMatrix τ)⁻¹ 0 1 : ℝ) : ℂ) *
          deriv (fun x' : ℝ ↦ deriv (fun y' : ℝ ↦ u x' y') y) x +
        (((torusMetricMatrix τ)⁻¹ 1 1 : ℝ) : ℂ) *
          deriv (fun y' : ℝ ↦ deriv (fun y'' : ℝ ↦ u x y'') y') y) +
      (V₀ : ℂ) * u x y := by
  rw [torusOperator]

private lemma hasDerivAt_cexp_linear (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ) + b))
      (a * Complex.exp (a * (x : ℂ) + b)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ) + b) a x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul a).add_const b
  simpa [mul_comm] using h1.cexp

theorem torusOperator_torusEigenstate (τ : ℍ) (V₀ : ℝ) (m n : ℤ) (x y : ℝ) :
    torusOperator τ V₀ (torusEigenstate m n) x y =
      (torusEigenvalue τ V₀ m n : ℂ) * torusEigenstate m n x y := by
  let cx : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
  let cy : ℂ := 2 * Real.pi * Complex.I * (n : ℂ)
  have hexp : ∀ x' y' : ℝ, torusEigenstate m n x' y' =
      Complex.exp (cx * (x' : ℂ) + cy * (y' : ℂ)) := fun x' y' ↦ by
    rw [torusEigenstate_def]; congr 1; dsimp [cx, cy]; ring
  have hexp_y : ∀ x' y' : ℝ, torusEigenstate m n x' y' =
      Complex.exp (cy * (y' : ℂ) + cx * (x' : ℂ)) := fun x' y' ↦ by rw [hexp, add_comm]
  have hxx : deriv (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ torusEigenstate m n x'' y) x') x =
      cx * (cx * torusEigenstate m n x y) := by
    have hdx : (fun x' : ℝ ↦ deriv (fun x'' : ℝ ↦ torusEigenstate m n x'' y) x') =
        fun x' : ℝ ↦ cx * Complex.exp (cx * (x' : ℂ) + cy * (y : ℂ)) := by
      ext x'; simp_rw [hexp _ y]; exact (hasDerivAt_cexp_linear cx (cy * (y : ℂ)) x').deriv
    rw [hdx, hexp x y]; exact ((hasDerivAt_cexp_linear cx (cy * (y : ℂ)) x).const_mul cx).deriv
  have hxy : deriv (fun x' : ℝ ↦ deriv (fun y' : ℝ ↦ torusEigenstate m n x' y') y) x =
      cx * (cy * torusEigenstate m n x y) := by
    have hxy_fn : (fun x' : ℝ ↦ deriv (fun y' : ℝ ↦ torusEigenstate m n x' y') y) =
        fun x' : ℝ ↦ cy * Complex.exp (cx * (x' : ℂ) + cy * (y : ℂ)) := by
      ext x'; simp_rw [hexp_y x' _]
      rw [(hasDerivAt_cexp_linear cy (cx * (x' : ℂ)) y).deriv, add_comm]
    rw [hxy_fn, hexp x y]
    simpa [mul_left_comm] using ((hasDerivAt_cexp_linear cx (cy * (y : ℂ)) x).const_mul cy).deriv
  have hyy : deriv (fun y' : ℝ ↦ deriv (fun y'' : ℝ ↦ torusEigenstate m n x y'') y') y =
      cy * (cy * torusEigenstate m n x y) := by
    have hdy : (fun y' : ℝ ↦ deriv (fun y'' : ℝ ↦ torusEigenstate m n x y'') y') =
        fun y' : ℝ ↦ cy * Complex.exp (cy * (y' : ℂ) + cx * (x : ℂ)) := by
      ext y'; simp_rw [hexp_y x _]; exact (hasDerivAt_cexp_linear cy (cx * (x : ℂ)) y').deriv
    rw [hdy, hexp_y x y]; exact ((hasDerivAt_cexp_linear cy (cx * (x : ℂ)) y).const_mul cy).deriv
  rw [torusOperator_def, hxx, hxy, hyy, torusEigenvalue_eq_quadFormA, quadFormA_eq_expanded,
    inv_torusMetricMatrix]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ↓reduceIte, Fin.isValue,
    one_ne_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.ofReal_intCast, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_one]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  dsimp only [cx, cy]; field_simp
  linear_combination
    -4 * (Real.pi : ℂ) ^ 2 * torusEigenstate m n x y *
      ((m : ℂ) ^ 2 * (τ.re ^ 2 + τ.im ^ 2) - 2 * (m : ℂ) * (n : ℂ) * τ.re + (n : ℂ) ^ 2) * hI

/-! ### Coercivity, summability, spectral zeta function, and heat kernel -/

theorem exists_pos_quadFormA_ge (τ : ℍ) :
    ∃ c > 0, ∀ m n : ℤ, c * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ≤ quadFormA τ m n := by
  let R : ℝ := τ.re ^ 2 + τ.im ^ 2
  let c : ℝ := τ.im ^ 2 / (2 * (R + 1))
  have him : 0 < τ.im := τ.im_pos
  have hc_pos : 0 < c := by dsimp [c, R]; positivity
  have hR : τ.im ^ 2 < R + 1 := by dsimp [R]; linarith [sq_nonneg τ.re]
  have hc_lt : c < 1 := by
    have : c < 1 / 2 := by
      dsimp [c]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  refine ⟨c, hc_pos, fun m n ↦ ?_⟩
  rw [quadFormA_def]
  have hdisc : (1 - c) * (R - c) - τ.re ^ 2 = τ.im ^ 2 / 2 + c ^ 2 := by
    have hmul : c * (R + 1) = τ.im ^ 2 / 2 := by
      dsimp [c]; have hRpos : R + 1 ≠ 0 := by positivity
      field_simp
    dsimp [R] at hmul ⊢; linarith
  have hnonneg :
      0 ≤ (1 - c) * (((n : ℝ) - (m : ℝ) * τ.re) ^ 2 + (m : ℝ) ^ 2 * τ.im ^ 2 -
        c * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) := by
    have h1 : 0 ≤ ((1 - c) * (n : ℝ) - (m : ℝ) * τ.re) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((1 - c) * (R - c) - τ.re ^ 2) * (m : ℝ) ^ 2 := by rw [hdisc]; positivity
    have hid :
        (1 - c) * (((n : ℝ) - (m : ℝ) * τ.re) ^ 2 + (m : ℝ) ^ 2 * τ.im ^ 2 -
            c * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) =
          ((1 - c) * (n : ℝ) - (m : ℝ) * τ.re) ^ 2 +
            ((1 - c) * (R - c) - τ.re ^ 2) * (m : ℝ) ^ 2 := by dsimp [R]; ring
    linarith
  linarith [nonneg_of_mul_nonneg_right hnonneg (by linarith : 0 < 1 - c)]

theorem summable_torusEigenvalue_neg_cpow {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun p : ℤ × ℤ ↦ (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_quadFormA_ge τ
  let A : ℝ := 4 * Real.pi ^ 2 / τ.im * c
  have him : 0 < τ.im := τ.im_pos
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let e : ℤ × ℤ ≃ (Fin 2 → ℤ) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun v ↦ (v 0, v 1),
      left_inv := fun _ ↦ rfl, right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  have hbase : Summable fun p : ℤ × ℤ ↦ A ^ (-s.re) * ‖![p.1, p.2]‖ ^ (-(2 * s.re)) :=
    ((e.summable_iff).mpr (EisensteinSeries.summable_one_div_norm_rpow (by linarith))).mul_left _
  refine Summable.of_norm_bounded_eventually hbase ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton ((0 : ℤ), (0 : ℤ))).subset fun p hp ↦ ?_
  simp only [Set.mem_singleton_iff] at hp ⊢
  by_contra hne
  apply hp
  have hnorm_pos : 0 < ‖![p.1, p.2]‖ := by
    rw [norm_pos_iff]; intro hz; apply hne; ext
    · exact congrFun hz 0
    · exact congrFun hz 1
  have hnorm_sq : ‖![p.1, p.2]‖ ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    simp only [EisensteinSeries.norm_eq_max_natAbs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases max_choice p.1.natAbs p.2.natAbs with hmax | hmax <;> rw [hmax]
    · have h1 : ((p.1.natAbs : ℝ)) ^ 2 = (p.1 : ℝ) ^ 2 := by norm_cast; simp
      linarith [sq_nonneg (p.2 : ℝ)]
    · have h2 : ((p.2.natAbs : ℝ)) ^ 2 = (p.2 : ℝ) ^ 2 := by norm_cast; simp
      linarith [sq_nonneg (p.1 : ℝ)]
  have hle_eig : A * ‖![p.1, p.2]‖ ^ 2 ≤ torusEigenvalue τ V₀ p.1 p.2 := by
    calc
      A * ‖![p.1, p.2]‖ ^ 2 ≤ A * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq hA_pos.le
      _ = 4 * Real.pi ^ 2 / τ.im * (c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by dsimp [A]; ring
      _ ≤ 4 * Real.pi ^ 2 / τ.im * quadFormA τ p.1 p.2 :=
        mul_le_mul_of_nonneg_left (hc_le p.1 p.2) (by positivity)
      _ ≤ torusEigenvalue τ V₀ p.1 p.2 := by rw [torusEigenvalue_eq_quadFormA]; linarith
  have hA_norm_pos : 0 < A * ‖![p.1, p.2]‖ ^ 2 := by positivity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (torusEigenvalue_pos hV p.1 p.2), Complex.neg_re]
  calc
    (torusEigenvalue τ V₀ p.1 p.2) ^ (-s.re) ≤ (A * ‖![p.1, p.2]‖ ^ 2) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hA_norm_pos hle_eig (by linarith)
    _ = A ^ (-s.re) * (‖![p.1, p.2]‖ ^ (2 : ℝ)) ^ (-s.re) := by
      rw [Real.mul_rpow hA_pos.le (sq_nonneg _), Real.rpow_two]
    _ = A ^ (-s.re) * ‖![p.1, p.2]‖ ^ (-(2 * s.re)) := by
      rw [← Real.rpow_mul (norm_nonneg _)]; ring_nf

/-- Spectral zeta function `ζ(s) = ∑_{m,n ∈ ℤ} l_{mn}^{-s}`. -/
noncomputable def spectralZeta (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s)

theorem spectralZeta_def (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    spectralZeta τ V₀ s = ∑' p : ℤ × ℤ, (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s) := by
  rw [spectralZeta]

/-- Heat kernel trace `Θ(t) = ∑_{m,n ∈ ℤ} exp(-l_{mn} t)`. -/
noncomputable def heatKernelTheta (τ : ℍ) (V₀ t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t)

theorem heatKernelTheta_def (τ : ℍ) (V₀ t : ℝ) :
    heatKernelTheta τ V₀ t =
      ∑' p : ℤ × ℤ, Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) := by
  rw [heatKernelTheta]

private lemma summable_exp_neg_mul_sq_int {a : ℝ} (ha : 0 < a) :
    Summable fun m : ℤ ↦ Real.exp (-a * (m : ℝ) ^ 2) := by
  have hgeom : Summable fun k : ℕ ↦ (Real.exp (-a)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable fun k : ℕ ↦ Real.exp (-a * (k : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hgeom
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) k
    calc
      Real.exp (-a * (k : ℝ) ^ 2) ≤ Real.exp (-a * (k : ℝ)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp ((k : ℝ) * (-a)) := by ring_nf
      _ = (Real.exp (-a)) ^ k := Real.exp_nat_mul (-a) k
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

theorem summable_heatKernelTheta {τ : ℍ} {V₀ t : ℝ} (hV : 0 ≤ V₀) (ht : 0 < t) :
    Summable fun p : ℤ × ℤ ↦ Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_quadFormA_ge τ
  let a : ℝ := 4 * Real.pi ^ 2 / τ.im * c * t
  have him : 0 < τ.im := τ.im_pos
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have h1d := summable_exp_neg_mul_sq_int ha_pos
  have h2d : Summable fun p : ℤ × ℤ ↦
      Real.exp (-a * (p.1 : ℝ) ^ 2) * Real.exp (-a * (p.2 : ℝ) ^ 2) :=
    Summable.mul_of_nonneg h1d h1d (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun p ↦ ?_) h2d
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  have hq : 4 * Real.pi ^ 2 / τ.im * (c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) ≤
      torusEigenvalue τ V₀ p.1 p.2 := by
    calc
      4 * Real.pi ^ 2 / τ.im * (c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
          ≤ 4 * Real.pi ^ 2 / τ.im * quadFormA τ p.1 p.2 :=
            mul_le_mul_of_nonneg_left (hc_le p.1 p.2) (by positivity)
      _ ≤ torusEigenvalue τ V₀ p.1 p.2 := by rw [torusEigenvalue_eq_quadFormA]; linarith
  have hmul := mul_le_mul_of_nonneg_right hq ht.le
  dsimp [a] at hmul ⊢; linarith

/-! ### Mellin integral representation, `SL(2, ℤ)` invariance, and finite product -/

private lemma integrableOn_mellin_mode {mu : ℝ} (hmu : 0 < mu) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.exp (-mu * t) : ℝ))
      (Set.Ioi (0 : ℝ)) := by
  have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s := by
    rw [MellinConvergent]; simpa [smul_eq_mul, mul_comm] using Complex.GammaIntegral_convergent hs
  simpa [MellinConvergent, smul_eq_mul, neg_mul] using
    (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (s := s) hmu).mpr hconv

private lemma integral_mellin_mode {mu : ℝ} (hmu : 0 < mu) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-mu * t) : ℝ)) =
      (mu : ℂ) ^ (-s) * Complex.Gamma s := by
  have hm := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s hmu
  have hG : mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s = Complex.Gamma s := by
    rw [mellin, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; simp [smul_eq_mul, mul_comm]
  rw [hG, smul_eq_mul] at hm; simpa [mellin, smul_eq_mul, neg_mul] using hm

private lemma integral_norm_mellin_mode {mu : ℝ} (hmu : 0 < mu) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * (Real.exp (-mu * t) : ℝ)‖) =
      mu ^ (-s.re) * Real.Gamma s.re := by
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) * (Real.exp (-mu * t) : ℝ)‖)
      (fun t : ℝ ↦ mu ^ (1 - s.re) * ((mu * t) ^ (s.re - 1) * Real.exp (-(mu * t))))
      (Set.Ioi (0 : ℝ)) := by
    intro t ht; dsimp only; have ht_pos : 0 < t := ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re, Complex.one_re,
      Real.mul_rpow hmu.le ht_pos.le, neg_mul]
    have hpow : mu ^ (1 - s.re) * mu ^ (s.re - 1) = 1 := by rw [← Real.rpow_add hmu]; norm_num
    calc
      t ^ (s.re - 1) * Real.exp (-(mu * t))
          = (mu ^ (1 - s.re) * mu ^ (s.re - 1)) * (t ^ (s.re - 1) * Real.exp (-(mu * t))) := by
            rw [hpow, one_mul]
      _ = mu ^ (1 - s.re) * (mu ^ (s.re - 1) * t ^ (s.re - 1) * Real.exp (-(mu * t))) := by
            ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (s.re - 1) * Real.exp (-u)) 0 hmu, mul_zero, smul_eq_mul]
  have hI : (∫ u in Set.Ioi (0 : ℝ), u ^ (s.re - 1) * Real.exp (-u)) = Real.Gamma s.re := by
    rw [Real.Gamma_eq_integral hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [hI, ← mul_assoc, ← Real.rpow_neg_one mu, ← Real.rpow_add hmu]; ring_nf

private lemma summable_integral_norm_mellin {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun p : ℤ × ℤ ↦
      ∫ t in Set.Ioi (0 : ℝ),
        ‖(t : ℂ) ^ (s - 1) * (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℝ)‖ := by
  have hnorm : Summable fun p : ℤ × ℤ ↦ (torusEigenvalue τ V₀ p.1 p.2) ^ (-s.re) := by
    refine ((summable_torusEigenvalue_neg_cpow (τ := τ) hV hs).norm).congr fun p ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (torusEigenvalue_pos hV p.1 p.2), Complex.neg_re]
  refine (hnorm.mul_right (Real.Gamma s.re)).congr fun p ↦ ?_
  exact (integral_norm_mellin_mode (torusEigenvalue_pos hV p.1 p.2) (by linarith)).symm

private lemma mellin_theta_ae_eq {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) (s : ℂ) :
    (fun t : ℝ ↦ ∑' p : ℤ × ℤ,
        (t : ℂ) ^ (s - 1) * (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℝ))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
    fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (heatKernelTheta τ V₀ t : ℂ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hc : Summable fun p : ℤ × ℤ ↦ (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℂ) :=
    Complex.ofRealCLM.summable (summable_heatKernelTheta (τ := τ) hV.le ht)
  rw [heatKernelTheta_def, Complex.ofReal_tsum, tsum_mul_left]

theorem integrableOn_heatKernelTheta_mellin {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ}
    (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (heatKernelTheta τ V₀ t : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  let F : ℤ × ℤ → ℝ → ℂ := fun p t ↦
    (t : ℂ) ^ (s - 1) * (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℝ)
  have hF_int : ∀ p : ℤ × ℤ, Integrable (F p) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun p ↦ integrableOn_mellin_mode (torusEigenvalue_pos hV p.1 p.2) (by linarith)
  have hF_sum := summable_integral_norm_mellin (τ := τ) hV hs
  let S : ℕ → Finset (ℤ × ℤ) := fun N ↦ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  have hS_cof : Filter.Tendsto S Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro B
    refine ⟨B.sup fun p ↦ max p.1.natAbs p.2.natAbs, fun N hN p hp ↦ ?_⟩
    have hle : max p.1.natAbs p.2.natAbs ≤ N :=
      le_trans (Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp) hN
    have h1 : |p.1| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast le_trans (le_max_left _ _) hle
    have h2 : |p.2| ≤ (N : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast le_trans (le_max_right _ _) hle
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h1),
      Finset.mem_Icc.mpr (abs_le.mp h2)⟩
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (heatKernelTheta τ V₀ t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (S N) fun p _ ↦
        (hF_int p).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hc : Summable fun p : ℤ × ℤ ↦
        (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℂ) :=
      Complex.ofRealCLM.summable (summable_heatKernelTheta (τ := τ) hV.le ht)
    have hsum_t : Summable (fun p : ℤ × ℤ ↦ F p t) := by
      simpa [F] using hc.mul_left ((t : ℂ) ^ (s - 1))
    rw [heatKernelTheta_def, Complex.ofReal_tsum]
    have heq : (t : ℂ) ^ (s - 1) *
        ∑' p : ℤ × ℤ, (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℂ) =
        ∑' p : ℤ × ℤ, F p t := by
      simpa [F] using (hc.tsum_mul_left ((t : ℂ) ^ (s - 1))).symm
    rw [heq]
    exact (hsum_t.hasSum : Filter.Tendsto (fun s ↦ ∑ b ∈ s, F b t) Filter.atTop
      (nhds (∑' b, F b t))).comp hS_cof
  have hfin : HasFiniteIntegral
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (heatKernelTheta τ V₀ t : ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [HasFiniteIntegral]
    have h_ae : (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) * (heatKernelTheta τ V₀ t : ℂ)‖ₑ) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ ↦ ∑' p : ℤ × ℤ, ‖F p t‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hreal := summable_heatKernelTheta (τ := τ) hV.le ht
      have hnonneg : 0 ≤ heatKernelTheta τ V₀ t := by
        rw [heatKernelTheta_def]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
      have hen : ∀ r : ℝ, ‖(r : ℂ)‖ₑ = ‖r‖ₑ := fun r ↦ by
        simp only [eNorm_eq_nnNorm, Complex.nnNorm_real]
      rw [eNorm_mul, hen, Real.eNorm_eq_ofReal hnonneg, heatKernelTheta_def,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hreal,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun p ↦ ?_; dsimp [F]
      rw [eNorm_mul, hen, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    rw [lintegral_congr_ae h_ae, lintegral_tsum fun p ↦ (hF_int p).aestronglyMeasurable.eNorm]
    have hl_eq : ∀ p : ℤ × ℤ,
        ∫⁻ t in Set.Ioi (0 : ℝ), ‖F p t‖ₑ = ‖∫ t in Set.Ioi (0 : ℝ), ‖F p t‖‖ₑ := fun p ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int p),
        Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [hl_eq]
    have hne : ∑' p : ℤ × ℤ, ‖∫ t in Set.Ioi (0 : ℝ), ‖F p t‖‖ₑ ≠ ⊤ := by
      dsimp [eNorm]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF_sum.abs
    exact lt_top_iff_ne_top.mpr hne
  exact ⟨hmeas, hfin⟩

theorem spectralZeta_eq_mellin {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ} (hs : 1 < s.re) :
    spectralZeta τ V₀ s = (Complex.Gamma s)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (heatKernelTheta τ V₀ t : ℂ) := by
  let F : ℤ × ℤ → ℝ → ℂ := fun p t ↦
    (t : ℂ) ^ (s - 1) * (Real.exp (-(torusEigenvalue τ V₀ p.1 p.2) * t) : ℝ)
  have hs0 : 0 < s.re := by linarith
  have hF_int : ∀ p : ℤ × ℤ, Integrable (F p) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun p ↦ integrableOn_mellin_mode (torusEigenvalue_pos hV p.1 p.2) hs0
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (summable_integral_norm_mellin (τ := τ) hV hs)
  rw [MeasureTheory.integral_congr_ae (mellin_theta_ae_eq hV s)] at hswap
  have hmodes : (∑' p : ℤ × ℤ, ∫ t in Set.Ioi (0 : ℝ), F p t) =
      spectralZeta τ V₀ s * Complex.Gamma s := by
    have heq : ∀ p : ℤ × ℤ, (∫ t in Set.Ioi (0 : ℝ), F p t) =
        (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s) * Complex.Gamma s :=
      fun p ↦ integral_mellin_mode (torusEigenvalue_pos hV p.1 p.2) hs0
    simp_rw [heq, tsum_mul_right, spectralZeta_def]
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← hswap, hmodes, mul_comm (spectralZeta τ V₀ s), inv_mul_cancel_left₀ hG_ne]

theorem torusEigenvalue_sl2_action (g : SL(2, ℤ)) (τ : ℍ) (V₀ : ℝ) (m n : ℤ) :
    torusEigenvalue (g • τ) V₀ m n =
      torusEigenvalue τ V₀ (-g 1 0 * n + g 0 0 * m) (g 1 1 * n - g 0 1 * m) := by
  let a : ℂ := (g 0 0 : ℂ); let b : ℂ := (g 0 1 : ℂ)
  let c : ℂ := (g 1 0 : ℂ); let d : ℂ := (g 1 1 : ℂ)
  have hdenom : c * (τ : ℂ) + d ≠ 0 := by
    simpa [c, d, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  have him : (g • τ).im = τ.im / ‖c * (τ : ℂ) + d‖ ^ 2 := by
    rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq]
    have hdet : |(Matrix.SpecialLinearGroup.mapGL ℝ g).det.val| = 1 := by simp
    rw [hdet, one_mul, Complex.normSq_eq_norm_sq]
    simp [c, d, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hcoe : ((g • τ : ℍ) : ℂ) = (a * (τ : ℂ) + b) / (c * (τ : ℂ) + d) := by
    simpa [a, b, c, d] using UpperHalfPlane.coe_specialLinearGroup_apply g τ
  have hnum : (n : ℂ) - (m : ℂ) * ((g • τ : ℍ) : ℂ) =
      ((((g 1 1 * n - g 0 1 * m : ℤ) : ℂ) - ((-g 1 0 * n + g 0 0 * m : ℤ) : ℂ) * (τ : ℂ))) /
        (c * (τ : ℂ) + d) := by
    rw [hcoe, eq_div_iff hdenom, sub_mul, mul_assoc, div_mul_cancel₀ _ hdenom]
    dsimp [a, b, c, d]; push_cast; ring
  have hnorm : ‖(n : ℂ) - (m : ℂ) * ((g • τ : ℍ) : ℂ)‖ ^ 2 =
      ‖((g 1 1 * n - g 0 1 * m : ℤ) : ℂ) - ((-g 1 0 * n + g 0 0 * m : ℤ) : ℂ) * (τ : ℂ)‖ ^ 2 /
        ‖c * (τ : ℂ) + d‖ ^ 2 := by rw [hnum, norm_div, div_pow]
  rw [torusEigenvalue_def, torusEigenvalue_def, him, hnorm]
  have hnd : ‖c * (τ : ℂ) + d‖ ≠ 0 := norm_ne_zero_iff.mpr hdenom
  have hti : τ.im ≠ 0 := τ.im_ne_zero
  field_simp

private def sl2LatticeEquiv (g : SL(2, ℤ)) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (-g 1 0 * p.2 + g 0 0 * p.1, g 1 1 * p.2 - g 0 1 * p.1)
  invFun q := (g 1 1 * q.1 + g 1 0 * q.2, g 0 1 * q.1 + g 0 0 * q.2)
  left_inv p := by
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)]; exact g.det_coe
    ext <;> dsimp
    · linear_combination p.1 * hdet
    · linear_combination p.2 * hdet
  right_inv q := by
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ)]; exact g.det_coe
    ext <;> dsimp
    · linear_combination q.1 * hdet
    · linear_combination q.2 * hdet

theorem heatKernelTheta_modular_invariant (g : SL(2, ℤ)) (τ : ℍ) (V₀ t : ℝ) :
    heatKernelTheta (g • τ) V₀ t = heatKernelTheta τ V₀ t := by
  rw [heatKernelTheta_def, heatKernelTheta_def]
  have heq : (fun p : ℤ × ℤ ↦ Real.exp (-(torusEigenvalue (g • τ) V₀ p.1 p.2) * t)) =
      fun p : ℤ × ℤ ↦ Real.exp (-(torusEigenvalue τ V₀ (sl2LatticeEquiv g p).1
        (sl2LatticeEquiv g p).2) * t) := by
    ext p; rw [torusEigenvalue_sl2_action g τ V₀ p.1 p.2]; rfl
  rw [heq]
  exact (sl2LatticeEquiv g).tsum_eq fun q : ℤ × ℤ ↦ Real.exp (-(torusEigenvalue τ V₀ q.1 q.2) * t)

theorem spectralZeta_modular_invariant (g : SL(2, ℤ)) (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    spectralZeta (g • τ) V₀ s = spectralZeta τ V₀ s := by
  rw [spectralZeta_def, spectralZeta_def]
  have heq : (fun p : ℤ × ℤ ↦ (torusEigenvalue (g • τ) V₀ p.1 p.2 : ℂ) ^ (-s)) =
      fun p : ℤ × ℤ ↦ (torusEigenvalue τ V₀ (sl2LatticeEquiv g p).1
        (sl2LatticeEquiv g p).2 : ℂ) ^ (-s) := by
    ext p; rw [torusEigenvalue_sl2_action g τ V₀ p.1 p.2]; rfl
  rw [heq]
  exact (sl2LatticeEquiv g).tsum_eq fun q : ℤ × ℤ ↦ (torusEigenvalue τ V₀ q.1 q.2 : ℂ) ^ (-s)

theorem spectralZeta_add_one (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    spectralZeta ((1 : ℝ) +ᵥ τ) V₀ s = spectralZeta τ V₀ s := by
  rw [← UpperHalfPlane.modular_T_smul τ]
  exact spectralZeta_modular_invariant ModularGroup.T τ V₀ s

theorem finiteSubsetDet_eq_exp_neg_deriv (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℝ)
    (hf : ∀ p ∈ S, 0 < f p) :
    Complex.exp (-(deriv (fun s : ℂ ↦ ∑ p ∈ S, (f p : ℂ) ^ (-s)) 0)) =
      ∏ p ∈ S, (f p : ℂ) := by
  have hterm : ∀ p ∈ S,
      HasDerivAt (fun s : ℂ ↦ (f p : ℂ) ^ (-s)) (-Complex.log (f p : ℂ)) 0 := by
    intro p hp; have hne : (f p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hf p hp).ne'
    simpa [neg_zero, Complex.cpow_zero] using (hasDerivAt_neg 0).const_cpow (Or.inl hne)
  have hsum : HasDerivAt (fun s : ℂ ↦ ∑ p ∈ S, (f p : ℂ) ^ (-s))
      (∑ p ∈ S, -Complex.log (f p : ℂ)) 0 := by
    convert HasDerivAt.sum hterm using 1
    ext s; simp
  rw [hsum.deriv, Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  exact Finset.prod_congr rfl fun p hp ↦
    Complex.exp_log (Complex.ofReal_ne_zero.mpr (hf p hp).ne')

end Papers.arxiv_1302_4497
