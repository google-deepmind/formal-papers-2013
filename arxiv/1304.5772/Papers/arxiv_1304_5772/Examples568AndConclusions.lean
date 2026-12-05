module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_1304_5772.AlgebraicCurvesAndContact
public import Papers.arxiv_1304_5772.OneFormsAndFoliations
public import Papers.arxiv_1304_5772.ParacomplexWeb
public import Papers.arxiv_1304_5772.PolarCurveAndTheorem2
public import Papers.arxiv_1304_5772.SingularPointsTheorem7
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Examples 5, 6, 8 and Section 4 Conclusions

Formalization of Examples 5 and 6 (`main.tex` Section 3), Example 8 (`main.tex` Section 3,
harmonic quadruple, non-exact rational/polynomial `1`-form with regular polar points at infinite
contact order, and integrating factor `1 / x²` excluding the common leaf `{x = 0}`), and Section 4
Conclusions (`main.tex` Section 4) of Fernando Etayo's *Singular 2-webs and Polar Curves*
(`arXiv:1304.5772v1`).

## Main declarations

* `Papers.arxiv_1304_5772.SingularTwoWeb.ex5P₁`, `Papers.arxiv_1304_5772.SingularTwoWeb.ex5P₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex5Q₁`, `Papers.arxiv_1304_5772.SingularTwoWeb.ex5Q₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex5Polar`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex5_example` (Example 5).
* `Papers.arxiv_1304_5772.SingularTwoWeb.ex6P₁`, `Papers.arxiv_1304_5772.SingularTwoWeb.ex6P₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex6Polar`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex6_example` (Example 6).
* `Papers.arxiv_1304_5772.SingularTwoWeb.ex8Open`, `Papers.arxiv_1304_5772.SingularTwoWeb.ex8P₁`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8P₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8Polar`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8_harmonic_quadruple`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8_circle_properties`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8_not_exact`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8_polar_singular_and_regular`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8_common_axis_contact`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8_paracomplexMatrix_eq`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex8_integrating_factor` (Example 8).
* `Papers.arxiv_1304_5772.SingularTwoWeb.planar_local_equivalence_vectorField_oneForm_foliation`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.twoWeb_of_rankOneParacomplex`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.exists_local_integratingFactor_of_planarOneForm`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.paracomplexOfPlanarCoeffs_not_injective` (Section 4
  Conclusions).

## Source correspondence

* `main.tex`:
  - Section 3: Example 5 (`ω = y² dx - dy`, `η = -x³ dx + dy`, cusp `y² = x³`), Example 6
    (`α = dy`, `η = -x³ dx + dy`, `{x³ = 0}`), and Example 8 (harmonic quadruple circles `C_a`,
    polar curve `{xy = 0}`, common leaf `{x = 0}`, and integrating factor `μ = 1 / x²`);
  - Section 4: Conclusions (local equivalence of planar 1-forms, vector fields, distributions,
    and foliations; local existence of integrating factors via Frobenius charts; paracomplex
    structure non-invertibility).
-/

@[expose] public section

open Bundle Filter Module MvPolynomial Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1304_5772.SingularTwoWeb

/-! ### 1. Example 5 (`ω = y² dx - dy`, `η = -x³ dx + dy`, cusp `y² = x³`) -/

section Example5

/-- First coefficient of `ω = y² dx - dy`. -/
def ex5P₁ : MvPolynomial (Fin 2) ℝ := X 1 ^ 2

/-- Second coefficient of `ω = y² dx - dy`. -/
def ex5P₂ : MvPolynomial (Fin 2) ℝ := -1

/-- First coefficient of `η = -x³ dx + dy`. -/
def ex5Q₁ : MvPolynomial (Fin 2) ℝ := -(X 0 ^ 3)

/-- Second coefficient of `η = -x³ dx + dy`. -/
def ex5Q₂ : MvPolynomial (Fin 2) ℝ := 1

/-- Polar polynomial `y² - x³` of `ω = y² dx - dy` and `η = -x³ dx + dy`. -/
def ex5Polar : MvPolynomial (Fin 2) ℝ := ex5P₁ * ex5Q₂ - ex5P₂ * ex5Q₁

/-- Hyperbolic integral curves `t ↦ (t, (k - t)⁻¹)` of `ω = y² dx - dy`. -/
def ex5Hyp (k t : ℝ) : ℝ × ℝ := (t, (k - t)⁻¹)

/-- Horizontal axis integral curve `t ↦ (t, 0)` of `ω = y² dx - dy`. -/
def ex5Horiz (t : ℝ) : ℝ × ℝ := (t, 0)

/-- Quartic integral curves `t ↦ (t, k + t⁴ / 4)` of `η = -x³ dx + dy`. -/
def ex5Quartic (k t : ℝ) : ℝ × ℝ := (t, k + t ^ 4 / 4)

/-- **Cusp polar curve for `ω = y² dx - dy` and `η = -x³ dx + dy`**: verifies the dual vector
fields, hyperbolic/horizontal integral curves of `ω`, quartic integral curves of `η`, exactness of
`η`, polar curve `y² - x³`, cusp multiplicity `mult_C(0, 0) = 2`, and contact order
`ord_{γ_ω γ_η}(0, 0) = 3`. -/
theorem ex5_example :
    (∀ p : ℝ × ℝ, evalPlane ex5P₁ p ≠ 0 ∨ evalPlane ex5P₂ p ≠ 0) ∧
    (∀ p : ℝ × ℝ, evalPlane ex5Q₁ p ≠ 0 ∨ evalPlane ex5Q₂ p ≠ 0) ∧
    (∀ p : ℝ × ℝ, dualVectorField (evalPlane ex5P₁) (evalPlane ex5P₂) p = (1, p.2 ^ 2)) ∧
    (∀ p : ℝ × ℝ, dualVectorField (evalPlane ex5Q₁) (evalPlane ex5Q₂) p = (-1, -p.1 ^ 3)) ∧
    IsExactDiffEqOn (evalPlane ex5Q₁) (evalPlane ex5Q₂) ⊤ ∧
    (∀ k t : ℝ, t ≠ k →
      evalPlane ex5P₁ (ex5Hyp k t) * (deriv (ex5Hyp k) t).1 +
        evalPlane ex5P₂ (ex5Hyp k t) * (deriv (ex5Hyp k) t).2 = 0) ∧
    (∀ t : ℝ,
      evalPlane ex5P₁ (ex5Horiz t) * (deriv ex5Horiz t).1 +
        evalPlane ex5P₂ (ex5Horiz t) * (deriv ex5Horiz t).2 = 0) ∧
    (∀ k t : ℝ,
      evalPlane ex5Q₁ (ex5Quartic k t) * (deriv (ex5Quartic k) t).1 +
        evalPlane ex5Q₂ (ex5Quartic k t) * (deriv (ex5Quartic k) t).2 = 0) ∧
    ex5Polar = X 1 ^ 2 - X 0 ^ 3 ∧
    curveMultiplicity ex5Polar (0, 0) = 2 ∧
    curveContactOrder ex5Horiz (ex5Quartic 0) 0 0 = 3 := by
  have hpol : ex5Polar = X 1 ^ 2 - X 0 ^ 3 := by
    simp [ex5Polar, ex5P₁, ex5P₂, ex5Q₁, ex5Q₂]
  refine ⟨fun _ ↦ Or.inr (by simp [ex5P₂]), fun _ ↦ Or.inr (by simp [ex5Q₂]),
    fun p ↦ by ext <;> simp [dualVectorField_def, ex5P₁, ex5P₂],
    fun p ↦ by ext <;> simp [dualVectorField_def, ex5Q₁, ex5Q₂],
    fun p _ ↦ by
      simp [evalPlane_def, fderiv_evalPlane_snd, fderiv_evalPlane_fst, ex5Q₁, ex5Q₂,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)],
    fun k t htk ↦ ?_, fun t ↦ ?_, fun k t ↦ ?_, hpol, ?_, ?_⟩
  · have hsub : k - t ≠ 0 := sub_ne_zero.mpr htk.symm
    have hd_sub : HasDerivAt (fun u ↦ k - u) (-1) t :=
      (hasDerivAt_id t).neg.const_add k
    have hd_inv : HasDerivAt (fun u ↦ (k - u)⁻¹) (-(-1) / (k - t) ^ 2) t :=
      hd_sub.inv hsub
    have hd : HasDerivAt (ex5Hyp k) (1, (k - t)⁻¹ ^ 2) t := by
      have hd_inv' : HasDerivAt (fun u ↦ (k - u)⁻¹) ((k - t)⁻¹ ^ 2) t := by
        convert hd_inv using 1
        field_simp [hsub]
      exact (hasDerivAt_id t).prodMk hd_inv'
    rw [hd.deriv]
    simp [ex5Hyp, ex5P₁, ex5P₂]
  · have hd : HasDerivAt ex5Horiz (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
    rw [hd.deriv]
    simp [ex5Horiz, ex5P₁, ex5P₂]
  · have hd4 : HasDerivAt (fun u : ℝ ↦ k + u ^ 4 / 4) (t ^ 3) t := by
      have hp := ((hasDerivAt_pow 4 t).div_const 4).const_add k
      convert hp using 1
      ring
    have hd : HasDerivAt (ex5Quartic k) (1, t ^ 3) t := (hasDerivAt_id t).prodMk hd4
    rw [hd.deriv]
    simp [ex5Quartic, ex5Q₁, ex5Q₂]
  · rw [hpol]
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      have h3 : ((3 : ℕ) : ℕ∞) ≤ (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ).orderAt ![0, 0] :=
        Order.succ_le_of_lt hgt
      rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv] at h3
      have h0 := h3 [1, 1] (by simp)
      simp at h0
    · rw [two_le_curveMultiplicity_iff]
      simp
  · have hq0 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ 4 / 4) 0 :=
      ((contDiff_id.pow 4).div_const 4).contDiffAt
    change curveContactOrder (fun t ↦ (t, (0 : ℝ)))
      (fun t ↦ (t, (0 : ℝ) + t ^ 4 / 4)) 0 0 = ((3 : ℕ) : ℕ∞)
    rw [curveContactOrder_graph_eq_coe_iff (u := fun _ ↦ (0 : ℝ))
      (v := fun t : ℝ ↦ 0 + t ^ 4 / 4) contDiffAt_const (contDiffAt_const.add hq0) (by norm_num)]
    have hdiv_eq : (fun t : ℝ ↦ (0 : ℝ) + t ^ 4 / 4) = fun t ↦ (1 / 4 : ℝ) * t ^ 4 := by
      funext t
      ring
    rw [hdiv_eq]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [iteratedDeriv_const_mul (c := (1 / 4 : ℝ)) (f := fun t : ℝ ↦ t ^ 4)
        (contDiffAt_id.pow 4)]
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj3 with rfl | rfl | rfl | rfl <;> simp
    · rw [iteratedDeriv_const_mul (c := (1 / 4 : ℝ)) (f := fun t : ℝ ↦ t ^ 4)
        (contDiffAt_id.pow 4)]
      simp

end Example5

/-! ### 2. Example 6 (`α = dy`, `η = -x³ dx + dy`, vertical axis `{x³ = 0}`) -/

section Example6

/-- First coefficient of `α = dy`. -/
def ex6P₁ : MvPolynomial (Fin 2) ℝ := 0

/-- Second coefficient of `α = dy`. -/
def ex6P₂ : MvPolynomial (Fin 2) ℝ := 1

/-- Polar polynomial `x³` of `α = dy` and `η = -x³ dx + dy`. -/
def ex6Polar : MvPolynomial (Fin 2) ℝ := ex6P₁ * ex5Q₂ - ex6P₂ * ex5Q₁

/-- **Triple vertical-axis polar curve for `α = dy` and `η = -x³ dx + dy`**: the polar curve is
`{x³ = 0}`, every point `(0, y₀)` on it is singular of multiplicity `3`, and the tangent integral
curves `(t, y₀)` and `(t, y₀ + t⁴ / 4)` have contact order `3 = mult_C(0, y₀)`. -/
theorem ex6_example (y₀ : ℝ) :
    ex6Polar = X 0 ^ 3 ∧
    curveMultiplicity ex6Polar (0, y₀) = 3 ∧
    (∀ t : ℝ,
      let γ_α : ℝ → ℝ × ℝ := fun u ↦ (u, y₀)
      evalPlane ex6P₁ (γ_α t) * (deriv γ_α t).1 +
        evalPlane ex6P₂ (γ_α t) * (deriv γ_α t).2 = 0) ∧
    curveContactOrder (fun u : ℝ ↦ (u, y₀)) (ex5Quartic y₀) 0 0 = 3 := by
  have hpol : ex6Polar = X 0 ^ 3 := by
    simp [ex6Polar, ex6P₁, ex6P₂, ex5Q₁, ex5Q₂]
  refine ⟨hpol, ?_, fun t ↦ ?_, ?_⟩
  · rw [hpol, curveMultiplicity_def]
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      have h4 : ((4 : ℕ) : ℕ∞) ≤ (X 0 ^ 3 : MvPolynomial (Fin 2) ℝ).orderAt ![0, y₀] :=
        Order.succ_le_of_lt hgt
      rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv] at h4
      have h0 := h4 [0, 0, 0] (by simp)
      simp at h0
    · change ((3 : ℕ) : ℕ∞) ≤ (X 0 ^ 3 : MvPolynomial (Fin 2) ℝ).orderAt ![0, y₀]
      rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv]
      intro l hl
      have hl2 : l = [] ∨ ∃ a, l = [a] ∨ ∃ b, l = [a, b] := by
        cases l with
        | nil => exact Or.inl rfl
        | cons a l1 =>
          cases l1 with
          | nil => exact Or.inr ⟨a, Or.inl rfl⟩
          | cons b l2 =>
            cases l2 with
            | nil => exact Or.inr ⟨a, Or.inr ⟨b, rfl⟩⟩
            | cons c l3 =>
              simp only [List.length_cons] at hl
              omega
      rcases hl2 with rfl | ⟨a, rfl | ⟨b, rfl⟩⟩
      · simp
      · fin_cases a <;> simp
      · fin_cases a <;> fin_cases b <;> simp
  · intro γ_α
    have hd : HasDerivAt γ_α (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y₀)
    rw [hd.deriv]
    simp [ex6P₁, ex6P₂]
  · have hq0 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ y₀ + t ^ 4 / 4) 0 :=
      (contDiffAt_const.add ((contDiff_id.pow 4).div_const 4).contDiffAt)
    change curveContactOrder (fun u : ℝ ↦ (u, y₀)) (fun t : ℝ ↦ (t, y₀ + t ^ 4 / 4)) 0 0 =
      ((3 : ℕ) : ℕ∞)
    rw [curveContactOrder_graph_eq_coe_iff (u := fun _ ↦ y₀) (v := fun t : ℝ ↦ y₀ + t ^ 4 / 4)
      contDiffAt_const hq0 (by norm_num)]
    have heq : (fun t : ℝ ↦ y₀ + t ^ 4 / 4) = fun t ↦ y₀ + (1 / 4 : ℝ) * t ^ 4 := by
      funext t
      ring
    rw [heq]
    have hshift (j : ℕ) (hj : 1 ≤ j) :
        iteratedDeriv j (fun t : ℝ ↦ y₀ + (1 / 4 : ℝ) * t ^ 4) 0 =
          (1 / 4 : ℝ) * iteratedDeriv j (fun t : ℝ ↦ t ^ 4) 0 := by
      rw [iteratedDeriv_fun_add (f := fun _ ↦ y₀) (g := fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4)
        contDiffAt_const ((contDiff_const.mul (contDiff_id.pow 4)).contDiffAt),
        iteratedDeriv_const, ite_eq_right (by omega), zero_add,
        iteratedDeriv_const_mul (c := (1 / 4 : ℝ)) (f := fun t : ℝ ↦ t ^ 4)
          (contDiffAt_id.pow 4)]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj3 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj3 with rfl | rfl | rfl | rfl
      · simp
      · rw [iteratedDeriv_const, ite_eq_right (by omega), hshift 1 (by omega)]
        simp
      · rw [iteratedDeriv_const, ite_eq_right (by omega), hshift 2 (by omega)]
        simp
      · rw [iteratedDeriv_const, ite_eq_right (by omega), hshift 3 (by omega)]
        simp
    · rw [iteratedDeriv_const, ite_eq_right (by omega), hshift 4 (by omega)]
      simp

end Example6

/-! ### 3. Example 8 (harmonic quadruple circles, `{xy = 0}`, integrating factor `1 / x²`) -/

section Example8

/-- The twice-punctured plane `ℝ² \ {(1, 0), (-1, 0)}`. -/
def ex8Open : Opens (ℝ × ℝ) where
  carrier := {((1 : ℝ), (0 : ℝ)), ((-1 : ℝ), (0 : ℝ))}ᶜ
  is_open' :=
    ((Set.finite_singleton ((-1 : ℝ), (0 : ℝ))).insert ((1 : ℝ), (0 : ℝ))).isClosed.isOpen_compl

@[simp, grind =]
theorem mem_ex8Open_iff (p : ℝ × ℝ) : p ∈ ex8Open ↔ p ≠ (1, 0) ∧ p ≠ (-1, 0) := by
  simp [ex8Open, not_or]

/-- First polynomial coefficient of `ω = (x² - y² - 1) dx + 2xy dy`. -/
def ex8P₁ : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 - X 1 ^ 2 - 1

/-- Second polynomial coefficient of `ω = (x² - y² - 1) dx + 2xy dy`. -/
def ex8P₂ : MvPolynomial (Fin 2) ℝ := C 2 * X 0 * X 1

/-- Polar polynomial `-2xy` of `ω = (x² - y² - 1) dx + 2xy dy` and `η = dx`. -/
def ex8Polar : MvPolynomial (Fin 2) ℝ := -(C 2 * X 0 * X 1)

/-- Defining polynomial of the circle `C_a`: `x² - ((a² + 1) / a) x + y² + 1`. -/
def ex8CircleEq (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 2 - (a ^ 2 + 1) / a * z.1 + z.2 ^ 2 + 1

/-- **Harmonic quadruple cross ratio**: for `a ∉ {0, 1, -1}`, the four points `a, 1, a⁻¹, -1` on
`OnePoint ℝ` (ordered `(a, 1, a⁻¹, -1)` so `{a, a⁻¹}` separates `{1, -1}`) have cross ratio `-1`. -/
theorem ex8_harmonic_quadruple {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha_neg1 : a ≠ -1) :
    OnePoint.crossRatio (a : OnePoint ℝ) (1 : ℝ) (a⁻¹ : ℝ) (-1 : ℝ) = ((-1 : ℝ) : OnePoint ℝ) := by
  have h1 : a ≠ (1 : ℝ) := ha1
  have h2 : a ≠ a⁻¹ := fun h ↦ by
    have hsq : a ^ 2 = 1 := by
      calc a ^ 2 = a * a := by ring
        _ = a * a⁻¹ := by rw [← h]
        _ = 1 := mul_inv_cancel₀ ha0
    rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> contradiction
  have h3 : (1 : ℝ) ≠ a⁻¹ := fun h ↦ ha1 (by simpa [eq_comm] using congrArg Inv.inv h)
  have h4 : (-1 : ℝ) ≠ a⁻¹ := fun h ↦ ha_neg1 (by simpa [eq_comm] using congrArg Inv.inv h)
  have ha1' : 1 - a ≠ 0 := sub_ne_zero.mpr h1.symm
  have ha_inv : -1 - a⁻¹ ≠ 0 := sub_ne_zero.mpr h4
  have ha_neg1' : -1 - a ≠ 0 := by
    intro h
    apply ha_neg1
    linarith
  rw [OnePoint.crossRatio_coe h1 h2 h3 h4]
  congr 1
  rw [div_eq_iff (mul_ne_zero ha_inv (sub_ne_zero.mpr h1.symm))]
  field_simp [ha0]
  ring

/-- **Coaxial circle equations and integral curves**: `C_a` has center `((a² + 1)/(2a), 0)` and
radius squared `((a² - 1)/(2a))²`, passes through `(a, 0)` and `(a⁻¹, 0)`, and every regular curve
along `C_a` annihilates `ω = (x² - y² - 1) dx + 2xy dy`. -/
theorem ex8_circle_properties {a : ℝ} (ha0 : a ≠ 0) :
    (∀ z : ℝ × ℝ,
      (z.1 - (a ^ 2 + 1) / (2 * a)) ^ 2 + z.2 ^ 2 = ((a ^ 2 - 1) / (2 * a)) ^ 2 ↔
        ex8CircleEq a z = 0) ∧
    ex8CircleEq a (a, 0) = 0 ∧
    ex8CircleEq a (a⁻¹, 0) = 0 ∧
    (∀ (γ : ℝ → ℝ × ℝ) (t₀ : ℝ),
      DifferentiableAt ℝ γ t₀ →
      (∀ᶠ t in 𝓝 t₀, ex8CircleEq a (γ t) = 0) →
      evalPlane ex8P₁ (γ t₀) * (deriv γ t₀).1 +
        evalPlane ex8P₂ (γ t₀) * (deriv γ t₀).2 = 0) := by
  refine ⟨fun z ↦ ?_, ?_, ?_, fun γ t₀ hγd hcircle ↦ ?_⟩
  · have hid :
        (z.1 - (a ^ 2 + 1) / (2 * a)) ^ 2 + z.2 ^ 2 - ((a ^ 2 - 1) / (2 * a)) ^ 2 =
          ex8CircleEq a z := by
      dsimp [ex8CircleEq]
      field_simp [ha0]
      ring
    rw [← sub_eq_zero, hid]
  · dsimp [ex8CircleEq]
    field_simp [ha0]
    ring
  · dsimp [ex8CircleEq]
    field_simp [ha0]
    ring
  · have hcomp : HasDerivAt (fun t ↦ ex8CircleEq a (γ t))
        ((2 * (γ t₀).1 - (a ^ 2 + 1) / a) * (deriv γ t₀).1 + (2 * (γ t₀).2) * (deriv γ t₀).2)
        t₀ := by
      have h1 : HasDerivAt (fun t ↦ (γ t).1) (deriv γ t₀).1 t₀ :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγd.hasDerivAt)
      have h2 : HasDerivAt (fun t ↦ (γ t).2) (deriv γ t₀).2 t₀ :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hγd.hasDerivAt)
      have hsq1 := h1.fun_pow 2
      have hlin := h1.const_mul ((a ^ 2 + 1) / a)
      have hsq2 := h2.fun_pow 2
      have htot := (((hsq1.fun_sub hlin).fun_add hsq2).add_const 1)
      convert htot using 1
      · funext t
        dsimp [ex8CircleEq]
      · norm_num
        ring
    have hd0 : deriv (fun t ↦ ex8CircleEq a (γ t)) t₀ = 0 := by
      have hcircle' : (fun t ↦ ex8CircleEq a (γ t)) =ᶠ[𝓝 t₀] 0 := hcircle
      rw [hcircle'.deriv_eq, Pi.zero_def, deriv_const]
    have htan : (2 * (γ t₀).1 - (a ^ 2 + 1) / a) * (deriv γ t₀).1 +
        (2 * (γ t₀).2) * (deriv γ t₀).2 = 0 :=
      hcomp.deriv.symm.trans hd0
    have h0 : ex8CircleEq a (γ t₀) = 0 := mem_of_mem_nhds hcircle
    by_cases hx0 : (γ t₀).1 = 0
    · dsimp [ex8CircleEq] at h0
      rw [hx0] at h0
      nlinarith [sq_nonneg (γ t₀).2]
    · have h0' : a * ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2 + 1) = (a ^ 2 + 1) * (γ t₀).1 := by
        dsimp [ex8CircleEq] at h0
        field_simp [ha0] at h0
        linarith
      have hratio : (a ^ 2 + 1) / a = ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2 + 1) / (γ t₀).1 := by
        rw [div_eq_div_iff ha0 hx0]
        linarith [h0']
      rw [hratio] at htan
      have hmul := congrArg (fun r ↦ (γ t₀).1 * r) htan
      simp only [mul_zero] at hmul
      have heq : (γ t₀).1 * ((2 * (γ t₀).1 - ((γ t₀).1 ^ 2 + (γ t₀).2 ^ 2 + 1) / (γ t₀).1) *
          (deriv γ t₀).1 + 2 * (γ t₀).2 * (deriv γ t₀).2) =
          evalPlane ex8P₁ (γ t₀) * (deriv γ t₀).1 + evalPlane ex8P₂ (γ t₀) * (deriv γ t₀).2 := by
        simp only [ex8P₁, ex8P₂, evalPlane_sub, evalPlane_mul, evalPlane_pow,
          evalPlane_C, evalPlane_X_zero, evalPlane_X_one, evalPlane_one]
        field_simp [hx0]
        ring
      linarith

/-- **Non-exactness of `(x² - y² - 1) dx + 2xy dy`**: `ω` is nowhere zero on
`ex8Open = ℝ² \ {(1, 0), (-1, 0)}` and is **not** exact at any point with `y ≠ 0`. -/
theorem ex8_not_exact :
    (∀ p : ℝ × ℝ, p ∈ ex8Open ↔ evalPlane ex8P₁ p ≠ 0 ∨ evalPlane ex8P₂ p ≠ 0) ∧
    (∀ p : ℝ × ℝ, p.2 ≠ 0 →
      fderiv ℝ (evalPlane ex8P₁) p (0, 1) ≠ fderiv ℝ (evalPlane ex8P₂) p (1, 0)) ∧
    ¬ IsExactDiffEqOn (evalPlane ex8P₁) (evalPlane ex8P₂) ex8Open := by
  have hdy₁ : pderiv 1 ex8P₁ = -(2 * X 1) := by
    simp [ex8P₁]
  have hdx₂ : pderiv 0 ex8P₂ = C 2 * X 1 := by
    simp [ex8P₂]
    ring
  refine ⟨fun p ↦ ?_, fun p hp2 ↦ ?_, fun hex ↦ ?_⟩
  · rw [mem_ex8Open_iff]
    simp only [ex8P₁, ex8P₂, evalPlane_sub, evalPlane_mul, evalPlane_pow,
      evalPlane_C, evalPlane_X_zero, evalPlane_X_one, evalPlane_one]
    constructor
    · intro ⟨h1, h2⟩
      by_contra! hboth
      rcases mul_eq_zero.mp hboth.2 with h2x | hy0
      · rcases mul_eq_zero.mp h2x with h20 | hx0
        · exact two_ne_zero h20
        · rw [hx0] at hboth
          nlinarith [sq_nonneg p.2, hboth.1]
      · rw [hy0] at hboth
        have hsq : p.1 ^ 2 = 1 := by linarith [hboth.1]
        rcases sq_eq_one_iff.mp hsq with hx1 | hx1
        · exact h1 (Prod.ext hx1 hy0)
        · exact h2 (Prod.ext hx1 hy0)
    · intro hne
      refine ⟨fun hp1 ↦ ?_, fun hp1 ↦ ?_⟩ <;> (subst hp1; norm_num at hne)
  · rw [fderiv_evalPlane_snd, fderiv_evalPlane_fst, hdy₁, hdx₂]
    simp only [evalPlane_def, map_neg, map_mul, map_ofNat, eval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    intro heq
    apply hp2
    linarith
  · have hp01 : ((0 : ℝ), (1 : ℝ)) ∈ ex8Open := by simp
    have h01 := hex (0, 1) hp01
    rw [fderiv_evalPlane_snd, fderiv_evalPlane_fst, hdy₁, hdx₂] at h01
    simp only [evalPlane_def, map_neg, map_mul, map_ofNat, eval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h01
    norm_num at h01

/-- **Polar curve singularities of `{(x² - y² - 1) dx + 2xy dy, dx}`**: the polar polynomial
`ex8Polar = -2xy` has `(0, 0)` as its **unique** singular point (`curveMultiplicity = 2`), while
every other point on `{xy = 0}` is regular (`curveMultiplicity = 1`). -/
theorem ex8_polar_singular_and_regular :
    ex8P₁ * 1 - ex8P₂ * 0 = ex8P₁ ∧
    ex8P₁ * 0 - ex8P₂ * 1 = ex8Polar ∧
    (∀ p : ℝ × ℝ, 2 ≤ curveMultiplicity ex8Polar p ↔ p = (0, 0)) ∧
    curveMultiplicity ex8Polar (0, 0) = 2 ∧
    (∀ p : ℝ × ℝ, p.1 * p.2 = 0 → p ≠ (0, 0) → curveMultiplicity ex8Polar p = 1) := by
  have hdx : pderiv 0 ex8Polar = -(C 2 * X 1) := by
    simp [ex8Polar]
    ring
  have hdy : pderiv 1 ex8Polar = -(C 2 * X 0) := by
    simp [ex8Polar]
  refine ⟨by ring, by simp [ex8Polar, ex8P₂], fun p ↦ ?_, ?_, fun p hp hp0 ↦ ?_⟩
  · rw [two_le_curveMultiplicity_iff, hdx, hdy]
    simp only [ex8Polar, evalPlane_neg, evalPlane_mul, evalPlane_C, evalPlane_X_zero,
      evalPlane_X_one, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact Prod.ext (by linarith) (by linarith)
    · rintro rfl
      norm_num
  · refine le_antisymm ?_ ?_
    · by_contra! hgt
      have h3 : ((3 : ℕ) : ℕ∞) ≤ ex8Polar.orderAt ![0, 0] := Order.succ_le_of_lt hgt
      rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv] at h3
      have h0 := h3 [0, 1] (by simp)
      simp [ex8Polar] at h0
    · rw [two_le_curveMultiplicity_iff]
      simp [ex8Polar]
  · rw [curveMultiplicity_eq_one_iff, hdx, hdy]
    simp only [ex8Polar, evalPlane_neg, evalPlane_mul, evalPlane_C, evalPlane_X_zero,
      evalPlane_X_one, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, ne_eq]
    refine ⟨mul_eq_zero.mp hp, ?_⟩
    by_contra! hboth
    exact hp0 (Prod.ext (by linarith [hboth.2]) (by linarith [hboth.1]))

/-- **Infinite contact along the common leaf `{x = 0}`**: at any point `(0, y₀)` with `y₀ ≠ 0`,
`γ(t) = (0, y₀ + t)` is a regular integral curve of **both** `ω = (x² - y² - 1) dx + 2xy dy` and
`η = dx`, giving infinite contact order at `(0, y₀)` even though `(0, y₀)` is a regular point
(`mult = 1`) of `{xy = 0}`. -/
theorem ex8_common_axis_contact {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    let γ : ℝ → ℝ × ℝ := fun t ↦ (0, y₀ + t)
    (∀ t : ℝ, evalPlane ex8P₁ (γ t) * (deriv γ t).1 + evalPlane ex8P₂ (γ t) * (deriv γ t).2 = 0) ∧
    (∀ t : ℝ, (1 : ℝ) * (deriv γ t).1 + (0 : ℝ) * (deriv γ t).2 = 0) ∧
    curveContactOrder γ γ 0 0 = ⊤ ∧
    curveMultiplicity ex8Polar (0, y₀) = 1 := by
  intro γ
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · have hd : HasDerivAt γ (0, 1) t :=
      (hasDerivAt_const t 0).prodMk ((hasDerivAt_id t).const_add y₀)
    rw [hd.deriv]
    simp [γ, ex8P₁, ex8P₂]
  · have hd : HasDerivAt γ (0, 1) t :=
      (hasDerivAt_const t 0).prodMk ((hasDerivAt_id t).const_add y₀)
    rw [hd.deriv]
    simp
  · exact curveContactOrder_eq_top_of_eventuallyEq EventuallyEq.rfl
  · exact ex8_polar_singular_and_regular.2.2.2.2 (0, y₀) (by simp)
      (fun h ↦ hy₀ (congrArg Prod.snd h))

/-- **Paracomplex matrix for `ω = (x² - y² - 1) dx + 2xy dy` and `η = dx`**: off `{xy = 0}`,
`webParacomplexMatrix` equals `[[1, 0], [-(x² - y² - 1) / (xy), -1]]`. -/
theorem ex8_paracomplexMatrix_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    webParacomplexMatrix (evalPlane ex8P₁) (evalPlane ex8P₂) (fun _ ↦ 1) (fun _ ↦ 0) (x, y) =
      planarTensorMatrix 1 0 (-(x ^ 2 - y ^ 2 - 1) / (x * y)) (-1) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [webParacomplexMatrix_apply, planarTensorMatrix_apply]
  simp only [ex8P₁, ex8P₂, evalPlane_sub, evalPlane_mul, evalPlane_pow,
    evalPlane_C, evalPlane_X_zero, evalPlane_X_one, evalPlane_one]
  apply Prod.ext <;> dsimp only <;> field_simp [hx, hy] <;> ring

/-- The open subset `{ (x, y) | x ≠ 0 }` where the integrating factor `1 / x²` is defined. -/
def ex8OpenXNeZero : Opens (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | p.1 ≠ 0}
  is_open' := continuous_fst.isOpen_preimage _ isOpen_ne

@[simp, grind =]
theorem mem_ex8OpenXNeZero_iff (p : ℝ × ℝ) : p ∈ ex8OpenXNeZero ↔ p.1 ≠ 0 :=
  Iff.rfl

/-- **Exact integrating factor `1 / x²` on `{x ≠ 0}`**: multiplying `ω` by `μ(x, y) = 1 / x²`
produces the exact `1`-form `((x² - y² - 1) / x²) dx + (2y / x) dy = d(x + (y² + 1) / x)` whose
polar determinant with `η = dx` is `-2y / x`, excluding the vertical axis `{x = 0}`. -/
theorem ex8_integrating_factor :
    let ωt₁ : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 - p.2 ^ 2 - 1) / p.1 ^ 2
    let ωt₂ : ℝ × ℝ → ℝ := fun p ↦ (2 * p.2) / p.1
    let G : ℝ × ℝ → ℝ := fun p ↦ p.1 + (p.2 ^ 2 + 1) / p.1
    ContDiffOn ℝ ∞ ωt₁ ex8OpenXNeZero ∧
    ContDiffOn ℝ ∞ ωt₂ ex8OpenXNeZero ∧
    (∀ p ∈ ex8OpenXNeZero, fderiv ℝ G p (1, 0) = ωt₁ p ∧ fderiv ℝ G p (0, 1) = ωt₂ p) ∧
    IsExactDiffEqOn ωt₁ ωt₂ ex8OpenXNeZero ∧
    (∀ p : ℝ × ℝ, p ∈ ex8OpenXNeZero → (ωt₁ p * 0 - ωt₂ p * 1 = 0 ↔ p.2 = 0)) := by
  intro ωt₁ ωt₂ G
  have hx0 : ∀ p ∈ ex8OpenXNeZero, p.1 ≠ 0 := fun _ hp ↦ hp
  have hx2 : ∀ p ∈ ex8OpenXNeZero, p.1 ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hx0 p hp)
  have h1 : ContDiffOn ℝ ∞ ωt₁ ex8OpenXNeZero :=
    (((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).sub contDiff_const).contDiffOn.div
      (contDiff_fst.pow 2).contDiffOn hx2
  have h2 : ContDiffOn ℝ ∞ ωt₂ ex8OpenXNeZero :=
    ((contDiff_const.mul contDiff_snd).contDiffOn).div contDiff_fst.contDiffOn hx0
  have hG : ∀ p ∈ ex8OpenXNeZero, HasFDerivAt G
      ((ωt₁ p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (ωt₂ p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have hpx : p.1 ≠ 0 := hp
    have hnum : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 ^ 2 + 1)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      convert hs.add_const 1 using 1
      · funext z
        simp only [Pi.mul_apply]
        ring
      · apply ContinuousLinearMap.ext
        intro v
        simp [smul_eq_mul]
        ring
    have hdiv : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.2 ^ 2 + 1) / z.1)
        ((p.1 ^ 2)⁻¹ • (p.1 • ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) -
          (p.2 ^ 2 + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      have hi := (hasFDerivAt_inv hpx).comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
      convert (hnum.mul hi) using 1
      · funext z
        simp only [Function.comp_apply, Pi.mul_apply]
        rw [div_eq_mul_inv]
      · apply ContinuousLinearMap.ext
        intro v
        simp [smul_eq_mul]
        field_simp [hpx]
        ring
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add hdiv).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, ωt₁, ωt₂]
    field_simp [hpx]
    ring
  have hGs : ContDiffOn ℝ ∞ G ex8OpenXNeZero :=
    contDiff_fst.contDiffOn.add
      (((contDiff_snd.pow 2).add contDiff_const).contDiffOn.div contDiff_fst.contDiffOn hx0)
  refine ⟨h1, h2, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [(hG p hp).fderiv]
    simp
  · have hG_at : ContDiffAt ℝ 2 G p := (hGs.contDiffAt (ex8OpenXNeZero.isOpen.mem_nhds hp)).of_le
      (by simp)
    have hsymm := (hG_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hdG : ∀ z ∈ ex8OpenXNeZero, fderiv ℝ G z =
        (ωt₁ z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (ωt₂ z) • ContinuousLinearMap.snd ℝ ℝ ℝ := fun z hz ↦ (hG z hz).fderiv
    have hfst : (fun z ↦ fderiv ℝ G z (1, 0)) =ᶠ[𝓝 p] ωt₁ := by
      filter_upwards [ex8OpenXNeZero.isOpen.mem_nhds hp] with z hz
      rw [hdG z hz]
      simp
    have hsnd : (fun z ↦ fderiv ℝ G z (0, 1)) =ᶠ[𝓝 p] ωt₂ := by
      filter_upwards [ex8OpenXNeZero.isOpen.mem_nhds hp] with z hz
      rw [hdG z hz]
      simp
    have hw1 : fderiv ℝ ωt₁ p (0, 1) = fderiv ℝ (fun z ↦ fderiv ℝ G z (1, 0)) p (0, 1) := by
      rw [hfst.fderiv_eq]
    have hw2 : fderiv ℝ ωt₂ p (1, 0) = fderiv ℝ (fun z ↦ fderiv ℝ G z (0, 1)) p (1, 0) := by
      rw [hsnd.fderiv_eq]
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ G) p :=
      (hG_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have h10 : fderiv ℝ (fun z ↦ fderiv ℝ G z (1, 0)) p (0, 1) =
        fderiv ℝ (fderiv ℝ G) p (0, 1) (1, 0) := by
      have h := (hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).fderiv
      rw [h]
      simp
    have h01 : fderiv ℝ (fun z ↦ fderiv ℝ G z (0, 1)) p (1, 0) =
        fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1) := by
      have h := (hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)).fderiv
      rw [h]
      simp
    rw [hw1, hw2, h10, h01, hsymm]
  · simp only [ωt₂, mul_zero, zero_sub, mul_one, neg_eq_zero, div_eq_zero_iff, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, or_iff_left hp]

end Example8

/-! ### 4. Section 4: Conclusions -/

section Conclusions

/-- **Planar equivalence of vector fields, `1`-forms, distributions, and foliations**: on any
planar open set `U`, a smooth nowhere-zero vector field `(X₁, X₂)` defines a smooth nowhere-zero
`1`-form `-X₂ dx + X₁ dy` whose kernel equals `span {X}` at every point (and thus yields a smooth
rank-`1` foliation); conversely, any smooth rank-`1` foliation is locally near every point the
kernel of a smooth nowhere-zero exact `1`-form `dG`. -/
theorem planar_local_equivalence_vectorField_oneForm_foliation {U : Opens (ℝ × ℝ)}
    {X₁ X₂ : ℝ × ℝ → ℝ} (hX₁ : ContDiffOn ℝ ∞ X₁ U) (hX₂ : ContDiffOn ℝ ∞ X₂ U)
    (hXne : ∀ p ∈ U, X₁ p ≠ 0 ∨ X₂ p ≠ 0) :
    let ω₁ : ℝ × ℝ → ℝ := fun p ↦ -X₂ p
    let ω₂ : ℝ × ℝ → ℝ := fun p ↦ X₁ p
    let hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0 := fun p hp ↦
      (hXne p hp).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl (neg_ne_zero.mpr h))
    let ℱ := foliationOfPlanarOneForm U ω₁ ω₂ hX₂.neg hX₁ hωne
    (∀ p : U, ℱ.distribution p =
        Submodule.span ℝ {(openPlaneTangentEquiv p).symm (X₁ p.1, X₂ p.1)}) ∧
      (∀ p₀ : U, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ U ∧ p₀.1 ∈ V ∧
        ∃ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G V ∧
          ∀ q : U, q.1 ∈ V → fderiv ℝ G q.1 ≠ 0 ∧
            ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q,
              v ∈ ℱ.distribution q ↔ fderiv ℝ G q.1 (openPlaneTangentEquiv q v) = 0) := by
  intro ω₁ ω₂ hωne ℱ
  refine ⟨fun p ↦ ?_, fun p₀ ↦ exists_local_submersion_of_foliation ℱ p₀⟩
  rw [foliationOfPlanarOneForm_distribution,
    ker_planarOneForm_eq_span_dualVectorField U ω₁ ω₂ (hωne p.1 p.2)]
  have hvec : (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) =
      -((openPlaneTangentEquiv p).symm (X₁ p.1, X₂ p.1)) := by
    rw [← map_neg]
    rfl
  rw [hvec]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ rfl
    exact neg_mem (Submodule.mem_span_singleton_self _)
  · rintro _ rfl
    have hmem := neg_mem (Submodule.mem_span_singleton_self (R := ℝ)
      (-((openPlaneTangentEquiv p).symm (X₁ p.1, X₂ p.1))))
    rwa [neg_neg] at hmem

/-- **Paracomplex structure with rank-`1` smooth eigenspaces yields a 2-web**: given any smooth
almost paracomplex structure `F` on `U ⊆ ℝ × ℝ` whose `+1` and `-1` eigendistributions are smooth
of rank `1`, they form a regular 2-web on `U`. -/
theorem twoWeb_of_rankOneParacomplex {U : Opens (ℝ × ℝ)}
    (F : SmoothAlmostParacomplexStructure 𝓘(ℝ, ℝ × ℝ) U)
    (hPos : IsContMDiffDistribution 𝓘(ℝ, ℝ × ℝ) ∞ 1 F.posEigenSubmodule)
    (hNeg : IsContMDiffDistribution 𝓘(ℝ, ℝ × ℝ) ∞ 1 F.negEigenSubmodule) :
    let ℱ₁ := foliationOfRankOne (n := ∞) (by norm_num : (1 : ℕ∞ω) ≤ ∞) F.posEigenSubmodule hPos
    let ℱ₂ := foliationOfRankOne (n := ∞) (by norm_num : (1 : ℕ∞ω) ≤ ∞) F.negEigenSubmodule hNeg
    IsTwoWeb ℱ₁ ℱ₂ := by
  intro _ _ p
  exact F.isCompl_eigenSubmodules p

/-- **Local existence of an integrating factor**: around every point `p₀ ∈ U` where a smooth
`1`-form `ω = ω₁ dx + ω₂ dy` is nowhere zero, there exist an open neighborhood `V ⊆ U` of `p₀`,
a smooth nonvanishing integrating factor `μ`, and a smooth potential `G` on `V` such that
`μ ω = dG` is exact on `V`. -/
theorem exists_local_integratingFactor_of_planarOneForm {U : Opens (ℝ × ℝ)}
    {ω₁ ω₂ : ℝ × ℝ → ℝ} (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0) (p₀ : U) :
    ∃ V : Opens (ℝ × ℝ), (V : Set (ℝ × ℝ)) ⊆ U ∧ p₀.1 ∈ V ∧
      ∃ μ G : ℝ × ℝ → ℝ,
        ContDiffOn ℝ ∞ μ V ∧ ContDiffOn ℝ ∞ G V ∧
        (∀ p ∈ V, μ p ≠ 0) ∧
        (∀ p ∈ V, fderiv ℝ G p (1, 0) = μ p * ω₁ p ∧ fderiv ℝ G p (0, 1) = μ p * ω₂ p) ∧
        IsExactDiffEqOn (fun p ↦ μ p * ω₁ p) (fun p ↦ μ p * ω₂ p) V := by
  obtain ⟨V₀, hV₀open, hV₀U, hp₀V₀, G, hGsmooth, hG⟩ :=
    exists_local_submersion_of_foliation (foliationOfPlanarOneForm U ω₁ ω₂ h₁ h₂ hne) p₀
  have hGprop : ∀ z ∈ V₀, fderiv ℝ G z ≠ 0 ∧
      fderiv ℝ G z (1, 0) * (-ω₂ z) + fderiv ℝ G z (0, 1) * ω₁ z = 0 := by
    intro z hzV₀
    let q : U := ⟨z, hV₀U hzV₀⟩
    obtain ⟨hqne, hqiff⟩ := hG q hzV₀
    refine ⟨hqne, ?_⟩
    have hv : (openPlaneTangentEquiv q).symm (dualVectorField ω₁ ω₂ z) ∈
        (foliationOfPlanarOneForm U ω₁ ω₂ h₁ h₂ hne).distribution q := by
      rw [foliationOfPlanarOneForm_distribution]
      exact dualVectorField_mem_ker U ω₁ ω₂ q
    have h0 := (hqiff _).mp hv
    rw [ContinuousLinearEquiv.apply_symm_apply, dualVectorField_def] at h0
    have hsplit : (-ω₂ z, ω₁ z) = (-ω₂ z) • (1, 0) + (ω₁ z) • (0, 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    linarith
  have hderiv_nz (z : ℝ × ℝ) (hz : z ∈ V₀) :
      fderiv ℝ G z (1, 0) ≠ 0 ∨ fderiv ℝ G z (0, 1) ≠ 0 := by
    by_contra! hboth
    apply (hGprop z hz).1
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hboth.1, hboth.2]
    simp
  have hg_cont : ContDiffOn ℝ ∞ G V₀ := hGsmooth
  have hexact_from_pot (V : Opens (ℝ × ℝ)) (hVV₀ : (V : Set (ℝ × ℝ)) ⊆ V₀) (μ : ℝ × ℝ → ℝ)
      (hGx : ∀ p ∈ V, fderiv ℝ G p (1, 0) = μ p * ω₁ p)
      (hGy : ∀ p ∈ V, fderiv ℝ G p (0, 1) = μ p * ω₂ p) :
      IsExactDiffEqOn (fun p ↦ μ p * ω₁ p) (fun p ↦ μ p * ω₂ p) V := by
    intro p hp
    have hG_at : ContDiffAt ℝ 2 G p :=
      ((hGsmooth.mono hVV₀).contDiffAt (V.isOpen.mem_nhds hp)).of_le (by simp)
    have hsymm := (hG_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ G) p :=
      (hG_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hfst : (fun z ↦ μ z * ω₁ z) =ᶠ[𝓝 p] fun z ↦ fderiv ℝ G z (1, 0) := by
      filter_upwards [V.isOpen.mem_nhds hp] with z hz
      exact (hGx z hz).symm
    have hsnd : (fun z ↦ μ z * ω₂ z) =ᶠ[𝓝 p] fun z ↦ fderiv ℝ G z (0, 1) := by
      filter_upwards [V.isOpen.mem_nhds hp] with z hz
      exact (hGy z hz).symm
    have h10 : fderiv ℝ (fun z ↦ fderiv ℝ G z (1, 0)) p (0, 1) =
        fderiv ℝ (fderiv ℝ G) p (0, 1) (1, 0) := by
      have h := (hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).fderiv
      rw [h]
      simp
    have h01 : fderiv ℝ (fun z ↦ fderiv ℝ G z (0, 1)) p (1, 0) =
        fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1) := by
      have h := (hd_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)).fderiv
      rw [h]
      simp
    rw [hfst.fderiv_eq, hsnd.fderiv_eq, h10, h01, hsymm]
  rcases hne p₀.1 p₀.2 with hω1 | hω2
  · let V : Opens (ℝ × ℝ) :=
      { carrier := {z ∈ V₀ | ω₁ z ≠ 0}
        is_open' := (h₁.mono hV₀U).continuousOn.isOpen_inter_preimage hV₀open isOpen_ne }
    have hVV₀ : (V : Set (ℝ × ℝ)) ⊆ V₀ := fun _ hz ↦ hz.1
    have hVU : (V : Set (ℝ × ℝ)) ⊆ U := hVV₀.trans hV₀U
    have hp₀V : p₀.1 ∈ V := ⟨hp₀V₀, hω1⟩
    let μ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z (1, 0) / ω₁ z
    have hGs : ContDiffOn ℝ ∞ G V := hGsmooth.mono hVV₀
    have hfd_s : ContDiffOn ℝ ∞ (fderiv ℝ G) V := by
      intro z hz
      exact ((hGs.contDiffAt (V.isOpen.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
    have hGx_s : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ G z (1, 0)) V :=
      hfd_s.clm_apply contDiffOn_const
    have hμ_s : ContDiffOn ℝ ∞ μ V := hGx_s.div (h₁.mono hVU) (fun _ hz ↦ hz.2)
    have hμ_ne : ∀ z ∈ V, μ z ≠ 0 := fun z hz ↦ by
      intro h0
      have hfx0 : fderiv ℝ G z (1, 0) = 0 := (div_eq_zero_iff.mp h0).resolve_right hz.2
      have h0' := (hGprop z hz.1).2
      rw [hfx0, zero_mul, zero_add] at h0'
      have hfy0 : fderiv ℝ G z (0, 1) = 0 := (mul_eq_zero.mp h0').resolve_right hz.2
      rcases hderiv_nz z hz.1 with h | h <;> contradiction
    have hGx : ∀ z ∈ V, fderiv ℝ G z (1, 0) = μ z * ω₁ z := fun z hz ↦ by
      dsimp [μ]
      exact (div_mul_cancel₀ _ hz.2).symm
    have hGy : ∀ z ∈ V, fderiv ℝ G z (0, 1) = μ z * ω₂ z := fun z hz ↦ by
      have h0' := (hGprop z hz.1).2
      dsimp [μ]
      field_simp [hz.2]
      linarith
    exact ⟨V, hVU, hp₀V, μ, G, hμ_s, hGs, hμ_ne, fun z hz ↦ ⟨hGx z hz, hGy z hz⟩,
      hexact_from_pot V hVV₀ μ hGx hGy⟩
  · let V : Opens (ℝ × ℝ) :=
      { carrier := {z ∈ V₀ | ω₂ z ≠ 0}
        is_open' := (h₂.mono hV₀U).continuousOn.isOpen_inter_preimage hV₀open isOpen_ne }
    have hVV₀ : (V : Set (ℝ × ℝ)) ⊆ V₀ := fun _ hz ↦ hz.1
    have hVU : (V : Set (ℝ × ℝ)) ⊆ U := hVV₀.trans hV₀U
    have hp₀V : p₀.1 ∈ V := ⟨hp₀V₀, hω2⟩
    let μ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z (0, 1) / ω₂ z
    have hGs : ContDiffOn ℝ ∞ G V := hGsmooth.mono hVV₀
    have hfd_s : ContDiffOn ℝ ∞ (fderiv ℝ G) V := by
      intro z hz
      exact ((hGs.contDiffAt (V.isOpen.mem_nhds hz)).fderiv_right (by simp)).contDiffWithinAt
    have hGy_s : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ G z (0, 1)) V :=
      hfd_s.clm_apply contDiffOn_const
    have hμ_s : ContDiffOn ℝ ∞ μ V := hGy_s.div (h₂.mono hVU) (fun _ hz ↦ hz.2)
    have hμ_ne : ∀ z ∈ V, μ z ≠ 0 := fun z hz ↦ by
      intro h0
      have hfy0 : fderiv ℝ G z (0, 1) = 0 := (div_eq_zero_iff.mp h0).resolve_right hz.2
      have h0' := (hGprop z hz.1).2
      rw [hfy0, zero_mul, add_zero] at h0'
      have hfx0 : fderiv ℝ G z (1, 0) = 0 :=
        (mul_eq_zero.mp h0').resolve_right (neg_ne_zero.mpr hz.2)
      rcases hderiv_nz z hz.1 with h | h <;> contradiction
    have hGx : ∀ z ∈ V, fderiv ℝ G z (1, 0) = μ z * ω₁ z := fun z hz ↦ by
      have h0' := (hGprop z hz.1).2
      dsimp [μ]
      field_simp [hz.2]
      linarith
    have hGy : ∀ z ∈ V, fderiv ℝ G z (0, 1) = μ z * ω₂ z := fun z hz ↦ by
      dsimp [μ]
      exact (div_mul_cancel₀ _ hz.2).symm
    exact ⟨V, hVU, hp₀V, μ, G, hμ_s, hGs, hμ_ne, fun z hz ↦ ⟨hGx z hz, hGy z hz⟩,
      hexact_from_pot V hVV₀ μ hGx hGy⟩

/-- **Non-uniqueness of recovering `1`-forms from a paracomplex structure**: distinct pairs of
nowhere-zero `1`-forms `(dx, dy)` and `(2 dx, 3 dy)` produce the exact same paracomplex structure
on `ℝ²`. -/
theorem paracomplexOfPlanarCoeffs_not_injective :
    let h1 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (⊤ : Opens (ℝ × ℝ)) := contDiffOn_const
    let h0 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (⊤ : Opens (ℝ × ℝ)) := contDiffOn_const
    let h2 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ (2 : ℝ)) (⊤ : Opens (ℝ × ℝ)) := contDiffOn_const
    let h3 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ ↦ (3 : ℝ)) (⊤ : Opens (ℝ × ℝ)) := contDiffOn_const
    paracomplexOfPlanarCoeffs ⊤ (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 3)
        h2 h0 h0 h3 (fun _ _ ↦ by norm_num) =
      paracomplexOfPlanarCoeffs ⊤ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
        h1 h0 h0 h1 (fun _ _ ↦ by norm_num) := by
  intro h1 h0 h2 h3
  ext p v
  apply (openPlaneTangentEquiv p).injective
  change openPlaneTangentEquiv p
      (paracomplexOfPlanarCoeffs ⊤ (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 3)
        h2 h0 h0 h3 _ p v) =
    openPlaneTangentEquiv p
      (paracomplexOfPlanarCoeffs ⊤ (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
        h1 h0 h0 h1 _ p v)
  rw [openPlaneTangentEquiv_paracomplexOfPlanarCoeffs,
    openPlaneTangentEquiv_paracomplexOfPlanarCoeffs]
  have hsm := congrArg (fun M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ M (openPlaneTangentEquiv p v))
    (webParacomplexMatrix_smul (fun _ ↦ 2) (fun _ ↦ 3)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (p := p.1)
      (by norm_num) (by norm_num))
  simpa using hsm

end Conclusions

end Papers.arxiv_1304_5772.SingularTwoWeb
