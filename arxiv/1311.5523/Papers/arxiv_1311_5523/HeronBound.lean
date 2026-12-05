module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexisz Tamás Gaál, "Long range order in a hard disk model in statistical mechanics",
arXiv:1311.5523 (v1), https://arxiv.org/abs/1311.5523, DOI: 10.1214/ECP.v19-3047.
Original paper copyright (c) 2013 Alexisz Tamás Gaál, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Heron's Formula and Area Deviation Bounds

This module formalizes Heron's formula for the area of a planar triangle in terms of its
side lengths, relates it to the Euclidean cross-product determinant formula, and establishes
the linear and quadratic side-length deviation bounds around the unit equilateral triangle.

## Main declarations

- `heronArea`: Heron's area formula as a function of three side lengths.
- `heronArea_equilateral`: the unit equilateral triangle has area `√3 / 4`.
- `heronArea_eq_half_abs_det`: agreement of Heron's formula with half the
  absolute determinant for vectors in `EuclideanSpace ℝ (Fin 2)`.
- `AreaLinearLowerBound`: predicate expressing the linear area-deviation
  lower bound on `(1, 1 + ε)^3`.
- `exists_pos_areaLinearLowerBound`: existence of `ε ∈ (0, 1]` satisfying
  the linear area-deviation lower bound.
- `sum_sq_sub_one_le_of_areaLinearLowerBound`: quadratic side-length
  deviation bound in terms of the area excess.

## Source correspondence

Corresponds to Section 5 (proof of `\label{thm1}`, equations `\label{heron}`,
and `\label{area}`) of arXiv:1311.5523v1.
-/

@[expose] public section

namespace Papers.arxiv_1311_5523

/-- Heron's formula for the area of a triangle with side lengths `a₁`, `a₂`, `a₃`. -/
noncomputable def heronArea (a₁ a₂ a₃ : ℝ) : ℝ :=
  (1 / 4) * √((a₁ + a₂ + a₃) * (-a₁ + a₂ + a₃) * (a₁ - a₂ + a₃) * (a₁ + a₂ - a₃))

/-- Definitional unfolding lemma for `heronArea`. -/
theorem heronArea_def (a₁ a₂ a₃ : ℝ) :
    heronArea a₁ a₂ a₃ =
      (1 / 4) * √((a₁ + a₂ + a₃) * (-a₁ + a₂ + a₃) * (a₁ - a₂ + a₃) * (a₁ + a₂ - a₃)) := by
  rfl

/-- `heronArea` is always nonnegative. -/
theorem heronArea_nonneg (a₁ a₂ a₃ : ℝ) : 0 ≤ heronArea a₁ a₂ a₃ := by
  rw [heronArea_def]
  positivity

/-- The unit equilateral triangle has Heron area `√3 / 4`. -/
@[simp, grind =]
theorem heronArea_equilateral : heronArea 1 1 1 = √3 / 4 := by
  rw [heronArea_def]
  have h : (1 + 1 + 1 : ℝ) * (-1 + 1 + 1) * (1 - 1 + 1) * (1 + 1 - 1) = 3 := by norm_num
  rw [h]
  ring

/-- Heron's formula for the triangle spanned by two vectors `u, v ∈ EuclideanSpace ℝ (Fin 2)`
equals half the absolute value of their `2 × 2` determinant. -/
theorem heronArea_eq_half_abs_det (u v : EuclideanSpace ℝ (Fin 2)) :
    heronArea ‖u‖ ‖v‖ ‖u - v‖ = (1 / 2) * |u 0 * v 1 - u 1 * v 0| := by
  rw [heronArea_def]
  have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have huv : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hrad :
      (‖u‖ + ‖v‖ + ‖u - v‖) * (-‖u‖ + ‖v‖ + ‖u - v‖) *
          (‖u‖ - ‖v‖ + ‖u - v‖) * (‖u‖ + ‖v‖ - ‖u - v‖) =
        (2 * (u 0 * v 1 - u 1 * v 0)) ^ 2 := by
    have hpoly :
        (‖u‖ + ‖v‖ + ‖u - v‖) * (-‖u‖ + ‖v‖ + ‖u - v‖) *
            (‖u‖ - ‖v‖ + ‖u - v‖) * (‖u‖ + ‖v‖ - ‖u - v‖) =
          4 * ‖u‖ ^ 2 * ‖v‖ ^ 2 - (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) ^ 2 := by
      ring
    rw [hpoly, hu, hv, huv]
    ring
  rw [hrad, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The linear area-deviation lower bound on `(1, 1 + ε)^3`: for all side lengths
`a₁, a₂, a₃ ∈ (1, 1 + ε)`, the area excess over the unit equilateral triangle dominates
`(1 / (4 * √3)) * ((a₁ - 1) + (a₂ - 1) + (a₃ - 1))`. -/
def AreaLinearLowerBound (ε : ℝ) : Prop :=
  ∀ a₁ a₂ a₃ : ℝ,
    1 < a₁ → a₁ < 1 + ε →
    1 < a₂ → a₂ < 1 + ε →
    1 < a₃ → a₃ < 1 + ε →
      (1 / (4 * √3)) * ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) ≤ heronArea a₁ a₂ a₃ - √3 / 4

/-- Definitional unfolding lemma for `AreaLinearLowerBound`. -/
theorem areaLinearLowerBound_def (ε : ℝ) :
    AreaLinearLowerBound ε ↔
      ∀ a₁ a₂ a₃ : ℝ,
        1 < a₁ → a₁ < 1 + ε →
        1 < a₂ → a₂ < 1 + ε →
        1 < a₃ → a₃ < 1 + ε →
          (1 / (4 * √3)) * ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) ≤ heronArea a₁ a₂ a₃ - √3 / 4 := by
  rfl

/-- Polynomial lower bound on the squared Heron radicand relative to the linear approximation
for `x₁, x₂, x₃ ∈ (0, 1 / 20)`. -/
private lemma heron_radicand_ge_linear_sq {x₁ x₂ x₃ : ℝ}
    (hx₁₀ : 0 < x₁) (hx₁ : x₁ < 1 / 20)
    (hx₂₀ : 0 < x₂) (hx₂ : x₂ < 1 / 20)
    (hx₃₀ : 0 < x₃) (hx₃ : x₃ < 1 / 20) :
    (√3 + (x₁ + x₂ + x₃) / √3) ^ 2 ≤
      (3 + x₁ + x₂ + x₃) * (1 - x₁ + x₂ + x₃) *
        (1 + x₁ - x₂ + x₃) * (1 + x₁ + x₂ - x₃) := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ne : √3 ≠ 0 := ne_of_gt hsqrt3_pos
  have hlhs : (√3 + (x₁ + x₂ + x₃) / √3) ^ 2 =
      3 + 2 * (x₁ + x₂ + x₃) + (x₁ + x₂ + x₃) ^ 2 / 3 := by
    field_simp [hsqrt3_ne]
    rw [hsq3]
    ring
  have hdiff :
      (3 + x₁ + x₂ + x₃) * (1 - x₁ + x₂ + x₃) *
          (1 + x₁ - x₂ + x₃) * (1 + x₁ + x₂ - x₃) -
        (3 + 2 * (x₁ + x₂ + x₃) + (x₁ + x₂ + x₃) ^ 2 / 3) =
      2 * (x₁ + x₂ + x₃) - (7 / 3) * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) +
        (22 / 3) * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) -
        4 * (x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3) +
        4 * (x₁ * x₂ * (x₁ + x₂) + x₂ * x₃ * (x₂ + x₃) + x₃ * x₁ * (x₃ + x₁)) -
        (x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) +
        2 * (x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 2 * x₃ ^ 2 + x₃ ^ 2 * x₁ ^ 2) := by
    ring
  have hpos_p : 0 ≤ x₁ * x₂ + x₂ * x₃ + x₃ * x₁ := by positivity
  have hpos_mix :
      0 ≤ x₁ * x₂ * (x₁ + x₂) + x₂ * x₃ * (x₂ + x₃) + x₃ * x₁ * (x₃ + x₁) := by
    positivity
  have hpos_cross : 0 ≤ x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 2 * x₃ ^ 2 + x₃ ^ 2 * x₁ ^ 2 := by
    positivity
  have hpow (t : ℝ) (ht0 : 0 < t) (ht : t < 1 / 20) :
      (7 / 3) * t ^ 2 + 4 * t ^ 3 + t ^ 4 ≤ t := by
    have ht_nonneg : 0 ≤ t := le_of_lt ht0
    have h_sq : t ^ 2 ≤ (1 / 20) * t := by
      simpa [sq, mul_comm] using mul_le_mul_of_nonneg_right (le_of_lt ht) ht_nonneg
    have h_cu : t ^ 3 ≤ (1 / 400) * t := by
      calc
        t ^ 3 = t * t ^ 2 := by ring
        _ ≤ (1 / 20) * ((1 / 20) * t) :=
          mul_le_mul (le_of_lt ht) h_sq (sq_nonneg t) (by norm_num)
        _ = (1 / 400) * t := by ring
    have h_qu : t ^ 4 ≤ (1 / 8000) * t := by
      calc
        t ^ 4 = t * t ^ 3 := by ring
        _ ≤ (1 / 20) * ((1 / 400) * t) :=
          mul_le_mul (le_of_lt ht) h_cu (by positivity) (by norm_num)
        _ = (1 / 8000) * t := by ring
    linarith
  have h1 := hpow x₁ hx₁₀ hx₁
  have h2 := hpow x₂ hx₂₀ hx₂
  have h3 := hpow x₃ hx₃₀ hx₃
  rw [hlhs]
  linarith

/-- There exists `ε ∈ (0, 1]` satisfying the linear area-deviation lower bound
`AreaLinearLowerBound ε`. -/
theorem exists_pos_areaLinearLowerBound :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ AreaLinearLowerBound ε := by
  refine ⟨1 / 20, by norm_num, by norm_num, ?_⟩
  rw [areaLinearLowerBound_def]
  intro a₁ a₂ a₃ ha₁₀ ha₁ ha₂₀ ha₂ ha₃₀ ha₃
  have hx₁₀ : 0 < a₁ - 1 := by linarith
  have hx₁ : a₁ - 1 < 1 / 20 := by linarith
  have hx₂₀ : 0 < a₂ - 1 := by linarith
  have hx₂ : a₂ - 1 < 1 / 20 := by linarith
  have hx₃₀ : 0 < a₃ - 1 := by linarith
  have hx₃ : a₃ - 1 < 1 / 20 := by linarith
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hbase_nonneg : 0 ≤ √3 + ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) / √3 := by positivity
  have hrad_ge := heron_radicand_ge_linear_sq hx₁₀ hx₁ hx₂₀ hx₂ hx₃₀ hx₃
  have hrad_eq :
      (a₁ + a₂ + a₃) * (-a₁ + a₂ + a₃) * (a₁ - a₂ + a₃) * (a₁ + a₂ - a₃) =
        (3 + (a₁ - 1) + (a₂ - 1) + (a₃ - 1)) * (1 - (a₁ - 1) + (a₂ - 1) + (a₃ - 1)) *
          (1 + (a₁ - 1) - (a₂ - 1) + (a₃ - 1)) * (1 + (a₁ - 1) + (a₂ - 1) - (a₃ - 1)) := by
    ring
  have hsqrt_le :
      √3 + ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) / √3 ≤
        √((a₁ + a₂ + a₃) * (-a₁ + a₂ + a₃) * (a₁ - a₂ + a₃) * (a₁ + a₂ - a₃)) := by
    rw [hrad_eq]
    calc
      √3 + ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) / √3 =
          √((√3 + ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) / √3) ^ 2) :=
        (Real.sqrt_sq hbase_nonneg).symm
      _ ≤ √((3 + (a₁ - 1) + (a₂ - 1) + (a₃ - 1)) *
          (1 - (a₁ - 1) + (a₂ - 1) + (a₃ - 1)) *
          (1 + (a₁ - 1) - (a₂ - 1) + (a₃ - 1)) *
          (1 + (a₁ - 1) + (a₂ - 1) - (a₃ - 1))) :=
        Real.sqrt_le_sqrt hrad_ge
  rw [heronArea_def]
  have h4 :
      (1 / (4 * √3)) * ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) + √3 / 4 =
        (1 / 4) * (√3 + ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) / √3) := by
    ring
  linarith

/-- Quadratic side-length deviation bound from the linear area-deviation lower bound:
for `a₁, a₂, a₃ ∈ (1, 1 + ε)` under `AreaLinearLowerBound ε`, the sum of squared
deviations `(aᵢ - 1)^2` is bounded by `4 * √3 * ε * (heronArea a₁ a₂ a₃ - √3 / 4)`. -/
theorem sum_sq_sub_one_le_of_areaLinearLowerBound
    {ε a₁ a₂ a₃ : ℝ} (hε : 0 < ε) (hlin : AreaLinearLowerBound ε)
    (ha₁₀ : 1 < a₁) (ha₁ : a₁ < 1 + ε)
    (ha₂₀ : 1 < a₂) (ha₂ : a₂ < 1 + ε)
    (ha₃₀ : 1 < a₃) (ha₃ : a₃ < 1 + ε) :
    (a₁ - 1) ^ 2 + (a₂ - 1) ^ 2 + (a₃ - 1) ^ 2 ≤
      4 * √3 * ε * (heronArea a₁ a₂ a₃ - √3 / 4) := by
  have hbound := (areaLinearLowerBound_def ε).mp hlin a₁ a₂ a₃ ha₁₀ ha₁ ha₂₀ ha₂ ha₃₀ ha₃
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h4s_pos : 0 < 4 * √3 := by positivity
  have h1 : (a₁ - 1) ^ 2 ≤ ε * (a₁ - 1) := by nlinarith
  have h2 : (a₂ - 1) ^ 2 ≤ ε * (a₂ - 1) := by nlinarith
  have h3 : (a₃ - 1) ^ 2 ≤ ε * (a₃ - 1) := by nlinarith
  have hsum :
      (a₁ - 1) ^ 2 + (a₂ - 1) ^ 2 + (a₃ - 1) ^ 2 ≤
        ε * ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) := by
    linarith
  have hmul :
      (a₁ - 1) + (a₂ - 1) + (a₃ - 1) ≤
        4 * √3 * (heronArea a₁ a₂ a₃ - √3 / 4) := by
    have h4s_ne : 4 * √3 ≠ 0 := ne_of_gt h4s_pos
    have := mul_le_mul_of_nonneg_left hbound (le_of_lt h4s_pos)
    have hcancel : 4 * √3 * ((1 / (4 * √3)) * ((a₁ - 1) + (a₂ - 1) + (a₃ - 1))) =
        (a₁ - 1) + (a₂ - 1) + (a₃ - 1) := by
      field_simp [h4s_ne]
    linarith
  calc
    (a₁ - 1) ^ 2 + (a₂ - 1) ^ 2 + (a₃ - 1) ^ 2
        ≤ ε * ((a₁ - 1) + (a₂ - 1) + (a₃ - 1)) := hsum
    _ ≤ ε * (4 * √3 * (heronArea a₁ a₂ a₃ - √3 / 4)) :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt hε)
    _ = 4 * √3 * ε * (heronArea a₁ a₂ a₃ - √3 / 4) := by ring

end Papers.arxiv_1311_5523

end
