module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Camci, Levent Kula, Mesut Altinok,
   "On Spherical Slant Helices in Euclidean 3-Space", arXiv:1308.5532,
   https://arxiv.org/abs/1308.5532. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1308_5532.Properties

import Papers.arxiv_1308_5532.Projection
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5 Examples and Source Discrepancy Disproofs

This module formalizes Section 5 (Examples 5.1, 5.2, and 5.3) of *On Spherical Slant Helices in
Euclidean 3-Space* (`arXiv:1308.5532`) by Çetin Camcı, Levent Kula, and Mesut Altınok in
`EuclideanSpace ℝ (Fin 3)`, together with smooth-curve disproofs of the algebraic/sign
discrepancies in Examples 5.1, 5.3, and Theorem 4.2:

- **Example 5.1** ($a = 1, A = 1, B = 0$): repaired curve `example1Curve`
  (`= slantHelixParam 1 1 0`), Frenet apparatus `example1T`/`example1N`/`example1B`
  (`frenet_example1Curve`), proper slant-helix property (`isProperSlantHelixOn_example1Curve`),
  non-periodicity (`not_periodic_example1Curve`), and self-intersection
  (`exists_selfIntersection_example1Curve`). Smooth disproofs of the literally printed
  $z$-coordinate (`example1CurvePaperLit_not_unitSphere`), the swapped $T_2$-component
  (`example1TPaperLit_norm_ne_one`, `example1TPaperLit_ne_curveTangent`), the $\sigma = -1$ sign
  (`normalGeodesicCurvature_example1Curve_ne_neg_one`), and the unsigned Theorem 4.2 torsion and
  $\sigma^Y = \sigma$ formulas on the time-reversed curve `example1CurveRev`
  (`sabbanBinormal_example1CurveRev_disproof`).
- **Example 5.2** ($a = 2, 3, 4$, $A = 1, B = 0$): proper spherical slant-helix property,
  $\kappa > 1$, and Sabban indicatrix preservation for all $a \ge 1$
  (`isProperSlantHelixOn_slantHelixParam_one_zero`), and irrational non-periodicity for
  $a = 2, 3, 4$ (`not_periodic_example2_curves`).
- **Example 5.3** (Sabban indicatrix of Example 5.1, $a = 1, A = 0, B = 1$): repaired curve
  `example3YCurve` (`= slantHelixParam 1 0 1`), identification with `sabbanBinormal example1Curve`
  on $(0, \pi / 2)$ (`sabbanBinormal_example1Curve_eq_pos`) and with the printed antipodal curve
  `example3YCurvePaperLit` (`= -example3YCurve = slantHelixParam 1 0 (-1)`) on $(-\pi / 2, 0)$
  (`sabbanBinormal_example1Curve_eq_neg`, `example3YCurvePaperLit_ne_sabbanBinormal`), Frenet
  apparatus (`frenet_example3YCurve`, `frenet_example3YCurvePaperLit`), and proper slant-helix
  property (`isProperSlantHelixOn_example3YCurve`).

## Main declarations

- `Papers.arxiv_1308_5532.example1Curve`, `Papers.arxiv_1308_5532.example1CurvePaperLit`,
  `Papers.arxiv_1308_5532.example1T`, `Papers.arxiv_1308_5532.example1TPaperLit`,
  `Papers.arxiv_1308_5532.example1N`, `Papers.arxiv_1308_5532.example1B`,
  `Papers.arxiv_1308_5532.example1CurveRev`.
- `Papers.arxiv_1308_5532.frenet_example1Curve`,
  `Papers.arxiv_1308_5532.isProperSlantHelixOn_example1Curve`,
  `Papers.arxiv_1308_5532.not_periodic_example1Curve`,
  `Papers.arxiv_1308_5532.exists_selfIntersection_example1Curve`,
  `Papers.arxiv_1308_5532.example1CurvePaperLit_not_unitSphere`,
  `Papers.arxiv_1308_5532.example1TPaperLit_norm_ne_one`,
  `Papers.arxiv_1308_5532.example1TPaperLit_ne_curveTangent`,
  `Papers.arxiv_1308_5532.normalGeodesicCurvature_example1Curve_ne_neg_one`,
  `Papers.arxiv_1308_5532.curveProjOrth_frenetCurvature_ne_signed_example1`,
  `Papers.arxiv_1308_5532.sabbanBinormal_example1CurveRev_disproof`,
  `Papers.arxiv_1308_5532.exists_wong_ode_not_isSpherical_radius`.
- `Papers.arxiv_1308_5532.isProperSlantHelixOn_slantHelixParam_one_zero`,
  `Papers.arxiv_1308_5532.not_periodic_example2_curves`.
- `Papers.arxiv_1308_5532.example3YCurve`, `Papers.arxiv_1308_5532.example3YCurvePaperLit`,
  `Papers.arxiv_1308_5532.sabbanBinormal_example1Curve_eq_pos`,
  `Papers.arxiv_1308_5532.sabbanBinormal_example1Curve_eq_neg`,
  `Papers.arxiv_1308_5532.example3YCurvePaperLit_ne_sabbanBinormal`,
  `Papers.arxiv_1308_5532.frenet_example3YCurve`,
  `Papers.arxiv_1308_5532.isProperSlantHelixOn_example3YCurve`,
  `Papers.arxiv_1308_5532.frenet_example3YCurvePaperLit`.

## Source correspondence

Corresponds to Section 5 (Examples 5.1–5.3, lines 350–448) of
`k__resel_slant.tex` (`arXiv:1308.5532`).

## Formalization notes

- Theorem 2.2(3) (lines 113–123): Wong's homogeneous ODE alone does not fix the sphere radius $r$;
  scaling `example1Curve` by $2r$ yields a smooth curve with $\kappa > 0$, $\tau \neq 0$,
  $(\kappa^{-1})' \neq 0$ satisfying the ODE while not lying on any sphere of radius $r$
  (`exists_wong_ode_not_isSpherical_radius`).
- Example 5.1 (lines 358–364, $z$ on line 363): the printed $z$-component has
  `+ \sin\theta \sin(\sin\theta)` instead of `- \sin\theta \sin(\sin\theta)` and leaves the unit
  sphere at $\theta = \pi / 4$ (`example1CurvePaperLit_not_unitSphere`).
- Example 5.1 (lines 370–374, $T_2$ on line 372): the printed $T_2$-component swaps $\sin\theta$
  and $\cos\theta$, so `example1TPaperLit (π / 4)` does not have unit norm
  (`example1TPaperLit_norm_ne_one`, `example1TPaperLit_ne_curveTangent`).
- Example 5.1 / Theorem 4.1 (line 297): at $(a, A, B) = (1, 1, 0)$ and $\theta = \pi / 4$, the true
  normal geodesic curvature is $+1 \neq -1$ (`normalGeodesicCurvature_example1Curve_ne_neg_one`).
- Theorem 4.2 (lines 316–334): on the smooth time-reversed curve `example1CurveRev` at
  $t = -\pi / 4$, $\langle \tilde\gamma, B_{\tilde\gamma} \rangle > 0$, so both $\tau_{S}$ and
  $\sigma_{S}$ acquire a minus sign relative to the unsigned formulas in the source
  (`sabbanBinormal_example1CurveRev_disproof`).
- Example 5.3 (lines 409–413): the printed curve $Y$ equals `-sabbanBinormal example1Curve` on
  $(0, \pi / 2)$ (`example3YCurvePaperLit_ne_sabbanBinormal`), while matching
  `sabbanBinormal example1Curve` on $(-\pi / 2, 0)$ (`sabbanBinormal_example1Curve_eq_neg`).
-/

public section

open Filter Function InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1308_5532

section SphericalSlantExamples

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Helpers -/

private lemma inner_toLp_vec3_ex (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3_ex (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3_ex]; ring

private lemma ite_sgn_pos_ex {x : ℝ} (h : 0 < x) : (if 0 < x then (1 : ℝ) else -1) = 1 := by
  simp [h]

private lemma ite_sgn_neg_ex {x : ℝ} (h : x < 0) : (if 0 < x then (1 : ℝ) else -1) = -1 := by
  simp [not_lt.mpr h.le]

private lemma irrational_sqrt_of_between_ex {n k : ℕ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    Irrational (√(n : ℝ)) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨m, hm⟩
  have hsq : m ^ 2 = n := by rw [sq]; exact hm.symm
  have hlt1 : k < m := by nlinarith
  have hlt2 : m < k + 1 := by nlinarith
  omega

/-! ### Section 5, Example 5.1: Curve `a = 1, A = 1, B = 0` and Disproofs -/

/-- **Example 5.1** (`k__resel_slant.tex:355-399`): explicit unit-sphere slant helix curve for
parameters $a = 1, A = 1, B = 0$, with third coordinate
$z(\theta) = \frac{1}{\sqrt{2}}(-\cos(\sin\theta) - \sin\theta \sin(\sin\theta))$. -/
noncomputable def example1Curve (θ : ℝ) : ℝ³ :=
  toLp 2 ![
    -Real.cos θ * Real.sin (√2 * θ) * Real.sin (Real.sin θ) -
      (Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    Real.cos θ * Real.cos (√2 * θ) * Real.sin (Real.sin θ) -
      (Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example1Curve`. -/
lemma example1Curve_def (θ : ℝ) : example1Curve θ = toLp 2 ![
    -Real.cos θ * Real.sin (√2 * θ) * Real.sin (Real.sin θ) -
      (Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    Real.cos θ * Real.cos (√2 * θ) * Real.sin (Real.sin θ) -
      (Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example1Curve`. -/
@[simp, grind =] lemma example1Curve_apply_zero (θ : ℝ) : (example1Curve θ).ofLp 0 =
    -Real.cos θ * Real.sin (√2 * θ) * Real.sin (Real.sin θ) -
      (Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2 *
        Real.cos (√2 * θ) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example1Curve`. -/
@[simp, grind =] lemma example1Curve_apply_one (θ : ℝ) : (example1Curve θ).ofLp 1 =
    Real.cos θ * Real.cos (√2 * θ) * Real.sin (Real.sin θ) -
      (Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2 *
        Real.sin (√2 * θ) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example1Curve`. -/
@[simp, grind =] lemma example1Curve_apply_two (θ : ℝ) : (example1Curve θ).ofLp 2 =
    (-Real.cos (Real.sin θ) - Real.sin θ * Real.sin (Real.sin θ)) / √2 := by rfl

/-- `example1Curve` agrees identically with `slantHelixParam 1 1 0`. -/
theorem example1Curve_eq_slantHelixParam : example1Curve = slantHelixParam 1 1 0 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  ext θ i; fin_cases i <;> simp [show (1 : ℝ) + 1 = 2 by norm_num] <;> field_simp [h2] <;> ring

/-- Uncorrected printed coordinate formula for the $a = 1, A = 1, B = 0$ curve, carrying the sign
variant $z(\theta) = \frac{1}{\sqrt{2}}(-\cos(\sin\theta) + \sin\theta \sin(\sin\theta))$. -/
noncomputable def example1CurvePaperLit (θ : ℝ) : ℝ³ :=
  toLp 2 ![
    -Real.cos θ * Real.sin (√2 * θ) * Real.sin (Real.sin θ) +
      (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    Real.cos θ * Real.cos (√2 * θ) * Real.sin (Real.sin θ) +
      (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example1CurvePaperLit`. -/
lemma example1CurvePaperLit_def (θ : ℝ) : example1CurvePaperLit θ = toLp 2 ![
    -Real.cos θ * Real.sin (√2 * θ) * Real.sin (Real.sin θ) +
      (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    Real.cos θ * Real.cos (√2 * θ) * Real.sin (Real.sin θ) +
      (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example1CurvePaperLit`. -/
@[simp, grind =] lemma example1CurvePaperLit_apply_zero (θ : ℝ) :
    (example1CurvePaperLit θ).ofLp 0 =
      -Real.cos θ * Real.sin (√2 * θ) * Real.sin (Real.sin θ) +
        (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2 *
          Real.cos (√2 * θ) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example1CurvePaperLit`. -/
@[simp, grind =] lemma example1CurvePaperLit_apply_one (θ : ℝ) :
    (example1CurvePaperLit θ).ofLp 1 =
      Real.cos θ * Real.cos (√2 * θ) * Real.sin (Real.sin θ) +
        (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2 *
          Real.sin (√2 * θ) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example1CurvePaperLit`. -/
@[simp, grind =] lemma example1CurvePaperLit_apply_two (θ : ℝ) :
    (example1CurvePaperLit θ).ofLp 2 =
      (-Real.cos (Real.sin θ) + Real.sin θ * Real.sin (Real.sin θ)) / √2 := by rfl

/-- Unit tangent indicatrix $T$ of `example1Curve` ($a = 1$). -/
noncomputable def example1T (θ : ℝ) : ℝ³ :=
  toLp 2 ![
    Real.cos θ * Real.cos (√2 * θ) / √2 + Real.sin θ * Real.sin (√2 * θ),
    Real.cos θ * Real.sin (√2 * θ) / √2 - Real.sin θ * Real.cos (√2 * θ),
    -Real.cos θ / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example1T`. -/
lemma example1T_def (θ : ℝ) : example1T θ = toLp 2 ![
    Real.cos θ * Real.cos (√2 * θ) / √2 + Real.sin θ * Real.sin (√2 * θ),
    Real.cos θ * Real.sin (√2 * θ) / √2 - Real.sin θ * Real.cos (√2 * θ),
    -Real.cos θ / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example1T`. -/
@[simp, grind =] lemma example1T_apply_zero (θ : ℝ) : (example1T θ).ofLp 0 =
    Real.cos θ * Real.cos (√2 * θ) / √2 + Real.sin θ * Real.sin (√2 * θ) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example1T`. -/
@[simp, grind =] lemma example1T_apply_one (θ : ℝ) : (example1T θ).ofLp 1 =
    Real.cos θ * Real.sin (√2 * θ) / √2 - Real.sin θ * Real.cos (√2 * θ) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example1T`. -/
@[simp, grind =] lemma example1T_apply_two (θ : ℝ) :
    (example1T θ).ofLp 2 = -Real.cos θ / √2 := by rfl

/-- Uncorrected printed tangent formula for `example1Curve` with $\sin\theta$ and $\cos\theta$
swapped in the second coordinate $T_2$. -/
noncomputable def example1TPaperLit (θ : ℝ) : ℝ³ :=
  toLp 2 ![
    Real.cos θ * Real.cos (√2 * θ) / √2 + Real.sin (√2 * θ) * Real.sin θ,
    Real.sin θ * Real.cos (√2 * θ) / √2 - Real.sin (√2 * θ) * Real.cos θ,
    -Real.cos θ / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example1TPaperLit`. -/
lemma example1TPaperLit_def (θ : ℝ) : example1TPaperLit θ = toLp 2 ![
    Real.cos θ * Real.cos (√2 * θ) / √2 + Real.sin (√2 * θ) * Real.sin θ,
    Real.sin θ * Real.cos (√2 * θ) / √2 - Real.sin (√2 * θ) * Real.cos θ,
    -Real.cos θ / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example1TPaperLit`. -/
@[simp, grind =] lemma example1TPaperLit_apply_zero (θ : ℝ) : (example1TPaperLit θ).ofLp 0 =
    Real.cos θ * Real.cos (√2 * θ) / √2 + Real.sin (√2 * θ) * Real.sin θ := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example1TPaperLit`. -/
@[simp, grind =] lemma example1TPaperLit_apply_one (θ : ℝ) : (example1TPaperLit θ).ofLp 1 =
    Real.sin θ * Real.cos (√2 * θ) / √2 - Real.sin (√2 * θ) * Real.cos θ := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example1TPaperLit`. -/
@[simp, grind =] lemma example1TPaperLit_apply_two (θ : ℝ) : (example1TPaperLit θ).ofLp 2 =
    -Real.cos θ / √2 := by rfl

/-- Unit principal normal indicatrix $N$ of `example1Curve` ($a = 1$). -/
noncomputable def example1N (θ : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos (√2 * θ) / √2, Real.sin (√2 * θ) / √2, 1 / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example1N`. -/
lemma example1N_def (θ : ℝ) : example1N θ =
    toLp 2 ![Real.cos (√2 * θ) / √2, Real.sin (√2 * θ) / √2, 1 / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example1N`. -/
@[simp, grind =] lemma example1N_apply_zero (θ : ℝ) :
    (example1N θ).ofLp 0 = Real.cos (√2 * θ) / √2 := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example1N`. -/
@[simp, grind =] lemma example1N_apply_one (θ : ℝ) :
    (example1N θ).ofLp 1 = Real.sin (√2 * θ) / √2 := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example1N`. -/
@[simp, grind =] lemma example1N_apply_two (θ : ℝ) :
    (example1N θ).ofLp 2 = 1 / √2 := by rfl

/-- Unit binormal indicatrix $B$ of `example1Curve` ($a = 1$). -/
noncomputable def example1B (θ : ℝ) : ℝ³ :=
  toLp 2 ![
    -Real.sin θ * Real.cos (√2 * θ) / √2 + Real.sin (√2 * θ) * Real.cos θ,
    -Real.sin θ * Real.sin (√2 * θ) / √2 - Real.cos (√2 * θ) * Real.cos θ,
    Real.sin θ / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example1B`. -/
lemma example1B_def (θ : ℝ) : example1B θ = toLp 2 ![
    -Real.sin θ * Real.cos (√2 * θ) / √2 + Real.sin (√2 * θ) * Real.cos θ,
    -Real.sin θ * Real.sin (√2 * θ) / √2 - Real.cos (√2 * θ) * Real.cos θ,
    Real.sin θ / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example1B`. -/
@[simp, grind =] lemma example1B_apply_zero (θ : ℝ) : (example1B θ).ofLp 0 =
    -Real.sin θ * Real.cos (√2 * θ) / √2 + Real.sin (√2 * θ) * Real.cos θ := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example1B`. -/
@[simp, grind =] lemma example1B_apply_one (θ : ℝ) : (example1B θ).ofLp 1 =
    -Real.sin θ * Real.sin (√2 * θ) / √2 - Real.cos (√2 * θ) * Real.cos θ := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example1B`. -/
@[simp, grind =] lemma example1B_apply_two (θ : ℝ) :
    (example1B θ).ofLp 2 = Real.sin θ / √2 := by rfl

private lemma example1T_eq_frameT : example1T = frameT 1 := by
  ext θ i; fin_cases i <;> simp [show (1 : ℝ) + 1 = 2 by norm_num]

private lemma example1N_eq_frameN : example1N = frameN 1 := by
  ext θ i; fin_cases i <;> simp [show (1 : ℝ) + 1 = 2 by norm_num]

private lemma example1B_eq_frameB : example1B = frameB 1 := by
  ext θ i; fin_cases i <;> simp [show (1 : ℝ) + 1 = 2 by norm_num] <;> ring

private lemma paramP_one_zero_pos {a θ : ℝ} (ha : 1 ≤ a) : 0 < paramP a 1 0 θ := by
  rw [paramP_def, one_mul, zero_mul, add_zero]
  refine Real.cos_pos_of_mem_Ioo
    (abs_lt.mp (lt_of_le_of_lt ?_ (show (1 : ℝ) < Real.pi / 2 by linarith [Real.pi_gt_three])))
  rw [abs_div, abs_of_pos (show (0 : ℝ) < a by linarith)]
  exact div_le_one_of_le₀ ((Real.abs_sin_le_one θ).trans ha) (by linarith)

/-- `example1Curve` is $C^n$ for every $n$. -/
theorem contDiff_example1Curve {n : WithTop ℕ∞} : ContDiff ℝ n example1Curve := by
  rw [example1Curve_eq_slantHelixParam]; exact contDiff_slantHelixParam 1 1 0

/-- Every point of `example1Curve` lies on the unit sphere $S^2$. -/
theorem norm_example1Curve (θ : ℝ) : ‖example1Curve θ‖ = 1 := by
  rw [example1Curve_eq_slantHelixParam]; exact norm_slantHelixParam (by norm_num) θ

/-- `example1Curve` is spherical of radius $1$ on every parameter set. -/
theorem isSphericalCurveOn_example1Curve (s : Set ℝ) :
    IsSphericalCurveOn example1Curve 1 s :=
  isSphericalCurveOn_iff.mpr ⟨one_pos, 0, fun θ _ ↦ by simpa using norm_example1Curve θ⟩

/-- Explicit Frenet apparatus of `example1Curve` for $\theta \in (0, \pi / 2)$. -/
theorem frenet_example1Curve {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    curveTangent example1Curve θ = example1T θ ∧
      principalNormal example1Curve θ = example1N θ ∧
      curveBinormal example1Curve θ = example1B θ ∧
      frenetCurvature example1Curve θ = (Real.cos (Real.sin θ))⁻¹ ∧
      1 < frenetCurvature example1Curve θ ∧
      frenetTorsion example1Curve θ = -(Real.cos θ / Real.sin θ) / Real.cos (Real.sin θ) ∧
      normalGeodesicCurvature example1Curve θ = 1 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hP : 0 < paramP 1 1 0 θ := paramP_one_zero_pos le_rfl
  have hP_val : paramP 1 1 0 θ = Real.cos (Real.sin θ) := by rw [paramP_def]; simp
  have hf := frenet_slantHelixParam (a := 1) (A := 1) (B := 0) one_ne_zero hsin.ne' hP.ne'
  rw [← example1Curve_eq_slantHelixParam] at hf
  obtain ⟨hT, hκ, hN, hB⟩ := hf
  rw [div_one, ite_sgn_pos_ex (mul_pos hsin hP), one_smul, ← example1T_eq_frameT] at hT
  rw [ite_sgn_pos_ex hP, one_smul, ← example1N_eq_frameN] at hN
  rw [div_one, ite_sgn_pos_ex hsin, one_smul, ← example1B_eq_frameB] at hB
  rw [hP_val, abs_of_pos (by rwa [← hP_val])] at hκ
  have hκ_gt : 1 < frenetCurvature example1Curve θ := by
    rw [hκ, one_lt_inv_iff₀]
    refine ⟨by rwa [← hP_val], ?_⟩
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
      le_rfl (by linarith [Real.sin_le_one θ, Real.two_le_pi]) hsin
  have hτ := frenetTorsion_slantHelixParam (a := 1) (A := 1) (B := 0) (θ := θ) one_ne_zero
    hsin.ne' hP.ne'
  rw [← example1Curve_eq_slantHelixParam, hP_val] at hτ
  have hσ := normalGeodesicCurvature_slantHelixParam (a := 1) (A := 1) (B := 0) (θ := θ)
    one_ne_zero hsin.ne' hP.ne'
  rw [← example1Curve_eq_slantHelixParam, abs_one, ite_sgn_pos_ex hP, one_mul] at hσ
  exact ⟨hT, hN, hB, hκ, hκ_gt, hτ, hσ⟩

/-- `example1Curve` is a proper spherical slant helix on $(0, \pi / 2)$. -/
theorem isProperSlantHelixOn_example1Curve :
    IsProperSlantHelixOn example1Curve (Ioo 0 (Real.pi / 2)) := by
  rw [example1Curve_eq_slantHelixParam]
  exact isProperSlantHelixOn_slantHelixParam one_ne_zero
    (fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])).ne')
    (fun _ _ ↦ (paramP_one_zero_pos (a := 1) le_rfl).ne')

/-- `example1Curve` is never periodic with any nonzero period $T$. -/
theorem not_periodic_example1Curve {T : ℝ} (hT : T ≠ 0) :
    ¬ Function.Periodic example1Curve T := by
  rw [example1Curve_eq_slantHelixParam]
  refine not_periodic_slantHelixParam_of_irrational one_ne_zero (by norm_num) ?_ hT
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using irrational_sqrt_two

/-- **Self-intersection of `example1Curve`**: although $\sqrt{2}$ is irrational so
`example1Curve` is non-periodic, there exists $\theta_0 \in (\pi, 2\pi)$ such that
`example1Curve (-θ₀) = example1Curve θ₀`. -/
theorem exists_selfIntersection_example1Curve :
    ∃ θ₀ ∈ Ioo Real.pi (2 * Real.pi), example1Curve (-θ₀) = example1Curve θ₀ := by
  let y : ℝ → ℝ := fun θ ↦ (example1Curve θ).ofLp 1
  have hy_odd : ∀ θ, y (-θ) = -y θ := fun θ ↦ by
    simp only [y, example1Curve_apply_one, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul]; ring
  have hsqrt2_gt1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt2 : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h2sqrt2_gt2 : 2 < 2 * √2 := by linarith
  have h2sqrt2_lt3 : 2 * √2 < 3 := by
    have hlt : √8 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have heq : 2 * √2 = √8 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith
  have hy_pi_pos : 0 < y Real.pi := by
    dsimp only [y]; rw [example1Curve_apply_one, Real.sin_pi, Real.sin_zero, Real.cos_zero]
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos] : 0 < √2 * Real.pi - Real.pi)
      (by nlinarith [Real.pi_pos] : √2 * Real.pi - Real.pi < Real.pi)
    rw [Real.sin_sub_pi] at hs
    have hpos : 0 < -Real.sin (√2 * Real.pi) / √2 := div_pos hs (by positivity)
    convert hpos using 1; ring
  have hy_2pi_neg : y (2 * Real.pi) < 0 := by
    dsimp only [y]; rw [example1Curve_apply_one, Real.sin_two_pi, Real.sin_zero, Real.cos_zero]
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos] : 0 < 2 * √2 * Real.pi - 2 * Real.pi)
      (by nlinarith [Real.pi_pos] : 2 * √2 * Real.pi - 2 * Real.pi < Real.pi)
    rw [Real.sin_sub_two_pi] at hs
    have hneg : -(Real.sin (2 * √2 * Real.pi) / √2) < 0 :=
      neg_lt_zero.mpr (div_pos hs (by positivity))
    rw [show √2 * (2 * Real.pi) = 2 * √2 * Real.pi by ring]
    convert hneg using 1; ring
  have hy_cont : Continuous y :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
      (contDiff_example1Curve (n := 0)).continuous
  obtain ⟨θ₀, hθ₀_Icc, hy0⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    hy_cont.continuousOn ⟨hy_2pi_neg.le, hy_pi_pos.le⟩
  refine ⟨θ₀, ⟨lt_of_le_of_ne hθ₀_Icc.1 (fun h ↦ by rw [← h] at hy0; exact hy_pi_pos.ne' hy0),
    lt_of_le_of_ne hθ₀_Icc.2 (fun h ↦ by rw [h] at hy0; exact hy_2pi_neg.ne hy0)⟩, ?_⟩
  ext i; fin_cases i
  · simp [Real.cos_neg, Real.sin_neg]
  · change y (-θ₀) = y θ₀; rw [hy_odd, hy0, neg_zero]
  · simp [Real.sin_neg]

/-- **Smooth disproof of the sign-flipped $z$-coordinate variant**: at $\theta = \pi / 4$,
`example1CurvePaperLit (π / 4)` does not lie on the unit sphere $S^2$. -/
theorem example1CurvePaperLit_not_unitSphere :
    ‖example1CurvePaperLit (Real.pi / 4)‖ ≠ 1 := by
  intro hnorm
  have hdiff : ‖example1CurvePaperLit (Real.pi / 4)‖ ^ 2 -
      ‖example1Curve (Real.pi / 4)‖ ^ 2 = 0 := by
    rw [hnorm, norm_example1Curve, one_pow, sub_self]
  have h0 : (example1CurvePaperLit (Real.pi / 4)).ofLp 0 =
      (example1Curve (Real.pi / 4)).ofLp 0 := by simp; ring
  have h1 : (example1CurvePaperLit (Real.pi / 4)).ofLp 1 =
      (example1Curve (Real.pi / 4)).ofLp 1 := by simp; ring
  have hexp : ‖example1CurvePaperLit (Real.pi / 4)‖ ^ 2 - ‖example1Curve (Real.pi / 4)‖ ^ 2 =
      ((example1CurvePaperLit (Real.pi / 4)).ofLp 2) ^ 2 -
        ((example1Curve (Real.pi / 4)).ofLp 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, Matrix.vec3_dotProduct, Matrix.vec3_dotProduct]
    dsimp only [Matrix.cons_val]; rw [h0, h1]; ring
  rw [hexp, example1CurvePaperLit_apply_two, example1Curve_apply_two] at hdiff
  have hz_eq : ((-Real.cos (Real.sin (Real.pi / 4)) +
        Real.sin (Real.pi / 4) * Real.sin (Real.sin (Real.pi / 4))) / √2) ^ 2 -
      ((-Real.cos (Real.sin (Real.pi / 4)) -
        Real.sin (Real.pi / 4) * Real.sin (Real.sin (Real.pi / 4))) / √2) ^ 2 =
      -2 * Real.sin (Real.pi / 4) * Real.sin (Real.sin (Real.pi / 4)) *
        Real.cos (Real.sin (Real.pi / 4)) := by
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [show √2 ≠ 0 by positivity]; rw [hsq2]; ring
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hsin_lt : Real.sin (Real.pi / 4) < Real.pi / 2 := by
    rw [Real.sin_pi_div_four]
    have : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith [Real.two_le_pi]
  have hss_pos := Real.sin_pos_of_pos_of_lt_pi hsin_pos (by linarith [Real.pi_pos])
  have hcs_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsin_lt⟩
  have hprod : 0 < Real.sin (Real.pi / 4) * Real.sin (Real.sin (Real.pi / 4)) *
      Real.cos (Real.sin (Real.pi / 4)) := mul_pos (mul_pos hsin_pos hss_pos) hcs_pos
  linarith [hdiff, hz_eq]

/-- **Smooth disproof of the swapped $T_2$ tangent formula**: at $\theta = \pi / 4$, the vector
`example1TPaperLit (π / 4)` does not have unit norm and hence disagrees with
`curveTangent example1Curve (π / 4)`. -/
theorem example1TPaperLit_norm_ne_one :
    ‖example1TPaperLit (Real.pi / 4)‖ ≠ 1 := by
  intro hnorm
  have hsq : ‖example1TPaperLit (Real.pi / 4)‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  rw [example1TPaperLit_def, norm_sq_toLp_vec3_ex, Real.sin_pi_div_four, Real.cos_pi_div_four]
    at hsq
  set α : ℝ := √2 * (Real.pi / 4)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsimp :
      (√2 / 2 * Real.cos α / √2 + Real.sin α * (√2 / 2)) ^ 2 +
        (√2 / 2 * Real.cos α / √2 - Real.sin α * (√2 / 2)) ^ 2 +
        (-(√2 / 2) / √2) ^ 2 =
      3 / 4 + Real.sin α ^ 2 / 2 := by
    field_simp [show √2 ≠ 0 by positivity]
    linear_combination 8 * Real.sin_sq_add_cos_sq α + (8 * Real.sin α ^ 2) * hsq2
  rw [hsimp] at hsq
  have h1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsin_gt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by dsimp [α]; nlinarith [Real.pi_pos] : α ≤ Real.pi / 2)
    (by dsimp [α]; nlinarith [Real.pi_pos] : Real.pi / 4 < α)
  rw [Real.sin_pi_div_four] at hsin_gt
  nlinarith [show (0 : ℝ) < √2 / 2 by positivity, hsq2]

/-- At $\theta = \pi / 4$, `example1TPaperLit (π / 4)` does not equal the true tangent
`curveTangent example1Curve (π / 4)`. -/
theorem example1TPaperLit_ne_curveTangent :
    example1TPaperLit (Real.pi / 4) ≠ curveTangent example1Curve (Real.pi / 4) := fun heq ↦
  example1TPaperLit_norm_ne_one (by
    rw [heq]
    exact norm_curveTangent (frenetCurvature_pos_iff.mp (lt_trans zero_lt_one
      (frenet_example1Curve (θ := Real.pi / 4)
        ⟨by positivity, by linarith [Real.pi_pos]⟩).2.2.2.2.1)).1)

/-- Smooth-curve disproof of $\sigma = -a$: for `example1Curve` ($a = 1$) at $\theta = \pi / 4$,
$\sigma = 1 \neq -1$. -/
theorem normalGeodesicCurvature_example1Curve_ne_neg_one :
    normalGeodesicCurvature example1Curve (Real.pi / 4) = 1 ∧
      normalGeodesicCurvature example1Curve (Real.pi / 4) ≠ -1 := by
  have h := (frenet_example1Curve (θ := Real.pi / 4)
    ⟨by positivity, by linarith [Real.pi_pos]⟩).2.2.2.2.2.2
  exact ⟨h, by linarith⟩

/-- **Smooth disproof of the unsigned projection curvature formula without `|sin θ|`**: for
`example1Curve` with reversed unit slant axis $u = -e_3$ ($a_0 = -1$) and projection angle
$\psi = 5\pi/4$ at $\theta = \pi / 4$, $\langle N, u \rangle = a_0 / \sqrt{1 + a_0^2}$,
$\langle T, u \rangle = -\cos\psi / \sqrt{1 + a_0^2}$,
$\langle B, u \rangle = \sin\psi / \sqrt{1 + a_0^2}$, yet the nonnegative Frenet curvature
`frenetCurvature (curveProjOrth example1Curve u) (π / 4)` is strictly positive while the signed
expression $(1 + a_0^2)\sin\psi / (a_0^2 + \sin^2\psi)^{3/2} \kappa$ is strictly negative. -/
theorem curveProjOrth_frenetCurvature_ne_signed_example1 :
    let u : ℝ³ := toLp 2 ![0, 0, -1]
    let a₀ : ℝ := -1
    let ψ : ℝ := Real.pi / 4 + Real.pi
    ‖u‖ = 1 ∧
      ⟪curveTangent example1Curve (Real.pi / 4), u⟫ = -Real.cos ψ / √(1 + a₀ ^ 2) ∧
      ⟪principalNormal example1Curve (Real.pi / 4), u⟫ = a₀ / √(1 + a₀ ^ 2) ∧
      ⟪curveBinormal example1Curve (Real.pi / 4), u⟫ = Real.sin ψ / √(1 + a₀ ^ 2) ∧
      frenetCurvature (curveProjOrth example1Curve u) (Real.pi / 4) ≠
        (1 + a₀ ^ 2) * Real.sin ψ / (a₀ ^ 2 + Real.sin ψ ^ 2) ^ ((3 : ℝ) / 2) *
          frenetCurvature example1Curve (Real.pi / 4) := by
  let u : ℝ³ := toLp 2 ![0, 0, -1]
  let a₀ : ℝ := -1
  let ψ : ℝ := Real.pi / 4 + Real.pi
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    dsimp only [u]; rw [one_pow, norm_sq_toLp_vec3_ex]; norm_num
  have hf := frenet_example1Curve (θ := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h1a : (1 : ℝ) + a₀ ^ 2 = 2 := by dsimp [a₀]; norm_num
  have hT : ⟪curveTangent example1Curve (Real.pi / 4), u⟫ = -Real.cos ψ / √(1 + a₀ ^ 2) := by
    rw [hf.1, example1T_def, h1a]; dsimp only [u, ψ]
    rw [inner_toLp_vec3_ex, Real.cos_add_pi]; ring
  have hN : ⟪principalNormal example1Curve (Real.pi / 4), u⟫ = a₀ / √(1 + a₀ ^ 2) := by
    rw [hf.2.1, example1N_def, h1a]; dsimp only [u, a₀]
    rw [inner_toLp_vec3_ex]; ring
  have hB : ⟪curveBinormal example1Curve (Real.pi / 4), u⟫ = Real.sin ψ / √(1 + a₀ ^ 2) := by
    rw [hf.2.2.1, example1B_def, h1a]; dsimp only [u, ψ]
    rw [inner_toLp_vec3_ex, Real.sin_add_pi]; ring
  have hκ_pos : 0 < frenetCurvature example1Curve (Real.pi / 4) := lt_trans zero_lt_one hf.2.2.2.2.1
  have hden_ne : a₀ ^ 2 + Real.sin ψ ^ 2 ≠ 0 := by dsimp [a₀]; positivity
  have hκ_proj := curveProjOrth_frenetCurvature (α := example1Curve) (u := u) (a₀ := a₀) (θ := ψ)
    hu hden_ne contDiff_example1Curve.contDiffAt hκ_pos hT hB
  have hsin_neg : Real.sin ψ < 0 := by
    dsimp only [ψ]; rw [Real.sin_add_pi, Real.sin_pi_div_four]
    linarith [show (0 : ℝ) < √2 / 2 by positivity]
  have hden_pos : 0 < (a₀ ^ 2 + Real.sin ψ ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by dsimp [a₀]; positivity) _
  have hpos : 0 < frenetCurvature (curveProjOrth example1Curve u) (Real.pi / 4) := by
    rw [hκ_proj]
    exact mul_pos (div_pos (mul_pos (by dsimp [a₀]; positivity) (abs_pos.mpr hsin_neg.ne)) hden_pos)
      hκ_pos
  have hneg : (1 + a₀ ^ 2) * Real.sin ψ / (a₀ ^ 2 + Real.sin ψ ^ 2) ^ ((3 : ℝ) / 2) *
      frenetCurvature example1Curve (Real.pi / 4) < 0 :=
    mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by dsimp [a₀]; positivity) hsin_neg) hden_pos)
      hκ_pos
  exact ⟨hu, hT, hN, hB, ne_of_gt (hneg.trans hpos)⟩

/-- Time-reversed curve $\tilde\gamma(t) = \mathrm{example1Curve}(-t)$, providing a smooth
unit-sphere curve with $\kappa > 1$, $\tau \neq 0$, and
$\langle \tilde\gamma, B_{\tilde\gamma} \rangle > 0$ on $(-\pi / 2, 0)$. -/
noncomputable def example1CurveRev (t : ℝ) : ℝ³ := example1Curve (-t)

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example1CurveRev`. -/
lemma example1CurveRev_def (t : ℝ) : example1CurveRev t = example1Curve (-t) := by rfl

/-- `example1CurveRev` is $C^n$ for every $n$. -/
theorem contDiff_example1CurveRev {n : WithTop ℕ∞} : ContDiff ℝ n example1CurveRev :=
  contDiff_example1Curve.comp contDiff_neg

/-- Every point of `example1CurveRev` lies on the unit sphere $S^2$. -/
theorem norm_example1CurveRev (t : ℝ) : ‖example1CurveRev t‖ = 1 := norm_example1Curve (-t)

private lemma deriv_example1CurveRev (t : ℝ) :
    deriv example1CurveRev t = -deriv example1Curve (-t) := by
  have hdiff : DifferentiableAt ℝ example1Curve (-t) :=
    ((contDiff_example1Curve (n := 1)).differentiable one_ne_zero).differentiableAt
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
  have hd : HasDerivAt (fun s ↦ example1Curve (-s)) ((-1 : ℝ) • deriv example1Curve (-t)) t :=
    hdiff.hasDerivAt.scomp t hn
  rw [funext example1CurveRev_def]
  simpa using hd.deriv

private lemma deriv_deriv_example1CurveRev (t : ℝ) :
    deriv (deriv example1CurveRev) t = deriv (deriv example1Curve) (-t) := by
  have hdiff : DifferentiableAt ℝ (deriv example1Curve) (-t) :=
    ((contDiff_example1Curve (n := 2)).contDiffAt.derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
  have hd : HasDerivAt (fun s ↦ -deriv example1Curve (-s))
      (-((-1 : ℝ) • deriv (deriv example1Curve) (-t))) t :=
    (hdiff.hasDerivAt.scomp t hn).neg
  rw [funext deriv_example1CurveRev]
  simpa using hd.deriv

private lemma deriv3_example1CurveRev (t : ℝ) :
    deriv (deriv (deriv example1CurveRev)) t = -deriv (deriv (deriv example1Curve)) (-t) := by
  have hdiff : DifferentiableAt ℝ (deriv (deriv example1Curve)) (-t) :=
    (((contDiff_example1Curve (n := 3)).contDiffAt.derivWithin (m := 2)
      (by norm_num)).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
  have hd : HasDerivAt (fun s ↦ deriv (deriv example1Curve) (-s))
      ((-1 : ℝ) • deriv (deriv (deriv example1Curve)) (-t)) t :=
    hdiff.hasDerivAt.scomp t hn
  rw [funext deriv_deriv_example1CurveRev]
  simpa using hd.deriv

/-- **Smooth disproof of the unsigned Sabban-indicatrix torsion and $\sigma^Y = \sigma$
formulas**: at $t = -\pi / 4$, `example1CurveRev` satisfies $\kappa > 1$, $\tau \neq 0$, and
$\langle \gamma, B_\gamma \rangle > 0$, so
$\tau_{S_\gamma}(t) = -\tau_\gamma(t) / \sqrt{\kappa_\gamma(t)^2 - 1} \neq
\tau_\gamma(t) / \sqrt{\kappa_\gamma(t)^2 - 1}$ and
$\sigma_{S_\gamma}(t) = -\sigma_\gamma(t) \neq \sigma_\gamma(t)$. -/
theorem sabbanBinormal_example1CurveRev_disproof :
    let t : ℝ := -(Real.pi / 4)
    1 < frenetCurvature example1CurveRev t ∧
      frenetTorsion example1CurveRev t ≠ 0 ∧
      0 < ⟪example1CurveRev t, curveBinormal example1CurveRev t⟫ ∧
      frenetTorsion (sabbanBinormal example1CurveRev) t =
        -(frenetTorsion example1CurveRev t / √(frenetCurvature example1CurveRev t ^ 2 - 1)) ∧
      frenetTorsion (sabbanBinormal example1CurveRev) t ≠
        frenetTorsion example1CurveRev t / √(frenetCurvature example1CurveRev t ^ 2 - 1) ∧
      normalGeodesicCurvature (sabbanBinormal example1CurveRev) t =
        -normalGeodesicCurvature example1CurveRev t ∧
      normalGeodesicCurvature (sabbanBinormal example1CurveRev) t ≠
        normalGeodesicCurvature example1CurveRev t := by
  let t : ℝ := -(Real.pi / 4)
  have ht_mem : t ∈ Ioo (-(Real.pi / 2)) 0 := ⟨by dsimp [t]; linarith [Real.pi_pos],
    by dsimp [t]; linarith [Real.pi_pos]⟩
  have hrev_app : ∀ s ∈ Ioo (-(Real.pi / 2)) 0,
      frenetCurvature example1CurveRev s = frenetCurvature example1Curve (-s) ∧
      frenetTorsion example1CurveRev s = frenetTorsion example1Curve (-s) ∧
      curveBinormal example1CurveRev s = -curveBinormal example1Curve (-s) := fun s hs ↦ by
    have hf := frenet_example1Curve (θ := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (lt_trans zero_lt_one hf.2.2.2.2.1)
    have hW_rev : toLp 2 (ofLp (deriv example1CurveRev s) ⨯₃
        ofLp (deriv (deriv example1CurveRev) s)) =
        -toLp 2 (ofLp (deriv example1Curve (-s)) ⨯₃
          ofLp (deriv (deriv example1Curve) (-s))) := by
      rw [← cross3_def, ← cross3_def, deriv_example1CurveRev, deriv_deriv_example1CurveRev,
        ← neg_one_smul ℝ (deriv example1Curve (-s)), cross3_smul_left, neg_one_smul]
    have hreg_rev : deriv example1CurveRev s ≠ 0 := by
      rw [deriv_example1CurveRev]; exact neg_ne_zero.mpr hreg
    have hacc_rev : curveNormalAccel example1CurveRev s ≠ 0 :=
      (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg_rev).mpr (by
        rw [hW_rev]; exact neg_ne_zero.mpr
          ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc))
    refine ⟨?_, ?_, ?_⟩
    · rw [frenetCurvature_eq_norm_crossProduct_div, frenetCurvature_eq_norm_crossProduct_div,
        hW_rev, deriv_example1CurveRev, norm_neg, norm_neg]
    · rw [frenetTorsion_eq_inner_crossProduct_div contDiff_example1CurveRev.contDiffAt hreg_rev
          hacc_rev,
        frenetTorsion_eq_inner_crossProduct_div contDiff_example1Curve.contDiffAt hreg hacc,
        hW_rev, deriv3_example1CurveRev, inner_neg_left, inner_neg_right, neg_neg, norm_neg]
    · rw [curveBinormal_eq_crossProduct_deriv, curveBinormal_eq_crossProduct_deriv, hW_rev,
        norm_neg, smul_neg]
  have ht_pos : -t ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp [t]; linarith [Real.pi_pos], by dsimp [t]; linarith [Real.pi_pos]⟩
  have hf_pos := frenet_example1Curve ht_pos
  obtain ⟨hκ_eq, hτ_eq, hB_eq⟩ := hrev_app t ht_mem
  have hκ_gt : 1 < frenetCurvature example1CurveRev t := by rw [hκ_eq]; exact hf_pos.2.2.2.2.1
  have hsin_nt := (Real.sin_pos_of_pos_of_lt_pi ht_pos.1 (by linarith [Real.pi_pos, ht_pos.2])).ne'
  have hcs_pos : 0 < Real.cos (Real.sin (-t)) := by
    have hpos := lt_trans zero_lt_one hf_pos.2.2.2.2.1; rw [hf_pos.2.2.2.1] at hpos
    exact inv_pos.mp hpos
  have hτ_ne : frenetTorsion example1CurveRev t ≠ 0 := by
    rw [hτ_eq, hf_pos.2.2.2.2.2.1]
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht_pos.1], ht_pos.2⟩
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero hcos_pos.ne' hsin_nt)) hcs_pos.ne'
  have hB_pos : 0 < ⟪example1CurveRev t, curveBinormal example1CurveRev t⟫ := by
    rw [example1CurveRev_def, hB_eq, inner_neg_right, hf_pos.2.2.1, example1B_eq_frameB,
      example1Curve_eq_slantHelixParam, slantHelixParam_eq_frame_comb]
    have hfr := isRightHandedFrame3_paramFrame 1 (-t)
    simp only [paramP_def, paramQ_def, div_one, one_mul, zero_mul, add_zero, zero_sub,
      inner_add_left, real_inner_smul_left, hfr.inner_n_b, hfr.inner_b_b, mul_zero, zero_add,
      mul_one, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (Real.sin_pos_of_pos_of_lt_pi ht_pos.1
      (by linarith [Real.pi_pos, ht_pos.2])) (by linarith [Real.sin_le_one (-t), Real.two_le_pi])
  have hτ_sab := sabbanBinormal_torsion ht_mem contDiff_example1CurveRev.contDiffOn
    (fun s _ ↦ norm_example1CurveRev s) hκ_gt
  rw [ite_sgn_pos_ex hB_pos] at hτ_sab
  have hτ_sab_eq : frenetTorsion (sabbanBinormal example1CurveRev) t =
      -(frenetTorsion example1CurveRev t / √(frenetCurvature example1CurveRev t ^ 2 - 1)) := by
    rw [hτ_sab]; ring
  have hτ_sab_ne : frenetTorsion (sabbanBinormal example1CurveRev) t ≠
      frenetTorsion example1CurveRev t / √(frenetCurvature example1CurveRev t ^ 2 - 1) := by
    rw [hτ_sab_eq]; intro h
    have hk1 : 0 < frenetCurvature example1CurveRev t ^ 2 - 1 := by nlinarith
    have hrt : √(frenetCurvature example1CurveRev t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
    exact hτ_ne ((div_eq_zero_iff.mp (by linarith : frenetTorsion example1CurveRev t /
      √(frenetCurvature example1CurveRev t ^ 2 - 1) = 0)).resolve_right hrt)
  have hσ_rev : normalGeodesicCurvature example1CurveRev t = -1 := by
    have hev_neg : (fun s ↦ frenetTorsion example1CurveRev s /
        frenetCurvature example1CurveRev s) =ᶠ[nhds t]
        fun s ↦ -(Real.cos (-s) / Real.sin (-s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
      have hfs := frenet_example1Curve (θ := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hcs : Real.cos (Real.sin (-s)) ≠ 0 := by
        have hp := lt_trans zero_lt_one hfs.2.2.2.2.1; rw [hfs.2.2.2.1] at hp
        exact (inv_pos.mp hp).ne'
      rw [(hrev_app s hs).1, (hrev_app s hs).2.1, hfs.2.2.2.2.2.1, hfs.2.2.2.1]
      field_simp [hcs]
    have hcot : HasDerivAt (fun s ↦ -(Real.cos s / Real.sin s)) (1 / Real.sin (-t) ^ 2) (-t) := by
      refine ((Real.hasDerivAt_cos (-t)).div (Real.hasDerivAt_sin (-t)) hsin_nt).neg.congr_deriv ?_
      have htrig := Real.sin_sq_add_cos_sq (-t); field_simp [hsin_nt]; linarith
    have hev_pos : (fun s ↦ frenetTorsion example1Curve s / frenetCurvature example1Curve s) =ᶠ[
        nhds (-t)] fun s ↦ -(Real.cos s / Real.sin s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_pos] with s hs
      have hfs := frenet_example1Curve hs
      have hcs : Real.cos (Real.sin s) ≠ 0 := by
        have hp := lt_trans zero_lt_one hfs.2.2.2.2.1; rw [hfs.2.2.2.1] at hp
        exact (inv_pos.mp hp).ne'
      rw [hfs.2.2.2.2.2.1, hfs.2.2.2.1]; field_simp [hcs]
    have hσ_pos := hf_pos.2.2.2.2.2.2
    rw [normalGeodesicCurvature_def, hev_pos.deriv_eq, hcot.deriv] at hσ_pos
    have hn : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
    have hcot_neg : HasDerivAt (fun s ↦ -(Real.cos (-s) / Real.sin (-s)))
        (-(1 / Real.sin (-t) ^ 2)) t := (hcot.comp t hn).congr_deriv (by ring)
    rw [normalGeodesicCurvature_def, deriv_example1CurveRev, norm_neg, hκ_eq, hτ_eq,
      hev_neg.deriv_eq, hcot_neg.deriv]
    linarith
  have hσ_sab := sabbanBinormal_normalGeodesicCurvature ht_mem contDiff_example1CurveRev.contDiffOn
    (fun s _ ↦ norm_example1CurveRev s) hκ_gt
  rw [ite_sgn_pos_ex hB_pos, neg_one_mul] at hσ_sab
  exact ⟨hκ_gt, hτ_ne, hB_pos, hτ_sab_eq, hτ_sab_ne, hσ_sab, by rw [hσ_sab, hσ_rev]; norm_num⟩

/-! ### Section 5, Example 5.2: Family `a = 2, 3, 4` (`A = 1, B = 0`) -/

/-- **Example 5.2** (`k__resel_slant.tex:401-403`): for every parameter $a \ge 1$ with
$A = 1, B = 0$ (in particular $a = 2, 3, 4$), `slantHelixParam a 1 0` is a proper spherical slant
helix on $(0, \pi / 2)$ with $\kappa > 1$, so its Sabban binormal indicatrix is also a proper
spherical slant helix on $(0, \pi / 2)$. -/
theorem isProperSlantHelixOn_slantHelixParam_one_zero {a : ℝ} (ha : 1 ≤ a) :
    IsSphericalCurveOn (slantHelixParam a 1 0) 1 univ ∧
      IsProperSlantHelixOn (slantHelixParam a 1 0) (Ioo 0 (Real.pi / 2)) ∧
      (∀ θ ∈ Ioo 0 (Real.pi / 2), 1 < frenetCurvature (slantHelixParam a 1 0) θ) ∧
      IsProperSlantHelixOn (sabbanBinormal (slantHelixParam a 1 0)) (Ioo 0 (Real.pi / 2)) := by
  have ha0 : a ≠ 0 := by linarith
  have hsin : ∀ θ ∈ Ioo 0 (Real.pi / 2), Real.sin θ ≠ 0 := fun θ hθ ↦
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])).ne'
  have hP : ∀ θ ∈ Ioo 0 (Real.pi / 2), paramP a 1 0 θ ≠ 0 := fun _ _ ↦
    (paramP_one_zero_pos ha).ne'
  have hQ : ∀ θ ∈ Ioo 0 (Real.pi / 2), paramQ a 1 0 θ ≠ 0 := fun θ hθ ↦ by
    rw [paramQ_def]
    have hsp := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have hle : Real.sin θ / a ≤ 1 := div_le_one_of_le₀ ((Real.sin_le_one θ).trans ha) (by linarith)
    simpa using (Real.sin_pos_of_pos_of_lt_pi (div_pos hsp (by linarith))
      (by linarith [Real.two_le_pi])).ne'
  refine ⟨isSphericalCurveOn_slantHelixParam (by norm_num) univ,
    isProperSlantHelixOn_slantHelixParam ha0 hsin hP, fun θ hθ ↦ ?_,
    sabbanBinormal_slantHelixParam_isProperSlantHelixOn ha0 (by norm_num) hsin hP hQ⟩
  rw [(frenet_slantHelixParam ha0 (hsin θ hθ) (hP θ hθ)).2.1]
  have hPQ : paramP a 1 0 θ ^ 2 + paramQ a 1 0 θ ^ 2 = 1 := by
    rw [paramP_sq_add_paramQ_sq]; norm_num
  have hP_lt : |paramP a 1 0 θ| < 1 := by
    have hsq : |paramP a 1 0 θ| ^ 2 < 1 := by
      rw [sq_abs]; nlinarith [sq_pos_of_ne_zero (hQ θ hθ)]
    nlinarith [abs_nonneg (paramP a 1 0 θ)]
  exact one_lt_inv_iff₀.mpr ⟨abs_pos.mpr (hP θ hθ), hP_lt⟩

/-- **Example 5.2** (`k__resel_slant.tex:401-403`): each curve `slantHelixParam a 1 0` for
$a \in \{2, 3, 4\}$ has irrational ratio $\sqrt{1 + a^2} / a$ and is therefore non-periodic for
every nonzero period $T$. -/
theorem not_periodic_example2_curves {T : ℝ} (hT : T ≠ 0) :
    (¬ Function.Periodic (slantHelixParam 2 1 0) T) ∧
      (¬ Function.Periodic (slantHelixParam 3 1 0) T) ∧
      (¬ Function.Periodic (slantHelixParam 4 1 0) T) := by
  have hi2 : Irrational (√(1 + (2 : ℝ) ^ 2) / 2) := by
    rw [show (1 : ℝ) + 2 ^ 2 = ((5 : ℕ) : ℝ) by norm_num]
    exact (irrational_sqrt_of_between_ex (k := 2) (by decide) (by decide)).div_natCast
      (by decide : 2 ≠ 0)
  have hi3 : Irrational (√(1 + (3 : ℝ) ^ 2) / 3) := by
    rw [show (1 : ℝ) + 3 ^ 2 = ((10 : ℕ) : ℝ) by norm_num]
    exact (irrational_sqrt_of_between_ex (k := 3) (by decide) (by decide)).div_natCast
      (by decide : 3 ≠ 0)
  have hi4 : Irrational (√(1 + (4 : ℝ) ^ 2) / 4) := by
    rw [show (1 : ℝ) + 4 ^ 2 = ((17 : ℕ) : ℝ) by norm_num]
    exact (irrational_sqrt_of_between_ex (k := 4) (by decide) (by decide)).div_natCast
      (by decide : 4 ≠ 0)
  exact ⟨not_periodic_slantHelixParam_of_irrational (by norm_num) (by norm_num) hi2 hT,
    not_periodic_slantHelixParam_of_irrational (by norm_num) (by norm_num) hi3 hT,
    not_periodic_slantHelixParam_of_irrational (by norm_num) (by norm_num) hi4 hT⟩

/-! ### Section 5, Example 5.3: Sabban Indicatrix of Example 5.1 -/

/-- **Example 5.3** (`k__resel_slant.tex:405-448`): explicit Sabban binormal indicatrix curve $Y$
for parameters $a = 1, A = 0, B = 1$, equal to `sabbanBinormal example1Curve` on
$(0, \pi / 2)$. -/
noncomputable def example3YCurve (θ : ℝ) : ℝ³ :=
  toLp 2 ![
    Real.cos θ * Real.sin (√2 * θ) * Real.cos (Real.sin θ) -
      (Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    -Real.cos θ * Real.cos (√2 * θ) * Real.cos (Real.sin θ) -
      (Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example3YCurve`. -/
lemma example3YCurve_def (θ : ℝ) : example3YCurve θ = toLp 2 ![
    Real.cos θ * Real.sin (√2 * θ) * Real.cos (Real.sin θ) -
      (Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    -Real.cos θ * Real.cos (√2 * θ) * Real.cos (Real.sin θ) -
      (Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example3YCurve`. -/
@[simp, grind =] lemma example3YCurve_apply_zero (θ : ℝ) : (example3YCurve θ).ofLp 0 =
    Real.cos θ * Real.sin (√2 * θ) * Real.cos (Real.sin θ) -
      (Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2 *
        Real.cos (√2 * θ) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example3YCurve`. -/
@[simp, grind =] lemma example3YCurve_apply_one (θ : ℝ) : (example3YCurve θ).ofLp 1 =
    -Real.cos θ * Real.cos (√2 * θ) * Real.cos (Real.sin θ) -
      (Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2 *
        Real.sin (√2 * θ) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example3YCurve`. -/
@[simp, grind =] lemma example3YCurve_apply_two (θ : ℝ) : (example3YCurve θ).ofLp 2 =
    (-Real.sin (Real.sin θ) + Real.sin θ * Real.cos (Real.sin θ)) / √2 := by rfl

/-- `example3YCurve` agrees identically with `slantHelixParam 1 0 1`. -/
theorem example3YCurve_eq_slantHelixParam : example3YCurve = slantHelixParam 1 0 1 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  ext θ i; fin_cases i <;> simp [show (1 : ℝ) + 1 = 2 by norm_num] <;> field_simp [h2] <;> ring

/-- Antipodal curve `-example3YCurve` ($= \mathrm{slantHelixParam}\,1\,0\,(-1)$), matching
`sabbanBinormal example1Curve` on $(-\pi / 2, 0)$. -/
noncomputable def example3YCurvePaperLit (θ : ℝ) : ℝ³ :=
  toLp 2 ![
    -Real.cos θ * Real.sin (√2 * θ) * Real.cos (Real.sin θ) +
      (Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    Real.cos θ * Real.cos (√2 * θ) * Real.cos (Real.sin θ) +
      (Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.example3YCurvePaperLit`. -/
lemma example3YCurvePaperLit_def (θ : ℝ) : example3YCurvePaperLit θ = toLp 2 ![
    -Real.cos θ * Real.sin (√2 * θ) * Real.cos (Real.sin θ) +
      (Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2 * Real.cos (√2 * θ),
    Real.cos θ * Real.cos (√2 * θ) * Real.cos (Real.sin θ) +
      (Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2 * Real.sin (√2 * θ),
    (-Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.example3YCurvePaperLit`. -/
@[simp, grind =] lemma example3YCurvePaperLit_apply_zero (θ : ℝ) :
    (example3YCurvePaperLit θ).ofLp 0 =
      -Real.cos θ * Real.sin (√2 * θ) * Real.cos (Real.sin θ) +
        (Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2 *
          Real.cos (√2 * θ) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.example3YCurvePaperLit`. -/
@[simp, grind =] lemma example3YCurvePaperLit_apply_one (θ : ℝ) :
    (example3YCurvePaperLit θ).ofLp 1 =
      Real.cos θ * Real.cos (√2 * θ) * Real.cos (Real.sin θ) +
        (Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2 *
          Real.sin (√2 * θ) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.example3YCurvePaperLit`. -/
@[simp, grind =] lemma example3YCurvePaperLit_apply_two (θ : ℝ) :
    (example3YCurvePaperLit θ).ofLp 2 =
      (-Real.cos (Real.sin θ) * Real.sin θ + Real.sin (Real.sin θ)) / √2 := by rfl

/-- `example3YCurvePaperLit` is the antipodal reflection `-example3YCurve` and equals
`slantHelixParam 1 0 (-1)`. -/
theorem example3YCurvePaperLit_eq_neg :
    (∀ θ, example3YCurvePaperLit θ = -example3YCurve θ) ∧
      example3YCurvePaperLit = slantHelixParam 1 0 (-1) := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  refine ⟨fun θ ↦ ?_, ?_⟩
  · ext i; fin_cases i <;> simp <;> ring
  · ext θ i; fin_cases i <;> simp [show (1 : ℝ) + 1 = 2 by norm_num] <;> field_simp [h2] <;> ring

private lemma cross3_example1Curve_example1T (θ : ℝ) :
    cross3 (example1Curve θ) (example1T θ) = example3YCurve θ := by
  have h1 : example1Curve θ = (-Real.cos (Real.sin θ)) • frameN 1 θ +
      (-Real.sin (Real.sin θ)) • frameB 1 θ := by
    rw [example1Curve_eq_slantHelixParam, slantHelixParam_eq_frame_comb, paramP_def, paramQ_def]
    simp
  have hf := isRightHandedFrame3_paramFrame 1 θ
  rw [h1, example1T_eq_frameT, cross3_add_left, cross3_smul_left, cross3_smul_left, hf.cross3_n_t,
    hf.cross3_b_t, example3YCurve_eq_slantHelixParam, slantHelixParam_eq_frame_comb, paramP_def,
    paramQ_def]
  simp only [div_one, zero_mul, one_mul, zero_add, sub_zero, neg_smul, smul_neg, neg_neg]
  module

/-- On $(0, \pi / 2)$, the Sabban binormal indicatrix of `example1Curve` is `example3YCurve`. -/
theorem sabbanBinormal_example1Curve_eq_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    sabbanBinormal example1Curve θ = example3YCurve θ := by
  rw [sabbanBinormal_def, (frenet_example1Curve hθ).1, cross3_example1Curve_example1T]

/-- On $(-\pi / 2, 0)$, the Sabban binormal indicatrix of `example1Curve` is
`example3YCurvePaperLit` (`= -example3YCurve`). -/
theorem sabbanBinormal_example1Curve_eq_neg {θ : ℝ} (hθ : θ ∈ Ioo (-(Real.pi / 2)) 0) :
    sabbanBinormal example1Curve θ = example3YCurvePaperLit θ := by
  have hsin : Real.sin θ < 0 := by
    have hlt := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ.2) (by linarith [Real.pi_pos, hθ.1])
    rw [Real.sin_neg] at hlt; linarith
  have hP : 0 < paramP 1 1 0 θ := paramP_one_zero_pos le_rfl
  have hf := frenet_slantHelixParam (a := 1) (A := 1) (B := 0) one_ne_zero hsin.ne hP.ne'
  rw [← example1Curve_eq_slantHelixParam] at hf
  have hT : curveTangent example1Curve θ = -example1T θ := by
    rw [hf.1, div_one, ite_sgn_neg_ex (mul_neg_of_neg_of_pos hsin hP), neg_one_smul,
      ← example1T_eq_frameT]
  rw [sabbanBinormal_def, hT, cross3_neg_right, cross3_example1Curve_example1T,
    example3YCurvePaperLit_eq_neg.1 θ]

/-- At $\theta = \pi / 4$, the printed curve `example3YCurvePaperLit` is the negative of the true
Sabban indicatrix `sabbanBinormal example1Curve (π / 4)` and does not equal it. -/
theorem example3YCurvePaperLit_ne_sabbanBinormal :
    example3YCurvePaperLit (Real.pi / 4) = -sabbanBinormal example1Curve (Real.pi / 4) ∧
      example3YCurvePaperLit (Real.pi / 4) ≠ sabbanBinormal example1Curve (Real.pi / 4) := by
  have hpos := sabbanBinormal_example1Curve_eq_pos (θ := Real.pi / 4)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hlit := example3YCurvePaperLit_eq_neg.1 (Real.pi / 4)
  rw [← hpos] at hlit
  refine ⟨hlit, fun heq ↦ ?_⟩
  have h2zero : (2 : ℝ) • sabbanBinormal example1Curve (Real.pi / 4) = 0 := by
    have hadd : sabbanBinormal example1Curve (Real.pi / 4) +
        (-sabbanBinormal example1Curve (Real.pi / 4)) = 0 := add_neg_cancel _
    have h2 : (2 : ℝ) • sabbanBinormal example1Curve (Real.pi / 4) =
        sabbanBinormal example1Curve (Real.pi / 4) +
          sabbanBinormal example1Curve (Real.pi / 4) := two_smul ℝ _
    rw [h2]
    nth_rw 2 [← heq]
    rw [hlit, hadd]
  have hzero : sabbanBinormal example1Curve (Real.pi / 4) = 0 :=
    (smul_eq_zero.mp h2zero).resolve_left two_ne_zero
  have hnorm : ‖sabbanBinormal example1Curve (Real.pi / 4)‖ = 1 := by
    rw [hpos, example3YCurve_eq_slantHelixParam]
    exact norm_slantHelixParam (by norm_num) (Real.pi / 4)
  rw [hzero, norm_zero] at hnorm; norm_num at hnorm

/-- `example3YCurve` is $C^n$ for every $n$ and lies on the unit sphere $S^2$. -/
theorem contDiff_and_norm_example3YCurve {n : WithTop ℕ∞} :
    ContDiff ℝ n example3YCurve ∧ ∀ θ, ‖example3YCurve θ‖ = 1 := by
  rw [example3YCurve_eq_slantHelixParam]
  exact ⟨contDiff_slantHelixParam 1 0 1, norm_slantHelixParam (by norm_num)⟩

/-- Explicit Frenet apparatus of `example3YCurve` on $(0, \pi / 2)$. -/
theorem frenet_example3YCurve {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    curveTangent example3YCurve θ = example1T θ ∧
      principalNormal example3YCurve θ = example1N θ ∧
      curveBinormal example3YCurve θ = example1B θ ∧
      frenetCurvature example3YCurve θ = (Real.sin (Real.sin θ))⁻¹ ∧
      frenetTorsion example3YCurve θ = -(Real.cos θ / Real.sin θ) / Real.sin (Real.sin θ) ∧
      normalGeodesicCurvature example3YCurve θ = 1 := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hP : 0 < paramP 1 0 1 θ := by
    rw [paramP_def, zero_mul, zero_add, one_mul, div_one]
    exact Real.sin_pos_of_pos_of_lt_pi hsin (by linarith [Real.sin_le_one θ, Real.two_le_pi])
  have hP_val : paramP 1 0 1 θ = Real.sin (Real.sin θ) := by rw [paramP_def]; simp
  have hf := frenet_slantHelixParam (a := 1) (A := 0) (B := 1) one_ne_zero hsin.ne' hP.ne'
  rw [← example3YCurve_eq_slantHelixParam] at hf
  obtain ⟨hT, hκ, hN, hB⟩ := hf
  rw [div_one, ite_sgn_pos_ex (mul_pos hsin hP), one_smul, ← example1T_eq_frameT] at hT
  rw [ite_sgn_pos_ex hP, one_smul, ← example1N_eq_frameN] at hN
  rw [div_one, ite_sgn_pos_ex hsin, one_smul, ← example1B_eq_frameB] at hB
  rw [hP_val, abs_of_pos (by rwa [← hP_val])] at hκ
  have hτ := frenetTorsion_slantHelixParam (a := 1) (A := 0) (B := 1) (θ := θ) one_ne_zero
    hsin.ne' hP.ne'
  rw [← example3YCurve_eq_slantHelixParam, hP_val] at hτ
  have hσ := normalGeodesicCurvature_slantHelixParam (a := 1) (A := 0) (B := 1) (θ := θ)
    one_ne_zero hsin.ne' hP.ne'
  rw [← example3YCurve_eq_slantHelixParam, abs_one, ite_sgn_pos_ex hP, one_mul] at hσ
  exact ⟨hT, hN, hB, hκ, hτ, hσ⟩

/-- `example3YCurve` is a proper spherical slant helix on $(0, \pi / 2)$. -/
theorem isProperSlantHelixOn_example3YCurve :
    IsProperSlantHelixOn example3YCurve (Ioo 0 (Real.pi / 2)) := by
  rw [example3YCurve_eq_slantHelixParam]
  refine isProperSlantHelixOn_slantHelixParam one_ne_zero
    (fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])).ne')
    (fun θ hθ ↦ ?_)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  rw [paramP_def]
  simpa [zero_mul, zero_add, one_mul, div_one] using
    (Real.sin_pos_of_pos_of_lt_pi hsin (by linarith [Real.sin_le_one θ, Real.two_le_pi])).ne'

/-- On $(0, \pi / 2)$, the antipodal curve `example3YCurvePaperLit` has Frenet frame
`(-example1T, -example1N, example1B)` and is a proper spherical slant helix. -/
theorem frenet_example3YCurvePaperLit :
    (∀ θ ∈ Ioo 0 (Real.pi / 2),
      curveTangent example3YCurvePaperLit θ = -example1T θ ∧
      principalNormal example3YCurvePaperLit θ = -example1N θ ∧
      curveBinormal example3YCurvePaperLit θ = example1B θ) ∧
    IsProperSlantHelixOn example3YCurvePaperLit (Ioo 0 (Real.pi / 2)) := by
  have hlit := example3YCurvePaperLit_eq_neg.2
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have hP : paramP 1 0 (-1) θ < 0 := by
      rw [paramP_def, zero_mul, zero_add, div_one, neg_one_mul, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi hsin (by linarith [Real.sin_le_one θ, Real.two_le_pi])
    have hf := frenet_slantHelixParam (a := 1) (A := 0) (B := -1) one_ne_zero hsin.ne' hP.ne
    rw [← hlit] at hf
    refine ⟨?_, ?_, ?_⟩
    · rw [hf.1, div_one, ite_sgn_neg_ex (mul_neg_of_pos_of_neg hsin hP), neg_one_smul,
        ← example1T_eq_frameT]
    · rw [hf.2.2.1, ite_sgn_neg_ex hP, neg_one_smul, ← example1N_eq_frameN]
    · rw [hf.2.2.2, div_one, ite_sgn_pos_ex hsin, one_smul, ← example1B_eq_frameB]
  · rw [hlit]
    refine isProperSlantHelixOn_slantHelixParam one_ne_zero
      (fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])).ne')
      (fun θ hθ ↦ ?_)
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    rw [paramP_def]
    simpa [zero_mul, zero_add, div_one] using
      (Real.sin_pos_of_pos_of_lt_pi hsin (by linarith [Real.sin_le_one θ, Real.two_le_pi])).ne'

private lemma deriv_const_smul_ex {c : ℝ} {γ : ℝ → ℝ³} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s ↦ c • γ s) t = c • deriv γ t :=
  (hγ.hasDerivAt.const_smul c).deriv

private lemma deriv_deriv_const_smul_ex {c : ℝ} {γ : ℝ → ℝ³} {t : ℝ} (hγ : ContDiff ℝ 2 γ) :
    deriv (deriv (fun s ↦ c • γ s)) t = c • deriv (deriv γ) t := by
  have heq : deriv (fun s ↦ c • γ s) = fun s ↦ c • deriv γ s :=
    funext fun s ↦ deriv_const_smul_ex ((hγ.differentiable (by norm_num)).differentiableAt)
  rw [heq]
  exact deriv_const_smul_ex
    ((hγ.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma deriv3_const_smul_ex {c : ℝ} {γ : ℝ → ℝ³} {t : ℝ} (hγ : ContDiff ℝ 3 γ) :
    deriv (deriv (deriv (fun s ↦ c • γ s))) t = c • deriv (deriv (deriv γ)) t := by
  have heq : deriv (deriv (fun s ↦ c • γ s)) = fun s ↦ c • deriv (deriv γ) s :=
    funext fun s ↦ deriv_deriv_const_smul_ex (hγ.of_le (by norm_num))
  rw [heq]
  exact deriv_const_smul_ex
    (((hγ.contDiffAt.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero)

private lemma frenetCurvature_const_smul_ex {c : ℝ} (hc : 0 < c) {γ : ℝ → ℝ³}
    (hγ : ContDiff ℝ 2 γ) (t : ℝ) :
    frenetCurvature (fun s ↦ c • γ s) t = c⁻¹ * frenetCurvature γ t := by
  have hd1 :=
    deriv_const_smul_ex (c := c) ((hγ.differentiable (by norm_num)).differentiableAt (x := t))
  have hd2 := deriv_deriv_const_smul_ex (c := c) (t := t) hγ
  have hcr : cross3 (deriv (fun s ↦ c • γ s) t) (deriv (deriv (fun s ↦ c • γ s)) t) =
      (c ^ 2) • cross3 (deriv γ t) (deriv (deriv γ) t) := by
    rw [hd1, hd2, cross3_smul_left, cross3_smul_right, smul_smul, sq]
  rw [frenetCurvature_eq_norm_crossProduct_div, frenetCurvature_eq_norm_crossProduct_div,
    ← cross3_def, ← cross3_def, hcr, hd1, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hc, abs_of_pos (pow_pos hc 2), mul_pow]
  field_simp [hc.ne']

private lemma frenetTorsion_const_smul_ex {c : ℝ} (hc : 0 < c) {γ : ℝ → ℝ³}
    (hγ : ContDiff ℝ 3 γ) {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    frenetTorsion (fun s ↦ c • γ s) t = c⁻¹ * frenetTorsion γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 :=
    deriv_const_smul_ex (c := c) ((hγ.differentiable (by norm_num)).differentiableAt (x := t))
  have hd2 := deriv_deriv_const_smul_ex (c := c) (t := t) (hγ.of_le (by norm_num))
  have hd3 := deriv3_const_smul_ex (c := c) (t := t) hγ
  have hcr : cross3 (deriv (fun s ↦ c • γ s) t) (deriv (deriv (fun s ↦ c • γ s)) t) =
      (c ^ 2) • cross3 (deriv γ t) (deriv (deriv γ) t) := by
    rw [hd1, hd2, cross3_smul_left, cross3_smul_right, smul_smul, sq]
  have hreg_s : deriv (fun s ↦ c • γ s) t ≠ 0 := by rw [hd1]; exact smul_ne_zero hc.ne' hreg
  have hacc_s : curveNormalAccel (fun s ↦ c • γ s) t ≠ 0 := by
    rw [curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg_s, ← cross3_def, hcr]
    exact smul_ne_zero (pow_ne_zero 2 hc.ne') (by
      rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc)
  rw [frenetTorsion_eq_inner_crossProduct_div (hγ.const_smul c).contDiffAt hreg_s hacc_s,
    frenetTorsion_eq_inner_crossProduct_div hγ.contDiffAt hreg hacc,
    ← cross3_def, ← cross3_def, hcr, hd3, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hc 2), mul_pow]
  field_simp [hc.ne']

/-- **Sharpness witness for fixed-radius normalization in Wong's ODE**: for any fixed $r > 0$,
scaling `example1Curve` by $2r$ produces a $C^\infty$ curve on $(0, \pi / 2)$ with $\kappa > 0$,
$\tau \neq 0$, and $(\kappa^{-1})' \neq 0$ that satisfies Wong's homogeneous differential equation
everywhere on $(0, \pi / 2)$ yet does not lie on any sphere of radius $r$. -/
theorem exists_wong_ode_not_isSpherical_radius {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ → ℝ³, ContDiff ℝ ⊤ α ∧
      (∀ s ∈ Ioo 0 (Real.pi / 2), 0 < frenetCurvature α s) ∧
      (∀ s ∈ Ioo 0 (Real.pi / 2), frenetTorsion α s ≠ 0) ∧
      (∀ s ∈ Ioo 0 (Real.pi / 2), deriv (fun u ↦ (frenetCurvature α u)⁻¹) s ≠ 0) ∧
      (∀ s ∈ Ioo 0 (Real.pi / 2),
        ‖deriv α s‖⁻¹ *
            deriv (fun u ↦ (‖deriv α u‖ * frenetTorsion α u)⁻¹ *
              deriv (fun v ↦ (frenetCurvature α v)⁻¹) u) s +
          frenetTorsion α s / frenetCurvature α s = 0) ∧
      ¬ IsSphericalCurveOn α r (Ioo 0 (Real.pi / 2)) := by
  let c : ℝ := 2 * r
  have hc : 0 < c := by dsimp [c]; linarith
  let α : ℝ → ℝ³ := fun s ↦ c • example1Curve s
  have hα_smooth : ContDiff ℝ ⊤ α := contDiff_example1Curve.const_smul c
  have hα_sph2r : IsSphericalCurveOn α c (Ioo 0 (Real.pi / 2)) :=
    isSphericalCurveOn_iff.mpr ⟨hc, 0, fun s _ ↦ by
      simp [α, norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_example1Curve]⟩
  have hκ_pos : ∀ s ∈ Ioo 0 (Real.pi / 2), 0 < frenetCurvature α s := fun s hs ↦ by
    rw [frenetCurvature_const_smul_ex hc contDiff_example1Curve s]
    exact mul_pos (inv_pos.mpr hc) (lt_trans zero_lt_one (frenet_example1Curve hs).2.2.2.2.1)
  have hτ_ne : ∀ s ∈ Ioo 0 (Real.pi / 2), frenetTorsion α s ≠ 0 := fun s hs ↦ by
    have hf := frenet_example1Curve hs
    rw [frenetTorsion_const_smul_ex hc contDiff_example1Curve (lt_trans zero_lt_one hf.2.2.2.2.1),
      hf.2.2.2.2.2.1]
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_pos, hs.2])).ne'
    have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩).ne'
    have hcs : Real.cos (Real.sin s) ≠ 0 := by
      have hp := lt_trans zero_lt_one hf.2.2.2.2.1; rw [hf.2.2.2.1] at hp; exact (inv_pos.mp hp).ne'
    exact mul_ne_zero (inv_ne_zero hc.ne')
      (div_ne_zero (neg_ne_zero.mpr (div_ne_zero hcos hsin)) hcs)
  have hκ'_ne : ∀ s ∈ Ioo 0 (Real.pi / 2),
      deriv (fun u ↦ (frenetCurvature α u)⁻¹) s ≠ 0 := fun s hs ↦ by
    have hev : (fun u ↦ (frenetCurvature α u)⁻¹) =ᶠ[nhds s]
        fun u ↦ c * Real.cos (Real.sin u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      rw [frenetCurvature_const_smul_ex hc contDiff_example1Curve u,
        (frenet_example1Curve hu).2.2.2.1, mul_inv, inv_inv, inv_inv]
    have hd : HasDerivAt (fun u ↦ c * Real.cos (Real.sin u))
        (c * (-Real.sin (Real.sin s) * Real.cos s)) s :=
      ((Real.hasDerivAt_cos (Real.sin s)).comp s (Real.hasDerivAt_sin s)).const_mul c
    rw [hev.deriv_eq, hd.deriv]
    have hsin := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_pos, hs.2])
    have hss := Real.sin_pos_of_pos_of_lt_pi hsin (by linarith [Real.sin_le_one s, Real.two_le_pi])
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
    exact mul_ne_zero hc.ne' (mul_ne_zero (neg_ne_zero.mpr hss.ne') hcos.ne')
  have hode : ∀ s ∈ Ioo 0 (Real.pi / 2),
      ‖deriv α s‖⁻¹ *
          deriv (fun u ↦ (‖deriv α u‖ * frenetTorsion α u)⁻¹ *
            deriv (fun v ↦ (frenetCurvature α v)⁻¹) u) s +
        frenetTorsion α s / frenetCurvature α s = 0 := fun s hs ↦
    wong_ode_of_isSpherical hs (hα_smooth.of_le (by simp)).contDiffOn hα_sph2r
      (hκ_pos s hs) (hτ_ne s hs)
  refine ⟨α, hα_smooth, hκ_pos, hτ_ne, hκ'_ne, hode, fun hsph_r ↦ ?_⟩
  have ht₀ : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsq_c := wong_sq_eq_of_isSpherical ht₀ (hα_smooth.of_le (by simp)).contDiffOn hα_sph2r
    (hκ_pos _ ht₀) (hτ_ne _ ht₀)
  have hsq_r := wong_sq_eq_of_isSpherical ht₀ (hα_smooth.of_le (by simp)).contDiffOn hsph_r
    (hκ_pos _ ht₀) (hτ_ne _ ht₀)
  have hcr : c ^ 2 = r ^ 2 := hsq_c.symm.trans hsq_r
  dsimp only [c] at hcr; nlinarith

end SphericalSlantExamples

end Papers.arxiv_1308_5532
