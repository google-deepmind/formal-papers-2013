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

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Basic
public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Projection
public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Salkowski
public import PaperLib.Geometry.DifferentialGeometry.SphericalCurve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Parametrization of Spherical Slant Helices

This module formalizes the explicit Section 4 construction of *On Spherical Slant Helices in
Euclidean 3-Space* (`arXiv:1308.5532`) by Çetin Camcı, Levent Kula, and Mesut Altınok in
`EuclideanSpace ℝ (Fin 3)`:

- The planar projection tangent angle $\phi_\pi(a, \theta)$ together with its derivative and
  trigonometric identities (`phiPi`, `hasDerivAt_phiPi`, `phiPi_deriv_eq_projCurv_mul_speed`,
  `cos_phiPi`, `sin_phiPi`, `cos_sin_phiPi_of_pos`).
- The moving right-handed orthonormal frame $(T_{\mathrm{pap}}, N_{\mathrm{pap}},
  B_{\mathrm{pap}})$ and its differential system (`frameT`, `frameN`, `frameB`,
  `isRightHandedFrame3_paramFrame`, `hasDerivAt_frameT`, `hasDerivAt_frameN`,
  `hasDerivAt_frameB`).
- The explicit spherical slant helix parametrization $\alpha(a, A, B, \theta)$ (`paramP`,
  `paramQ`, `slantHelixParam`), its frame representation (`slantHelixParam_eq_frame_comb`),
  smoothness (`contDiff_slantHelixParam`), unit-sphere property (`norm_slantHelixParam`,
  `isSphericalCurveOn_slantHelixParam`), and counterexample to the literal unscaled second term
  in the paper's $z$-coordinate (`slantHelixParamPaperLit`,
  `norm_slantHelixParamPaperLit_ne_one`).

## Main declarations

- `Papers.arxiv_1308_5532.phiPi`, `Papers.arxiv_1308_5532.hasDerivAt_phiPi`,
  `Papers.arxiv_1308_5532.cos_phiPi`, `Papers.arxiv_1308_5532.sin_phiPi`.
- `Papers.arxiv_1308_5532.frameT`, `Papers.arxiv_1308_5532.frameN`,
  `Papers.arxiv_1308_5532.frameB`, `Papers.arxiv_1308_5532.isRightHandedFrame3_paramFrame`,
  `Papers.arxiv_1308_5532.hasDerivAt_frameT`, `Papers.arxiv_1308_5532.hasDerivAt_frameN`,
  `Papers.arxiv_1308_5532.hasDerivAt_frameB`.
- `Papers.arxiv_1308_5532.paramP`, `Papers.arxiv_1308_5532.paramQ`,
  `Papers.arxiv_1308_5532.slantHelixParam`,
  `Papers.arxiv_1308_5532.slantHelixParamPaperLit`,
  `Papers.arxiv_1308_5532.slantHelixParam_eq_frame_comb`,
  `Papers.arxiv_1308_5532.norm_slantHelixParam`,
  `Papers.arxiv_1308_5532.norm_slantHelixParamPaperLit_ne_one`.

## Source correspondence

Corresponds to Section 4 (equations (4.1)–(4.3) and the explicit parametrization
for $x, y, z$, lines 209–270) of `k__resel_slant.tex`
(`arXiv:1308.5532`).

## Formalization notes

- Missing outer factor $1/\sqrt{1+a^2}$ in the second term of $z(\theta)$ (line 266): the literal
  formula drops parentheses around the second term so the outer factor only multiplies the first
  term; `norm_slantHelixParamPaperLit_ne_one` verifies that the literal curve leaves $S^2$ at
  $(a, A, B, \theta) = (1, 1, 0, \pi / 4)$.
-/

public section

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1308_5532

section SphericalSlantParametrization

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Euclidean and Trigonometric Helpers -/

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]; ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private lemma inv_abs_mul_eq_ite {x : ℝ} (hx : x ≠ 0) :
    |x|⁻¹ * x = if 0 < x then (1 : ℝ) else -1 := by
  split_ifs with h
  · rw [abs_of_pos h, inv_mul_cancel₀ h.ne']
  · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne]

/-! ### Part 1: Projection Tangent Angle $\phi_\pi$ -/

/-- The planar projection tangent angle
$\phi_\pi(a, \theta) = -\arctan\left(\frac{\sqrt{1+a^2}}{a}\tan\theta\right) +
\frac{\sqrt{1+a^2}}{a}\theta$. -/
noncomputable def phiPi (a θ : ℝ) : ℝ :=
  -Real.arctan (√(1 + a ^ 2) / a * Real.tan θ) + √(1 + a ^ 2) / a * θ

/-- Definitional unfolding of `Papers.arxiv_1308_5532.phiPi`. -/
lemma phiPi_def (a θ : ℝ) :
    phiPi a θ = -Real.arctan (√(1 + a ^ 2) / a * Real.tan θ) + √(1 + a ^ 2) / a * θ := by rfl

/-- Evaluation of `Papers.arxiv_1308_5532.phiPi`. -/
@[simp, grind =] lemma phiPi_apply (a θ : ℝ) :
    phiPi a θ = -Real.arctan (√(1 + a ^ 2) / a * Real.tan θ) + √(1 + a ^ 2) / a * θ := by rfl

/-- Derivative of $\phi_\pi(a, \theta)$ with respect to $\theta$ when $a \neq 0$ and
$\cos\theta \neq 0$:
$\frac{d}{d\theta}\phi_\pi(a, \theta) = \frac{\sqrt{1+a^2} \sin^2\theta}{a(a^2+\sin^2\theta)}$. -/
theorem hasDerivAt_phiPi {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    HasDerivAt (phiPi a)
      (√(1 + a ^ 2) * Real.sin θ ^ 2 / (a * (a ^ 2 + Real.sin θ ^ 2))) θ := by
  let w : ℝ := √(1 + a ^ 2)
  have hw2 : w ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have ha2sin : a ^ 2 + Real.sin θ ^ 2 ≠ 0 := (by positivity : 0 < a ^ 2 + Real.sin θ ^ 2).ne'
  have htan : HasDerivAt Real.tan (1 / Real.cos θ ^ 2) θ := Real.hasDerivAt_tan hcos
  have hu : HasDerivAt (fun t ↦ w / a * Real.tan t) (w / a * (1 / Real.cos θ ^ 2)) θ :=
    htan.const_mul (w / a)
  have harc : HasDerivAt (fun t ↦ -Real.arctan (w / a * Real.tan t))
      (-(1 / (1 + (w / a * Real.tan θ) ^ 2) * (w / a * (1 / Real.cos θ ^ 2)))) θ :=
    (hu.arctan).neg
  have hlin : HasDerivAt (fun t ↦ w / a * t) (w / a) θ := by
    simpa using (hasDerivAt_id' θ).const_mul (w / a)
  refine (harc.add hlin).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  have htrig := Real.sin_sq_add_cos_sq θ
  have h1u : 1 + (w / a * (Real.sin θ / Real.cos θ)) ^ 2 =
      (a ^ 2 + Real.sin θ ^ 2) / (a ^ 2 * Real.cos θ ^ 2) := by
    field_simp [ha, hcos]; nlinarith [hw2, htrig]
  rw [h1u]
  field_simp [ha, hcos, ha2sin]
  ring

/-- Consistency between $\phi_\pi'$ and the projected planar curvature formula
$\kappa_\pi \frac{ds_\pi}{d\theta}$ when $a \neq 0$, $\cos\theta \neq 0$, and $P \neq 0$. -/
theorem phiPi_deriv_eq_projCurv_mul_speed {a P θ : ℝ} (ha : a ≠ 0) (hP : P ≠ 0) :
    ((1 + a ^ 2) * Real.sin θ / (a ^ 2 + Real.sin θ ^ 2) ^ ((3 : ℝ) / 2)) * P⁻¹ *
        ((P * Real.sin θ / a) * (√(a ^ 2 + Real.sin θ ^ 2) / √(1 + a ^ 2))) =
      √(1 + a ^ 2) * Real.sin θ ^ 2 / (a * (a ^ 2 + Real.sin θ ^ 2)) := by
  have ha2sin : 0 < a ^ 2 + Real.sin θ ^ 2 := by positivity
  have h1a : 0 < 1 + a ^ 2 := by positivity
  have hrpow : (a ^ 2 + Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) =
      (a ^ 2 + Real.sin θ ^ 2) * √(a ^ 2 + Real.sin θ ^ 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add ha2sin, Real.rpow_one,
      Real.sqrt_eq_rpow, one_div]
  rw [hrpow]
  have hw2 : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt h1a.le
  field_simp [ha, hP, ha2sin.ne', (Real.sqrt_pos.mpr ha2sin).ne',
    (Real.sqrt_pos.mpr h1a).ne']
  nlinarith [hw2]

private lemma cos_sin_arctan_scaled {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    let w := √(1 + a ^ 2)
    let s := if 0 < a * Real.cos θ then (1 : ℝ) else -1
    Real.cos (Real.arctan (w / a * Real.tan θ)) =
        s * (a * Real.cos θ / √(a ^ 2 + Real.sin θ ^ 2)) ∧
      Real.sin (Real.arctan (w / a * Real.tan θ)) =
        s * (w * Real.sin θ / √(a ^ 2 + Real.sin θ ^ 2)) := by
  intro w s
  have hw2 : w ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have htrig := Real.sin_sq_add_cos_sq θ
  have ha2sin : 0 < a ^ 2 + Real.sin θ ^ 2 := by positivity
  have hacos_ne : a * Real.cos θ ≠ 0 := mul_ne_zero ha hcos
  have h1u : 1 + (w / a * Real.tan θ) ^ 2 =
      (a ^ 2 + Real.sin θ ^ 2) / (a * Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ha, hcos]; nlinarith [hw2, htrig]
  have hsqrt_1u : √(1 + (w / a * Real.tan θ) ^ 2) =
      √(a ^ 2 + Real.sin θ ^ 2) / |a * Real.cos θ| := by
    rw [h1u, Real.sqrt_div ha2sin.le, Real.sqrt_sq_eq_abs]
  have hsign : |a * Real.cos θ| = s * (a * Real.cos θ) := by
    dsimp only [s]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · have hlt : a * Real.cos θ < 0 := lt_of_le_of_ne (not_lt.mp h) hacos_ne
      rw [abs_of_neg hlt]; ring
  have hc : Real.cos (Real.arctan (w / a * Real.tan θ)) =
      s * (a * Real.cos θ / √(a ^ 2 + Real.sin θ ^ 2)) := by
    rw [Real.cos_arctan, hsqrt_1u, one_div_div, hsign]
    ring
  have hs : Real.sin (Real.arctan (w / a * Real.tan θ)) =
      s * (w * Real.sin θ / √(a ^ 2 + Real.sin θ ^ 2)) := by
    rw [Real.sin_arctan, hsqrt_1u, Real.tan_eq_sin_div_cos, hsign]
    have hsq_ne : √(a ^ 2 + Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr ha2sin).ne'
    have hs2 : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    field_simp [ha, hcos, hsq_ne]
  exact ⟨hc, hs⟩

/-- Cosine of the projection tangent angle $\phi_\pi(a, \theta)$ for $a \neq 0$ and
$\cos\theta \neq 0$. -/
theorem cos_phiPi {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    let w := √(1 + a ^ 2)
    let s := if 0 < a * Real.cos θ then (1 : ℝ) else -1
    Real.cos (phiPi a θ) = s * ((a * Real.cos θ / √(a ^ 2 + Real.sin θ ^ 2)) *
        Real.cos (w / a * θ) +
      (w * Real.sin θ / √(a ^ 2 + Real.sin θ ^ 2)) * Real.sin (w / a * θ)) := by
  intro w s
  obtain ⟨hc, hs⟩ := cos_sin_arctan_scaled ha hcos
  rw [phiPi_def, neg_add_eq_sub, Real.cos_sub, hc, hs]
  dsimp only [w, s]
  ring

/-- Sine of the projection tangent angle $\phi_\pi(a, \theta)$ for $a \neq 0$ and
$\cos\theta \neq 0$. -/
theorem sin_phiPi {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    let w := √(1 + a ^ 2)
    let s := if 0 < a * Real.cos θ then (1 : ℝ) else -1
    Real.sin (phiPi a θ) = s * ((a * Real.cos θ / √(a ^ 2 + Real.sin θ ^ 2)) *
        Real.sin (w / a * θ) -
      (w * Real.sin θ / √(a ^ 2 + Real.sin θ ^ 2)) * Real.cos (w / a * θ)) := by
  intro w s
  obtain ⟨hc, hs⟩ := cos_sin_arctan_scaled ha hcos
  rw [phiPi_def, neg_add_eq_sub, Real.sin_sub, hc, hs]
  dsimp only [w, s]
  ring

/-- Positive-branch specialization of `cos_phiPi` and `sin_phiPi` when $a \cos\theta > 0$. -/
theorem cos_sin_phiPi_of_pos {a θ : ℝ} (ha : a ≠ 0) (hpos : 0 < a * Real.cos θ) :
    let w := √(1 + a ^ 2)
    Real.cos (phiPi a θ) = (a * Real.cos θ / √(a ^ 2 + Real.sin θ ^ 2)) * Real.cos (w / a * θ) +
        (w * Real.sin θ / √(a ^ 2 + Real.sin θ ^ 2)) * Real.sin (w / a * θ) ∧
      Real.sin (phiPi a θ) = (a * Real.cos θ / √(a ^ 2 + Real.sin θ ^ 2)) * Real.sin (w / a * θ) -
        (w * Real.sin θ / √(a ^ 2 + Real.sin θ ^ 2)) * Real.cos (w / a * θ) := by
  have hcos : Real.cos θ ≠ 0 := right_ne_zero_of_mul hpos.ne'
  refine ⟨?_, ?_⟩
  · simpa [hpos] using cos_phiPi ha hcos
  · simpa [hpos] using sin_phiPi ha hcos

/-! ### Part 2: Moving Orthonormal Frame and Spherical Slant Helix Parametrization -/

/-- Tangent frame vector $T_{\mathrm{pap}}(a, \theta)$ of the spherical slant helix
parametrization. -/
noncomputable def frameT (a θ : ℝ) : ℝ³ :=
  let w := √(1 + a ^ 2)
  let ψ := w / a * θ
  toLp 2 ![
    a * Real.cos θ * Real.cos ψ / w + Real.sin θ * Real.sin ψ,
    a * Real.cos θ * Real.sin ψ / w - Real.sin θ * Real.cos ψ,
    -Real.cos θ / w]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.frameT`. -/
lemma frameT_def (a θ : ℝ) :
    frameT a θ =
      toLp 2 ![
        a * Real.cos θ * Real.cos (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) +
          Real.sin θ * Real.sin (√(1 + a ^ 2) / a * θ),
        a * Real.cos θ * Real.sin (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) -
          Real.sin θ * Real.cos (√(1 + a ^ 2) / a * θ),
        -Real.cos θ / √(1 + a ^ 2)] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.frameT`. -/
@[simp, grind =] lemma frameT_apply_zero (a θ : ℝ) :
    (frameT a θ).ofLp 0 =
      a * Real.cos θ * Real.cos (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) +
        Real.sin θ * Real.sin (√(1 + a ^ 2) / a * θ) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.frameT`. -/
@[simp, grind =] lemma frameT_apply_one (a θ : ℝ) :
    (frameT a θ).ofLp 1 =
      a * Real.cos θ * Real.sin (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) -
        Real.sin θ * Real.cos (√(1 + a ^ 2) / a * θ) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.frameT`. -/
@[simp, grind =] lemma frameT_apply_two (a θ : ℝ) :
    (frameT a θ).ofLp 2 = -Real.cos θ / √(1 + a ^ 2) := by rfl

/-- Principal-normal frame vector $N_{\mathrm{pap}}(a, \theta)$ of the spherical slant helix
parametrization. -/
noncomputable def frameN (a θ : ℝ) : ℝ³ :=
  let w := √(1 + a ^ 2)
  let ψ := w / a * θ
  toLp 2 ![Real.cos ψ / w, Real.sin ψ / w, a / w]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.frameN`. -/
lemma frameN_def (a θ : ℝ) :
    frameN a θ = toLp 2 ![
      Real.cos (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2),
      Real.sin (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2),
      a / √(1 + a ^ 2)] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.frameN`. -/
@[simp, grind =] lemma frameN_apply_zero (a θ : ℝ) :
    (frameN a θ).ofLp 0 = Real.cos (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.frameN`. -/
@[simp, grind =] lemma frameN_apply_one (a θ : ℝ) :
    (frameN a θ).ofLp 1 = Real.sin (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.frameN`. -/
@[simp, grind =] lemma frameN_apply_two (a θ : ℝ) :
    (frameN a θ).ofLp 2 = a / √(1 + a ^ 2) := by rfl

/-- Binormal frame vector $B_{\mathrm{pap}}(a, \theta)$ of the spherical slant helix
parametrization. -/
noncomputable def frameB (a θ : ℝ) : ℝ³ :=
  let w := √(1 + a ^ 2)
  let ψ := w / a * θ
  toLp 2 ![
    -a * Real.sin θ * Real.cos ψ / w + Real.cos θ * Real.sin ψ,
    -a * Real.sin θ * Real.sin ψ / w - Real.cos θ * Real.cos ψ,
    Real.sin θ / w]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.frameB`. -/
lemma frameB_def (a θ : ℝ) :
    frameB a θ =
      toLp 2 ![
        -a * Real.sin θ * Real.cos (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) +
          Real.cos θ * Real.sin (√(1 + a ^ 2) / a * θ),
        -a * Real.sin θ * Real.sin (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) -
          Real.cos θ * Real.cos (√(1 + a ^ 2) / a * θ),
        Real.sin θ / √(1 + a ^ 2)] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.frameB`. -/
@[simp, grind =] lemma frameB_apply_zero (a θ : ℝ) :
    (frameB a θ).ofLp 0 =
      -a * Real.sin θ * Real.cos (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) +
        Real.cos θ * Real.sin (√(1 + a ^ 2) / a * θ) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.frameB`. -/
@[simp, grind =] lemma frameB_apply_one (a θ : ℝ) :
    (frameB a θ).ofLp 1 =
      -a * Real.sin θ * Real.sin (√(1 + a ^ 2) / a * θ) / √(1 + a ^ 2) -
        Real.cos θ * Real.cos (√(1 + a ^ 2) / a * θ) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.frameB`. -/
@[simp, grind =] lemma frameB_apply_two (a θ : ℝ) :
    (frameB a θ).ofLp 2 = Real.sin θ / √(1 + a ^ 2) := by rfl

/-- `frameT a` is $C^n$ for every $n$ and every $a \in \mathbb{R}$. -/
theorem contDiff_frameT (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (frameT a) := by
  have hψ : ContDiff ℝ n (fun θ : ℝ ↦ √(1 + a ^ 2) / a * θ) := contDiff_const.mul contDiff_id
  refine contDiff_euclidean.mpr fun i ↦ ?_; fin_cases i
  · exact (((contDiff_const.mul Real.contDiff_cos).mul
      (Real.contDiff_cos.comp hψ)).div_const _).add
      (Real.contDiff_sin.mul (Real.contDiff_sin.comp hψ))
  · exact (((contDiff_const.mul Real.contDiff_cos).mul
      (Real.contDiff_sin.comp hψ)).div_const _).sub
      (Real.contDiff_sin.mul (Real.contDiff_cos.comp hψ))
  · exact Real.contDiff_cos.neg.div_const _

/-- `frameN a` is $C^n$ for every $n$ and every $a \in \mathbb{R}$. -/
theorem contDiff_frameN (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (frameN a) := by
  have hψ : ContDiff ℝ n (fun θ : ℝ ↦ √(1 + a ^ 2) / a * θ) := contDiff_const.mul contDiff_id
  refine contDiff_euclidean.mpr fun i ↦ ?_; fin_cases i
  · exact (Real.contDiff_cos.comp hψ).div_const _
  · exact (Real.contDiff_sin.comp hψ).div_const _
  · exact contDiff_const

/-- `frameB a` is $C^n$ for every $n$ and every $a \in \mathbb{R}$. -/
theorem contDiff_frameB (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (frameB a) := by
  have hψ : ContDiff ℝ n (fun θ : ℝ ↦ √(1 + a ^ 2) / a * θ) := contDiff_const.mul contDiff_id
  refine contDiff_euclidean.mpr fun i ↦ ?_; fin_cases i
  · exact (((contDiff_const.mul Real.contDiff_sin).mul
      (Real.contDiff_cos.comp hψ)).div_const _).add
      (Real.contDiff_cos.mul (Real.contDiff_sin.comp hψ))
  · exact (((contDiff_const.mul Real.contDiff_sin).mul
      (Real.contDiff_sin.comp hψ)).div_const _).sub
      (Real.contDiff_cos.mul (Real.contDiff_cos.comp hψ))
  · exact Real.contDiff_sin.div_const _

/-- The triple $(T_{\mathrm{pap}}(a, \theta), N_{\mathrm{pap}}(a, \theta),
B_{\mathrm{pap}}(a, \theta))$ is a right-handed orthonormal frame in $\mathbb{R}^3$ for all
$a, \theta \in \mathbb{R}$. -/
theorem isRightHandedFrame3_paramFrame (a θ : ℝ) :
    IsRightHandedFrame3 (frameT a θ) (frameN a θ) (frameB a θ) := by
  let w : ℝ := √(1 + a ^ 2)
  let ψ : ℝ := w / a * θ
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have htrig1 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have htrig2 : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  rw [isRightHandedFrame3_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, frameT_def, norm_sq_toLp_vec3]
    change (a * Real.cos θ * Real.cos ψ / w + Real.sin θ * Real.sin ψ) ^ 2 +
        (a * Real.cos θ * Real.sin ψ / w - Real.sin θ * Real.cos ψ) ^ 2 +
        (-Real.cos θ / w) ^ 2 = 1
    field_simp [hwpos.ne']
    linear_combination (a ^ 2 * Real.cos θ ^ 2 + w ^ 2 * Real.sin θ ^ 2) * htrig2 -
      Real.cos θ ^ 2 * hw2 + w ^ 2 * htrig1
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, frameN_def, norm_sq_toLp_vec3]
    change (Real.cos ψ / w) ^ 2 + (Real.sin ψ / w) ^ 2 + (a / w) ^ 2 = 1
    field_simp [hwpos.ne']
    linear_combination htrig2 - hw2
  · rw [frameT_def, frameN_def, inner_toLp_vec3]
    change (a * Real.cos θ * Real.cos ψ / w + Real.sin θ * Real.sin ψ) * (Real.cos ψ / w) +
        (a * Real.cos θ * Real.sin ψ / w - Real.sin θ * Real.cos ψ) * (Real.sin ψ / w) +
        (-Real.cos θ / w) * (a / w) = 0
    field_simp [hwpos.ne']
    linear_combination a * Real.cos θ * htrig2
  · ext i
    rw [frameB_def, frameT_def, frameN_def]
    fin_cases i
    · dsimp; rw [cross3_apply_zero]; dsimp
      change -a * Real.sin θ * Real.cos ψ / w + Real.cos θ * Real.sin ψ =
        (a * Real.cos θ * Real.sin ψ / w - Real.sin θ * Real.cos ψ) * (a / w) -
          (-Real.cos θ / w) * (Real.sin ψ / w)
      field_simp [hwpos.ne']
      linear_combination (Real.cos θ * Real.sin ψ) * hw2
    · dsimp; rw [cross3_apply_one]; dsimp
      change -a * Real.sin θ * Real.sin ψ / w - Real.cos θ * Real.cos ψ =
        (-Real.cos θ / w) * (Real.cos ψ / w) -
          (a * Real.cos θ * Real.cos ψ / w + Real.sin θ * Real.sin ψ) * (a / w)
      field_simp [hwpos.ne']
      linear_combination -(Real.cos θ * Real.cos ψ) * hw2
    · dsimp; rw [cross3_apply_two]; dsimp
      change Real.sin θ / w =
        (a * Real.cos θ * Real.cos ψ / w + Real.sin θ * Real.sin ψ) * (Real.sin ψ / w) -
          (a * Real.cos θ * Real.sin ψ / w - Real.sin θ * Real.cos ψ) * (Real.cos ψ / w)
      field_simp [hwpos.ne']
      ring_nf; rw [eq_sub_of_add_eq htrig2]; ring

/-- Derivative of `frameT a` when $a \neq 0$:
$T'_{\mathrm{pap}}(a, \theta) = \frac{\sin\theta}{a} N_{\mathrm{pap}}(a, \theta)$. -/
theorem hasDerivAt_frameT {a : ℝ} (ha : a ≠ 0) (θ : ℝ) :
    HasDerivAt (frameT a) ((Real.sin θ / a) • frameN a θ) θ := by
  let w : ℝ := √(1 + a ^ 2)
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hψ : HasDerivAt (fun t ↦ w / a * t) (w / a) θ := by
    simpa using (hasDerivAt_id' θ).const_mul (w / a)
  have hcψ : HasDerivAt (fun t ↦ Real.cos (w / a * t)) (-(w / a) * Real.sin (w / a * θ)) θ :=
    ((Real.hasDerivAt_cos _).comp θ hψ).congr_deriv (by ring)
  have hsψ : HasDerivAt (fun t ↦ Real.sin (w / a * t)) ((w / a) * Real.cos (w / a * θ)) θ :=
    ((Real.hasDerivAt_sin _).comp θ hψ).congr_deriv (by ring)
  have h0 : HasDerivAt (fun t ↦ a * Real.cos t * Real.cos (w / a * t) / w +
        Real.sin t * Real.sin (w / a * t))
      (Real.sin θ / a * (Real.cos (w / a * θ) / w)) θ := by
    refine (((((Real.hasDerivAt_cos θ).const_mul a).mul hcψ).div_const w).add
      ((Real.hasDerivAt_sin θ).mul hsψ)).congr_deriv ?_
    rw [show w / a * θ = w * θ / a by ring]
    field_simp [ha, hwpos.ne']
    linear_combination (Real.sin θ * Real.cos (w * θ / a)) * hw2
  have h1 : HasDerivAt (fun t ↦ a * Real.cos t * Real.sin (w / a * t) / w -
        Real.sin t * Real.cos (w / a * t))
      (Real.sin θ / a * (Real.sin (w / a * θ) / w)) θ := by
    refine (((((Real.hasDerivAt_cos θ).const_mul a).mul hsψ).div_const w).sub
      ((Real.hasDerivAt_sin θ).mul hcψ)).congr_deriv ?_
    rw [show w / a * θ = w * θ / a by ring]
    field_simp [ha, hwpos.ne']
    linear_combination (Real.sin θ * Real.sin (w * θ / a)) * hw2
  have h2 : HasDerivAt (fun t ↦ -Real.cos t / w) (Real.sin θ / a * (a / w)) θ := by
    refine ((Real.hasDerivAt_cos θ).neg.div_const w).congr_deriv ?_
    field_simp [ha, hwpos.ne']
  rw [funext (frameT_def a)]
  refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
  ext i; fin_cases i
  · simp [frameN_def, w]
  · simp [frameN_def, w]
  · simp [frameN_def, w]

/-- Derivative of `frameN a` when $a \neq 0$:
$N'_{\mathrm{pap}}(a, \theta) = -\frac{\sin\theta}{a} T_{\mathrm{pap}}(a, \theta) -
\frac{\cos\theta}{a} B_{\mathrm{pap}}(a, \theta)$. -/
theorem hasDerivAt_frameN {a : ℝ} (ha : a ≠ 0) (θ : ℝ) :
    HasDerivAt (frameN a)
      (-(Real.sin θ / a) • frameT a θ + (-(Real.cos θ / a)) • frameB a θ) θ := by
  let w : ℝ := √(1 + a ^ 2)
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw0 : √(1 + a ^ 2) ≠ 0 := hwpos.ne'
  have hψ : HasDerivAt (fun t ↦ w / a * t) (w / a) θ := by
    simpa using (hasDerivAt_id' θ).const_mul (w / a)
  have h0 : HasDerivAt (fun t ↦ Real.cos (w / a * t) / w) (-(Real.sin (w / a * θ) / a)) θ := by
    refine (((Real.hasDerivAt_cos _).comp θ hψ).div_const w).congr_deriv ?_
    field_simp [ha, hwpos.ne']
  have h1 : HasDerivAt (fun t ↦ Real.sin (w / a * t) / w) (Real.cos (w / a * θ) / a) θ := by
    refine (((Real.hasDerivAt_sin _).comp θ hψ).div_const w).congr_deriv ?_
    field_simp [ha, hwpos.ne']
  have h2 : HasDerivAt (fun _ : ℝ ↦ a / w) 0 θ := hasDerivAt_const θ _
  rw [funext (frameN_def a)]
  refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)
  rw [frameT_def, frameB_def]
  ext i; fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp
    dsimp only [w]
    rw [show √(1 + a ^ 2) / a * θ = √(1 + a ^ 2) * θ / a by ring]
    field_simp [ha, hw0]
    ring_nf; rw [hsin2]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp
    dsimp only [w]
    rw [show √(1 + a ^ 2) / a * θ = √(1 + a ^ 2) * θ / a by ring]
    field_simp [ha, hw0]
    ring_nf; rw [hsin2]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp
    ring

/-- Derivative of `frameB a` when $a \neq 0$:
$B'_{\mathrm{pap}}(a, \theta) = \frac{\cos\theta}{a} N_{\mathrm{pap}}(a, \theta)$. -/
theorem hasDerivAt_frameB {a : ℝ} (ha : a ≠ 0) (θ : ℝ) :
    HasDerivAt (frameB a) ((Real.cos θ / a) • frameN a θ) θ := by
  let w : ℝ := √(1 + a ^ 2)
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hψ : HasDerivAt (fun t ↦ w / a * t) (w / a) θ := by
    simpa using (hasDerivAt_id' θ).const_mul (w / a)
  have hcψ : HasDerivAt (fun t ↦ Real.cos (w / a * t)) (-(w / a) * Real.sin (w / a * θ)) θ :=
    ((Real.hasDerivAt_cos _).comp θ hψ).congr_deriv (by ring)
  have hsψ : HasDerivAt (fun t ↦ Real.sin (w / a * t)) ((w / a) * Real.cos (w / a * θ)) θ :=
    ((Real.hasDerivAt_sin _).comp θ hψ).congr_deriv (by ring)
  have h0 : HasDerivAt (fun t ↦ -a * Real.sin t * Real.cos (w / a * t) / w +
        Real.cos t * Real.sin (w / a * t))
      (Real.cos θ / a * (Real.cos (w / a * θ) / w)) θ := by
    refine (((((Real.hasDerivAt_sin θ).const_mul (-a)).mul hcψ).div_const w).add
      ((Real.hasDerivAt_cos θ).mul hsψ)).congr_deriv ?_
    rw [show w / a * θ = w * θ / a by ring]
    field_simp [ha, hwpos.ne']
    linear_combination (Real.cos θ * Real.cos (w * θ / a)) * hw2
  have h1 : HasDerivAt (fun t ↦ -a * Real.sin t * Real.sin (w / a * t) / w -
        Real.cos t * Real.cos (w / a * t))
      (Real.cos θ / a * (Real.sin (w / a * θ) / w)) θ := by
    refine (((((Real.hasDerivAt_sin θ).const_mul (-a)).mul hsψ).div_const w).sub
      ((Real.hasDerivAt_cos θ).mul hcψ)).congr_deriv ?_
    rw [show w / a * θ = w * θ / a by ring]
    field_simp [ha, hwpos.ne']
    linear_combination (Real.cos θ * Real.sin (w * θ / a)) * hw2
  have h2 : HasDerivAt (fun t ↦ Real.sin t / w) (Real.cos θ / a * (a / w)) θ := by
    refine ((Real.hasDerivAt_sin θ).div_const w).congr_deriv ?_
    field_simp [ha, hwpos.ne']
  rw [funext (frameB_def a)]
  refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
  ext i; fin_cases i <;> simp [frameN_def, w]

/-- Curvature-radius coefficient $P(a, A, B, \theta) = A \cos(\sin\theta / a) +
B \sin(\sin\theta / a)$. -/
noncomputable def paramP (a A B θ : ℝ) : ℝ :=
  A * Real.cos (Real.sin θ / a) + B * Real.sin (Real.sin θ / a)

/-- Definitional unfolding of `Papers.arxiv_1308_5532.paramP`. -/
lemma paramP_def (a A B θ : ℝ) :
    paramP a A B θ = A * Real.cos (Real.sin θ / a) + B * Real.sin (Real.sin θ / a) := by rfl

/-- Evaluation of `Papers.arxiv_1308_5532.paramP`. -/
@[simp, grind =] lemma paramP_apply (a A B θ : ℝ) :
    paramP a A B θ = A * Real.cos (Real.sin θ / a) + B * Real.sin (Real.sin θ / a) := by rfl

/-- Binormal coordinate coefficient $Q(a, A, B, \theta) = B \cos(\sin\theta / a) -
A \sin(\sin\theta / a)$. -/
noncomputable def paramQ (a A B θ : ℝ) : ℝ :=
  B * Real.cos (Real.sin θ / a) - A * Real.sin (Real.sin θ / a)

/-- Definitional unfolding of `Papers.arxiv_1308_5532.paramQ`. -/
lemma paramQ_def (a A B θ : ℝ) :
    paramQ a A B θ = B * Real.cos (Real.sin θ / a) - A * Real.sin (Real.sin θ / a) := by rfl

/-- Evaluation of `Papers.arxiv_1308_5532.paramQ`. -/
@[simp, grind =] lemma paramQ_apply (a A B θ : ℝ) :
    paramQ a A B θ = B * Real.cos (Real.sin θ / a) - A * Real.sin (Real.sin θ / a) := by rfl

/-- The explicit spherical slant helix parametrization $\alpha(\theta) = (x(\theta), y(\theta),
z(\theta))$ in $\mathbb{R}^3$ (with the $1/\sqrt{1+a^2}$ scaling factor on both terms of $z$). -/
noncomputable def slantHelixParam (a A B θ : ℝ) : ℝ³ :=
  let w := √(1 + a ^ 2)
  let ψ := w / a * θ
  let cσ := Real.cos (Real.sin θ / a)
  let sσ := Real.sin (Real.sin θ / a)
  let tPQ := cσ * (A + a * B * Real.sin θ) + (B - a * A * Real.sin θ) * sσ
  toLp 2 ![
    (1 / w) * (w * Real.cos θ * Real.sin ψ * (B * cσ - A * sσ) - Real.cos ψ * tPQ),
    -(1 / w) * (w * Real.cos θ * Real.cos ψ * (B * cσ - A * sσ) + Real.sin ψ * tPQ),
    (1 / w) * (cσ * (-a * A + B * Real.sin θ) - sσ * (a * B + A * Real.sin θ))]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.slantHelixParam`. -/
lemma slantHelixParam_def (a A B θ : ℝ) :
    slantHelixParam a A B θ =
      toLp 2 ![
        (1 / √(1 + a ^ 2)) * (√(1 + a ^ 2) * Real.cos θ *
            Real.sin (√(1 + a ^ 2) / a * θ) *
            (B * Real.cos (Real.sin θ / a) - A * Real.sin (Real.sin θ / a)) -
          Real.cos (√(1 + a ^ 2) / a * θ) *
            (Real.cos (Real.sin θ / a) * (A + a * B * Real.sin θ) +
              (B - a * A * Real.sin θ) * Real.sin (Real.sin θ / a))),
        -(1 / √(1 + a ^ 2)) * (√(1 + a ^ 2) * Real.cos θ *
            Real.cos (√(1 + a ^ 2) / a * θ) *
            (B * Real.cos (Real.sin θ / a) - A * Real.sin (Real.sin θ / a)) +
          Real.sin (√(1 + a ^ 2) / a * θ) *
            (Real.cos (Real.sin θ / a) * (A + a * B * Real.sin θ) +
              (B - a * A * Real.sin θ) * Real.sin (Real.sin θ / a))),
        (1 / √(1 + a ^ 2)) * (Real.cos (Real.sin θ / a) * (-a * A + B * Real.sin θ) -
          Real.sin (Real.sin θ / a) * (a * B + A * Real.sin θ))] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.slantHelixParam`. -/
@[simp, grind =] lemma slantHelixParam_apply_zero (a A B θ : ℝ) :
    (slantHelixParam a A B θ).ofLp 0 =
      (1 / √(1 + a ^ 2)) * (√(1 + a ^ 2) * Real.cos θ *
          Real.sin (√(1 + a ^ 2) / a * θ) *
          (B * Real.cos (Real.sin θ / a) - A * Real.sin (Real.sin θ / a)) -
        Real.cos (√(1 + a ^ 2) / a * θ) *
          (Real.cos (Real.sin θ / a) * (A + a * B * Real.sin θ) +
            (B - a * A * Real.sin θ) * Real.sin (Real.sin θ / a))) := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.slantHelixParam`. -/
@[simp, grind =] lemma slantHelixParam_apply_one (a A B θ : ℝ) :
    (slantHelixParam a A B θ).ofLp 1 =
      -(1 / √(1 + a ^ 2)) * (√(1 + a ^ 2) * Real.cos θ *
          Real.cos (√(1 + a ^ 2) / a * θ) *
          (B * Real.cos (Real.sin θ / a) - A * Real.sin (Real.sin θ / a)) +
        Real.sin (√(1 + a ^ 2) / a * θ) *
          (Real.cos (Real.sin θ / a) * (A + a * B * Real.sin θ) +
            (B - a * A * Real.sin θ) * Real.sin (Real.sin θ / a))) := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.slantHelixParam`. -/
@[simp, grind =] lemma slantHelixParam_apply_two (a A B θ : ℝ) :
    (slantHelixParam a A B θ).ofLp 2 =
      (1 / √(1 + a ^ 2)) * (Real.cos (Real.sin θ / a) * (-a * A + B * Real.sin θ) -
        Real.sin (Real.sin θ / a) * (a * B + A * Real.sin θ)) := by rfl

/-- Literal source parametrization with the unscaled second term in the $z$-coordinate. -/
noncomputable def slantHelixParamPaperLit (a A B θ : ℝ) : ℝ³ :=
  toLp 2 ![
    (slantHelixParam a A B θ).ofLp 0,
    (slantHelixParam a A B θ).ofLp 1,
    (1 / √(1 + a ^ 2)) * Real.cos (Real.sin θ / a) * (-a * A + B * Real.sin θ) -
      Real.sin (Real.sin θ / a) * (a * B + A * Real.sin θ)]

/-- Definitional unfolding of `Papers.arxiv_1308_5532.slantHelixParamPaperLit`. -/
lemma slantHelixParamPaperLit_def (a A B θ : ℝ) :
    slantHelixParamPaperLit a A B θ = toLp 2 ![
      (slantHelixParam a A B θ).ofLp 0,
      (slantHelixParam a A B θ).ofLp 1,
      (1 / √(1 + a ^ 2)) * Real.cos (Real.sin θ / a) * (-a * A + B * Real.sin θ) -
        Real.sin (Real.sin θ / a) * (a * B + A * Real.sin θ)] := by rfl

/-- First coordinate of `Papers.arxiv_1308_5532.slantHelixParamPaperLit`. -/
@[simp, grind =] lemma slantHelixParamPaperLit_apply_zero (a A B θ : ℝ) :
    (slantHelixParamPaperLit a A B θ).ofLp 0 = (slantHelixParam a A B θ).ofLp 0 := by rfl

/-- Second coordinate of `Papers.arxiv_1308_5532.slantHelixParamPaperLit`. -/
@[simp, grind =] lemma slantHelixParamPaperLit_apply_one (a A B θ : ℝ) :
    (slantHelixParamPaperLit a A B θ).ofLp 1 = (slantHelixParam a A B θ).ofLp 1 := by rfl

/-- Third coordinate of `Papers.arxiv_1308_5532.slantHelixParamPaperLit`. -/
@[simp, grind =] lemma slantHelixParamPaperLit_apply_two (a A B θ : ℝ) :
    (slantHelixParamPaperLit a A B θ).ofLp 2 =
      (1 / √(1 + a ^ 2)) * Real.cos (Real.sin θ / a) * (-a * A + B * Real.sin θ) -
        Real.sin (Real.sin θ / a) * (a * B + A * Real.sin θ) := by rfl

/-- Frame expansion of `slantHelixParam`:
$\alpha(a, A, B, \theta) = -P(a, A, B, \theta) N_{\mathrm{pap}}(a, \theta) +
Q(a, A, B, \theta) B_{\mathrm{pap}}(a, \theta)$. -/
theorem slantHelixParam_eq_frame_comb (a A B θ : ℝ) :
    slantHelixParam a A B θ =
      (-paramP a A B θ) • frameN a θ + paramQ a A B θ • frameB a θ := by
  have hwpos : 0 < √(1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [slantHelixParam_def, frameN_def, frameB_def, paramP_def, paramQ_def]
  ext i
  fin_cases i <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp
    field_simp [hwpos.ne']; ring

/-- `slantHelixParam a A B` is $C^n$ for every $n$ and all $a, A, B \in \mathbb{R}$. -/
theorem contDiff_slantHelixParam (a A B : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (slantHelixParam a A B) := by
  have hσ : ContDiff ℝ n (fun θ : ℝ ↦ Real.sin θ / a) := Real.contDiff_sin.div_const a
  have hP : ContDiff ℝ n (paramP a A B) :=
    (contDiff_const.mul (Real.contDiff_cos.comp hσ)).add
      (contDiff_const.mul (Real.contDiff_sin.comp hσ))
  have hQ : ContDiff ℝ n (paramQ a A B) :=
    (contDiff_const.mul (Real.contDiff_cos.comp hσ)).sub
      (contDiff_const.mul (Real.contDiff_sin.comp hσ))
  rw [show slantHelixParam a A B =
      fun θ ↦ (-paramP a A B θ) • frameN a θ + paramQ a A B θ • frameB a θ from
      funext (slantHelixParam_eq_frame_comb a A B)]
  exact (hP.neg.smul (contDiff_frameN a)).add (hQ.smul (contDiff_frameB a))

/-- Unit-sphere property: when $A^2 + B^2 = 1$, `slantHelixParam a A B θ` has norm $1$ for every
$a, \theta \in \mathbb{R}$. -/
theorem norm_slantHelixParam {a A B : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) (θ : ℝ) :
    ‖slantHelixParam a A B θ‖ = 1 := by
  have hf := isRightHandedFrame3_paramFrame a θ
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, slantHelixParam_eq_frame_comb]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b]
  have htrig := Real.sin_sq_add_cos_sq (Real.sin θ / a)
  rw [paramP_def, paramQ_def]
  nlinarith [hAB, htrig]

/-- When $A^2 + B^2 = 1$, `slantHelixParam a A B` is a spherical curve of radius $1$ on every
parameter set $s \subseteq \mathbb{R}$. -/
theorem isSphericalCurveOn_slantHelixParam {a A B : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) (s : Set ℝ) :
    IsSphericalCurveOn (slantHelixParam a A B) 1 s :=
  isSphericalCurveOn_iff.mpr ⟨one_pos, 0, fun θ _ ↦ by simpa using norm_slantHelixParam hAB θ⟩

/-- Counterexample showing that the literal unscaled $z$-coordinate formula in the paper leaves the
unit sphere $S^2$ at $(a, A, B, \theta) = (1, 1, 0, \pi / 4)$. -/
theorem norm_slantHelixParamPaperLit_ne_one :
    ‖slantHelixParamPaperLit 1 1 0 (Real.pi / 4)‖ ≠ 1 := by
  intro h1
  have hsq : ‖slantHelixParamPaperLit 1 1 0 (Real.pi / 4)‖ ^ 2 = 1 := by rw [h1, one_pow]
  have hcorr : ‖slantHelixParam 1 1 0 (Real.pi / 4)‖ ^ 2 = 1 := by
    rw [norm_slantHelixParam (by norm_num) (Real.pi / 4), one_pow]
  have hxy0 : (slantHelixParamPaperLit 1 1 0 (Real.pi / 4)).ofLp 0 =
      (slantHelixParam 1 1 0 (Real.pi / 4)).ofLp 0 := rfl
  have hxy1 : (slantHelixParamPaperLit 1 1 0 (Real.pi / 4)).ofLp 1 =
      (slantHelixParam 1 1 0 (Real.pi / 4)).ofLp 1 := rfl
  rw [EuclideanSpace.norm_sq_eq] at hsq hcorr
  simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs] at hsq hcorr
  rw [hxy0, hxy1] at hsq
  have hz_sq : (slantHelixParamPaperLit 1 1 0 (Real.pi / 4)).ofLp 2 ^ 2 =
      (slantHelixParam 1 1 0 (Real.pi / 4)).ofLp 2 ^ 2 := by linarith
  have hsin_pi4 : Real.sin (Real.pi / 4) = √2 / 2 := Real.sin_pi_div_four
  have hsqrt2_lt2 : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsin_lt_pi : Real.sin (Real.pi / 4) < Real.pi := by
    rw [hsin_pi4]; linarith [Real.two_le_pi]
  have hsin_lt_half_pi : Real.sin (Real.pi / 4) < Real.pi / 2 := by
    rw [hsin_pi4]; linarith [Real.two_le_pi]
  have hsin_pi4_pos : 0 < Real.sin (Real.pi / 4) := by rw [hsin_pi4]; positivity
  have hsin_pos : 0 < Real.sin (Real.sin (Real.pi / 4)) :=
    Real.sin_pos_of_pos_of_lt_pi hsin_pi4_pos hsin_lt_pi
  have hcos_pos : 0 < Real.cos (Real.sin (Real.pi / 4)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsin_lt_half_pi⟩
  have hsqrt2_gt : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  have hz_corr_neg : (slantHelixParam 1 1 0 (Real.pi / 4)).ofLp 2 < 0 := by
    rw [slantHelixParam_apply_two]
    norm_num [hsin_pi4]
    have hp : 0 < Real.cos (√2 / 2) + Real.sin (√2 / 2) * (√2 / 2) := by
      have hprod : 0 < Real.sin (√2 / 2) * (√2 / 2) :=
        mul_pos (by simpa [hsin_pi4] using hsin_pos) (by positivity)
      linarith [show 0 < Real.cos (√2 / 2) by simpa [hsin_pi4] using hcos_pos]
    have hw : 0 < (√2)⁻¹ := inv_pos.mpr (by positivity)
    nlinarith
  have hz_diff : (slantHelixParamPaperLit 1 1 0 (Real.pi / 4)).ofLp 2 <
      (slantHelixParam 1 1 0 (Real.pi / 4)).ofLp 2 := by
    rw [slantHelixParamPaperLit_apply_two, slantHelixParam_apply_two]
    norm_num [hsin_pi4]
    have hprod : 0 < Real.sin (√2 / 2) * (√2 / 2) :=
      mul_pos (by simpa [hsin_pi4] using hsin_pos) (by positivity)
    have hinv_lt : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt
    nlinarith
  nlinarith

end SphericalSlantParametrization

end Papers.arxiv_1308_5532
