module

public import Papers.arxiv_1311_6900.AcousticAdjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Acoustic Wave Equation: Discrete Wave-Speed Gradient and Simplified Form

Formalization of the discrete gradient with respect to the local wave speed `c`, its
simplification using the discrete state equation, and Remark 4 (Section 3.2,
lines 1422–1480) of L. C. Wilcox, G. Stadler, T. Bui-Thanh, and O. Ghattas, *Discretely exact
derivatives for hyperbolic PDE-constrained optimization problems discretized by the discontinuous
Galerkin method* (`arXiv:1311.6900v1`, `dggradient_clean.tex`; public
domain dedication `http://creativecommons.org/licenses/publicdomain/`).

## Main declarations

- `acousticGradVolTerm`, `acousticGradFaceTerm`: element-interior integrand `G c̃`
  (Eq. (33a), line 1434) and inter-element face weight `g`
  (Eq. (33b), lines 1436–1438).
- `acousticGradGeneral`: full directional derivative `𝒥'(c)(c̃)` (Eq. (32),
  lines 1425–1428).
- `acoustic_lagrangian_var_c`: exact directional derivative of `acousticLagrangian` with respect
  to `c` in direction `c̃` under standard Lean axioms.
- `acousticGradSimpVolTerm`, `acousticGradSimpFaceTerm`, `acousticGradSimplified`,
  `acoustic_grad_simp_eq`: simplified gradient (Eq. (34a),
  Eq. (34b), lines 1458–1465) obtained by testing Eq. (26)
  with a discrete test function matching `(2 c̃ / c) h_h` at quadrature nodes.
- `acousticGradFaceTerm_eq_zero_of_continuous`, `acousticGradSimpFaceTerm_eq_zero_of_continuous`:
  Remark 4 (lines 1472–1480) vanishing of face terms for continuous
  states and adjoints.
- `witness_acoustic_grad`: concrete two-element 1D acoustic witness with nonzero face gradient.

## Source correspondence

- `dggradient_clean.tex` (L1422–1480):
  - General wave-speed derivative (Eq. (32), Eq. (33)):
    `acousticGradVolTerm`, `acousticGradFaceTerm`, `acousticGradGeneral`,
    `acoustic_lagrangian_var_c`.
  - Simplified wave-speed derivative (Eq. (34)):
    `acousticGradSimpVolTerm`, `acousticGradSimpFaceTerm`, `acousticGradSimplified`,
    `acoustic_grad_simp_eq`.
  - Remark 4: `acousticGradFaceTerm_eq_zero_of_continuous`,
    `acousticGradSimpFaceTerm_eq_zero_of_continuous`.

## Formalization Notes

- In Eq. (33) → Eq. (34) (line 1445), the paper states that the simplification holds when
  `ρ c c̃ h_h ∈ P^h`. Because Eq. (26) already weights the dilatation test function by
  `λ = c² ρ`, eliminating `2 ρ c c̃ (e_{h,t} - ∇ · v_h) h_h` requires a test function `ψ ∈ P^h`
  matching `(2 c̃ / c) h_h` at element and face quadrature points (`λ ψ = 2 ρ c c̃ h_h`), verified
  in `acoustic_grad_simp_eq` and `acoustic_grad_simp_test_factor_counterexample`.
-/

public section

open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_1311_6900.Acoustic

section WaveSpeedGradient
noncomputable section

/-- Element-interior directional derivative integrand `G c̃` (Eq. (33a),
line 1434): `-2 ∇(ρ c c̃ e_h) · w_h + 2 ρ c c̃ (e_{h,t} - ∇ · v_h) h_h`. -/
@[expose]
def acousticGradVolTerm {E : Type*} {d : ℕ} (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e : E) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  -2 * ⟪gradient (fun y ↦ ρ e y * c e y * cTilde e y * e_h e y t) x, w_h e x t⟫_ℝ +
    2 * ρ e x * c e x * cTilde e x *
      (deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) * h_h e x t
@[simp, grind =] theorem acousticGradVolTerm_apply {E : Type*} {d : ℕ}
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e : E) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticGradVolTerm c ρ cTilde e_h h_h v_h w_h e x t =
      -2 * ⟪gradient (fun y ↦ ρ e y * c e y * cTilde e y * e_h e y t) x, w_h e x t⟫_ℝ +
        2 * ρ e x * c e x * cTilde e x *
          (deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) * h_h e x t := rfl

/-- Inter-element face sensitivity coefficient `g` (Eq. (33b), lines 1436–1438). -/
@[expose] def acousticGradFaceTerm {d : ℕ} (c ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ρ * c * jumpVec vL vR n * meanScalar hL hR +
    (3 / 2 : ℝ) * ρ * c ^ 2 * diffScalar eL eR * diffScalar hL hR +
    (1 / 2 : ℝ) * ρ * jumpVec vL vR n * jumpVec wL wR n +
    2 * ρ * c * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ
@[simp, grind =] theorem acousticGradFaceTerm_apply {d : ℕ} (c ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) :
    acousticGradFaceTerm c ρ eL eR hL hR vL vR wL wR n =
      2 * ρ * c * jumpVec vL vR n * meanScalar hL hR +
        (3 / 2 : ℝ) * ρ * c ^ 2 * diffScalar eL eR * diffScalar hL hR +
        (1 / 2 : ℝ) * ρ * jumpVec vL vR n * jumpVec wL wR n +
        2 * ρ * c * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ := rfl

/-- Simplified element-interior directional derivative integrand `G c̃`
(Eq. (34a), line 1460): `-2 ∇(ρ c c̃ e_h) · w_h`. -/
@[expose]
def acousticGradSimpVolTerm {E : Type*} {d : ℕ} (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e : E) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  -2 * ⟪gradient (fun y ↦ ρ e y * c e y * cTilde e y * e_h e y t) x, w_h e x t⟫_ℝ
@[simp, grind =] theorem acousticGradSimpVolTerm_apply {E : Type*} {d : ℕ}
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e : E) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticGradSimpVolTerm c ρ cTilde e_h w_h e x t =
      -2 * ⟪gradient (fun y ↦ ρ e y * c e y * cTilde e y * e_h e y t) x, w_h e x t⟫_ℝ := rfl

/-- Simplified inter-element face sensitivity coefficient `g`
(Eq. (34b), lines 1461–1463). -/
@[expose] def acousticGradSimpFaceTerm {d : ℕ} (c ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ρ * c ^ 2 * diffScalar eL eR * diffScalar hL hR +
    (1 / 2 : ℝ) * ρ * jumpVec vL vR n * jumpVec wL wR n +
    2 * ρ * c * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ
@[simp, grind =] theorem acousticGradSimpFaceTerm_apply {d : ℕ} (c ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) :
    acousticGradSimpFaceTerm c ρ eL eR hL hR vL vR wL wR n =
      (1 / 2 : ℝ) * ρ * c ^ 2 * diffScalar eL eR * diffScalar hL hR +
        (1 / 2 : ℝ) * ρ * jumpVec vL vR n * jumpVec wL wR n +
        2 * ρ * c * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ := rfl

/-- Remark 4 (lines 1472–1480): on continuous states and adjoints across
an interior face (`eL = eR`, `hL = hR`, `vL = vR`, `wL = wR`), `acousticGradFaceTerm` vanishes. -/
theorem acousticGradFaceTerm_eq_zero_of_continuous {d : ℕ} (c ρ e0 h0 : ℝ)
    (v0 w0 n : EuclideanSpace ℝ (Fin d)) :
    acousticGradFaceTerm c ρ e0 e0 h0 h0 v0 v0 w0 w0 n = 0 := by
  simp only [acousticGradFaceTerm_apply, jumpVec_apply, diffScalar_apply, jumpScalar_apply,
    mul_zero, zero_mul, sub_self, zero_smul, add_zero, inner_zero_left]

/-- Remark 4 (lines 1472–1480): on continuous states and adjoints across
an interior face, `acousticGradSimpFaceTerm` also vanishes. -/
theorem acousticGradSimpFaceTerm_eq_zero_of_continuous {d : ℕ} (c ρ e0 h0 : ℝ)
    (v0 w0 n : EuclideanSpace ℝ (Fin d)) :
    acousticGradSimpFaceTerm c ρ e0 e0 h0 h0 v0 v0 w0 w0 n = 0 := by
  simp only [acousticGradSimpFaceTerm_apply, jumpVec_apply, diffScalar_apply, jumpScalar_apply,
    mul_zero, sub_self, zero_smul, add_zero, inner_zero_left]

private lemma acousticFaceForm_poly_c {d : ℕ} (c cTilde ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    acousticFaceForm (c + s * cTilde) ρ eL eR hL hR vL vR wL wR n =
      acousticFaceForm c ρ eL eR hL hR vL vR wL wR n +
        s * (acousticGradFaceTerm c ρ eL eR hL hR vL vR wL wR n * cTilde) +
        s ^ 2 * ((ρ * jumpVec vL vR n * meanScalar hL hR +
          (3 / 2 : ℝ) * ρ * c * diffScalar eL eR * diffScalar hL hR +
          ρ * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ) * cTilde ^ 2) +
        s ^ 3 * (((1 / 2 : ℝ) * ρ * diffScalar eL eR * diffScalar hL hR) * cTilde ^ 3) := by
  simp only [acousticFaceForm_apply, acousticGradFaceTerm_apply]; ring

private lemma gradient_const_smul_fun {d : ℕ} (a : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ a * f y) x = a • gradient f x := by
  have h1 : fderiv ℝ (fun y ↦ a * f y) x = a • fderiv ℝ f x := by
    change fderiv ℝ (a • f) x = a • fderiv ℝ f x
    exact fderiv_const_smul hf a
  simp only [gradient, h1, map_smul]

private lemma gradient_add_fun {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x := by
  have h1 : fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_add hf hg
  simp only [gradient, h1, map_add]

private lemma acousticStateVolIntegrand_poly_c {E : Type*} {d : ℕ}
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e : E) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hd0 : DifferentiableAt ℝ (fun y ↦ (c e y ^ 2 * ρ e y) * e_h e y t) x)
    (hd1 : DifferentiableAt ℝ (fun y ↦ ρ e y * c e y * cTilde e y * e_h e y t) x)
    (hd2 : DifferentiableAt ℝ (fun y ↦ (cTilde e y ^ 2 * ρ e y) * e_h e y t) x) (s : ℝ) :
    acousticStateVolIntegrand (fun e' y ↦ c e' y + s * cTilde e' y) ρ f e_h h_h v_h w_h e x t =
      acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e x t +
        s * acousticGradVolTerm c ρ cTilde e_h h_h v_h w_h e x t +
        s ^ 2 * ((deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) *
          ((cTilde e x ^ 2 * ρ e x) * h_h e x t) -
          ⟪gradient (fun y ↦ (cTilde e y ^ 2 * ρ e y) * e_h e y t) x, w_h e x t⟫_ℝ) := by
  have hd1_two : DifferentiableAt ℝ
      (fun y ↦ 2 * (ρ e y * c e y * cTilde e y * e_h e y t)) x :=
    hd1.const_mul 2
  have hgrad : gradient (fun y ↦ ((c e y + s * cTilde e y) ^ 2 * ρ e y) * e_h e y t) x =
      gradient (fun y ↦ (c e y ^ 2 * ρ e y) * e_h e y t) x +
        (2 * s) • gradient (fun y ↦ ρ e y * c e y * cTilde e y * e_h e y t) x +
        s ^ 2 • gradient (fun y ↦ (cTilde e y ^ 2 * ρ e y) * e_h e y t) x := by
    have h_fun' : (fun y ↦ ((c e y + s * cTilde e y) ^ 2 * ρ e y) * e_h e y t) =
        fun y ↦ ((c e y ^ 2 * ρ e y) * e_h e y t +
          s * (2 * (ρ e y * c e y * cTilde e y * e_h e y t))) +
          s ^ 2 * ((cTilde e y ^ 2 * ρ e y) * e_h e y t) := by
      ext y; ring
    have h_diff_01 : DifferentiableAt ℝ (fun y ↦
        (c e y ^ 2 * ρ e y) * e_h e y t +
          s * (2 * (ρ e y * c e y * cTilde e y * e_h e y t))) x :=
      hd0.fun_add (hd1_two.const_mul s)
    have h_diff_2 : DifferentiableAt ℝ
        (fun y ↦ s ^ 2 * ((cTilde e y ^ 2 * ρ e y) * e_h e y t)) x :=
      hd2.const_mul (s ^ 2)
    rw [h_fun', gradient_add_fun x h_diff_01 h_diff_2,
      gradient_add_fun x hd0 (hd1_two.const_mul s),
      gradient_const_smul_fun s _ x hd1_two,
      gradient_const_smul_fun 2 _ x hd1,
      gradient_const_smul_fun (s ^ 2) _ x hd2, smul_smul, mul_comm s 2]
  simp only [acousticStateVolIntegrand_apply, acousticGradVolTerm_apply, hgrad, inner_sub_left,
    inner_add_left, real_inner_smul_left]; ring

private lemma hasDerivAt_integral_cubic {T : ℝ} (g₀ g₁ g₂ g₃ : ℝ → ℝ)
    (hg₀ : IntervalIntegrable g₀ MeasureTheory.volume 0 T)
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 T)
    (hg₂ : IntervalIntegrable g₂ MeasureTheory.volume 0 T)
    (hg₃ : IntervalIntegrable g₃ MeasureTheory.volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, (g₀ t + s * g₁ t + s ^ 2 * g₂ t + s ^ 3 * g₃ t))
      (∫ t in (0 : ℝ)..T, g₁ t) 0 := by
  have h_eq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, (g₀ t + s * g₁ t + s ^ 2 * g₂ t + s ^ 3 * g₃ t)) =
      fun s : ℝ ↦ (∫ t in (0 : ℝ)..T, g₀ t) + s * (∫ t in (0 : ℝ)..T, g₁ t) +
        s ^ 2 * (∫ t in (0 : ℝ)..T, g₂ t) + s ^ 3 * (∫ t in (0 : ℝ)..T, g₃ t) := by
    ext s
    rw [intervalIntegral.integral_add
          ((hg₀.add (hg₁.const_mul s)).add (hg₂.const_mul (s ^ 2))) (hg₃.const_mul (s ^ 3)),
      intervalIntegral.integral_add (hg₀.add (hg₁.const_mul s)) (hg₂.const_mul (s ^ 2)),
      intervalIntegral.integral_add hg₀ (hg₁.const_mul s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [h_eq]
  have hd0 : HasDerivAt (fun _ : ℝ ↦ ∫ t in (0 : ℝ)..T, g₀ t) 0 0 := hasDerivAt_const 0 _
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * ∫ t in (0 : ℝ)..T, g₁ t)
      (1 * ∫ t in (0 : ℝ)..T, g₁ t) 0 := (hasDerivAt_id (0 : ℝ)).mul_const _
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ∫ t in (0 : ℝ)..T, g₂ t)
      (((2 : ℕ) * (0 : ℝ) ^ 1) * ∫ t in (0 : ℝ)..T, g₂ t) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 * ∫ t in (0 : ℝ)..T, g₃ t)
      (((3 : ℕ) * (0 : ℝ) ^ 2) * ∫ t in (0 : ℝ)..T, g₃ t) 0 :=
    (hasDerivAt_pow 3 (0 : ℝ)).mul_const _
  convert ((hd0.add hd1).add hd2).add hd3 using 1; ring

section MeshOps
variable {E F B : Type*} {d : ℕ} (m : AcousticMesh E F B d)

/-- Full semi-discrete directional gradient `𝒥'(c)(c̃)` (Eq. (32),
lines 1425–1428) with general volume integrand `acousticGradVolTerm` (Eq. (33a))
and face weight `acousticGradFaceTerm` (Eq. (33b)). -/
@[expose] def acousticGradGeneral [Fintype E] [Fintype F] (T : ℝ)
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ e : E, (m.quadE e).eval fun x ↦ deriv (r x) (c e x) * cTilde e x) +
    ∫ t in (0 : ℝ)..T,
      (∑ e : E, (m.quadE e).eval fun x ↦ acousticGradVolTerm c ρ cTilde e_h h_h v_h w_h e x t) +
      ∑ f : F, (m.quadF f).eval fun x ↦
        acousticGradFaceTerm (c (m.left f) x) (ρ (m.left f) x)
          (e_h (m.left f) x t) (e_h (m.right f) x t)
          (h_h (m.left f) x t) (h_h (m.right f) x t)
          (v_h (m.left f) x t) (v_h (m.right f) x t)
          (w_h (m.left f) x t) (w_h (m.right f) x t) (m.normal f) * cTilde (m.left f) x
@[simp, grind =] theorem acousticGradGeneral_apply [Fintype E] [Fintype F] (T : ℝ)
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    acousticGradGeneral m T c ρ cTilde r e_h h_h v_h w_h =
      (∑ e : E, (m.quadE e).eval fun x ↦ deriv (r x) (c e x) * cTilde e x) +
        ∫ t in (0 : ℝ)..T,
          (∑ e : E, (m.quadE e).eval fun x ↦
            acousticGradVolTerm c ρ cTilde e_h h_h v_h w_h e x t) +
          ∑ f : F, (m.quadF f).eval fun x ↦
            acousticGradFaceTerm (c (m.left f) x) (ρ (m.left f) x)
              (e_h (m.left f) x t) (e_h (m.right f) x t)
              (h_h (m.left f) x t) (h_h (m.right f) x t)
              (v_h (m.left f) x t) (v_h (m.right f) x t)
              (w_h (m.left f) x t) (w_h (m.right f) x t) (m.normal f) * cTilde (m.left f) x := rfl

/-- Simplified semi-discrete directional gradient (Eq. (34), lines 1458–1465)
using `acousticGradSimpVolTerm` and `acousticGradSimpFaceTerm`. -/
@[expose] def acousticGradSimplified [Fintype E] [Fintype F] (T : ℝ)
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ e : E, (m.quadE e).eval fun x ↦ deriv (r x) (c e x) * cTilde e x) +
    ∫ t in (0 : ℝ)..T,
      (∑ e : E, (m.quadE e).eval fun x ↦ acousticGradSimpVolTerm c ρ cTilde e_h w_h e x t) +
      ∑ f : F, (m.quadF f).eval fun x ↦
        acousticGradSimpFaceTerm (c (m.left f) x) (ρ (m.left f) x)
          (e_h (m.left f) x t) (e_h (m.right f) x t)
          (h_h (m.left f) x t) (h_h (m.right f) x t)
          (v_h (m.left f) x t) (v_h (m.right f) x t)
          (w_h (m.left f) x t) (w_h (m.right f) x t) (m.normal f) * cTilde (m.left f) x
@[simp, grind =] theorem acousticGradSimplified_apply [Fintype E] [Fintype F] (T : ℝ)
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    acousticGradSimplified m T c ρ cTilde r e_h h_h v_h w_h =
      (∑ e : E, (m.quadE e).eval fun x ↦ deriv (r x) (c e x) * cTilde e x) +
        ∫ t in (0 : ℝ)..T,
          (∑ e : E, (m.quadE e).eval fun x ↦ acousticGradSimpVolTerm c ρ cTilde e_h w_h e x t) +
          ∑ f : F, (m.quadF f).eval fun x ↦
            acousticGradSimpFaceTerm (c (m.left f) x) (ρ (m.left f) x)
              (e_h (m.left f) x t) (e_h (m.right f) x t)
              (h_h (m.left f) x t) (h_h (m.right f) x t)
              (v_h (m.left f) x t) (v_h (m.right f) x t)
              (w_h (m.left f) x t) (w_h (m.right f) x t) (m.normal f) *
                cTilde (m.left f) x := rfl

/-- **Exact wave-speed derivative of the semi-discrete DG acoustic Lagrangian**
(Eq. (32), Eq. (33a), Eq. (33b), lines 1425–1439):
for face-continuous `c`, `ρ`, and direction `c̃`, the directional derivative `ℒ_c(c, e_h, v_h, h_h,
w_h)(c̃)` at `s = 0` equals `acousticGradGeneral`. -/
theorem acoustic_lagrangian_var_c [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hr_diff : ∀ e k, DifferentiableAt ℝ (r ((m.quadE e).nodes k)) (c e ((m.quadE e).nodes k)))
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hdiff0 : ∀ e k t, DifferentiableAt ℝ
      (fun y ↦ (c e y ^ 2 * ρ e y) * e_h e y t) ((m.quadE e).nodes k))
    (hdiff1 : ∀ e k t, DifferentiableAt ℝ
      (fun y ↦ ρ e y * c e y * cTilde e y * e_h e y t) ((m.quadE e).nodes k))
    (hdiff2 : ∀ e k t, DifferentiableAt ℝ
      (fun y ↦ (cTilde e y ^ 2 * ρ e y) * e_h e y t) ((m.quadE e).nodes k))
    (hint_v0 : ∀ e k, IntervalIntegrable (fun t ↦ acousticStateVolIntegrand c ρ f e_h h_h v_h w_h
      e ((m.quadE e).nodes k) t) MeasureTheory.volume 0 T)
    (hint_v1 : ∀ e k, IntervalIntegrable (fun t ↦ acousticGradVolTerm c ρ cTilde e_h h_h v_h w_h
      e ((m.quadE e).nodes k) t) MeasureTheory.volume 0 T)
    (hint_v2 : ∀ e k, IntervalIntegrable (fun t ↦
      (deriv (fun τ ↦ e_h e ((m.quadE e).nodes k) τ) t -
        spatialDiv (fun y ↦ v_h e y t) ((m.quadE e).nodes k)) *
        ((cTilde e ((m.quadE e).nodes k) ^ 2 * ρ e ((m.quadE e).nodes k)) *
          h_h e ((m.quadE e).nodes k) t) -
      ⟪gradient (fun y ↦ (cTilde e y ^ 2 * ρ e y) * e_h e y t) ((m.quadE e).nodes k),
        w_h e ((m.quadE e).nodes k) t⟫_ℝ) MeasureTheory.volume 0 T)
    (hint_f0 : ∀ f' k, IntervalIntegrable (fun t ↦ acousticFaceForm (c (m.left f')
      ((m.quadF f').nodes k)) (ρ (m.left f') ((m.quadF f').nodes k))
      (e_h (m.left f') ((m.quadF f').nodes k) t) (e_h (m.right f') ((m.quadF f').nodes k) t)
      (h_h (m.left f') ((m.quadF f').nodes k) t) (h_h (m.right f') ((m.quadF f').nodes k) t)
      (v_h (m.left f') ((m.quadF f').nodes k) t) (v_h (m.right f') ((m.quadF f').nodes k) t)
      (w_h (m.left f') ((m.quadF f').nodes k) t) (w_h (m.right f') ((m.quadF f').nodes k) t)
      (m.normal f')) MeasureTheory.volume 0 T)
    (hint_f1 : ∀ f' k, IntervalIntegrable (fun t ↦ acousticGradFaceTerm (c (m.left f')
      ((m.quadF f').nodes k)) (ρ (m.left f') ((m.quadF f').nodes k))
      (e_h (m.left f') ((m.quadF f').nodes k) t) (e_h (m.right f') ((m.quadF f').nodes k) t)
      (h_h (m.left f') ((m.quadF f').nodes k) t) (h_h (m.right f') ((m.quadF f').nodes k) t)
      (v_h (m.left f') ((m.quadF f').nodes k) t) (v_h (m.right f') ((m.quadF f').nodes k) t)
      (w_h (m.left f') ((m.quadF f').nodes k) t) (w_h (m.right f') ((m.quadF f').nodes k) t)
      (m.normal f') * cTilde (m.left f') ((m.quadF f').nodes k)) MeasureTheory.volume 0 T)
    (hint_f2 : ∀ f' k, IntervalIntegrable (fun t ↦
      (ρ (m.left f') ((m.quadF f').nodes k) *
          jumpVec (v_h (m.left f') ((m.quadF f').nodes k) t)
            (v_h (m.right f') ((m.quadF f').nodes k) t) (m.normal f') *
          meanScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
            (h_h (m.right f') ((m.quadF f').nodes k) t) +
        (3 / 2 : ℝ) * ρ (m.left f') ((m.quadF f').nodes k) *
          c (m.left f') ((m.quadF f').nodes k) *
          diffScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
            (e_h (m.right f') ((m.quadF f').nodes k) t) *
          diffScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
            (h_h (m.right f') ((m.quadF f').nodes k) t) +
        ρ (m.left f') ((m.quadF f').nodes k) *
          ⟪jumpScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
              (e_h (m.right f') ((m.quadF f').nodes k) t) (m.normal f'),
            meanVec (w_h (m.left f') ((m.quadF f').nodes k) t)
              (w_h (m.right f') ((m.quadF f').nodes k) t)⟫_ℝ) *
        cTilde (m.left f') ((m.quadF f').nodes k) ^ 2) MeasureTheory.volume 0 T)
    (hint_f3 : ∀ f' k, IntervalIntegrable (fun t ↦
      ((1 / 2 : ℝ) * ρ (m.left f') ((m.quadF f').nodes k) *
        diffScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
          (e_h (m.right f') ((m.quadF f').nodes k) t) *
        diffScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
          (h_h (m.right f') ((m.quadF f').nodes k) t)) *
        cTilde (m.left f') ((m.quadF f').nodes k) ^ 3) MeasureTheory.volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ acousticLagrangian m T (fun e x ↦ c e x + s * cTilde e x)
        ρ f jΩ jΓ r e_h h_h v_h w_h)
      (acousticGradGeneral m T c ρ cTilde r e_h h_h v_h w_h) 0 := by
  have hr_deriv : HasDerivAt
      (fun s : ℝ ↦ ∑ e : E, (m.quadE e).eval fun x ↦ r x (c e x + s * cTilde e x))
      (∑ e : E, (m.quadE e).eval fun x ↦ deriv (r x) (c e x) * cTilde e x) 0 := by
    simp only [SpatialQuad.eval_apply]
    refine HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have h_inner : HasDerivAt
        (fun s : ℝ ↦ c e ((m.quadE e).nodes k) + s * cTilde e ((m.quadE e).nodes k))
        (cTilde e ((m.quadE e).nodes k)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (c e ((m.quadE e).nodes k))).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (cTilde e ((m.quadE e).nodes k)))
    have h_comp : HasDerivAt (fun s : ℝ ↦ r ((m.quadE e).nodes k)
          (c e ((m.quadE e).nodes k) + s * cTilde e ((m.quadE e).nodes k)))
        (deriv (r ((m.quadE e).nodes k)) (c e ((m.quadE e).nodes k)) *
          cTilde e ((m.quadE e).nodes k)) 0 :=
      HasDerivAt.comp (0 : ℝ) (by simpa using (hr_diff e k).hasDerivAt) h_inner
    simpa [mul_assoc] using h_comp.const_mul ((m.quadE e).weights k)
  let g₀ : ℝ → ℝ := fun t ↦
    (∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e x t) +
      acousticMeshFaceSum m c ρ e_h h_h v_h w_h t
  let g₁ : ℝ → ℝ := fun t ↦
    (∑ e : E, (m.quadE e).eval fun x ↦ acousticGradVolTerm c ρ cTilde e_h h_h v_h w_h e x t) +
      ∑ f' : F, (m.quadF f').eval fun x ↦
        acousticGradFaceTerm (c (m.left f') x) (ρ (m.left f') x)
          (e_h (m.left f') x t) (e_h (m.right f') x t)
          (h_h (m.left f') x t) (h_h (m.right f') x t)
          (v_h (m.left f') x t) (v_h (m.right f') x t)
          (w_h (m.left f') x t) (w_h (m.right f') x t) (m.normal f') * cTilde (m.left f') x
  let g₂ : ℝ → ℝ := fun t ↦
    (∑ e : E, (m.quadE e).eval fun x ↦
      (deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) *
        ((cTilde e x ^ 2 * ρ e x) * h_h e x t) -
        ⟪gradient (fun y ↦ (cTilde e y ^ 2 * ρ e y) * e_h e y t) x, w_h e x t⟫_ℝ) +
      ∑ f' : F, (m.quadF f').eval fun x ↦
        (ρ (m.left f') x *
            jumpVec (v_h (m.left f') x t) (v_h (m.right f') x t) (m.normal f') *
            meanScalar (h_h (m.left f') x t) (h_h (m.right f') x t) +
          (3 / 2 : ℝ) * ρ (m.left f') x * c (m.left f') x *
            diffScalar (e_h (m.left f') x t) (e_h (m.right f') x t) *
            diffScalar (h_h (m.left f') x t) (h_h (m.right f') x t) +
          ρ (m.left f') x *
            ⟪jumpScalar (e_h (m.left f') x t) (e_h (m.right f') x t) (m.normal f'),
              meanVec (w_h (m.left f') x t) (w_h (m.right f') x t)⟫_ℝ) *
          cTilde (m.left f') x ^ 2
  let g₃ : ℝ → ℝ := fun t ↦
    ∑ f' : F, (m.quadF f').eval fun x ↦
      ((1 / 2 : ℝ) * ρ (m.left f') x *
        diffScalar (e_h (m.left f') x t) (e_h (m.right f') x t) *
        diffScalar (h_h (m.left f') x t) (h_h (m.right f') x t)) *
        cTilde (m.left f') x ^ 3
  have h_sum_int (φ : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (hφ : ∀ e k, IntervalIntegrable (fun t ↦ φ e ((m.quadE e).nodes k) t)
        MeasureTheory.volume 0 T) :
      IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦ φ e x t)
        MeasureTheory.volume 0 T := by
    have h_eq : (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦ φ e x t) =
        ∑ e : E, ∑ k : Fin (m.quadE e).n, fun t ↦
          (m.quadE e).weights k * φ e ((m.quadE e).nodes k) t := by
      ext t; simp [SpatialQuad.eval_apply, Finset.sum_apply]
    rw [h_eq]; exact IntervalIntegrable.sum Finset.univ fun e _ ↦
      IntervalIntegrable.sum Finset.univ fun k _ ↦ (hφ e k).const_mul ((m.quadE e).weights k)
  have h_fsum_int (φ : F → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (hφ : ∀ f' k, IntervalIntegrable (fun t ↦ φ f' ((m.quadF f').nodes k) t)
        MeasureTheory.volume 0 T) :
      IntervalIntegrable (fun t ↦ ∑ f' : F, (m.quadF f').eval fun x ↦ φ f' x t)
        MeasureTheory.volume 0 T := by
    have h_eq : (fun t ↦ ∑ f' : F, (m.quadF f').eval fun x ↦ φ f' x t) =
        ∑ f' : F, ∑ k : Fin (m.quadF f').n, fun t ↦
          (m.quadF f').weights k * φ f' ((m.quadF f').nodes k) t := by
      ext t; simp [SpatialQuad.eval_apply, Finset.sum_apply]
    rw [h_eq]; exact IntervalIntegrable.sum Finset.univ fun f' _ ↦
      IntervalIntegrable.sum Finset.univ fun k _ ↦ (hφ f' k).const_mul ((m.quadF f').weights k)
  have hg₀ : IntervalIntegrable g₀ MeasureTheory.volume 0 T :=
    (h_sum_int _ hint_v0).add (h_fsum_int _ hint_f0)
  have hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 T :=
    (h_sum_int _ hint_v1).add (h_fsum_int _ hint_f1)
  have hg₂ : IntervalIntegrable g₂ MeasureTheory.volume 0 T :=
    (h_sum_int _ hint_v2).add (h_fsum_int _ hint_f2)
  have hg₃ : IntervalIntegrable g₃ MeasureTheory.volume 0 T :=
    h_fsum_int _ hint_f3
  have h_poly (s t : ℝ) :
      (∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand
          (fun e' y ↦ c e' y + s * cTilde e' y) ρ f e_h h_h v_h w_h e x t) +
        acousticMeshFaceSum m (fun e' y ↦ c e' y + s * cTilde e' y) ρ e_h h_h v_h w_h t =
      g₀ t + s * g₁ t + s ^ 2 * g₂ t + s ^ 3 * g₃ t := by
    simp only [g₀, g₁, g₂, g₃, SpatialQuad.eval_apply]
    have hv : ∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
        acousticStateVolIntegrand (fun e' y ↦ c e' y + s * cTilde e' y) ρ f e_h h_h v_h w_h
          e ((m.quadE e).nodes k) t =
        (∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
          acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e ((m.quadE e).nodes k) t) +
        s * (∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
          acousticGradVolTerm c ρ cTilde e_h h_h v_h w_h e ((m.quadE e).nodes k) t) +
        s ^ 2 * (∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
          ((deriv (fun τ ↦ e_h e ((m.quadE e).nodes k) τ) t -
            spatialDiv (fun y ↦ v_h e y t) ((m.quadE e).nodes k)) *
            ((cTilde e ((m.quadE e).nodes k) ^ 2 * ρ e ((m.quadE e).nodes k)) *
              h_h e ((m.quadE e).nodes k) t) -
          ⟪gradient (fun y ↦ (cTilde e y ^ 2 * ρ e y) * e_h e y t) ((m.quadE e).nodes k),
            w_h e ((m.quadE e).nodes k) t⟫_ℝ)) := by
      simp_rw [acousticStateVolIntegrand_poly_c c ρ cTilde f e_h h_h v_h w_h _ _ t
        (hdiff0 _ _ t) (hdiff1 _ _ t) (hdiff2 _ _ t) s,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hf : ∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
        acousticFaceForm (c (m.left f') ((m.quadF f').nodes k) +
            s * cTilde (m.left f') ((m.quadF f').nodes k))
          (ρ (m.left f') ((m.quadF f').nodes k))
          (e_h (m.left f') ((m.quadF f').nodes k) t) (e_h (m.right f') ((m.quadF f').nodes k) t)
          (h_h (m.left f') ((m.quadF f').nodes k) t) (h_h (m.right f') ((m.quadF f').nodes k) t)
          (v_h (m.left f') ((m.quadF f').nodes k) t) (v_h (m.right f') ((m.quadF f').nodes k) t)
          (w_h (m.left f') ((m.quadF f').nodes k) t) (w_h (m.right f') ((m.quadF f').nodes k) t)
          (m.normal f') =
        (∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
          acousticFaceForm (c (m.left f') ((m.quadF f').nodes k))
            (ρ (m.left f') ((m.quadF f').nodes k))
            (e_h (m.left f') ((m.quadF f').nodes k) t) (e_h (m.right f') ((m.quadF f').nodes k) t)
            (h_h (m.left f') ((m.quadF f').nodes k) t) (h_h (m.right f') ((m.quadF f').nodes k) t)
            (v_h (m.left f') ((m.quadF f').nodes k) t) (v_h (m.right f') ((m.quadF f').nodes k) t)
            (w_h (m.left f') ((m.quadF f').nodes k) t) (w_h (m.right f') ((m.quadF f').nodes k) t)
            (m.normal f')) +
        s * (∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
          (acousticGradFaceTerm (c (m.left f') ((m.quadF f').nodes k))
            (ρ (m.left f') ((m.quadF f').nodes k))
            (e_h (m.left f') ((m.quadF f').nodes k) t) (e_h (m.right f') ((m.quadF f').nodes k) t)
            (h_h (m.left f') ((m.quadF f').nodes k) t) (h_h (m.right f') ((m.quadF f').nodes k) t)
            (v_h (m.left f') ((m.quadF f').nodes k) t) (v_h (m.right f') ((m.quadF f').nodes k) t)
            (w_h (m.left f') ((m.quadF f').nodes k) t) (w_h (m.right f') ((m.quadF f').nodes k) t)
            (m.normal f') * cTilde (m.left f') ((m.quadF f').nodes k))) +
        s ^ 2 * (∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
          ((ρ (m.left f') ((m.quadF f').nodes k) *
              jumpVec (v_h (m.left f') ((m.quadF f').nodes k) t)
                (v_h (m.right f') ((m.quadF f').nodes k) t) (m.normal f') *
              meanScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
                (h_h (m.right f') ((m.quadF f').nodes k) t) +
            (3 / 2 : ℝ) * ρ (m.left f') ((m.quadF f').nodes k) *
              c (m.left f') ((m.quadF f').nodes k) *
              diffScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
                (e_h (m.right f') ((m.quadF f').nodes k) t) *
              diffScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
                (h_h (m.right f') ((m.quadF f').nodes k) t) +
            ρ (m.left f') ((m.quadF f').nodes k) *
              ⟪jumpScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
                  (e_h (m.right f') ((m.quadF f').nodes k) t) (m.normal f'),
                meanVec (w_h (m.left f') ((m.quadF f').nodes k) t)
                  (w_h (m.right f') ((m.quadF f').nodes k) t)⟫_ℝ) *
            cTilde (m.left f') ((m.quadF f').nodes k) ^ 2)) +
        s ^ 3 * (∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
          (((1 / 2 : ℝ) * ρ (m.left f') ((m.quadF f').nodes k) *
            diffScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
              (e_h (m.right f') ((m.quadF f').nodes k) t) *
            diffScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
              (h_h (m.right f') ((m.quadF f').nodes k) t)) *
            cTilde (m.left f') ((m.quadF f').nodes k) ^ 3)) := by
      simp_rw [acousticFaceForm_poly_c, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_ <;>
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [acousticMeshFaceSum_apply, SpatialQuad.eval_apply]
    rw [hv, hf]; ring
  have h_int_deriv := hasDerivAt_integral_cubic g₀ g₁ g₂ g₃ hg₀ hg₁ hg₂ hg₃
  have hL_eq : (fun s : ℝ ↦ acousticLagrangian m T (fun e x ↦ c e x + s * cTilde e x)
        ρ f jΩ jΓ r e_h h_h v_h w_h) =
      fun s : ℝ ↦ ((∫ t in (0 : ℝ)..T, (∑ e : E, (m.quadE e).eval fun x ↦ jΩ x (v_h e x t)) +
          (∑ b : B, (m.quadB b).eval fun x ↦ jΓ x (v_h (m.elemB b) x t))) +
        ∑ e : E, (m.quadE e).eval fun x ↦ r x (c e x + s * cTilde e x)) +
        ∫ t in (0 : ℝ)..T, (g₀ t + s * g₁ t + s ^ 2 * g₂ t + s ^ 3 * g₃ t) := by
    ext s
    simp only [acousticLagrangian_apply, acousticCost_apply]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ h_poly s t
  rw [hL_eq]
  have h_cost_deriv := (hasDerivAt_const (0 : ℝ)
    ((∫ t in (0 : ℝ)..T, (∑ e : E, (m.quadE e).eval fun x ↦ jΩ x (v_h e x t)) +
      (∑ b : B, (m.quadB b).eval fun x ↦ jΓ x (v_h (m.elemB b) x t))))).fun_add hr_deriv
  rw [zero_add] at h_cost_deriv
  have h_sum_deriv := h_cost_deriv.fun_add h_int_deriv
  exact h_sum_deriv.congr_deriv (by simp only [acousticGradGeneral_apply, g₁])

private lemma ae_ne_endpoint_grad (T : ℝ) : ∀ᵐ t ∂MeasureTheory.volume, t ≠ T := by
  rw [MeasureTheory.ae_iff]; simp

/-- **Simplification of the wave-speed discrete gradient using the DG state equation**
(Eq. (34a), Eq. (34b), lines 1445–1465): when `(e_h, v_h)`
solves `IsAcousticStateSolution` and for each `t ∈ (0, T)` there exists a discrete test function
`ψ ∈ Ph` matching `(2 c̃ / c) h_h` at element and face quadrature points, `acousticGradGeneral`
reduces to `acousticGradSimplified` (eliminating the `2 ρ c c̃ (e_{h,t} - ∇·v_h) h_h` volume term
and reducing the `2 ρ c [v_h] {{h_h}} + (3/2) ρ c^2 [e_h] [h_h]` face terms to `(1/2) ρ c^2 [e_h]
[h_h]`). -/
theorem acoustic_grad_simp_eq [Fintype E] [Fintype F] {T : ℝ} (hT : 0 < T)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (c ρ cTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc_cont : IsFaceContinuous m c) (hρ_cont : IsFaceContinuous m ρ)
    (hct_cont : IsFaceContinuous m cTilde)
    (hc_neE : ∀ e k, c e ((m.quadE e).nodes k) ≠ 0)
    (hc_neF : ∀ f k, c (m.left f) ((m.quadF f).nodes k) ≠ 0)
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hstate : IsAcousticStateSolution m T Ph Qh c ρ f v_h e_h)
    (h_quad_test : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ ψ ∈ Ph,
      (∀ e k, ψ e ((m.quadE e).nodes k) =
        (2 * cTilde e ((m.quadE e).nodes k) / c e ((m.quadE e).nodes k)) *
          h_h e ((m.quadE e).nodes k) t) ∧
      (∀ f' k,
        ψ (m.left f') ((m.quadF f').nodes k) =
          (2 * cTilde (m.left f') ((m.quadF f').nodes k) /
            c (m.left f') ((m.quadF f').nodes k)) *
            h_h (m.left f') ((m.quadF f').nodes k) t ∧
        ψ (m.right f') ((m.quadF f').nodes k) =
          (2 * cTilde (m.right f') ((m.quadF f').nodes k) /
            c (m.right f') ((m.quadF f').nodes k)) *
            h_h (m.right f') ((m.quadF f').nodes k) t)) :
    acousticGradGeneral m T c ρ cTilde r e_h h_h v_h w_h =
      acousticGradSimplified m T c ρ cTilde r e_h h_h v_h w_h := by
  simp only [acousticGradGeneral_apply, acousticGradSimplified_apply]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ≠ T := ae_ne_endpoint_grad T
  filter_upwards [hae] with t htT htmem
  rw [Set.uIoc_of_le hT.le] at htmem
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨htmem.1, lt_of_le_of_ne htmem.2 htT⟩
  obtain ⟨ψ, hψ_mem, hψ_E, hψ_F⟩ := h_quad_test t ht
  have h_test := hstate.2 t ht ψ hψ_mem 0 Qh.zero_mem
  simp only [acousticStateStrongLHS_apply, acousticStateStrongRHS_apply,
    acousticStateVolIntegrand_apply, acousticStrongBoundaryTerm_apply, Pi.zero_apply,
    inner_zero_right, add_zero, mul_zero] at h_test
  have h_vol_eq : (∑ e : E, (m.quadE e).eval fun x ↦
      (deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) *
        ((c e x ^ 2 * ρ e x) * ψ e x)) =
      ∑ e : E, (m.quadE e).eval fun x ↦
        2 * ρ e x * c e x * cTilde e x *
          (deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) * h_h e x t := by
    simp only [SpatialQuad.eval_apply]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hψ_E e k]
    have hc0 := hc_neE e k
    field_simp [hc0]
  have h_face_eq : (-∑ f' : F, (m.quadF f').eval fun x ↦
      (⟪m.normal f', v_h (m.left f') x t⟫_ℝ -
        acousticFluxVelNormal (c (m.left f') x) (e_h (m.left f') x t) (e_h (m.right f') x t)
          (v_h (m.left f') x t) (v_h (m.right f') x t) (m.normal f')) *
        ((c (m.left f') x ^ 2 * ρ (m.left f') x) * ψ (m.left f') x) +
      (⟪-m.normal f', v_h (m.right f') x t⟫_ℝ -
        acousticFluxVelNormal (c (m.right f') x) (e_h (m.right f') x t) (e_h (m.left f') x t)
          (v_h (m.right f') x t) (v_h (m.left f') x t) (-m.normal f')) *
        ((c (m.right f') x ^ 2 * ρ (m.right f') x) * ψ (m.right f') x)) =
      -∑ f' : F, (m.quadF f').eval fun x ↦
        (2 * ρ (m.left f') x * c (m.left f') x *
            jumpVec (v_h (m.left f') x t) (v_h (m.right f') x t) (m.normal f') *
            meanScalar (h_h (m.left f') x t) (h_h (m.right f') x t) +
          ρ (m.left f') x * c (m.left f') x ^ 2 *
            diffScalar (e_h (m.left f') x t) (e_h (m.right f') x t) *
            diffScalar (h_h (m.left f') x t) (h_h (m.right f') x t)) *
          cTilde (m.left f') x := by
    congr 1
    simp only [SpatialQuad.eval_apply]
    refine Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hcF := hc_cont f' k
    have hρF := hρ_cont f' k
    have hctF := hct_cont f' k
    obtain ⟨hψL, hψR⟩ := hψ_F f' k
    rw [hψL, hψR, hcF, hρF, hctF]
    have hc0 : c (m.right f') ((m.quadF f').nodes k) ≠ 0 := hcF ▸ hc_neF f' k
    simp only [acousticFluxVelNormal_apply, meanVec_apply, jumpVec_apply, meanScalar_apply,
      diffScalar_apply, inner_add_right, inner_neg_left, real_inner_smul_right, inner_sub_right,
      real_inner_comm (m.normal f')]
    field_simp [hc0]; ring
  rw [h_vol_eq, h_face_eq] at h_test
  have h_sum_split : (∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
      (3 / 2 * ρ (m.left f') ((m.quadF f').nodes k) * c (m.left f') ((m.quadF f').nodes k) ^ 2 *
        diffScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
          (e_h (m.right f') ((m.quadF f').nodes k) t) *
        diffScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
          (h_h (m.right f') ((m.quadF f').nodes k) t) *
        cTilde (m.left f') ((m.quadF f').nodes k))) -
      (∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
        (ρ (m.left f') ((m.quadF f').nodes k) * c (m.left f') ((m.quadF f').nodes k) ^ 2 *
          diffScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
            (e_h (m.right f') ((m.quadF f').nodes k) t) *
          diffScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
            (h_h (m.right f') ((m.quadF f').nodes k) t) *
          cTilde (m.left f') ((m.quadF f').nodes k))) =
      ∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
        (1 / 2 * ρ (m.left f') ((m.quadF f').nodes k) * c (m.left f') ((m.quadF f').nodes k) ^ 2 *
          diffScalar (e_h (m.left f') ((m.quadF f').nodes k) t)
            (e_h (m.right f') ((m.quadF f').nodes k) t) *
          diffScalar (h_h (m.left f') ((m.quadF f').nodes k) t)
            (h_h (m.right f') ((m.quadF f').nodes k) t) *
          cTilde (m.left f') ((m.quadF f').nodes k)) := by
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ring
  simp only [acousticGradVolTerm_apply, acousticGradFaceTerm_apply,
    acousticGradSimpVolTerm_apply, acousticGradSimpFaceTerm_apply, SpatialQuad.eval_apply,
    add_mul, mul_add, Finset.sum_add_distrib] at h_test ⊢
  linarith [h_sum_split]

end MeshOps

/-! ### Non-vacuity witness for the discrete acoustic wave-speed gradient -/

section Witness

/-- **Non-vacuity witness** for `acousticGradFaceTerm`, `acousticGradSimpFaceTerm`, and
`acousticGradGeneral` on a two-element 1D acoustic mesh (`c = 2`, `ρ = 1`, `c̃ = 1`, `e_h = (1, 0)`,
`h_h = (1, 0)`, `v_h = ((1, 0), (0, 0))`, `w_h = ((1, 0), (0, 0))`): both the general and
simplified face sensitivity weights are strictly nonzero (`21/2 ≠ 0` and `9/2 ≠ 0`). -/
theorem witness_acoustic_grad :
    let n : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let vL : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let vR : EuclideanSpace ℝ (Fin 1) := 0
    let m : AcousticMesh (Fin 2) (Fin 1) Empty 1 :=
      { left := fun _ ↦ 0
        right := fun _ ↦ 1
        normal := fun _ ↦ n
        normal_norm := fun _ ↦ by simp [n]
        quadE := fun _ ↦ ⟨1, fun _ ↦ EuclideanSpace.single 0 (1 / 2 : ℝ), fun _ ↦ 1⟩
        quadF := fun _ ↦ ⟨1, fun _ ↦ n, fun _ ↦ 1⟩
        elemB := Empty.elim
        quadB := Empty.elim }
    acousticGradFaceTerm 2 1 1 0 1 0 vL vR vL vR n = 21 / 2 ∧
      acousticGradSimpFaceTerm 2 1 1 0 1 0 vL vR vL vR n = 9 / 2 ∧
      acousticGradGeneral m 1 (fun _ _ ↦ 2) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
        (fun _ _ ↦ 0) (fun e _ _ ↦ if e = 0 then 1 else 0)
        (fun e _ _ ↦ if e = 0 then 1 else 0) (fun e _ _ ↦ if e = 0 then vL else 0)
        (fun e _ _ ↦ if e = 0 then vL else 0) = 21 / 2 := by
  dsimp only
  have h1 : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [acousticGradFaceTerm_apply, jumpVec_apply, meanScalar_apply, diffScalar_apply,
      jumpScalar_apply, meanVec_apply, sub_zero, add_zero, real_inner_smul_left,
      real_inner_smul_right, h1]; norm_num
  · simp only [acousticGradSimpFaceTerm_apply, jumpVec_apply, diffScalar_apply, jumpScalar_apply,
      meanVec_apply, sub_zero, add_zero, real_inner_smul_left, real_inner_smul_right, h1]; norm_num
  · simp only [acousticGradGeneral_apply, SpatialQuad.eval_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, one_mul, acousticGradVolTerm_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, deriv_const', spatialDiv_apply,
      gradient, mul_zero, sub_zero, zero_mul, add_zero, acousticGradFaceTerm_apply,
      jumpVec_apply, meanScalar_apply, diffScalar_apply, jumpScalar_apply, meanVec_apply,
      real_inner_smul_left, real_inner_smul_right, h1, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num

/-- Counterexample showing why simplifying Eq. (33) to Eq. (34) via Eq. (26) requires test
function `(2 c̃ / c) h_h` rather than the paper's printed `ρ c c̃ h_h` (line 1445): for `ρ = 3`,
`c = 2`, `c̃ = 5`, `h = 1`, the `λ`-weighted Eq. (26) dilatation coefficient is
`λ · ((2 c̃ / c) h) = 2 ρ c c̃ h = 60`, whereas `λ · (ρ c c̃ h) = 360 ≠ 60`. -/
theorem acoustic_grad_simp_test_factor_counterexample :
    let ρ : ℝ := 3
    let c : ℝ := 2
    let cTilde : ℝ := 5
    let h : ℝ := 1
    let lam : ℝ := c ^ 2 * ρ
    lam * ((2 * cTilde / c) * h) = 2 * ρ * c * cTilde * h ∧
      lam * (ρ * c * cTilde * h) ≠ 2 * ρ * c * cTilde * h := by
  intro ρ c cTilde h lam
  constructor <;> norm_num [ρ, c, cTilde, h, lam]

end Witness

end
end WaveSpeedGradient

end Papers.arxiv_1311_6900.Acoustic
