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

public import Papers.arxiv_1308_5532.Parametrization

import Papers.arxiv_1308_5532.Projection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Frenet Apparatus and Classification Theorem for Spherical Slant Helices

This module completes the formalization of Section 4 through Theorem 4.1 of *On Spherical Slant
Helices in Euclidean 3-Space* (`arXiv:1308.5532`) by Çetin Camcı, Levent Kula, and Mesut Altınok
in `EuclideanSpace ℝ (Fin 3)`:

- **Derivative and coordinate derivation identities**: `hasDerivAt_paramP`, `hasDerivAt_paramQ`,
  `hasDerivAt_slantHelixParam`, `deriv_slantHelixParam`, and consistency of the explicit
  coordinates $(x, y, z)$ with the projection-angle integration and $z''$ equations
  (`slantHelixParam_xy_deriv_eq_phiPi`, `slantHelixParam_z_deriv2_eq`).
- **Frenet apparatus and normal geodesic curvature of `slantHelixParam`**: explicit formulas
  `frenet_slantHelixParam`, `frenetTorsion_slantHelixParam`, and
  `normalGeodesicCurvature_slantHelixParam`, together with disproofs of the literal torsion sign
  and $\sigma = -a$ formula in the source (`frenetTorsion_slantHelixParam_ne_paper_lit`,
  `normalGeodesicCurvature_slantHelixParam_ne_neg_a`).
- **Theorem 4.1 (forward and converse classification)**:
  - Forward (`isProperSlantHelixOn_slantHelixParam`, `spherical_slant_helix_of_param`): for
    $a \neq 0$ and $A^2 + B^2 = 1$, `slantHelixParam a A B` is a $C^\infty$ spherical proper slant
    helix of radius $1$ on every open interval where $\sin\theta \neq 0$ and $P(\theta) \neq 0$.
  - Converse (`exists_param_of_isSpherical_isProperSlantHelixOn`,
    `exists_param_of_unitSphere_isProperSlantHelixOn`): every $C^4$ spherical proper slant helix
    on $(t_1, t_2)$ arises (up to sphere center $c_0$, radius $r > 0$, proper rotation
    $\rho \in \mathrm{SO}(3)$, and $C^2$ reparametrization $\theta$ with $\theta' \neq 0$) from
    `slantHelixParam a₀ A B` with $a_0 \neq 0$ and $A^2 + B^2 = 1$.
  - Sharpness (`not_exists_param_unitCircle3`): improper spherical slant helices (such as the
    planar unit circle `unitCircle3`) do not arise from `slantHelixParam` for any $a_0 \neq 0$.

## Main declarations

- `Papers.arxiv_1308_5532.hasDerivAt_slantHelixParam`,
  `Papers.arxiv_1308_5532.deriv_slantHelixParam`,
  `Papers.arxiv_1308_5532.slantHelixParam_xy_deriv_eq_phiPi`,
  `Papers.arxiv_1308_5532.slantHelixParam_z_deriv2_eq`.
- `Papers.arxiv_1308_5532.frenet_slantHelixParam`,
  `Papers.arxiv_1308_5532.frenetTorsion_slantHelixParam`,
  `Papers.arxiv_1308_5532.normalGeodesicCurvature_slantHelixParam`,
  `Papers.arxiv_1308_5532.frenetTorsion_slantHelixParam_ne_paper_lit`,
  `Papers.arxiv_1308_5532.normalGeodesicCurvature_slantHelixParam_ne_neg_a`.
- `Papers.arxiv_1308_5532.isProperSlantHelixOn_slantHelixParam`,
  `Papers.arxiv_1308_5532.spherical_slant_helix_of_param`,
  `Papers.arxiv_1308_5532.exists_param_of_isSpherical_isProperSlantHelixOn`,
  `Papers.arxiv_1308_5532.exists_param_of_unitSphere_isProperSlantHelixOn`,
  `Papers.arxiv_1308_5532.not_exists_param_unitCircle3`.

## Source correspondence

Corresponds to Section 4 (lines 236–306, equation (4.4)–Theorem 4.1) of
`k__resel_slant.tex` (`arXiv:1308.5532`).

## Formalization notes

- Theorem 4.1 proof, torsion formula (line 292): the source prints
  $\tau = \cot\theta / P$ instead of $-\cot\theta / P$ (`frenetTorsion_slantHelixParam`,
  disproved at $(a, A, B, \theta) = (1, 1, 0, \pi / 4)$ by
  `frenetTorsion_slantHelixParam_ne_paper_lit`).
- Theorem 4.1 proof, normal geodesic curvature (line 297): the source writes $\sigma = -a$,
  whereas the true value is $|a|\,\mathrm{sgn}(P)$ (`normalGeodesicCurvature_slantHelixParam`,
  disproved at $(1, 1, 0, \pi / 4)$ by `normalGeodesicCurvature_slantHelixParam_ne_neg_a`).
- Theorem 4.1 converse (line 273): applies to *proper* spherical slant helices ($c \neq 0$,
  matching $a_0 \neq 0$), as improper planar circles on $S^2$ such as `unitCircle3` have
  $\tau \equiv 0$ and cannot arise from `slantHelixParam` with $a_0 \neq 0$
  (`not_exists_param_unitCircle3`).
-/

public section

open Filter InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1308_5532

section SphericalSlantClassification

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Helpers -/

private lemma inner_toLp_vec3_cl (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3_cl (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3_cl]; ring

private lemma ite_sgn_pos_cl {x : ℝ} (h : 0 < x) : (if 0 < x then (1 : ℝ) else -1) = 1 := by
  simp [h]

private lemma ite_sgn_neg_cl {x : ℝ} (h : x < 0) : (if 0 < x then (1 : ℝ) else -1) = -1 := by
  simp [not_lt.mpr h.le]

private lemma ite_sgn_nonpos_cl {x : ℝ} (h : ¬ 0 < x) :
    (if 0 < x then (1 : ℝ) else -1) = -1 := by
  simp [h]

private lemma inv_abs_mul_eq_ite_cl {x : ℝ} (hx : x ≠ 0) :
    |x|⁻¹ * x = if 0 < x then (1 : ℝ) else -1 := by
  split_ifs with h
  · rw [abs_of_pos h, inv_mul_cancel₀ h.ne']
  · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne]

private lemma eq_of_hasDerivAt_zero_Ioo_cl {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma mem_uIcc_Ioo_cl {a b t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hs : s ∈ uIcc t₁ t₂) : s ∈ Ioo a b :=
  ⟨lt_of_lt_of_le (lt_min ht₁.1 ht₂.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₁.2 ht₂.2)⟩

private lemma continuousOn_sign_const_on_Ioo_cl {f : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hf_cont : ContinuousOn f (Ioo t₁ t₂)) (hf_ne : ∀ s ∈ Ioo t₁ t₂, f s ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo t₁ t₂, (if 0 < f s then (1 : ℝ) else -1) = ε := by
  rcases le_or_gt t₂ t₁ with hle | hlt
  · exact ⟨1, Or.inl rfl, fun _ hs ↦ False.elim (not_lt.mpr hle (hs.1.trans hs.2))⟩
  · let t₀ : ℝ := (t₁ + t₂) / 2
    have ht₀ : t₀ ∈ Ioo t₁ t₂ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    rcases lt_or_gt_of_ne (hf_ne t₀ ht₀) with hneg | hpos
    · refine ⟨-1, Or.inr rfl, fun s hs ↦ ite_sgn_nonpos_cl (not_lt.mpr ?_)⟩
      by_contra hlt'; rw [not_le] at hlt'
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
        (hf_cont.mono fun _ hu ↦ mem_uIcc_Ioo_cl ht₀ hs hu)
        ⟨min_le_iff.mpr (Or.inl hneg.le), le_max_iff.mpr (Or.inr hlt'.le)⟩
      exact hf_ne u (mem_uIcc_Ioo_cl ht₀ hs hu) hu0
    · refine ⟨1, Or.inl rfl, fun s hs ↦ ite_sgn_pos_cl ?_⟩
      by_contra hle'; rw [not_lt] at hle'
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
        (hf_cont.mono fun _ hu ↦ mem_uIcc_Ioo_cl ht₀ hs hu)
        ⟨min_le_iff.mpr (Or.inr hle'), le_max_iff.mpr (Or.inl hpos.le)⟩
      exact hf_ne u (mem_uIcc_Ioo_cl ht₀ hs hu) hu0

private lemma deriv_frenet_eq_of_smul_cl {α : ℝ → ℝ³} {f : ℝ → ℝ} {T N B : ℝ → ℝ³} {a θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf0 : f θ ≠ 0)
    (hT : HasDerivAt T ((Real.sin θ / a) • N θ) θ)
    (hd : ∀ s, deriv α s = f s • T s) (hfr : IsRightHandedFrame3 (T θ) (N θ) (B θ)) :
    curveTangent α θ = (if 0 < f θ then (1 : ℝ) else -1) • T θ ∧
      frenetCurvature α θ = |Real.sin θ / a| / |f θ| ∧
      (Real.sin θ / a ≠ 0 →
        principalNormal α θ =
          (if 0 < f θ * (Real.sin θ / a) then (1 : ℝ) else -1) • N θ ∧
        curveBinormal α θ =
          ((if 0 < f θ then (1 : ℝ) else -1) *
            (if 0 < f θ * (Real.sin θ / a) then (1 : ℝ) else -1)) • B θ) := by
  have hnorm_d : ‖deriv α θ‖ = |f θ| := by
    rw [hd θ, norm_smul, hfr.norm_t, mul_one, Real.norm_eq_abs]
  have hT_eq : curveTangent α θ = (if 0 < f θ then (1 : ℝ) else -1) • T θ := by
    rw [curveTangent_def, hnorm_d, hd θ, smul_smul, inv_abs_mul_eq_ite_cl hf0]
  have hdd : deriv (deriv α) θ = deriv f θ • T θ + (f θ * (Real.sin θ / a)) • N θ := by
    rw [funext hd]
    exact ((hf.hasDerivAt.smul hT).congr_deriv (by rw [smul_smul, add_comm])).deriv
  have hacc : curveNormalAccel α θ = (f θ * (Real.sin θ / a)) • N θ := by
    rw [curveNormalAccel_def, hdd, hnorm_d, hd θ, sq_abs, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, hfr.inner_t_t, mul_one,
      real_inner_smul_left, real_inner_smul_right, hfr.inner_n_t, mul_zero, mul_zero,
      add_zero, smul_smul, smul_smul,
      show (f θ ^ 2)⁻¹ * (deriv f θ * f θ) * f θ = deriv f θ by field_simp [hf0],
      add_sub_cancel_left]
  have hκ : frenetCurvature α θ = |Real.sin θ / a| / |f θ| := by
    rw [frenetCurvature_def, hnorm_d, hacc, norm_smul, hfr.norm_n, mul_one, Real.norm_eq_abs,
      abs_mul]
    field_simp [abs_ne_zero.mpr hf0]
  refine ⟨hT_eq, hκ, fun hsin ↦ ?_⟩
  have hN_eq : principalNormal α θ =
      (if 0 < f θ * (Real.sin θ / a) then (1 : ℝ) else -1) • N θ := by
    rw [principalNormal_def, hacc, norm_smul, hfr.norm_n, mul_one, Real.norm_eq_abs, smul_smul,
      inv_abs_mul_eq_ite_cl (mul_ne_zero hf0 hsin)]
  exact ⟨hN_eq, by rw [curveBinormal_eq_cross3, hT_eq, hN_eq, cross3_smul_left,
    cross3_smul_right, hfr.cross3_t_n, smul_smul]⟩

/-! ### Part 1: Derivatives of `paramP`, `paramQ`, and `slantHelixParam` -/

/-- Pythagorean identity for the coefficient pair `(paramP, paramQ)`:
$P(a, A, B, \theta)^2 + Q(a, A, B, \theta)^2 = A^2 + B^2$. -/
theorem paramP_sq_add_paramQ_sq (a A B θ : ℝ) :
    paramP a A B θ ^ 2 + paramQ a A B θ ^ 2 = A ^ 2 + B ^ 2 := by
  rw [paramP_def, paramQ_def]
  linear_combination (A ^ 2 + B ^ 2) * Real.sin_sq_add_cos_sq (Real.sin θ / a)

/-- Derivative of `paramP a A B`:
$P'(a, A, B, \theta) = \frac{\cos\theta}{a} Q(a, A, B, \theta)$. -/
theorem hasDerivAt_paramP (a A B θ : ℝ) :
    HasDerivAt (paramP a A B) (Real.cos θ / a * paramQ a A B θ) θ := by
  have hu : HasDerivAt (fun s ↦ Real.sin s / a) (Real.cos θ / a) θ :=
    (Real.hasDerivAt_sin θ).div_const a
  rw [funext (paramP_def a A B)]
  refine (((Real.hasDerivAt_cos _).comp θ hu).const_mul A |>.add
    (((Real.hasDerivAt_sin _).comp θ hu).const_mul B)).congr_deriv ?_
  rw [paramQ_def]; ring

/-- Derivative of `paramQ a A B`:
$Q'(a, A, B, \theta) = -\frac{\cos\theta}{a} P(a, A, B, \theta)$. -/
theorem hasDerivAt_paramQ (a A B θ : ℝ) :
    HasDerivAt (paramQ a A B) (-(Real.cos θ / a) * paramP a A B θ) θ := by
  have hu : HasDerivAt (fun s ↦ Real.sin s / a) (Real.cos θ / a) θ :=
    (Real.hasDerivAt_sin θ).div_const a
  rw [funext (paramQ_def a A B)]
  refine (((Real.hasDerivAt_cos _).comp θ hu).const_mul B |>.sub
    (((Real.hasDerivAt_sin _).comp θ hu).const_mul A)).congr_deriv ?_
  rw [paramP_def]; ring

/-- `paramP a A B` is $C^n$ for every $n$. -/
theorem contDiff_paramP {n : WithTop ℕ∞} (a A B : ℝ) : ContDiff ℝ n (paramP a A B) := by
  rw [funext (paramP_def a A B)]
  exact (contDiff_const.mul (Real.contDiff_cos.comp (Real.contDiff_sin.div_const a))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (Real.contDiff_sin.div_const a)))

/-- `paramQ a A B` is $C^n$ for every $n$. -/
theorem contDiff_paramQ {n : WithTop ℕ∞} (a A B : ℝ) : ContDiff ℝ n (paramQ a A B) := by
  rw [funext (paramQ_def a A B)]
  exact (contDiff_const.mul (Real.contDiff_cos.comp (Real.contDiff_sin.div_const a))).sub
    (contDiff_const.mul (Real.contDiff_sin.comp (Real.contDiff_sin.div_const a)))

/-- Derivative of `slantHelixParam a A B` when $a \neq 0$:
$\alpha'(\theta) = \frac{\sin\theta}{a} P(a, A, B, \theta)\, T_{\mathrm{pap}}(a, \theta)$. -/
theorem hasDerivAt_slantHelixParam {a : ℝ} (ha : a ≠ 0) (A B θ : ℝ) :
    HasDerivAt (slantHelixParam a A B)
      ((Real.sin θ / a * paramP a A B θ) • frameT a θ) θ := by
  have hcomb := ((hasDerivAt_paramP a A B θ).neg.smul (hasDerivAt_frameN ha θ)).add
    ((hasDerivAt_paramQ a A B θ).smul (hasDerivAt_frameB ha θ))
  rw [funext (slantHelixParam_eq_frame_comb a A B)]
  exact hcomb.congr_deriv (by simp only [Pi.neg_apply]; module)

/-- `deriv` form of `hasDerivAt_slantHelixParam`. -/
theorem deriv_slantHelixParam {a : ℝ} (ha : a ≠ 0) (A B θ : ℝ) :
    deriv (slantHelixParam a A B) θ =
      (Real.sin θ / a * paramP a A B θ) • frameT a θ :=
  (hasDerivAt_slantHelixParam ha A B θ).deriv

/-- Coordinate consistency with the planar projection-angle derivation: when $a \cos\theta > 0$,
the $\theta$-derivatives of the $x$ and $y$ coordinates of `slantHelixParam a A B` equal
$\cos(\phi_\pi) \frac{ds_\pi}{d\theta}$ and $\sin(\phi_\pi) \frac{ds_\pi}{d\theta}$ with
$\frac{ds_\pi}{d\theta} = \frac{\sin\theta}{a} P(\theta) \frac{\sqrt{a^2 + \sin^2\theta}}
{\sqrt{1 + a^2}}$. -/
theorem slantHelixParam_xy_deriv_eq_phiPi {a A B θ : ℝ} (ha : a ≠ 0)
    (hpos : 0 < a * Real.cos θ) :
    let dsPi : ℝ := Real.sin θ / a * paramP a A B θ *
      √(a ^ 2 + Real.sin θ ^ 2) / √(1 + a ^ 2)
    HasDerivAt (fun t ↦ (slantHelixParam a A B t).ofLp 0) (Real.cos (phiPi a θ) * dsPi) θ ∧
      HasDerivAt (fun t ↦ (slantHelixParam a A B t).ofLp 1) (Real.sin (phiPi a θ) * dsPi) θ := by
  intro dsPi
  obtain ⟨hc, hs⟩ := cos_sin_phiPi_of_pos ha hpos
  have hd := hasDerivAt_slantHelixParam ha A B θ
  have h0 : HasDerivAt (fun t ↦ (slantHelixParam a A B t).ofLp 0)
      ((Real.sin θ / a * paramP a A B θ) * (frameT a θ).ofLp 0) θ := by
    simpa only [Function.comp_def, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt θ hd
  have h1 : HasDerivAt (fun t ↦ (slantHelixParam a A B t).ofLp 1)
      ((Real.sin θ / a * paramP a A B θ) * (frameT a θ).ofLp 1) θ := by
    simpa only [Function.comp_def, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt θ hd
  have ha2sin : √(a ^ 2 + Real.sin θ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1a : √(1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨h0.congr_deriv ?_, h1.congr_deriv ?_⟩
  · rw [hc, frameT_apply_zero]; dsimp only [dsPi]
    field_simp [ha, ha2sin, h1a]
  · rw [hs, frameT_apply_one]; dsimp only [dsPi]
    field_simp [ha, ha2sin, h1a]

/-- Coordinate consistency with the second-derivative equation for $z''$: at any point where
$a \neq 0$, $\frac{d^2}{d\theta^2} z(\theta)$ equals the third component of $\alpha''(\theta)$,
matching $\nu'(\theta) (-\cos\theta / \sqrt{1+a^2}) + \nu(\theta)^2 (a / \sqrt{1+a^2})
\kappa(\theta)$ whenever $\frac{\sin\theta}{a} P(\theta) > 0$. -/
theorem slantHelixParam_z_deriv2_eq {a A B θ : ℝ} (ha : a ≠ 0)
    (hsin : 0 < Real.sin θ / a) (hP : 0 < paramP a A B θ) :
    let ν : ℝ → ℝ := fun t ↦ ‖deriv (slantHelixParam a A B) t‖
    deriv (deriv (fun t ↦ (slantHelixParam a A B t).ofLp 2)) θ =
      deriv ν θ * (-Real.cos θ / √(1 + a ^ 2)) +
        ν θ ^ 2 * (a / √(1 + a ^ 2)) * (paramP a A B θ)⁻¹ := by
  intro ν
  let f : ℝ → ℝ := fun t ↦ Real.sin t / a * paramP a A B t
  have hf_pos : 0 < f θ := mul_pos hsin hP
  have hf_diff : DifferentiableAt ℝ f θ :=
    (((Real.contDiff_sin (n := 1)).div_const a).mul (contDiff_paramP (n := 1) a A B)).contDiffAt
      |>.differentiableAt one_ne_zero
  have hf_cont : ContinuousAt f θ := hf_diff.continuousAt
  have hν_ev : ν =ᶠ[nhds θ] f := by
    filter_upwards [hf_cont.eventually (Ioi_mem_nhds hf_pos)] with t ht
    simp only [ν, deriv_slantHelixParam ha, norm_smul, (isRightHandedFrame3_paramFrame a t).norm_t,
      mul_one, Real.norm_eq_abs]
    exact abs_of_pos ht
  have hν_val : ν θ = f θ := hν_ev.eq_of_nhds
  have hν_deriv : deriv ν θ = deriv f θ := hν_ev.deriv_eq
  have hz1 : ∀ t, deriv (fun s ↦ (slantHelixParam a A B s).ofLp 2) t =
      f t * (-Real.cos t / √(1 + a ^ 2)) := fun t ↦ by
    have hd := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_slantHelixParam ha A B t)
    simpa only [Function.comp_def, f, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      frameT_apply_two] using hd.deriv
  rw [funext hz1, hν_deriv, hν_val]
  have hcos_d : HasDerivAt (fun t ↦ -Real.cos t / √(1 + a ^ 2)) (Real.sin θ / √(1 + a ^ 2)) θ := by
    simpa using (Real.hasDerivAt_cos θ).neg.div_const √(1 + a ^ 2)
  have hmul : HasDerivAt (fun t ↦ f t * (-Real.cos t / √(1 + a ^ 2)))
      (deriv f θ * (-Real.cos θ / √(1 + a ^ 2)) + f θ * (Real.sin θ / √(1 + a ^ 2))) θ :=
    hf_diff.hasDerivAt.mul hcos_d
  rw [hmul.deriv]
  have h1a : √(1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  dsimp only [f]
  field_simp [ha, hP.ne', h1a]

/-! ### Part 2: Frenet Apparatus and Normal Geodesic Curvature of `slantHelixParam` -/

/-- Explicit Frenet frame $(T, N, B)$ and curvature $\kappa$ of `slantHelixParam a A B` at any
regular point ($a \neq 0$, $\sin\theta \neq 0$, $P(a, A, B, \theta) \neq 0$). -/
theorem frenet_slantHelixParam {a A B θ : ℝ} (ha : a ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hP : paramP a A B θ ≠ 0) :
    curveTangent (slantHelixParam a A B) θ =
        (if 0 < Real.sin θ / a * paramP a A B θ then (1 : ℝ) else -1) • frameT a θ ∧
      frenetCurvature (slantHelixParam a A B) θ = |paramP a A B θ|⁻¹ ∧
      principalNormal (slantHelixParam a A B) θ =
        (if 0 < paramP a A B θ then (1 : ℝ) else -1) • frameN a θ ∧
      curveBinormal (slantHelixParam a A B) θ =
        (if 0 < Real.sin θ / a then (1 : ℝ) else -1) • frameB a θ := by
  let f : ℝ → ℝ := fun s ↦ Real.sin s / a * paramP a A B s
  have hf_diff : DifferentiableAt ℝ f θ :=
    (((Real.contDiff_sin (n := 1)).div_const a).mul (contDiff_paramP (n := 1) a A B)).contDiffAt
      |>.differentiableAt one_ne_zero
  obtain ⟨hT, hκ, hNB⟩ := deriv_frenet_eq_of_smul_cl hf_diff
    (mul_ne_zero (div_ne_zero hsin ha) hP) (hasDerivAt_frameT ha θ)
    (fun _ ↦ deriv_slantHelixParam ha A B _) (isRightHandedFrame3_paramFrame a θ)
  obtain ⟨hN, hB⟩ := hNB (div_ne_zero hsin ha)
  have hκ' : frenetCurvature (slantHelixParam a A B) θ = |paramP a A B θ|⁻¹ := by
    rw [hκ]; dsimp [f]; rw [abs_mul, abs_div]
    field_simp [abs_ne_zero.mpr hsin, abs_ne_zero.mpr ha, abs_ne_zero.mpr hP]
  have hsgn1 : (if 0 < f θ * (Real.sin θ / a) then (1 : ℝ) else -1) =
      if 0 < paramP a A B θ then (1 : ℝ) else -1 := by
    simp only [show f θ * (Real.sin θ / a) = (Real.sin θ / a) ^ 2 * paramP a A B θ by
        dsimp [f]; ring,
      mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (div_ne_zero hsin ha))]
  have hsgn2 : (if 0 < f θ then (1 : ℝ) else -1) *
      (if 0 < f θ * (Real.sin θ / a) then (1 : ℝ) else -1) =
      if 0 < Real.sin θ / a then (1 : ℝ) else -1 := by
    rw [hsgn1]
    change (if 0 < Real.sin θ / a * paramP a A B θ then (1 : ℝ) else -1) *
      (if 0 < paramP a A B θ then (1 : ℝ) else -1) = _
    rcases lt_or_gt_of_ne (div_ne_zero hsin ha) with hsa | hsa <;>
      rcases lt_or_gt_of_ne hP with hPn | hPp
    · rw [ite_sgn_pos_cl (mul_pos_of_neg_of_neg hsa hPn), ite_sgn_neg_cl hPn,
        ite_sgn_neg_cl hsa]; norm_num
    · rw [ite_sgn_neg_cl (mul_neg_of_neg_of_pos hsa hPp), ite_sgn_pos_cl hPp,
        ite_sgn_neg_cl hsa]; norm_num
    · rw [ite_sgn_neg_cl (mul_neg_of_pos_of_neg hsa hPn), ite_sgn_neg_cl hPn,
        ite_sgn_pos_cl hsa]; norm_num
    · rw [ite_sgn_pos_cl (mul_pos hsa hPp), ite_sgn_pos_cl hPp, ite_sgn_pos_cl hsa]; norm_num
  rw [hsgn1] at hN; rw [hsgn2] at hB
  exact ⟨hT, hκ', hN, hB⟩

/-- Exact Frenet torsion of `slantHelixParam a A B`:
$\tau(\theta) = -\frac{\cot\theta}{P(a, A, B, \theta)}$ whenever $a \neq 0$, $\sin\theta \neq 0$,
and $P(a, A, B, \theta) \neq 0$. -/
theorem frenetTorsion_slantHelixParam {a A B θ : ℝ} (ha : a ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hP : paramP a A B θ ≠ 0) :
    frenetTorsion (slantHelixParam a A B) θ = -(Real.cos θ / Real.sin θ) / paramP a A B θ := by
  have hsa : Real.sin θ / a ≠ 0 := div_ne_zero hsin ha
  have hf := isRightHandedFrame3_paramFrame a θ
  have hcont_sa := (Real.continuous_sin.div_const a).continuousAt (x := θ)
  have hcont_P := (contDiff_paramP (n := 0) a A B).continuous.continuousAt (x := θ)
  let εB : ℝ := if 0 < Real.sin θ / a then 1 else -1
  have hev_B : curveBinormal (slantHelixParam a A B) =ᶠ[nhds θ] fun s ↦ εB • frameB a s := by
    have hε : ∀ᶠ s in nhds θ, (if 0 < Real.sin s / a then (1 : ℝ) else -1) = εB := by
      rcases lt_or_gt_of_ne hsa with hlt | hgt
      · filter_upwards [hcont_sa.eventually (Iio_mem_nhds hlt)] with s hs
        rw [ite_sgn_neg_cl hs, show εB = -1 from ite_sgn_neg_cl hlt]
      · filter_upwards [hcont_sa.eventually (Ioi_mem_nhds hgt)] with s hs
        rw [ite_sgn_pos_cl hs, show εB = 1 from ite_sgn_pos_cl hgt]
    filter_upwards [hcont_sa.eventually_ne hsa, hcont_P.eventually_ne hP, hε] with s hs1 hs2 hs3
    rw [(frenet_slantHelixParam ha (fun h0 ↦ hs1 (by simp [h0])) hs2).2.2.2, hs3]
  have hB' : deriv (curveBinormal (slantHelixParam a A B)) θ =
      (εB * (Real.cos θ / a)) • frameN a θ := by
    have hdB : HasDerivAt (fun s ↦ εB • frameB a s) (εB • ((Real.cos θ / a) • frameN a θ)) θ :=
      (hasDerivAt_frameB ha θ).const_smul εB
    rw [hev_B.deriv_eq, hdB.deriv, smul_smul]
  have hnorm : ‖deriv (slantHelixParam a A B) θ‖ = |Real.sin θ / a * paramP a A B θ| := by
    rw [deriv_slantHelixParam ha, norm_smul, hf.norm_t, mul_one, Real.norm_eq_abs]
  rw [frenetTorsion_def, hnorm, hB', (frenet_slantHelixParam ha hsin hP).2.2.1,
    real_inner_smul_left, real_inner_smul_right, hf.inner_n_n, mul_one, abs_mul]
  dsimp only [εB]
  rcases lt_or_gt_of_ne hsa with hsa_n | hsa_p <;> rcases lt_or_gt_of_ne hP with hPn | hPp
  · rw [ite_sgn_neg_cl hsa_n, ite_sgn_neg_cl hPn, abs_of_neg hsa_n, abs_of_neg hPn]
    field_simp [hsin, ha, hP]
  · rw [ite_sgn_neg_cl hsa_n, ite_sgn_pos_cl hPp, abs_of_neg hsa_n, abs_of_pos hPp]
    field_simp [hsin, ha, hP]
  · rw [ite_sgn_pos_cl hsa_p, ite_sgn_neg_cl hPn, abs_of_pos hsa_p, abs_of_neg hPn]
    field_simp [hsin, ha, hP]
  · rw [ite_sgn_pos_cl hsa_p, ite_sgn_pos_cl hPp, abs_of_pos hsa_p, abs_of_pos hPp]
    field_simp [hsin, ha, hP]

/-- Exact normal geodesic curvature of `slantHelixParam a A B`:
$\sigma(\theta) = |a|\,\mathrm{sgn}(P(a, A, B, \theta))$. -/
theorem normalGeodesicCurvature_slantHelixParam {a A B θ : ℝ} (ha : a ≠ 0)
    (hsin : Real.sin θ ≠ 0) (hP : paramP a A B θ ≠ 0) :
    normalGeodesicCurvature (slantHelixParam a A B) θ =
      |a| * (if 0 < paramP a A B θ then (1 : ℝ) else -1) := by
  have hf := isRightHandedFrame3_paramFrame a θ
  have hcont_P := (contDiff_paramP (n := 0) a A B).continuous.continuousAt (x := θ)
  let εP : ℝ := if 0 < paramP a A B θ then 1 else -1
  have hev_rat : (fun s ↦ frenetTorsion (slantHelixParam a A B) s /
        frenetCurvature (slantHelixParam a A B) s) =ᶠ[nhds θ]
      fun s ↦ -(Real.cos s / Real.sin s) * εP := by
    have hε : ∀ᶠ s in nhds θ, (if 0 < paramP a A B s then (1 : ℝ) else -1) = εP := by
      rcases lt_or_gt_of_ne hP with hlt | hgt
      · filter_upwards [hcont_P.eventually (Iio_mem_nhds hlt)] with s hs
        rw [ite_sgn_neg_cl hs, show εP = -1 from ite_sgn_neg_cl hlt]
      · filter_upwards [hcont_P.eventually (Ioi_mem_nhds hgt)] with s hs
        rw [ite_sgn_pos_cl hs, show εP = 1 from ite_sgn_pos_cl hgt]
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hsin,
      hcont_P.eventually_ne hP, hε] with s hs1 hs2 hs3
    rw [frenetTorsion_slantHelixParam ha hs1 hs2, (frenet_slantHelixParam ha hs1 hs2).2.1,
      div_inv_eq_mul,
      show |paramP a A B s| = (if 0 < paramP a A B s then (1 : ℝ) else -1) * paramP a A B s by
        split_ifs with h
        · rw [one_mul, abs_of_pos h]
        · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hs2)], hs3]
    field_simp [hs1, hs2]
  have hdrv_rat : deriv (fun s ↦ -(Real.cos s / Real.sin s) * εP) θ = εP / Real.sin θ ^ 2 := by
    have hcot : HasDerivAt (fun s ↦ -(Real.cos s / Real.sin s)) (1 / Real.sin θ ^ 2) θ := by
      refine ((Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hsin).neg.congr_deriv ?_
      have htrig := Real.sin_sq_add_cos_sq θ; field_simp [hsin]; linarith
    exact ((hcot.mul_const εP).congr_deriv (by ring)).deriv
  have hκ := (frenet_slantHelixParam ha hsin hP).2.1
  have hτ := frenetTorsion_slantHelixParam ha hsin hP
  have hnorm : ‖deriv (slantHelixParam a A B) θ‖ = |Real.sin θ / a * paramP a A B θ| := by
    rw [deriv_slantHelixParam ha, norm_smul, hf.norm_t, mul_one, Real.norm_eq_abs]
  have hsum : frenetCurvature (slantHelixParam a A B) θ ^ 2 +
      frenetTorsion (slantHelixParam a A B) θ ^ 2 = ((Real.sin θ * paramP a A B θ) ^ 2)⁻¹ := by
    rw [hκ, hτ, inv_pow, sq_abs]
    have htrig := Real.sin_sq_add_cos_sq θ; field_simp [hsin, hP]; nlinarith [htrig]
  have hrt : √(frenetCurvature (slantHelixParam a A B) θ ^ 2 +
      frenetTorsion (slantHelixParam a A B) θ ^ 2) = (|Real.sin θ| * |paramP a A B θ|)⁻¹ := by
    rw [hsum, Real.sqrt_inv, mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq_eq_abs]
  rw [normalGeodesicCurvature_def, hev_rat.deriv_eq, hdrv_rat, hnorm, hrt, hsum, hκ, abs_mul,
    abs_div]
  change ((|paramP a A B θ|⁻¹ ^ 2) / (|Real.sin θ| / |a| * |paramP a A B θ| *
    ((Real.sin θ * paramP a A B θ) ^ 2)⁻¹ * (|Real.sin θ| * |paramP a A B θ|)⁻¹)) *
    (εP / Real.sin θ ^ 2) = |a| * εP
  rw [mul_pow, ← sq_abs (Real.sin θ), ← sq_abs (paramP a A B θ)]
  field_simp [abs_ne_zero.mpr ha, abs_ne_zero.mpr hsin, abs_ne_zero.mpr hP]

private lemma paramP_one_zero_pi_div_four_pos : 0 < paramP 1 1 0 (Real.pi / 4) := by
  rw [paramP_def, one_mul, zero_mul, add_zero, div_one, Real.sin_pi_div_four]
  have hsqrt2_lt2 : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, show (0 : ℝ) < √2 / 2 by positivity],
    by linarith [Real.two_le_pi]⟩

/-- Disproof of the literal torsion sign $\tau = +\cot\theta / P$ at $(a, A, B, \theta) =
(1, 1, 0, \pi / 4)$. -/
theorem frenetTorsion_slantHelixParam_ne_paper_lit :
    frenetTorsion (slantHelixParam 1 1 0) (Real.pi / 4) ≠
      (Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4)) / paramP 1 1 0 (Real.pi / 4) := by
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hP := paramP_one_zero_pi_div_four_pos
  rw [frenetTorsion_slantHelixParam one_ne_zero hsin hP.ne', Real.sin_pi_div_four,
    Real.cos_pi_div_four, div_self (by positivity)]
  intro h
  have hinv : 0 < (paramP 1 1 0 (Real.pi / 4))⁻¹ := inv_pos.mpr hP
  linarith [show -(1 : ℝ) / paramP 1 1 0 (Real.pi / 4) = -(paramP 1 1 0 (Real.pi / 4))⁻¹ by ring,
    show (1 : ℝ) / paramP 1 1 0 (Real.pi / 4) = (paramP 1 1 0 (Real.pi / 4))⁻¹ by ring]

/-- Disproof of the literal $\sigma = -a$ formula at $(a, A, B, \theta) = (1, 1, 0, \pi / 4)$:
the true normal geodesic curvature equals $+1 \neq -1$. -/
theorem normalGeodesicCurvature_slantHelixParam_ne_neg_a :
    normalGeodesicCurvature (slantHelixParam 1 1 0) (Real.pi / 4) = 1 ∧
      normalGeodesicCurvature (slantHelixParam 1 1 0) (Real.pi / 4) ≠ -(1 : ℝ) := by
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hP := paramP_one_zero_pi_div_four_pos
  have h := normalGeodesicCurvature_slantHelixParam one_ne_zero hsin hP.ne'
  rw [abs_one, ite_sgn_pos_cl hP, one_mul] at h
  exact ⟨h, by linarith⟩

/-! ### Part 3: Theorem 4.1 (Forward Direction and Full Converse Classification) -/

/-- On any open interval $(t_1, t_2)$ where $\sin\theta \neq 0$ and $P(a, A, B, \theta) \neq 0$,
`slantHelixParam a A B` ($a \neq 0$) is a proper slant helix with axis $e_3$. -/
theorem isProperSlantHelixOn_slantHelixParam {a A B t₁ t₂ : ℝ} (ha : a ≠ 0)
    (hsin : ∀ θ ∈ Ioo t₁ t₂, Real.sin θ ≠ 0)
    (hP : ∀ θ ∈ Ioo t₁ t₂, paramP a A B θ ≠ 0) :
    IsProperSlantHelixOn (slantHelixParam a A B) (Ioo t₁ t₂) := by
  obtain ⟨ε, hε, hsign⟩ := continuousOn_sign_const_on_Ioo_cl
    (contDiff_paramP (n := 0) a A B).continuous.continuousOn hP
  let e3 : ℝ³ := toLp 2 ![0, 0, 1]
  have he3 : ‖e3‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_toLp_vec3_cl]; norm_num
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hr : 0 < √(1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine isProperSlantHelixOn_iff.mpr ⟨fun θ hθ ↦ ?_, e3, he3, ε * a / √(1 + a ^ 2),
    div_ne_zero (mul_ne_zero hε0 ha) hr.ne', fun θ hθ ↦ ?_⟩
  · rw [(frenet_slantHelixParam ha (hsin θ hθ) (hP θ hθ)).2.1]
    exact inv_pos.mpr (abs_pos.mpr (hP θ hθ))
  · dsimp only [e3]
    rw [(frenet_slantHelixParam ha (hsin θ hθ) (hP θ hθ)).2.2.1, real_inner_smul_left,
      hsign θ hθ, frameN_def, inner_toLp_vec3_cl]
    ring

/-- **Theorem 4.1, forward direction** (`k__resel_slant.tex:272-306`): for $a \neq 0$ and
$A^2 + B^2 = 1$, on any open interval $(t_1, t_2)$ where $\sin\theta \neq 0$ and
$P(a, A, B, \theta) \neq 0$, `slantHelixParam a A B` is $C^\infty$, lies on the unit sphere $S^2$,
and is a proper slant helix. -/
theorem spherical_slant_helix_of_param {a A B t₁ t₂ : ℝ} (ha : a ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = 1) (hsin : ∀ θ ∈ Ioo t₁ t₂, Real.sin θ ≠ 0)
    (hP : ∀ θ ∈ Ioo t₁ t₂, paramP a A B θ ≠ 0) :
    ContDiff ℝ ⊤ (slantHelixParam a A B) ∧
      IsSphericalCurveOn (slantHelixParam a A B) 1 (Ioo t₁ t₂) ∧
      IsProperSlantHelixOn (slantHelixParam a A B) (Ioo t₁ t₂) :=
  ⟨contDiff_slantHelixParam a A B, isSphericalCurveOn_slantHelixParam hAB (Ioo t₁ t₂),
    isProperSlantHelixOn_slantHelixParam ha hsin hP⟩

/-- **Theorem 4.1, converse classification (general sphere)** (`k__resel_slant.tex:272-306`):
every $C^4$ proper slant helix $\gamma$ on $(t_1, t_2)$ ($t_1 < t_2$) lying on a sphere of radius
$r > 0$ centered at $c_0$ arises from `slantHelixParam a₀ A B` ($a_0 \neq 0$, $A^2 + B^2 = 1$)
via a proper rotation $\rho \in \mathrm{SO}(3)$ and a $C^2$ monotone reparametrization $\theta$ on
$(t_1, t_2)$ with $\theta' \neq 0$, $\sin\theta \neq 0$, and $P(a_0, A, B, \theta) > 0$. -/
theorem exists_param_of_isSpherical_isProperSlantHelixOn {γ : ℝ → ℝ³} {c₀ : ℝ³} {t₁ t₂ r : ℝ}
    (ht : t₁ < t₂) (hr : 0 < r) (hγ : ContDiffOn ℝ 4 γ (Ioo t₁ t₂))
    (hsph : ∀ s ∈ Ioo t₁ t₂, ‖γ s - c₀‖ = r) (hprop : IsProperSlantHelixOn γ (Ioo t₁ t₂)) :
    ∃ (a₀ A B : ℝ) (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (θ : ℝ → ℝ),
      a₀ ≠ 0 ∧ A ^ 2 + B ^ 2 = 1 ∧ ρ.toLinearMap.det = 1 ∧
      ContDiffOn ℝ 2 θ (Ioo t₁ t₂) ∧
      ∀ s ∈ Ioo t₁ t₂,
        deriv θ s ≠ 0 ∧ Real.sin (θ s) ≠ 0 ∧ 0 < paramP a₀ A B (θ s) ∧
        γ s = c₀ + r • ρ (slantHelixParam a₀ A B (θ s)) ∧
        curveTangent γ s = ρ (frameT a₀ (θ s)) ∧
        principalNormal γ s = ρ (frameN a₀ (θ s)) ∧
        curveBinormal γ s = ρ (frameB a₀ (θ s)) := by
  have hopen : IsOpen (Ioo t₁ t₂) := isOpen_Ioo
  rw [isProperSlantHelixOn_iff] at hprop
  rcases hprop with ⟨hκ, u, hu, c, hc0, hc⟩
  obtain ⟨ha₀, hN_u, θ, hθ_c2, hTB_u⟩ :=
    exists_projAxisAngle_c2_of_inner_principalNormal_eq ht hγ hκ hu hc0 hc
  set a₀ : ℝ := c / √(1 - c ^ 2)
  have hw_pos : 0 < √(1 + a₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hθ_deriv_eq : ∀ s ∈ Ioo t₁ t₂,
      ‖deriv γ s‖ * frenetCurvature γ s = deriv θ s * Real.sin (θ s) / a₀ ∧
      ‖deriv γ s‖ * frenetTorsion γ s = -(deriv θ s * Real.cos (θ s) / a₀) := fun s hs ↦ by
    have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hθs : HasDerivAt θ (deriv θ s) s :=
      ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    have hT_d := hasDerivAt_curveTangent (hγs.of_le (by norm_num)) hreg
    have hB_d := hasDerivAt_curveBinormal (hγs.of_le (by norm_num)) hreg hacc
    have h1 := (hT_d.inner ℝ (hasDerivAt_const s u)).unique
      (((hθs.cos.neg.div_const √(1 + a₀ ^ 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) fun t ht ↦ (hTB_u t ht).1)))
    have h2 := (hB_d.inner ℝ (hasDerivAt_const s u)).unique
      (((hθs.sin.div_const √(1 + a₀ ^ 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) fun t ht ↦ (hTB_u t ht).2)))
    rw [inner_zero_right, zero_add, real_inner_smul_left, hN_u s hs] at h1 h2
    constructor
    · field_simp [ha₀, hw_pos.ne'] at h1 ⊢; linarith
    · field_simp [ha₀, hw_pos.ne'] at h2 ⊢; linarith
  let s₀ : ℝ := (t₁ + t₂) / 2
  have hs₀ : s₀ ∈ Ioo t₁ t₂ := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ s₀ hs₀)
  have hf_pap₀ := isRightHandedFrame3_paramFrame a₀ (θ s₀)
  have hf_γ₀ := isRightHandedFrame3_frenetFrame hreg₀ hacc₀
  let ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := hf_pap₀.equiv hf_γ₀
  have hdet : ρ.toLinearMap.det = 1 := hf_pap₀.det_equiv_eq_one hf_γ₀
  have hframe_eq : ∀ s ∈ Ioo t₁ t₂,
      curveTangent γ s = ρ (frameT a₀ (θ s)) ∧
      principalNormal γ s = ρ (frameN a₀ (θ s)) ∧
      curveBinormal γ s = ρ (frameB a₀ (θ s)) := by
    refine frenet_frame_ode_eqOn_Ioo hs₀
      (v := fun s ↦ ‖deriv γ s‖) (κ := frenetCurvature γ) (τ := frenetTorsion γ)
      (fun s hs ↦ hasDerivAt_curveTangent ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num))
        (frenetCurvature_pos_iff.mp (hκ s hs)).1)
      (fun s hs ↦ by
        obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
        exact hasDerivAt_principalNormal ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num))
          hreg hacc)
      (fun s hs ↦ by
        obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
        exact hasDerivAt_curveBinormal ((hγ.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_num))
          hreg hacc)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      (hf_pap₀.equiv_apply_t hf_γ₀).symm (hf_pap₀.equiv_apply_n hf_γ₀).symm
      (hf_pap₀.equiv_apply_b hf_γ₀).symm
    · have hθs := ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      have hc := ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_frameT ha₀ (θ s)).scomp s hθs)
      refine hc.congr_deriv ?_
      change ρ ((deriv θ s) • ((Real.sin (θ s) / a₀) • frameN a₀ (θ s))) = _
      rw [smul_smul, map_smul, (hθ_deriv_eq s hs).1]; congr 1; ring
    · have hθs := ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      have hc := ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_frameN ha₀ (θ s)).scomp s hθs)
      refine hc.congr_deriv ?_
      change ρ ((deriv θ s) • (-(Real.sin (θ s) / a₀) • frameT a₀ (θ s) +
        (-(Real.cos (θ s) / a₀)) • frameB a₀ (θ s))) = _
      rw [smul_add, smul_smul, smul_smul, map_add, map_smul, map_smul,
        (hθ_deriv_eq s hs).1, (hθ_deriv_eq s hs).2]
      congr 1
      · congr 1; ring
      · congr 1; ring
    · have hθs := ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      have hc := ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_frameB ha₀ (θ s)).scomp s hθs)
      refine hc.congr_deriv ?_
      change ρ ((deriv θ s) • ((Real.cos (θ s) / a₀) • frameN a₀ (θ s))) = _
      rw [smul_smul, map_smul, (hθ_deriv_eq s hs).2]; congr 1; ring
  let uN : ℝ → ℝ := fun s ↦ -⟪γ s - c₀, principalNormal γ s⟫
  let uB : ℝ → ℝ := fun s ↦ ⟪γ s - c₀, curveBinormal γ s⟫
  let φ : ℝ → ℝ := fun s ↦ Real.sin (θ s) / a₀
  let Afun : ℝ → ℝ := fun s ↦ uN s * Real.cos (φ s) - uB s * Real.sin (φ s)
  let Bfun : ℝ → ℝ := fun s ↦ uN s * Real.sin (φ s) + uB s * Real.cos (φ s)
  have hAB_deriv : ∀ s ∈ Ioo t₁ t₂, HasDerivAt Afun 0 s ∧ HasDerivAt Bfun 0 s := fun s hs ↦ by
    have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hγ_sub : HasDerivAt (fun t ↦ γ t - c₀) (‖deriv γ s‖ • curveTangent γ s) s := by
      have hd := (hγs.differentiableAt (by norm_num)).hasDerivAt.sub_const c₀
      refine hd.congr_deriv ?_
      rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
    have hT0 : ⟪γ s - c₀, curveTangent γ s⟫ = 0 :=
      inner_sub_curveTangent_eq_zero_of_isSpherical hs (hγs.differentiableAt (by norm_num)) hsph
    have hN_d := hasDerivAt_principalNormal (hγs.of_le (by norm_num)) hreg hacc
    have hB_d := hasDerivAt_curveBinormal (hγs.of_le (by norm_num)) hreg hacc
    have hfr := isRightHandedFrame3_frenetFrame hreg hacc
    have hφ_d : HasDerivAt φ (-(‖deriv γ s‖ * frenetTorsion γ s)) s := by
      have hθs := ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
      refine ((hθs.sin).div_const a₀).congr_deriv ?_
      rw [(hθ_deriv_eq s hs).2]; ring
    have huN_d : HasDerivAt uN (-(‖deriv γ s‖ * frenetTorsion γ s) * uB s) s := by
      refine (hγ_sub.inner ℝ hN_d).neg.congr_deriv ?_
      rw [real_inner_smul_left, hfr.inner_t_n, mul_zero, add_zero, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, hT0, mul_zero, zero_add]
      dsimp only [uB]; ring
    have huB_d : HasDerivAt uB ((‖deriv γ s‖ * frenetTorsion γ s) * uN s) s := by
      refine (hγ_sub.inner ℝ hB_d).congr_deriv ?_
      rw [real_inner_smul_left, hfr.inner_t_b, mul_zero, add_zero, real_inner_smul_right]
      dsimp only [uN]; ring
    exact ⟨((huN_d.mul hφ_d.cos).sub (huB_d.mul hφ_d.sin)).congr_deriv (by ring),
      ((huN_d.mul hφ_d.sin).add (huB_d.mul hφ_d.cos)).congr_deriv (by ring)⟩
  let A₀ : ℝ := Afun s₀
  let B₀ : ℝ := Bfun s₀
  let A : ℝ := A₀ / r
  let B : ℝ := B₀ / r
  have hAB_sq : A ^ 2 + B ^ 2 = 1 := by
    have hT0 : ⟪γ s₀ - c₀, curveTangent γ s₀⟫ = 0 :=
      inner_sub_curveTangent_eq_zero_of_isSpherical hs₀
        ((hγ.contDiffAt (hopen.mem_nhds hs₀)).differentiableAt (by norm_num)) hsph
    have hsum := projAxis_inner_sq_sum hf_γ₀ (u := γ s₀ - c₀)
    rw [real_inner_comm (γ s₀ - c₀) (curveTangent γ s₀),
      real_inner_comm (γ s₀ - c₀) (principalNormal γ s₀),
      real_inner_comm (γ s₀ - c₀) (curveBinormal γ s₀), hT0, zero_pow two_ne_zero, zero_add,
      hsph s₀ hs₀] at hsum
    have h0 : A₀ ^ 2 + B₀ ^ 2 = r ^ 2 := by
      dsimp only [A₀, B₀, Afun, Bfun, uN, uB]
      linear_combination (⟪γ s₀ - c₀, principalNormal γ s₀⟫ ^ 2 +
        ⟪γ s₀ - c₀, curveBinormal γ s₀⟫ ^ 2) * Real.sin_sq_add_cos_sq (φ s₀) + hsum
    dsimp only [A, B]; field_simp [hr.ne']; exact h0
  refine ⟨a₀, A, B, ρ, θ, ha₀, hAB_sq, hdet, hθ_c2, fun s hs ↦ ?_⟩
  have hγs := hγ.contDiffAt (hopen.mem_nhds hs)
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
  have hprod_ne : deriv θ s * Real.sin (θ s) ≠ 0 := by
    have hpos : 0 < ‖deriv γ s‖ * frenetCurvature γ s :=
      mul_pos (norm_pos_iff.mpr hreg) (hκ s hs)
    rw [(hθ_deriv_eq s hs).1] at hpos
    exact (div_ne_zero_iff.mp hpos.ne').1
  have hA_eq : Afun s = A₀ := eq_of_hasDerivAt_zero_Ioo_cl (fun w hw ↦ (hAB_deriv w hw).1) hs hs₀
  have hB_eq : Bfun s = B₀ := eq_of_hasDerivAt_zero_Ioo_cl (fun w hw ↦ (hAB_deriv w hw).2) hs hs₀
  have htrig := Real.sin_sq_add_cos_sq (φ s)
  have huN_eq : uN s = r * paramP a₀ A B (θ s) := by
    rw [paramP_def]
    have hlin : A₀ * Real.cos (φ s) + B₀ * Real.sin (φ s) = uN s := by
      rw [← hA_eq, ← hB_eq]; dsimp only [Afun, Bfun]; linear_combination uN s * htrig
    dsimp only [A, B, φ] at hlin ⊢; field_simp [hr.ne']; linarith
  have huB_eq : uB s = r * paramQ a₀ A B (θ s) := by
    rw [paramQ_def]
    have hlin : B₀ * Real.cos (φ s) - A₀ * Real.sin (φ s) = uB s := by
      rw [← hA_eq, ← hB_eq]; dsimp only [Afun, Bfun]; linear_combination uB s * htrig
    dsimp only [A, B, φ] at hlin ⊢; field_simp [hr.ne']; linarith
  have huN_pos : 0 < uN s := by
    dsimp only [uN]
    rw [inner_sub_principalNormal_eq_neg_inv_curvature_of_isSpherical hs
      (hγ.of_le (by norm_num)) hsph (hκ s hs), neg_neg]
    exact inv_pos.mpr (hκ s hs)
  have hP_pos : 0 < paramP a₀ A B (θ s) := by
    rw [huN_eq] at huN_pos; exact pos_of_mul_pos_right huN_pos hr.le
  have hT0 : ⟪γ s - c₀, curveTangent γ s⟫ = 0 :=
    inner_sub_curveTangent_eq_zero_of_isSpherical hs (hγs.differentiableAt (by norm_num)) hsph
  obtain ⟨hT_eq, hN_eq, hB_eq'⟩ := hframe_eq s hs
  have hγ_eq : γ s = c₀ + r • ρ (slantHelixParam a₀ A B (θ s)) := by
    have hexp := (isRightHandedFrame3_frenetFrame hreg hacc).eq_inner_smul_add (γ s - c₀)
    rw [real_inner_comm (γ s - c₀) (curveTangent γ s),
      real_inner_comm (γ s - c₀) (principalNormal γ s),
      real_inner_comm (γ s - c₀) (curveBinormal γ s), hT0, zero_smul, zero_add] at hexp
    have hsub : γ s - c₀ = r • ρ (slantHelixParam a₀ A B (θ s)) := by
      rw [slantHelixParam_eq_frame_comb, map_add, map_smul, map_smul, smul_add, smul_smul,
        smul_smul, ← hN_eq, ← hB_eq', mul_neg, ← huN_eq, ← huB_eq]
      dsimp only [uN, uB]; rw [neg_neg]; exact hexp
    exact eq_add_of_sub_eq' hsub
  exact ⟨left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne, hP_pos, hγ_eq, hT_eq, hN_eq,
    hB_eq'⟩

/-- **Theorem 4.1, converse classification (unit sphere $S^2$)** (`k__resel_slant.tex:272-306`):
every $C^4$ proper slant helix $\gamma$ on $(t_1, t_2)$ ($t_1 < t_2$) lying on the unit sphere
$S^2$ ($\|\gamma(s)\| = 1$) equals $\rho(\mathrm{slantHelixParam}(a_0, A, B, \theta(s)))$ on
$(t_1, t_2)$ for some $a_0 \neq 0$, $A^2 + B^2 = 1$, $\rho \in \mathrm{SO}(3)$, and $C^2$
reparametrization $\theta$ with $\theta' \neq 0$, $\sin\theta \neq 0$, and
$P(a_0, A, B, \theta) > 0$. -/
theorem exists_param_of_unitSphere_isProperSlantHelixOn {γ : ℝ → ℝ³} {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) (hγ : ContDiffOn ℝ 4 γ (Ioo t₁ t₂))
    (hsph : ∀ s ∈ Ioo t₁ t₂, ‖γ s‖ = 1) (hprop : IsProperSlantHelixOn γ (Ioo t₁ t₂)) :
    ∃ (a₀ A B : ℝ) (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (θ : ℝ → ℝ),
      a₀ ≠ 0 ∧ A ^ 2 + B ^ 2 = 1 ∧ ρ.toLinearMap.det = 1 ∧
      ContDiffOn ℝ 2 θ (Ioo t₁ t₂) ∧
      ∀ s ∈ Ioo t₁ t₂,
        deriv θ s ≠ 0 ∧ Real.sin (θ s) ≠ 0 ∧ 0 < paramP a₀ A B (θ s) ∧
        γ s = ρ (slantHelixParam a₀ A B (θ s)) := by
  obtain ⟨a₀, A, B, ρ, θ, ha₀, hAB, hdet, hθ_c2, h⟩ :=
    exists_param_of_isSpherical_isProperSlantHelixOn (c₀ := 0) ht one_pos hγ
      (fun s hs ↦ by simpa using hsph s hs) hprop
  exact ⟨a₀, A, B, ρ, θ, ha₀, hAB, hdet, hθ_c2, fun s hs ↦ by
    obtain ⟨h1, h2, h3, h4, _, _, _⟩ := h s hs
    exact ⟨h1, h2, h3, by simpa using h4⟩⟩

/-- **Sharpness of properness in spherical slant-helix classification**: the planar unit circle
`unitCircle3` is a smooth spherical slant helix on $S^2$, yet cannot be obtained as a scaled rigid
motion and regular $C^2$ reparametrization of `slantHelixParam a₀ A B` for any $a_0 \neq 0$. -/
theorem not_exists_param_unitCircle3 :
    ¬ ∃ (a₀ A B r : ℝ) (c₀ : ℝ³) (ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (θ : ℝ → ℝ),
        a₀ ≠ 0 ∧ 0 < r ∧ ContDiffOn ℝ 2 θ (Ioo (0 : ℝ) 1) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          deriv θ s ≠ 0 ∧ Real.sin (θ s) ≠ 0 ∧ paramP a₀ A B (θ s) ≠ 0 ∧
          unitCircle3 s = c₀ + r • ρ (slantHelixParam a₀ A B (θ s))) := by
  rintro ⟨a₀, A, B, r, c₀, ρ, θ, ha₀, hr, hθ_c2, h⟩
  have hopen : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
  let β : ℝ → ℝ³ := fun s ↦ c₀ + r • ρ (slantHelixParam a₀ A B (θ s))
  let f : ℝ → ℝ := fun s ↦ r * (deriv θ s * (Real.sin (θ s) / a₀ * paramP a₀ A B (θ s)))
  have hβ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt β (f s • ρ (frameT a₀ (θ s))) s := fun s hs ↦ by
    have hθs := ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    have hd1 := (hasDerivAt_slantHelixParam ha₀ A B (θ s)).scomp s hθs
    have hd2 := (ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd1).const_smul r
    have hd3 := (hasDerivAt_const s c₀).add hd2
    refine hd3.congr_deriv ?_
    change 0 + r • ρ (deriv θ s • ((Real.sin (θ s) / a₀ * paramP a₀ A B (θ s)) •
      frameT a₀ (θ s))) = _
    rw [zero_add, map_smul, map_smul, smul_smul, smul_smul]; congr 1; dsimp only [f]; ring
  have hN_sign : ∀ s ∈ Ioo (0 : ℝ) 1,
      principalNormal unitCircle3 s =
        (if 0 < paramP a₀ A B (θ s) then (1 : ℝ) else -1) • ρ (frameN a₀ (θ s)) := fun s hs ↦ by
    obtain ⟨hdθ, hsin, hP, _⟩ := h s hs
    have hev : unitCircle3 =ᶠ[nhds s] β :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) fun t ht ↦ (h t ht).2.2.2
    have hd1_eq : deriv unitCircle3 =ᶠ[nhds s] fun t ↦ f t • ρ (frameT a₀ (θ t)) := by
      filter_upwards [hopen.mem_nhds hs] with t ht
      have hevt : unitCircle3 =ᶠ[nhds t] β :=
        Filter.eventually_of_mem (hopen.mem_nhds ht) fun w hw ↦ (h w hw).2.2.2
      rw [hevt.deriv_eq, (hβ_deriv t ht).deriv]
    have hθs := ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
    have hf_diff : DifferentiableAt ℝ f s := by
      have hθ'_d : DifferentiableAt ℝ (deriv θ) s :=
        ((hθ_c2.contDiffAt (hopen.mem_nhds hs)).derivWithin (m := 1)
          (by norm_num)).differentiableAt one_ne_zero
      have hθ_d := hθs.differentiableAt
      exact (differentiableAt_const r).mul (hθ'_d.mul
        (((Real.differentiable_sin.differentiableAt.comp s hθ_d).div_const a₀).mul
          (((contDiff_paramP (n := 1) a₀ A B).differentiable one_ne_zero).differentiableAt.comp
            s hθ_d)))
    have hT_d : HasDerivAt (fun t ↦ ρ (frameT a₀ (θ t)))
        ((deriv θ s * (Real.sin (θ s) / a₀)) • ρ (frameN a₀ (θ s))) s := by
      have hc := ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_frameT ha₀ (θ s)).scomp s hθs)
      refine hc.congr_deriv ?_
      change ρ (deriv θ s • ((Real.sin (θ s) / a₀) • frameN a₀ (θ s))) = _
      rw [map_smul, map_smul, smul_smul]
    have hfr := isRightHandedFrame3_paramFrame a₀ (θ s)
    have hdd : deriv (deriv unitCircle3) s =
        deriv f s • ρ (frameT a₀ (θ s)) +
          (f s * (deriv θ s * (Real.sin (θ s) / a₀))) • ρ (frameN a₀ (θ s)) := by
      rw [hd1_eq.deriv_eq]
      exact ((hf_diff.hasDerivAt.smul hT_d).congr_deriv (by rw [smul_smul, add_comm])).deriv
    have hf0 : f s ≠ 0 :=
      mul_ne_zero hr.ne' (mul_ne_zero hdθ (mul_ne_zero (div_ne_zero hsin ha₀) hP))
    have hd_at : deriv unitCircle3 s = f s • ρ (frameT a₀ (θ s)) := hd1_eq.eq_of_nhds
    have hnorm_d : ‖deriv unitCircle3 s‖ = |f s| := by
      rw [hd_at, norm_smul, ρ.norm_map, hfr.norm_t, mul_one, Real.norm_eq_abs]
    have hacc : curveNormalAccel unitCircle3 s =
        (f s * (deriv θ s * (Real.sin (θ s) / a₀))) • ρ (frameN a₀ (θ s)) := by
      rw [curveNormalAccel_def, hdd, hnorm_d, hd_at, sq_abs, inner_add_left,
        real_inner_smul_left, real_inner_smul_right, ρ.inner_map_map, hfr.inner_t_t, mul_one,
        real_inner_smul_left, real_inner_smul_right, ρ.inner_map_map, hfr.inner_n_t, mul_zero,
        mul_zero, add_zero, smul_smul, smul_smul,
        show (f s ^ 2)⁻¹ * (deriv f s * f s) * f s = deriv f s by field_simp [hf0],
        add_sub_cancel_left]
    have hcoeff_pos :
        (0 < f s * (deriv θ s * (Real.sin (θ s) / a₀))) ↔ 0 < paramP a₀ A B (θ s) := by
      have heq : f s * (deriv θ s * (Real.sin (θ s) / a₀)) =
          (r * (deriv θ s * (Real.sin (θ s) / a₀)) ^ 2) * paramP a₀ A B (θ s) := by
        dsimp only [f]; ring
      rw [heq, mul_pos_iff_of_pos_left
        (mul_pos hr (sq_pos_of_ne_zero (mul_ne_zero hdθ (div_ne_zero hsin ha₀))))]
    rw [principalNormal_def, hacc, norm_smul, ρ.norm_map, hfr.norm_n, mul_one, Real.norm_eq_abs,
      smul_smul, inv_abs_mul_eq_ite_cl
        (mul_ne_zero hf0 (mul_ne_zero hdθ (div_ne_zero hsin ha₀)))]
    simp only [hcoeff_pos]
  obtain ⟨ε, hε, hsign⟩ := continuousOn_sign_const_on_Ioo_cl
    (((contDiff_paramP (n := 0) a₀ A B).continuous.comp_continuousOn hθ_c2.continuousOn))
    (fun s hs ↦ (h s hs).2.2.1)
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  let e3 : ℝ³ := toLp 2 ![0, 0, 1]
  have he3 : ‖e3‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_toLp_vec3_cl]; norm_num
  have hprop_circ : IsProperSlantHelixOn unitCircle3 (Ioo (0 : ℝ) 1) := by
    refine isProperSlantHelixOn_iff.mpr ⟨fun s _ ↦ by simp, ρ e3, by rw [ρ.norm_map, he3],
      ε * a₀ / √(1 + a₀ ^ 2),
      div_ne_zero (mul_ne_zero hε0 ha₀) (Real.sqrt_pos.mpr (by positivity)).ne', fun s hs ↦ ?_⟩
    have hsign' := hsign s hs
    dsimp only [Function.comp_apply] at hsign'
    dsimp only [e3]
    rw [hN_sign s hs, hsign', real_inner_smul_left, ρ.inner_map_map, frameN_def,
      inner_toLp_vec3_cl]
    ring
  exact not_isProperSlantHelixOn_unitCircle3 zero_lt_one hprop_circ

end SphericalSlantClassification

end Papers.arxiv_1308_5532
