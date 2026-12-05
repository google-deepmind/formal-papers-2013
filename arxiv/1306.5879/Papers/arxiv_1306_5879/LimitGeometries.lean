module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v1), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1306_5879.LimitDensitySeries

import Mathlib.Tactic

/-!
# Limit Geometries, Uniform $C^1$ Convergence, and Shift Continuity

This module constructs the $C^{1+\varepsilon}$ limit geometry diffeomorphisms
$k^{\underline{\theta}} : I(\theta_0) \to I(\theta_0)$ of a type-$\Sigma$ expanding map
(`TypeSigmaExpandingMap B`), proves uniform exponential $C^1$ convergence
$k_n^{\underline{\theta}} \to k^{\underline{\theta}}$, continuity in $\underline{\theta} \in
\Sigma^-$, and the identity specialization $k^{\underline{\theta}} = \mathrm{id}$ for affine maps,
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitGeomNorm`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitGeom`: normalization integral
  $N(\underline{\theta})$ and $C^1$ orientation-preserving diffeomorphism
  $k^{\underline{\theta}} : I(\theta_0) \to I(\theta_0)$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.hasDerivWithinAt_limitGeom`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.strictMonoOn_limitGeom`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.bijOn_limitGeom`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.contDiffOn_limitGeom`: regularity and
  bijection properties of $k^{\underline{\theta}}$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.abs_approxLimitGeom_sub_limitGeom_le`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.abs_derivWithin_approxLimitGeom_sub_limitGeom_le`:
  uniform exponential $C^1$ convergence $k_n^{\underline{\theta}} \to k^{\underline{\theta}}$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.abs_limitGeom_sub_le_of_thetaAt_eq`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.continuous_limitGeom_eval`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitGeom_eq_id_of_isAffine`: shift
  continuity and affine identity specialization.

## Source correspondence

* Section 2, Part 1 (`H.tex`, lines 226–228): existence and uniform $C^1$ convergence
  $k_n^{\underline{\theta}} \to k^{\underline{\theta}}$ of limit geometries.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set intervalIntegral
open scoped NNReal ENNReal Topology Affine

namespace TypeSigmaExpandingMap

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

private lemma intervalIntegral_hasDerivWithinAt_of_continuousOn {f : ℝ → ℝ} {a b x : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ t in a..u, f t) (f x) (Icc a b) x := by
  let f_ext : ℝ → ℝ := fun t ↦ f (Set.projIcc a b hab t)
  have hf_ext : Continuous f_ext :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
      (Set.projIcc a b hab t).2
  have hderiv : HasDerivWithinAt (fun u ↦ ∫ t in a..u, f_ext t) (f_ext x) (Icc a b) x :=
    (hf_ext.integral_hasStrictDerivAt a x).hasDerivAt.hasDerivWithinAt
  have hfx : f_ext x = f x :=
    congrArg (fun z : Set.Icc a b ↦ f z.1) (Set.projIcc_of_mem hab hx)
  rw [hfx] at hderiv
  refine hderiv.congr_of_eventuallyEq_of_mem
    (eventually_of_mem self_mem_nhdsWithin fun u hu ↦ ?_) hx
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  exact congrArg (fun z : Set.Icc a b ↦ f z.1)
    (Set.projIcc_of_mem hab ((Set.uIcc_subset_Icc (left_mem_Icc.mpr hab) hu) ht)).symm

/-- Normalization constant $N(\underline{\theta}) := \int_{I(\theta_0)} \rho^{\underline{\theta}}$.
-/
noncomputable def limitGeomNorm (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) : ℝ :=
  ∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.limitDensity θ t

lemma limitGeomNorm_def (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    g.limitGeomNorm θ =
      ∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.limitDensity θ t := rfl

lemma limitGeomNorm_bounds (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    g.minBaseLength * Real.exp (-g.distortionTailConst) ≤ g.limitGeomNorm θ ∧
      g.limitGeomNorm θ ≤ g.maxBaseLength * Real.exp g.distortionTailConst := by
  have hle : g.baseLeft (thetaZero θ) ≤ g.baseRight (thetaZero θ) := (g.lt_base _).le
  have hint : IntervalIntegrable (g.limitDensity θ) volume
      (g.baseLeft (thetaZero θ)) (g.baseRight (thetaZero θ)) :=
    (g.continuousOn_limitDensity θ).intervalIntegrable_of_Icc hle
  have hlo := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht ↦
    (g.limitDensity_bounds θ ht).1
  have hhi := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun t ht ↦
    (g.limitDensity_bounds θ ht).2
  rw [intervalIntegral.integral_const, smul_eq_mul, ← baseLength_def] at hlo hhi
  exact ⟨(mul_le_mul_of_nonneg_right (g.minBaseLength_le_baseLength (thetaZero θ))
      (Real.exp_pos _).le).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (g.baseLength_le_maxBaseLength (thetaZero θ))
      (Real.exp_pos _).le)⟩

lemma limitGeomNorm_pos (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    0 < g.limitGeomNorm θ :=
  (mul_pos g.minBaseLength_pos (Real.exp_pos _)).trans_le (g.limitGeomNorm_bounds θ).1

/-- Limiting geometry diffeomorphism $k^{\underline{\theta}} : I(\theta_0) \to I(\theta_0)$. -/
noncomputable def limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (x : ℝ) : ℝ :=
  g.baseLeft (thetaZero θ) + g.baseLength (thetaZero θ) *
    (∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t) / g.limitGeomNorm θ

lemma limitGeom_def (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (x : ℝ) :
    g.limitGeom θ x = g.baseLeft (thetaZero θ) + g.baseLength (thetaZero θ) *
      (∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t) / g.limitGeomNorm θ := rfl

@[simp, grind =] lemma limitGeom_baseLeft (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) :
    g.limitGeom θ (g.baseLeft (thetaZero θ)) = g.baseLeft (thetaZero θ) := by
  simp [limitGeom_def]

@[simp, grind =] lemma limitGeom_baseRight (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) :
    g.limitGeom θ (g.baseRight (thetaZero θ)) = g.baseRight (thetaZero θ) := by
  have hne : g.limitGeomNorm θ ≠ 0 := (g.limitGeomNorm_pos θ).ne'
  rw [limitGeom_def, ← limitGeomNorm_def, mul_div_cancel_right₀ _ hne, baseLength_def]; ring

theorem hasDerivWithinAt_limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    HasDerivWithinAt (g.limitGeom θ)
      (g.baseLength (thetaZero θ) * g.limitDensity θ x / g.limitGeomNorm θ)
      (g.baseInterval (thetaZero θ)) x := by
  have hint := intervalIntegral_hasDerivWithinAt_of_continuousOn
    (g.lt_base (thetaZero θ)).le (g.continuousOn_limitDensity θ) hx
  have h1 := ((hint.const_mul (g.baseLength (thetaZero θ) / g.limitGeomNorm θ)).const_add
    (g.baseLeft (thetaZero θ)))
  have hfun : (fun u ↦ g.baseLeft (thetaZero θ) +
      g.baseLength (thetaZero θ) / g.limitGeomNorm θ *
        ∫ t in g.baseLeft (thetaZero θ)..u, g.limitDensity θ t) = g.limitGeom θ := by
    ext u; rw [limitGeom_def]; ring
  rw [hfun, show g.baseLength (thetaZero θ) / g.limitGeomNorm θ * g.limitDensity θ x =
      g.baseLength (thetaZero θ) * g.limitDensity θ x / g.limitGeomNorm θ by ring] at h1
  exact h1

lemma derivWithin_limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) {x : ℝ}
    (hx : x ∈ g.baseInterval (thetaZero θ)) :
    derivWithin (g.limitGeom θ) (g.baseInterval (thetaZero θ)) x =
      g.baseLength (thetaZero θ) * g.limitDensity θ x / g.limitGeomNorm θ :=
  (g.hasDerivWithinAt_limitGeom θ hx).derivWithin (uniqueDiffOn_Icc (g.lt_base _) x hx)

lemma derivWithin_limitGeom_pos (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) {x : ℝ}
    (hx : x ∈ g.baseInterval (thetaZero θ)) :
    0 < derivWithin (g.limitGeom θ) (g.baseInterval (thetaZero θ)) x := by
  rw [g.derivWithin_limitGeom θ hx]
  exact div_pos (mul_pos (g.baseLength_pos _) (g.limitDensity_pos θ x)) (g.limitGeomNorm_pos θ)

theorem strictMonoOn_limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    StrictMonoOn (g.limitGeom θ) (g.baseInterval (thetaZero θ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hx ↦ (g.hasDerivWithinAt_limitGeom θ hx).continuousWithinAt) fun x hx ↦ ?_
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact g.derivWithin_limitGeom_pos θ (interior_subset hx)

lemma continuousOn_limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    ContinuousOn (g.limitGeom θ) (g.baseInterval (thetaZero θ)) :=
  fun _ hx ↦ (g.hasDerivWithinAt_limitGeom θ hx).continuousWithinAt

theorem bijOn_limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    BijOn (g.limitGeom θ) (g.baseInterval (thetaZero θ)) (g.baseInterval (thetaZero θ)) := by
  have himg : g.limitGeom θ '' g.baseInterval (thetaZero θ) = g.baseInterval (thetaZero θ) := by
    rw [baseInterval_def, (g.continuousOn_limitGeom θ).image_Icc_of_monotoneOn
        (g.lt_base _).le (g.strictMonoOn_limitGeom θ).monotoneOn,
      g.limitGeom_baseLeft, g.limitGeom_baseRight]
  refine ⟨fun _ hx ↦ himg ▸ mem_image_of_mem _ hx,
    (g.strictMonoOn_limitGeom θ).injOn, himg.symm.subset⟩

theorem contDiffOn_limitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    ContDiffOn ℝ 1 (g.limitGeom θ) (g.baseInterval (thetaZero θ)) := by
  rw [baseInterval_def, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (g.lt_base _)),
    ← baseInterval_def]
  refine ⟨fun _ hx ↦ (g.hasDerivWithinAt_limitGeom θ hx).differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ fun _ hx ↦ g.derivWithin_limitGeom θ hx
  exact (continuousOn_const.mul (g.continuousOn_limitDensity θ)).div_const _

/-- Affine specialization: when `g.IsAffine`, `g.limitGeom θ` is the identity on $I(\theta_0)$. -/
theorem limitGeom_eq_id_of_isAffine (g : TypeSigmaExpandingMap B) (hg : g.IsAffine)
    (θ : LeftShiftSpace B) {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    g.limitGeom θ x = x := by
  have hden_eq :
      (∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.limitDensity θ t) =
      ∫ _t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦
      g.limitDensity_eq_one_of_isAffine hg θ (by rwa [uIcc_of_le (g.lt_base _).le] at ht)
  have hden : g.limitGeomNorm θ = g.baseLength (thetaZero θ) := by
    rw [limitGeomNorm_def, hden_eq]; simp [baseLength_def]
  have hnum_eq : (∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t) =
      ∫ _t in g.baseLeft (thetaZero θ)..x, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦
      g.limitDensity_eq_one_of_isAffine hg θ
        ((Set.uIcc_subset_Icc (left_mem_Icc.mpr (g.lt_base _).le) hx) ht)
  have hnum : ∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t =
      x - g.baseLeft (thetaZero θ) := by
    rw [hnum_eq]; simp
  rw [limitGeom_def, hden, hnum, mul_div_cancel_left₀ _ (g.baseLength_pos _).ne']; ring

private lemma abs_div_sub_div_le {a b c d b0 d0 cmax amax bmax eps : ℝ}
    (hb : b0 ≤ b) (hd : d0 ≤ d) (hb0 : 0 < b0) (hd0 : 0 < d0)
    (hdmax : d ≤ cmax) (hcabs : |c| ≤ amax) (hac : |a - c| ≤ eps) (hbd : |b - d| ≤ bmax * eps)
    (heps : 0 ≤ eps) :
    |a / b - c / d| ≤ (cmax + amax * bmax) / (b0 * d0) * eps := by
  have hb_pos : 0 < b := hb0.trans_le hb
  have hd_pos : 0 < d := hd0.trans_le hd
  have heq : a / b - c / d = ((a - c) * d + c * (d - b)) / (b * d) := by
    field_simp [hb_pos.ne', hd_pos.ne']; ring
  rw [heq, abs_div, abs_of_pos (mul_pos hb_pos hd_pos)]
  have hnum : |(a - c) * d + c * (d - b)| ≤ (cmax + amax * bmax) * eps := by
    have h1 : |(a - c) * d + c * (d - b)| ≤ |a - c| * d + |c| * |d - b| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos hd_pos]) (by rw [abs_mul]))
    rw [abs_sub_comm d b] at h1
    have hA : |a - c| * d ≤ eps * cmax := mul_le_mul hac hdmax hd_pos.le heps
    have hB : |c| * |b - d| ≤ amax * (bmax * eps) :=
      mul_le_mul hcabs hbd (abs_nonneg _) ((abs_nonneg c).trans hcabs)
    linarith [h1, hA, hB]
  calc
    |(a - c) * d + c * (d - b)| / (b * d)
      ≤ (cmax + amax * bmax) * eps / (b0 * d0) :=
        div_le_div₀ ((abs_nonneg _).trans hnum) hnum (mul_pos hb0 hd0)
          (mul_le_mul hb hd hd0.le hb_pos.le)
    _ = (cmax + amax * bmax) / (b0 * d0) * eps := by ring

private lemma abs_integral_sub_le_of_pointwise {f₁ f₂ : ℝ → ℝ} {a b₀ b M : ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b₀)) (hf₂ : ContinuousOn f₂ (Icc a b₀))
    (ha : a ≤ b) (hb : b ≤ b₀) (hlen : b - a ≤ M)
    {E : ℝ} (hE : ∀ t ∈ Icc a b₀, |f₁ t - f₂ t| ≤ E) (hEnn : 0 ≤ E) :
    |(∫ t in a..b, f₁ t) - ∫ t in a..b, f₂ t| ≤ M * E := by
  have hsub : Icc a b ⊆ Icc a b₀ := Icc_subset_Icc le_rfl hb
  have h1 : IntervalIntegrable f₁ volume a b := (hf₁.mono hsub).intervalIntegrable_of_Icc ha
  have h2 : IntervalIntegrable f₂ volume a b := (hf₂.mono hsub).intervalIntegrable_of_Icc ha
  rw [← intervalIntegral.integral_sub h1 h2]
  have hdiff_int : IntervalIntegrable (fun t ↦ f₁ t - f₂ t) volume a b := h1.sub h2
  have hlo := intervalIntegral.integral_mono_on ha intervalIntegrable_const hdiff_int fun t ht ↦
    (abs_le.mp (hE t (hsub ht))).1
  have hhi := intervalIntegral.integral_mono_on ha hdiff_int intervalIntegrable_const fun t ht ↦
    (abs_le.mp (hE t (hsub ht))).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (mul_le_mul_of_nonneg_right hlen hEnn)

private lemma wordDensityRatio_integral_lower {g : TypeSigmaExpandingMap B}
    (θ : LeftShiftSpace B) (n : ℕ) :
    g.minBaseLength * Real.exp (-g.distortionTailConst) ≤
      ∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ),
        g.wordDensityRatio (thetaSuffix θ n) t := by
  let w := thetaSuffix θ n
  have hw_last : w.last = thetaZero θ := thetaSuffix_last θ n
  have hle : g.baseLeft (thetaZero θ) ≤ g.baseRight (thetaZero θ) := (g.lt_base _).le
  have hint : IntervalIntegrable (g.wordDensityRatio w) volume
      (g.baseLeft (thetaZero θ)) (g.baseRight (thetaZero θ)) :=
    (hw_last ▸ g.continuousOn_wordDensityRatio w).intervalIntegrable_of_Icc hle
  have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht ↦ by
    rw [← g.exp_wordLogDerivRatio w (hw_last ▸ ht)]
    exact Real.exp_le_exp.mpr (abs_le.mp (g.abs_wordLogDerivRatio_le θ n ht)).1
  rw [intervalIntegral.integral_const, smul_eq_mul, ← baseLength_def] at h1
  exact (mul_le_mul_of_nonneg_right (g.minBaseLength_le_baseLength _)
    (Real.exp_pos _).le).trans h1

private lemma abs_integral_limitDensity_le {g : TypeSigmaExpandingMap B} (θ : LeftShiftSpace B)
    {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    |∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t| ≤
      g.maxBaseLength * Real.exp g.distortionTailConst := by
  have hsub : Icc (g.baseLeft (thetaZero θ)) x ⊆ g.baseInterval (thetaZero θ) :=
    Icc_subset_Icc le_rfl hx.2
  have hsub2 : Icc x (g.baseRight (thetaZero θ)) ⊆ g.baseInterval (thetaZero θ) :=
    Icc_subset_Icc hx.1 le_rfl
  have hint1 : IntervalIntegrable (g.limitDensity θ) volume (g.baseLeft (thetaZero θ)) x :=
    (g.continuousOn_limitDensity θ).mono hsub |>.intervalIntegrable_of_Icc hx.1
  have hint2 : IntervalIntegrable (g.limitDensity θ) volume x (g.baseRight (thetaZero θ)) :=
    (g.continuousOn_limitDensity θ).mono hsub2 |>.intervalIntegrable_of_Icc hx.2
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hx.1 fun t _ ↦
    (g.limitDensity_pos θ t).le
  have hle : ∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t ≤ g.limitGeomNorm θ := by
    rw [limitGeomNorm_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hx.2 fun t _ ↦
      (g.limitDensity_pos θ t).le]
  rw [abs_of_nonneg hnn]; exact hle.trans (g.limitGeomNorm_bounds θ).2

/-- Uniform exponential $C^0$ convergence of `approxLimitGeom g θ n` to `limitGeom g θ`. -/
theorem abs_approxLimitGeom_sub_limitGeom_le (g : TypeSigmaExpandingMap B) :
    ∃ C > 0, ∀ (θ : LeftShiftSpace B) (n : ℕ) {x : ℝ},
      x ∈ g.baseInterval (thetaZero θ) →
        |g.approxLimitGeom θ n x - g.limitGeom θ x| ≤
          C * (g.contractionRate ^ g.holderExp) ^ n := by
  set D := g.distortionTailConst
  set Nmin := g.minBaseLength * Real.exp (-D)
  set Nmax := g.maxBaseLength * Real.exp D
  set E0 := Real.exp D * D
  set C := g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) * (g.maxBaseLength * E0)) + 1
  have hD : 0 ≤ D := g.distortionTailConst_nonneg
  have hNmin_pos : 0 < Nmin := mul_pos g.minBaseLength_pos (Real.exp_pos _)
  have hNmax_nn : 0 ≤ Nmax := mul_nonneg g.maxBaseLength_pos.le (Real.exp_pos _).le
  have hE0_nn : 0 ≤ E0 := mul_nonneg (Real.exp_pos _).le hD
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) *
        (g.maxBaseLength * E0)) :=
      mul_nonneg g.maxBaseLength_pos.le
        (mul_nonneg (div_nonneg (add_nonneg hNmax_nn (mul_nonneg hNmax_nn zero_le_one))
          (mul_nonneg hNmin_pos.le hNmin_pos.le)) (mul_nonneg g.maxBaseLength_pos.le hE0_nn))
    linarith
  refine ⟨C, hC_pos, fun θ n x hx ↦ ?_⟩
  let w := thetaSuffix θ n
  have hw_last : w.last = thetaZero θ := thetaSuffix_last θ n
  have hle : g.baseLeft (thetaZero θ) ≤ g.baseRight (thetaZero θ) := (g.lt_base _).le
  have hr_nn : 0 ≤ E0 * (g.contractionRate ^ g.holderExp) ^ n :=
    mul_nonneg hE0_nn (pow_nonneg g.contractionRate_rpow_holderExp_pos.le n)
  have herr : ∀ {b : ℝ}, b ∈ g.baseInterval (thetaZero θ) →
      |(∫ t in g.baseLeft (thetaZero θ)..b, g.wordDensityRatio w t) -
          ∫ t in g.baseLeft (thetaZero θ)..b, g.limitDensity θ t| ≤
        g.maxBaseLength * (E0 * (g.contractionRate ^ g.holderExp) ^ n) := fun {b} hb ↦
    abs_integral_sub_le_of_pointwise (hw_last ▸ g.continuousOn_wordDensityRatio w)
      (g.continuousOn_limitDensity θ) hb.1 hb.2
      ((sub_le_sub_right hb.2 _).trans
        (by rw [← baseLength_def]; exact g.baseLength_le_maxBaseLength _))
      (fun t ht ↦ g.abs_wordDensityRatio_sub_limitDensity_le θ n ht) hr_nn
  have herr_R : |(∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ),
        g.wordDensityRatio w t) - g.limitGeomNorm θ| ≤
      1 * (g.maxBaseLength * (E0 * (g.contractionRate ^ g.holderExp) ^ n)) := by
    simpa [limitGeomNorm_def, one_mul] using herr (right_mem_Icc.mpr hle)
  have hquo := abs_div_sub_div_le (wordDensityRatio_integral_lower θ n) (g.limitGeomNorm_bounds θ).1
    hNmin_pos hNmin_pos (g.limitGeomNorm_bounds θ).2 (abs_integral_limitDensity_le θ hx)
    (herr hx) herr_R (mul_nonneg g.maxBaseLength_pos.le hr_nn)
  have hdiff : g.approxLimitGeom θ n x - g.limitGeom θ x =
      g.baseLength (thetaZero θ) *
        ((∫ t in g.baseLeft (thetaZero θ)..x, g.wordDensityRatio w t) /
          (∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.wordDensityRatio w t) -
          (∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t) / g.limitGeomNorm θ) := by
    rw [approxLimitGeom_def, g.approxWordGeom_eq_integral w (hw_last ▸ hx), limitGeom_def]
    simp only [hw_last, limitGeomNorm_def, mul_div_assoc]; ring
  rw [hdiff, abs_mul, abs_of_pos (g.baseLength_pos _)]
  calc
    g.baseLength (thetaZero θ) * _
      ≤ g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) *
          (g.maxBaseLength * (E0 * (g.contractionRate ^ g.holderExp) ^ n))) :=
        mul_le_mul (g.baseLength_le_maxBaseLength _) hquo (abs_nonneg _) g.maxBaseLength_pos.le
    _ ≤ C * (g.contractionRate ^ g.holderExp) ^ n := by
        have hrnn : 0 ≤ (g.contractionRate ^ g.holderExp) ^ n :=
          pow_nonneg g.contractionRate_rpow_holderExp_pos.le n
        have heq : g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) *
            (g.maxBaseLength * (E0 * (g.contractionRate ^ g.holderExp) ^ n))) =
            (C - 1) * (g.contractionRate ^ g.holderExp) ^ n := by dsimp [C]; ring
        rw [heq]; nlinarith

/-- Uniform exponential $C^1$ convergence of derivatives of `approxLimitGeom g θ n` to those of
`limitGeom g θ`. -/
theorem abs_derivWithin_approxLimitGeom_sub_limitGeom_le (g : TypeSigmaExpandingMap B) :
    ∃ C > 0, ∀ (θ : LeftShiftSpace B) (n : ℕ) {x : ℝ},
      x ∈ g.baseInterval (thetaZero θ) →
        |derivWithin (g.approxLimitGeom θ n) (g.baseInterval (thetaZero θ)) x -
            derivWithin (g.limitGeom θ) (g.baseInterval (thetaZero θ)) x| ≤
          C * (g.contractionRate ^ g.holderExp) ^ n := by
  set D := g.distortionTailConst
  set Nmin := g.minBaseLength * Real.exp (-D)
  set Nmax := g.maxBaseLength * Real.exp D
  set E0 := Real.exp D * D
  set C := g.maxBaseLength * ((Nmax + Real.exp D * g.maxBaseLength) / (Nmin * Nmin) * E0) + 1
  have hD : 0 ≤ D := g.distortionTailConst_nonneg
  have hNmin_pos : 0 < Nmin := mul_pos g.minBaseLength_pos (Real.exp_pos _)
  have hNmax_nn : 0 ≤ Nmax := mul_nonneg g.maxBaseLength_pos.le (Real.exp_pos _).le
  have hE0_nn : 0 ≤ E0 := mul_nonneg (Real.exp_pos _).le hD
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ g.maxBaseLength * ((Nmax + Real.exp D * g.maxBaseLength) /
        (Nmin * Nmin) * E0) :=
      mul_nonneg g.maxBaseLength_pos.le
        (mul_nonneg (div_nonneg (add_nonneg hNmax_nn
          (mul_nonneg (Real.exp_pos _).le g.maxBaseLength_pos.le))
          (mul_nonneg hNmin_pos.le hNmin_pos.le)) hE0_nn)
    linarith
  refine ⟨C, hC_pos, fun θ n x hx ↦ ?_⟩
  let w := thetaSuffix θ n
  have hw_last : w.last = thetaZero θ := thetaSuffix_last θ n
  have hle : g.baseLeft (thetaZero θ) ≤ g.baseRight (thetaZero θ) := (g.lt_base _).le
  have hr_nn : 0 ≤ E0 * (g.contractionRate ^ g.holderExp) ^ n :=
    mul_nonneg hE0_nn (pow_nonneg g.contractionRate_rpow_holderExp_pos.le n)
  have herr_R :
      |(∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.wordDensityRatio w t) -
        g.limitGeomNorm θ| ≤
      g.maxBaseLength * (E0 * (g.contractionRate ^ g.holderExp) ^ n) := by
    rw [limitGeomNorm_def]
    exact abs_integral_sub_le_of_pointwise
      (hw_last ▸ g.continuousOn_wordDensityRatio w)
      (g.continuousOn_limitDensity θ) hle le_rfl (g.baseLength_le_maxBaseLength _)
      (fun t ht ↦ g.abs_wordDensityRatio_sub_limitDensity_le θ n ht) hr_nn
  have hrho : |g.limitDensity θ x| ≤ Real.exp D := by
    rw [abs_of_pos (g.limitDensity_pos θ x)]; exact (g.limitDensity_bounds θ hx).2
  have herr_R' :
      |(∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.wordDensityRatio w t) -
        g.limitGeomNorm θ| ≤
      g.maxBaseLength * (E0 * (g.contractionRate ^ g.holderExp) ^ n) := herr_R
  have hquo := abs_div_sub_div_le (wordDensityRatio_integral_lower θ n) (g.limitGeomNorm_bounds θ).1
    hNmin_pos hNmin_pos (g.limitGeomNorm_bounds θ).2 hrho
    (g.abs_wordDensityRatio_sub_limitDensity_le θ n hx) herr_R' hr_nn
  have hd_approx : derivWithin (g.approxLimitGeom θ n) (g.baseInterval (thetaZero θ)) x =
      g.baseLength (thetaZero θ) * g.wordDensityRatio w x /
        ∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.wordDensityRatio w t := by
    have hd1 := (g.hasDerivWithinAt_approxWordGeom w (hw_last ▸ hx)).derivWithin
      (uniqueDiffOn_Icc (g.lt_base _) _ (hw_last ▸ hx))
    rw [hw_last] at hd1; exact hd1
  rw [hd_approx, g.derivWithin_limitGeom θ hx]
  have hdiff : g.baseLength (thetaZero θ) * g.wordDensityRatio w x /
        (∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.wordDensityRatio w t) -
        g.baseLength (thetaZero θ) * g.limitDensity θ x / g.limitGeomNorm θ =
      g.baseLength (thetaZero θ) * (g.wordDensityRatio w x /
        (∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.wordDensityRatio w t) -
        g.limitDensity θ x / g.limitGeomNorm θ) := by ring
  rw [hdiff, abs_mul, abs_of_pos (g.baseLength_pos _)]
  calc
    g.baseLength (thetaZero θ) * _
      ≤ g.maxBaseLength * ((Nmax + Real.exp D * g.maxBaseLength) / (Nmin * Nmin) *
          (E0 * (g.contractionRate ^ g.holderExp) ^ n)) :=
        mul_le_mul (g.baseLength_le_maxBaseLength _) hquo (abs_nonneg _) g.maxBaseLength_pos.le
    _ ≤ C * (g.contractionRate ^ g.holderExp) ^ n := by
        have hrnn : 0 ≤ (g.contractionRate ^ g.holderExp) ^ n :=
          pow_nonneg g.contractionRate_rpow_holderExp_pos.le n
        have heq : g.maxBaseLength * ((Nmax + Real.exp D * g.maxBaseLength) / (Nmin * Nmin) *
            (E0 * (g.contractionRate ^ g.holderExp) ^ n)) =
            (C - 1) * (g.contractionRate ^ g.holderExp) ^ n := by dsimp [C]; ring
        rw [heq]; nlinarith

/-- Continuity of `θ ↦ g.limitGeom θ x` on `{θ | thetaZero θ = a}` uniformly in `x ∈ I(a)`. -/
theorem abs_limitGeom_sub_le_of_thetaAt_eq (g : TypeSigmaExpandingMap B) :
    ∃ C > 0, ∀ {θ₁ θ₂ : LeftShiftSpace B} (n : ℕ),
      (∀ j ≤ n + 1, thetaAt θ₁ j = thetaAt θ₂ j) →
      ∀ {x : ℝ}, x ∈ g.baseInterval (thetaZero θ₁) →
        |g.limitGeom θ₁ x - g.limitGeom θ₂ x| ≤
          C * (g.contractionRate ^ g.holderExp) ^ (n + 1) := by
  set D := g.distortionTailConst
  set Nmin := g.minBaseLength * Real.exp (-D)
  set Nmax := g.maxBaseLength * Real.exp D
  set E2 := 2 * Real.exp D * D
  set C := g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) * (g.maxBaseLength * E2)) + 1
  have hD : 0 ≤ D := g.distortionTailConst_nonneg
  have hNmin_pos : 0 < Nmin := mul_pos g.minBaseLength_pos (Real.exp_pos _)
  have hNmax_nn : 0 ≤ Nmax := mul_nonneg g.maxBaseLength_pos.le (Real.exp_pos _).le
  have hE2_nn : 0 ≤ E2 := mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hD
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) *
        (g.maxBaseLength * E2)) :=
      mul_nonneg g.maxBaseLength_pos.le
        (mul_nonneg (div_nonneg (add_nonneg hNmax_nn (mul_nonneg hNmax_nn zero_le_one))
          (mul_nonneg hNmin_pos.le hNmin_pos.le)) (mul_nonneg g.maxBaseLength_pos.le hE2_nn))
    linarith
  refine ⟨C, hC_pos, fun {θ₁ θ₂} n h x hx ↦ ?_⟩
  have hz : thetaZero θ₁ = thetaZero θ₂ := h 0 (Nat.zero_le _)
  have hle : g.baseLeft (thetaZero θ₁) ≤ g.baseRight (thetaZero θ₁) := (g.lt_base _).le
  have hr_nn : 0 ≤ E2 * (g.contractionRate ^ g.holderExp) ^ (n + 1) :=
    mul_nonneg hE2_nn (pow_nonneg g.contractionRate_rpow_holderExp_pos.le (n + 1))
  have herr : ∀ {b : ℝ}, b ∈ g.baseInterval (thetaZero θ₁) →
      |(∫ t in g.baseLeft (thetaZero θ₁)..b, g.limitDensity θ₁ t) -
          ∫ t in g.baseLeft (thetaZero θ₁)..b, g.limitDensity θ₂ t| ≤
        g.maxBaseLength * (E2 * (g.contractionRate ^ g.holderExp) ^ (n + 1)) := fun {b} hb ↦
    abs_integral_sub_le_of_pointwise (g.continuousOn_limitDensity θ₁)
      (hz ▸ g.continuousOn_limitDensity θ₂) hb.1 hb.2
      ((sub_le_sub_right hb.2 _).trans
        (by rw [← baseLength_def]; exact g.baseLength_le_maxBaseLength _))
      (fun t ht ↦ g.abs_limitDensity_sub_le_of_thetaAt_eq n h ht) hr_nn
  have herr_R :
      |(∫ t in g.baseLeft (thetaZero θ₁)..g.baseRight (thetaZero θ₁), g.limitDensity θ₁ t) -
        g.limitGeomNorm θ₂| ≤
      1 * (g.maxBaseLength * (E2 * (g.contractionRate ^ g.holderExp) ^ (n + 1))) := by
    simpa [limitGeomNorm_def, hz, one_mul] using herr (right_mem_Icc.mpr hle)
  have hquo := abs_div_sub_div_le (g.limitGeomNorm_bounds θ₁).1 (g.limitGeomNorm_bounds θ₂).1
    hNmin_pos hNmin_pos (g.limitGeomNorm_bounds θ₂).2
    (by simpa [hz] using abs_integral_limitDensity_le θ₂ (hz ▸ hx))
    (herr hx) herr_R (mul_nonneg g.maxBaseLength_pos.le hr_nn)
  have hdiff : g.limitGeom θ₁ x - g.limitGeom θ₂ x =
      g.baseLength (thetaZero θ₁) *
        ((∫ t in g.baseLeft (thetaZero θ₁)..x, g.limitDensity θ₁ t) / g.limitGeomNorm θ₁ -
          (∫ t in g.baseLeft (thetaZero θ₁)..x, g.limitDensity θ₂ t) / g.limitGeomNorm θ₂) := by
    rw [limitGeom_def, limitGeom_def, ← hz]; ring
  rw [hdiff, abs_mul, abs_of_pos (g.baseLength_pos _)]
  calc
    g.baseLength (thetaZero θ₁) * _
      ≤ g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) *
          (g.maxBaseLength * (E2 * (g.contractionRate ^ g.holderExp) ^ (n + 1)))) :=
        mul_le_mul (g.baseLength_le_maxBaseLength _) hquo (abs_nonneg _) g.maxBaseLength_pos.le
    _ ≤ C * (g.contractionRate ^ g.holderExp) ^ (n + 1) := by
        have hrnn : 0 ≤ (g.contractionRate ^ g.holderExp) ^ (n + 1) :=
          pow_nonneg g.contractionRate_rpow_holderExp_pos.le (n + 1)
        have heq : g.maxBaseLength * ((Nmax + Nmax * 1) / (Nmin * Nmin) *
            (g.maxBaseLength * (E2 * (g.contractionRate ^ g.holderExp) ^ (n + 1)))) =
            (C - 1) * (g.contractionRate ^ g.holderExp) ^ (n + 1) := by dsimp [C]; ring
        rw [heq]; nlinarith

/-- Continuity of `θ ↦ g.limitGeom θ x` on `{θ : LeftShiftSpace B // thetaZero θ = a}`. -/
theorem continuous_limitGeom_eval (g : TypeSigmaExpandingMap B) {a : A} {x : ℝ}
    (hx : x ∈ g.baseInterval a) :
    Continuous (fun θ : {θ : LeftShiftSpace B // thetaZero θ = a} ↦ g.limitGeom θ.1 x) := by
  let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
  rw [continuous_iff_continuousAt]; intro θ
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨C, hC, hbd⟩ := g.abs_limitGeom_sub_le_of_thetaAt_eq
  have htend : Tendsto (fun n : ℕ ↦ C * (g.contractionRate ^ g.holderExp) ^ (n + 1)) atTop
      (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (g.contractionRate ^ g.holderExp) ^ (n + 1)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one g.contractionRate_rpow_holderExp_pos.le
        g.contractionRate_rpow_holderExp_lt_one).comp (tendsto_add_atTop_nat 1))
    simpa using hpow.const_mul C
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let cyl : Set {τ : LeftShiftSpace B // thetaZero τ = a} :=
    {τ | ∀ j ≤ N + 1, thetaAt τ.1 j = thetaAt θ.1 j}
  have hcyl_open : IsOpen cyl := by
    have heq : cyl = ⋂ j ∈ Finset.range (N + 2),
        (fun τ : {τ : LeftShiftSpace B // thetaZero τ = a} ↦
          τ.1 ⟨-(j : ℤ), by omega⟩) ⁻¹' {thetaAt θ.1 j} := by
      ext τ; simp only [cyl, Set.mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
        mem_preimage, mem_singleton_iff, thetaAt_apply]
    rw [heq]
    refine isOpen_biInter_finset fun j _ ↦ (isOpen_discrete ({thetaAt θ.1 j} : Set A)).preimage
      ((continuous_eval_leftShift ⟨-(j : ℤ), by omega⟩).comp continuous_subtype_val)
  refine Filter.eventually_of_mem (hcyl_open.mem_nhds fun _ _ ↦ rfl) fun τ hτ ↦ ?_
  rw [Real.dist_eq, abs_sub_comm]
  exact (hbd N (fun j hj ↦ (hτ j hj).symm) (θ.2.symm ▸ hx)).trans_lt hN

end TypeSigmaExpandingMap

end Papers.arxiv_1306_5879
