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

public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Basic
public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Salkowski
public import PaperLib.Geometry.DifferentialGeometry.SphericalCurve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries: Frenet Apparatus, Slant Helices, and Wong's Theorem

This module formalizes Section 2 of *On Spherical Slant Helices in Euclidean 3-Space*
(`arXiv:1308.5532`) by Çetin Camcı, Levent Kula, and Mesut Altınok in `EuclideanSpace ℝ (Fin 3)`:

- General-parameter Frenet frame (`curveTangent_general_param`, `curveBinormal_general_param`,
  `principalNormal_eq_cross3_binormal_tangent`), Serret–Frenet equations
  (`serret_frenet_equations`), and general-parameter curvature and torsion formulas
  (`frenetCurvature_general_param`, `frenetTorsion_general_param`,
  `frenetTorsion_general_param_basis`, `frenetTorsion_general_param_inner`).
- Slant helices (`IsSlantHelixOn`, `isSlantHelixOn_Ioo_iff_abs_inner_const`), normal geodesic
  curvature (`normalGeodesicCurvature_formula`), and the Izumiya–Takeuchi characterizations
  (`izumiya_takeuchi_slant_helix`, `izumiya_takeuchi_proper_slant_helix`).
- Salkowski and anti-Salkowski curves (`isSalkowskiCurveOn_iff_slant_helix`,
  `isAntiSalkowskiCurveOn_iff_slant_helix`,
  `isSalkowskiCurveOn_Ioo_iff_normalGeodesicCurvature_const`,
  `isAntiSalkowskiCurveOn_Ioo_iff_normalGeodesicCurvature_const`).
- Wong's characterization of spherical curves (`wong_spherical_tfae`, `wong_spherical_trig_iff`,
  `wong_spherical_trig_integral_iff`, `wong_ode_implies_isSpherical`) together with the
  constant-curvature circular-helix sharpness witness (`exists_wong_sq_not_isSpherical`).

## Main declarations

- `Papers.arxiv_1308_5532.serret_frenet_equations`,
  `Papers.arxiv_1308_5532.frenetCurvature_general_param`,
  `Papers.arxiv_1308_5532.frenetTorsion_general_param`,
  `Papers.arxiv_1308_5532.isSlantHelixOn_Ioo_iff_abs_inner_const`,
  `Papers.arxiv_1308_5532.normalGeodesicCurvature_formula`,
  `Papers.arxiv_1308_5532.izumiya_takeuchi_slant_helix`,
  `Papers.arxiv_1308_5532.izumiya_takeuchi_proper_slant_helix`,
  `Papers.arxiv_1308_5532.isSalkowskiCurveOn_iff_slant_helix`,
  `Papers.arxiv_1308_5532.isAntiSalkowskiCurveOn_iff_slant_helix`,
  `Papers.arxiv_1308_5532.wong_spherical_tfae`,
  `Papers.arxiv_1308_5532.wong_spherical_trig_iff`,
  `Papers.arxiv_1308_5532.wong_spherical_trig_integral_iff`,
  `Papers.arxiv_1308_5532.wong_ode_implies_isSpherical`,
  `Papers.arxiv_1308_5532.exists_wong_sq_not_isSpherical`.

## Source correspondence

Corresponds to Section 2 (equations (2.1), (2.2), Definitions 2.1–2.2, Theorems 2.1–2.2) of
`k__resel_slant.tex` (`arXiv:1308.5532`).

## Formalization notes

- Theorem 2.2 (lines 113–123): in Wong's four-way equivalence, the converse
  $(2) \Rightarrow (1)$ requires non-constant curvature $(\kappa^{-1})' \neq 0$ and $\tau \neq 0$
  (`exists_wong_sq_not_isSpherical` exhibits a circular helix satisfying $(2)$ without being
  spherical), and $(3) \Rightarrow (1)$ yields sphericality of a fixed radius $r$ only once the
  radius is normalized at a point (`wong_ode_implies_isSpherical` yields some $r > 0$).
-/

public section

open Filter MeasureTheory Set Topology InnerProductGeometry
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_1308_5532

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Helpers -/

private lemma mem_uIcc_Ioo {a b t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hs : s ∈ uIcc t₁ t₂) : s ∈ Ioo a b :=
  ⟨lt_of_lt_of_le (lt_min ht₁.1 ht₂.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₁.2 ht₂.2)⟩

private lemma contDiffAt_cross3 {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ cross3 (f s) (g s)) t := by
  have hfi := contDiffAt_euclidean.mp hf
  have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cross3_apply_zero]
    exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simp only [Fin.mk_one, Fin.isValue, cross3_apply_one]
    exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simp only [Fin.reduceFinMk, Fin.isValue, cross3_apply_two]
    exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

/-! ### Section 2: Preliminaries -/

/-- General-parameter expression for the unit tangent vector:
$T_\alpha(s) = \|\alpha'(s)\|^{-1} \alpha'(s)$. -/
theorem curveTangent_general_param (α : ℝ → ℝ³) (s : ℝ) :
    curveTangent α s = ‖deriv α s‖⁻¹ • deriv α s :=
  curveTangent_def α s

/-- General-parameter expression for the binormal vector:
$B_\alpha(s) = \|\alpha'(s) \times \alpha''(s)\|^{-1} (\alpha'(s) \times \alpha''(s))$. -/
theorem curveBinormal_general_param (α : ℝ → ℝ³) (s : ℝ) :
    curveBinormal α s =
      ‖cross3 (deriv α s) (deriv (deriv α) s)‖⁻¹ •
        cross3 (deriv α s) (deriv (deriv α) s) := by
  rw [curveBinormal_eq_crossProduct_deriv, cross3_def]

/-- Whenever $\kappa_\alpha(s) > 0$, the principal normal satisfies $N_\alpha(s) = B_\alpha(s)
\times T_\alpha(s)$. -/
theorem principalNormal_eq_cross3_binormal_tangent {α : ℝ → ℝ³} {s : ℝ}
    (hκ : 0 < frenetCurvature α s) :
    principalNormal α s = cross3 (curveBinormal α s) (curveTangent α s) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  exact (isRightHandedFrame3_frenetFrame hreg hacc).cross3_b_t.symm

/-- **Serret–Frenet equations** (Equation (2.1), `k__resel_slant.tex:87-92`) for a $C^3$ space
curve $\alpha$ with $\kappa_\alpha(s) > 0$ and speed $\nu = \|\alpha'(s)\|$:
$T' = \nu \kappa N$, $N' = \nu (-\kappa T + \tau B)$, and $B' = -\nu \tau N$. -/
theorem serret_frenet_equations {α : ℝ → ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ 3 α s) (hκ : 0 < frenetCurvature α s) :
    deriv (curveTangent α) s =
        (‖deriv α s‖ * frenetCurvature α s) • principalNormal α s ∧
      deriv (principalNormal α) s =
        ‖deriv α s‖ • ((-frenetCurvature α s) • curveTangent α s +
          frenetTorsion α s • curveBinormal α s) ∧
      deriv (curveBinormal α) s =
        -(‖deriv α s‖ * frenetTorsion α s) • principalNormal α s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  obtain ⟨hT, hN, hB⟩ := InnerProductGeometry.frenet_serret_equations hα hreg hacc
  refine ⟨hT, ?_, hB⟩
  rw [hN]
  module

/-- **General-parameter Frenet curvature formula**:
$\kappa_\alpha(s) = \|\alpha'(s) \times \alpha''(s)\| / \|\alpha'(s)\|^3$. -/
theorem frenetCurvature_general_param (α : ℝ → ℝ³) (s : ℝ) :
    frenetCurvature α s =
      ‖cross3 (deriv α s) (deriv (deriv α) s)‖ / ‖deriv α s‖ ^ 3 := by
  rw [frenetCurvature_eq_norm_crossProduct_div, cross3_def]

/-- The matrix determinant of three vectors in $\mathbb{R}^3$ equals their scalar triple
product. -/
theorem matrix_det_vec3_eq_tripleProduct3 (u v w : ℝ³) :
    Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w] =
      tripleProduct3 u v w := by
  rw [tripleProduct3_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    ofLp_cross3, triple_product_eq_det]

/-- The basis determinant of three vectors in $\mathbb{R}^3$ equals their scalar triple
product. -/
theorem basis_det_vec3_eq_tripleProduct3 (u v w : ℝ³) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] = tripleProduct3 u v w := by
  have : Fact (Module.finrank ℝ ℝ³ = 3) := ⟨finrank_euclideanSpace_fin⟩
  rw [← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
    ← tripleProduct3_eq_volumeForm]

/-- **General-parameter Frenet torsion formula** (determinant form): for a $C^3$ curve with
$\kappa_\alpha(s) > 0$,
$\tau_\alpha(s) = \det(\alpha'(s), \alpha''(s), \alpha'''(s)) /
\|\alpha'(s) \times \alpha''(s)\|^2$. -/
theorem frenetTorsion_general_param {α : ℝ → ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ 3 α s) (hκ : 0 < frenetCurvature α s) :
    frenetTorsion α s =
      Matrix.det ![WithLp.ofLp (deriv α s), WithLp.ofLp (deriv (deriv α) s),
          WithLp.ofLp (deriv (deriv (deriv α)) s)] /
        ‖cross3 (deriv α s) (deriv (deriv α) s)‖ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetTorsion_eq_inner_crossProduct_div hα hreg hacc, matrix_det_vec3_eq_tripleProduct3,
    tripleProduct3_eq_inner_cross3_left, cross3_def]

/-- **General-parameter Frenet torsion formula** (basis determinant form): for a $C^3$ curve with
$\kappa_\alpha(s) > 0$,
$\tau_\alpha(s) = \det(\alpha'(s), \alpha''(s), \alpha'''(s)) /
\|\alpha'(s) \times \alpha''(s)\|^2$. -/
theorem frenetTorsion_general_param_basis {α : ℝ → ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ 3 α s) (hκ : 0 < frenetCurvature α s) :
    frenetTorsion α s =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          ![deriv α s, deriv (deriv α) s, deriv (deriv (deriv α)) s] /
        ‖cross3 (deriv α s) (deriv (deriv α) s)‖ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetTorsion_eq_inner_crossProduct_div hα hreg hacc, basis_det_vec3_eq_tripleProduct3,
    tripleProduct3_eq_inner_cross3_left, cross3_def]

/-- **General-parameter Frenet torsion formula** (inner-product form): for a $C^3$ curve with
$\kappa_\alpha(s) > 0$,
$\tau_\alpha(s) = \langle \alpha'(s) \times \alpha''(s), \alpha'''(s) \rangle /
\|\alpha'(s) \times \alpha''(s)\|^2$. -/
theorem frenetTorsion_general_param_inner {α : ℝ → ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ 3 α s) (hκ : 0 < frenetCurvature α s) :
    frenetTorsion α s =
      ⟪cross3 (deriv α s) (deriv (deriv α) s), deriv (deriv (deriv α)) s⟫ /
        ‖cross3 (deriv α s) (deriv (deriv α) s)‖ ^ 2 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  rw [frenetTorsion_eq_inner_crossProduct_div hα hreg hacc, cross3_def]

/-- **Definition 2.1** (`k__resel_slant.tex:97-99`): characterization of `IsSlantHelixOn` via
constant angle of the principal normal line on a nonempty open interval:
$|\langle N_\alpha(s), u \rangle|$ is constant on $(a, b)$ iff
$\langle N_\alpha(s), u \rangle$ is constant on $(a, b)$. -/
theorem isSlantHelixOn_Ioo_iff_abs_inner_const {α : ℝ → ℝ³} {a b : ℝ} (hab : a < b)
    (hα : ContDiffOn ℝ 2 α (Ioo a b)) (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    IsSlantHelixOn α (Ioo a b) ↔
      ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ c : ℝ, ∀ s ∈ Ioo a b, |⟪principalNormal α s, u⟫| = c := by
  rw [isSlantHelixOn_iff]
  refine ⟨fun ⟨_, u, hu, c, hc⟩ ↦ ⟨u, hu, |c|, fun s hs ↦ by rw [hc s hs]⟩, ?_⟩
  rintro ⟨u, hu, c, hc⟩
  refine ⟨hκ, u, hu, ?_⟩
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨0, fun s hs ↦ abs_eq_zero.mp (hc s hs)⟩
  · have hN_cont : ContinuousOn (fun s ↦ ⟪principalNormal α s, u⟫) (Ioo a b) := by
      refine ContinuousOn.inner ?_ continuousOn_const
      intro s hs
      have hγs := hα.contDiffAt (isOpen_Ioo.mem_nhds hs)
      obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      have hd1_cont : ContinuousAt (deriv α) s :=
        (hγs.derivWithin (m := 1) (by norm_num)).continuousAt
      have hd2_cont : ContinuousAt (deriv (deriv α)) s :=
        ((hγs.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
          (by norm_num)).continuousAt
      have hacc_cont : ContinuousAt (curveNormalAccel α) s := by
        rw [show curveNormalAccel α = fun t ↦ deriv (deriv α) t -
            (‖deriv α t‖ ^ 2)⁻¹ • ⟪deriv (deriv α) t, deriv α t⟫ • deriv α t from
          funext (curveNormalAccel_def α)]
        exact hd2_cont.sub ((((hd1_cont.norm.pow 2).inv₀
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg))).smul
            ((hd2_cont.inner (𝕜 := ℝ) hd1_cont).smul hd1_cont)))
      have hN_at : ContinuousAt (principalNormal α) s := by
        rw [show principalNormal α = fun t ↦ ‖curveNormalAccel α t‖⁻¹ • curveNormalAccel α t from
          funext (principalNormal_def α)]
        exact (hacc_cont.norm.inv₀ (norm_ne_zero_iff.mpr hacc)).smul hacc_cont
      exact hN_at.continuousWithinAt
    refine ⟨⟪principalNormal α t₀, u⟫, fun s hs ↦ ?_⟩
    by_contra hne
    have hc_nonneg : 0 ≤ c := by
      rw [← hc t₀ ht₀]
      exact abs_nonneg _
    have hcs : ⟪principalNormal α s, u⟫ = -⟪principalNormal α t₀, u⟫ := by
      rcases abs_eq hc_nonneg |>.mp (hc s hs) with h1 | h1 <;>
        rcases abs_eq hc_nonneg |>.mp (hc t₀ ht₀) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · linarith
      · linarith
      · exact absurd (h1.trans h2.symm) hne
    have hne0 : ⟪principalNormal α t₀, u⟫ ≠ 0 := fun h0 ↦ by
      have ht := hc t₀ ht₀
      rw [h0, abs_zero] at ht
      exact hc0 ht.symm
    have h0_mem : (0 : ℝ) ∈ uIcc ⟪principalNormal α s, u⟫ ⟪principalNormal α t₀, u⟫ := by
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact ⟨min_le_iff.mpr (Or.inr hlt.le), le_max_iff.mpr (Or.inl (by rw [hcs]; linarith))⟩
      · exact ⟨min_le_iff.mpr (Or.inl (by rw [hcs]; linarith)), le_max_iff.mpr (Or.inr hgt.le)⟩
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc
      (hN_cont.mono fun _ h ↦ mem_uIcc_Ioo hs ht₀ h) h0_mem
    have hw_zero : ⟪principalNormal α w, u⟫ = 0 := hw0
    have hcw := hc w (mem_uIcc_Ioo hs ht₀ hw)
    rw [hw_zero, abs_zero] at hcw
    exact hc0 hcw.symm

/-- Explicit real-power formula for the geodesic curvature of the principal normal indicatrix
(Theorem 2.1, Equation (2.2), `k__resel_slant.tex:102-105`):
$\sigma_\alpha(s) = \frac{\kappa^2}{\nu (\kappa^2 + \tau^2)^{3/2}}
\left(\frac{\tau}{\kappa}\right)'(s)$. -/
theorem normalGeodesicCurvature_formula (α : ℝ → ℝ³) (s : ℝ) :
    normalGeodesicCurvature α s =
      (frenetCurvature α s ^ 2 /
          (‖deriv α s‖ * (frenetCurvature α s ^ 2 + frenetTorsion α s ^ 2) ^ ((3 : ℝ) / 2))) *
        deriv (fun t ↦ frenetTorsion α t / frenetCurvature α t) s :=
  normalGeodesicCurvature_eq_rpow α s

/-- **Theorem 2.1** (Izumiya–Takeuchi characterization of slant helices, Equation (2.2),
`k__resel_slant.tex:100-107`): a $C^4$ curve $\alpha$ on $(a, b)$ with $\kappa_\alpha > 0$ is a
slant helix on $(a, b)$ iff its normal geodesic curvature $\sigma_\alpha$ is constant on
$(a, b)$. -/
theorem izumiya_takeuchi_slant_helix {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    IsSlantHelixOn α (Ioo a b) ↔
      ∃ σ₀ : ℝ, ∀ s ∈ Ioo a b, normalGeodesicCurvature α s = σ₀ :=
  isSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const hab hα hκ

/-- **Izumiya–Takeuchi characterization of proper slant helices** (Theorem 2.1 refinement,
`k__resel_slant.tex:100-107`): a $C^4$ curve $\alpha$ on $(a, b)$ with $\kappa_\alpha > 0$ is a
proper slant helix iff $\sigma_\alpha$ is a nonzero constant on $(a, b)$. -/
theorem izumiya_takeuchi_proper_slant_helix {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    IsProperSlantHelixOn α (Ioo a b) ↔
      ∃ σ₀ : ℝ, σ₀ ≠ 0 ∧ ∀ s ∈ Ioo a b, normalGeodesicCurvature α s = σ₀ :=
  isProperSlantHelixOn_Ioo_iff_normalGeodesicCurvature_const_ne_zero hab hα hκ

/-- **Definition 2.2** (`k__resel_slant.tex:109-111`): Salkowski curve characterization
(a slant helix with $\kappa \equiv 1$). -/
theorem isSalkowskiCurveOn_iff_slant_helix {α : ℝ → ℝ³} {s : Set ℝ} :
    IsSalkowskiCurveOn α s ↔ IsSlantHelixOn α s ∧ ∀ t ∈ s, frenetCurvature α t = 1 :=
  isSalkowskiCurveOn_iff

/-- **Definition 2.2** (`k__resel_slant.tex:109-111`): anti-Salkowski curve characterization
(a slant helix with $\tau \equiv 1$). -/
theorem isAntiSalkowskiCurveOn_iff_slant_helix {α : ℝ → ℝ³} {s : Set ℝ} :
    IsAntiSalkowskiCurveOn α s ↔ IsSlantHelixOn α s ∧ ∀ t ∈ s, frenetTorsion α t = 1 :=
  isAntiSalkowskiCurveOn_iff

/-- Geodesic-curvature characterization of $C^4$ Salkowski curves on $(a, b)$. -/
theorem isSalkowskiCurveOn_Ioo_iff_normalGeodesicCurvature_const {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, frenetCurvature α s = 1) :
    IsSalkowskiCurveOn α (Ioo a b) ↔
      ∃ σ₀ : ℝ, ∀ s ∈ Ioo a b, normalGeodesicCurvature α s = σ₀ := by
  rw [isSalkowskiCurveOn_iff, and_iff_left hκ]
  exact izumiya_takeuchi_slant_helix hab hα fun s hs ↦ by rw [hκ s hs]; exact one_pos

/-- Geodesic-curvature characterization of $C^4$ anti-Salkowski curves on $(a, b)$. -/
theorem isAntiSalkowskiCurveOn_Ioo_iff_normalGeodesicCurvature_const {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (hτ : ∀ s ∈ Ioo a b, frenetTorsion α s = 1) :
    IsAntiSalkowskiCurveOn α (Ioo a b) ↔
      ∃ σ₀ : ℝ, ∀ s ∈ Ioo a b, normalGeodesicCurvature α s = σ₀ := by
  rw [isAntiSalkowskiCurveOn_iff, and_iff_left hτ]
  exact izumiya_takeuchi_slant_helix hab hα hκ

/-- **Theorem 2.2** (Wong's four-way characterization of spherical curves,
`k__resel_slant.tex:113-123`) under $\kappa > 0$, $\tau \neq 0$, and $(\kappa^{-1})' \neq 0$,
with point radius normalization in clause (3). -/
theorem wong_spherical_tfae {α : ℝ → ℝ³} {θ : ℝ → ℝ} {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (hτ : ∀ s ∈ Ioo a b, frenetTorsion α s ≠ 0)
    (hκ' : ∀ s ∈ Ioo a b, deriv (fun u ↦ (frenetCurvature α u)⁻¹) s ≠ 0)
    (hθ : ∀ s ∈ Ioo a b, HasDerivAt θ (‖deriv α s‖ * frenetTorsion α s) s) :
    List.TFAE
      [ IsSphericalCurveOn α r (Ioo a b),
        ∀ s ∈ Ioo a b, (frenetCurvature α s)⁻¹ ^ 2 +
          ((‖deriv α s‖ * frenetTorsion α s)⁻¹ *
            deriv (fun u ↦ (frenetCurvature α u)⁻¹) s) ^ 2 = r ^ 2,
        (∀ s ∈ Ioo a b,
          ‖deriv α s‖⁻¹ *
              deriv (fun u ↦ (‖deriv α u‖ * frenetTorsion α u)⁻¹ *
                deriv (fun v ↦ (frenetCurvature α v)⁻¹) u) s +
            frenetTorsion α s / frenetCurvature α s = 0) ∧
          ∃ t₀ ∈ Ioo a b, (frenetCurvature α t₀)⁻¹ ^ 2 +
            ((‖deriv α t₀‖ * frenetTorsion α t₀)⁻¹ *
              deriv (fun u ↦ (frenetCurvature α u)⁻¹) t₀) ^ 2 = r ^ 2,
        ∃ A B : ℝ, √(A ^ 2 + B ^ 2) = r ∧
          ∀ s ∈ Ioo a b,
            (frenetCurvature α s)⁻¹ = A * Real.cos (θ s) + B * Real.sin (θ s) ] :=
  wong_spherical_tfae_of_nonzero_deriv_inv_curvature hab hr hα hκ hτ hκ' hθ

/-- **Theorem 2.2, (1) $\Leftrightarrow$ (4)** (`k__resel_slant.tex:113-123`): Wong's trigonometric
characterization of spherical curves (without assuming $\tau \neq 0$ or
$(\kappa^{-1})' \neq 0$). -/
theorem wong_spherical_trig_iff {α : ℝ → ℝ³} {θ : ℝ → ℝ} {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (hθ : ∀ s ∈ Ioo a b, HasDerivAt θ (‖deriv α s‖ * frenetTorsion α s) s) :
    IsSphericalCurveOn α r (Ioo a b) ↔
      ∃ A B : ℝ, √(A ^ 2 + B ^ 2) = r ∧
        ∀ s ∈ Ioo a b,
          (frenetCurvature α s)⁻¹ = A * Real.cos (θ s) + B * Real.sin (θ s) :=
  isSphericalCurveOn_Ioo_iff_wong_trig hab hr hα hκ hθ

/-- Integral-antiderivative form of Wong's trigonometric characterization using
$\theta(s) = \int_{t_0}^{s} \nu(t) \tau(t)\,dt$. -/
theorem wong_spherical_trig_integral_iff {α : ℝ → ℝ³} {a b r t₀ : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ Ioo a b) (hr : 0 < r) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    IsSphericalCurveOn α r (Ioo a b) ↔
      ∃ A B : ℝ, √(A ^ 2 + B ^ 2) = r ∧
        ∀ s ∈ Ioo a b,
          (frenetCurvature α s)⁻¹ =
            A * Real.cos (∫ t in t₀..s, ‖deriv α t‖ * frenetTorsion α t) +
              B * Real.sin (∫ t in t₀..s, ‖deriv α t‖ * frenetTorsion α t) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let g : ℝ → ℝ := fun t ↦ ‖deriv α t‖ * frenetTorsion α t
  have hg_cont : ContinuousOn g (Ioo a b) := by
    intro s hs
    have hαs := hα.contDiffAt (hopen.mem_nhds hs)
    obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hd1 := hαs.derivWithin (m := 2) (by norm_num)
    have hd2 := hd1.derivWithin (m := 1) (by norm_num)
    have hd3 := hd2.derivWithin (m := 0) (by norm_num)
    have hW := contDiffAt_cross3 (hd1.of_le (by norm_num)) hd2
    have hW0 : cross3 (deriv α s) (deriv (deriv α) s) ≠ 0 := by
      rw [cross3_def]
      exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
    have hτ_at : ContinuousAt (frenetTorsion α) s := by
      have hdiv : ContinuousAt (fun t ↦
          ⟪cross3 (deriv α t) (deriv (deriv α) t), deriv (deriv (deriv α)) t⟫ /
            ‖cross3 (deriv α t) (deriv (deriv α) t)‖ ^ 2) s :=
        (hW.continuousAt.inner hd3.continuousAt).div (hW.continuousAt.norm.pow 2)
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hW0))
      refine hdiv.congr ?_
      filter_upwards [hαs.eventually (by simp), hd1.continuousAt.eventually_ne hreg,
        hW.continuousAt.eventually_ne hW0] with t ht3 ht_reg ht_W
      have ht_acc : curveNormalAccel α t ≠ 0 := by
        rw [curveNormalAccel_ne_zero_iff_crossProduct_ne_zero ht_reg]
        simpa [cross3_def] using ht_W
      rw [frenetTorsion_eq_inner_crossProduct_div ht3 ht_reg ht_acc, cross3_def]
    exact (hd1.continuousAt.norm.mul hτ_at).continuousWithinAt
  have hθ : ∀ s ∈ Ioo a b, HasDerivAt (fun u ↦ ∫ t in t₀..u, g t) (g s) s := fun s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono fun _ h ↦ mem_uIcc_Ioo ht₀ hs h).intervalIntegrable (μ := volume))
      (hg_cont.stronglyMeasurableAtFilter hopen s hs)
      (hg_cont.continuousAt (hopen.mem_nhds hs))
  exact wong_spherical_trig_iff hab hr hα hκ hθ

/-- Wong's ODE alone implies that $\alpha$ lies on a sphere of some positive radius $r > 0$. -/
theorem wong_ode_implies_isSpherical {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (hτ : ∀ s ∈ Ioo a b, frenetTorsion α s ≠ 0)
    (hode : ∀ s ∈ Ioo a b,
      ‖deriv α s‖⁻¹ *
          deriv (fun u ↦ (‖deriv α u‖ * frenetTorsion α u)⁻¹ *
            deriv (fun v ↦ (frenetCurvature α v)⁻¹) u) s +
        frenetTorsion α s / frenetCurvature α s = 0) :
    ∃ r > 0, IsSphericalCurveOn α r (Ioo a b) :=
  isSphericalCurveOn_Ioo_of_wong_ode hab hα hκ hτ hode

/-- Sharpness witness for Wong's radius-squared identity: for any $r > 0$ and $a < b$, the
unit-speed circular helix `unitSpeedHelix r⁻¹ 1` has constant curvature $r^{-1} > 0$ and torsion
$1 \neq 0$, satisfies Wong's radius-squared identity identically, yet is not spherical. -/
theorem exists_wong_sq_not_isSpherical {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    ∃ α : ℝ → ℝ³, ContDiff ℝ 3 α ∧
      (∀ s : ℝ, 0 < frenetCurvature α s) ∧
      (∀ s : ℝ, frenetTorsion α s ≠ 0) ∧
      (∀ s : ℝ, (frenetCurvature α s)⁻¹ ^ 2 +
        ((‖deriv α s‖ * frenetTorsion α s)⁻¹ *
          deriv (fun u ↦ (frenetCurvature α u)⁻¹) s) ^ 2 = r ^ 2) ∧
      ¬ IsSphericalCurveOn α r (Ioo a b) :=
  ⟨unitSpeedHelix r⁻¹ 1, contDiff_unitSpeedHelix r⁻¹ 1,
    fun s ↦ by rw [frenetCurvature_unitSpeedHelix (inv_pos.mpr hr)]; exact inv_pos.mpr hr,
    fun s ↦ by rw [frenetTorsion_unitSpeedHelix (inv_pos.mpr hr)]; norm_num,
    fun s ↦ wong_sq_unitSpeedHelix hr s,
    not_isSphericalCurveOn_unitSpeedHelix hr hab⟩

end Papers.arxiv_1308_5532
