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
public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Projection
public import PaperLib.Geometry.DifferentialGeometry.SlantHelix.Salkowski

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Order.IntermediateValue

/-!
# Slant Helices and Their Orthogonal Projections

This module formalizes Section 3 of *On Spherical Slant Helices in Euclidean 3-Space*
(`arXiv:1308.5532`) by Çetin Camcı, Levent Kula, and Mesut Altınok in `EuclideanSpace ℝ (Fin 3)`:

- **Menninger's characterization of proper slant helices**: three-way equivalence
  (`menninger_proper_slant_helix_tfae`), signed-axis constancy
  (`menningerVector_hasDerivAt_zero_of_neg`, `menningerVector_neg_hasDerivAt_zero_of_pos`,
  `menningerVector_const_on_Ioo_of_angle`), and sharpness showing why Menninger's theorem
  applies precisely to proper slant helices (`inner_principalNormal_menningerVector`,
  `not_menninger_rep_of_frenetTorsion_eq_zero`, `not_menninger_rep_unitCircle3`).
- **Orthogonal projection onto the plane normal to the slant axis**: coordinate projections and
  unit-norm verification (`projAxis_inner_sq_sum`, `projAxisAngle_inner_sq_eq_one`), intermediate
  derivative, speed, and cross-product formulas (`curveProjOrth_deriv`, `curveProjOrth_speed`,
  `curveProjOrth_deriv2`, `curveProjOrth_cross_frame`, `curveProjOrth_cross`), vanishing torsion
  and planar curvature (`curveProjOrth_torsion_eq_zero`, `curveProjOrth_signedCurvature`,
  `curveProjOrth_frenetCurvature`), smooth angle extraction from `IsSlantHelixOn` /
  `IsProperSlantHelixOn` (`sq_inner_principalNormal_lt_one`,
  `exists_projAxisAngle_of_isSlantHelixOn`, `exists_projAxisAngle_of_isProperSlantHelixOn`), and
  the full projection theorem (`slant_helix_projection`, specialized to proper slant helices in
  `proper_slant_helix_projection`).

## Main declarations

- `Papers.arxiv_1308_5532.menninger_proper_slant_helix_tfae`,
  `Papers.arxiv_1308_5532.menningerVector_const_on_Ioo_of_angle`,
  `Papers.arxiv_1308_5532.not_menninger_rep_unitCircle3`.
- `Papers.arxiv_1308_5532.curveProjOrth_deriv`,
  `Papers.arxiv_1308_5532.curveProjOrth_speed`,
  `Papers.arxiv_1308_5532.curveProjOrth_deriv2`,
  `Papers.arxiv_1308_5532.curveProjOrth_cross`,
  `Papers.arxiv_1308_5532.curveProjOrth_torsion_eq_zero`,
  `Papers.arxiv_1308_5532.curveProjOrth_signedCurvature`,
  `Papers.arxiv_1308_5532.curveProjOrth_frenetCurvature`,
  `Papers.arxiv_1308_5532.sq_inner_principalNormal_lt_one`,
  `Papers.arxiv_1308_5532.exists_projAxisAngle_c2_of_inner_principalNormal_eq`,
  `Papers.arxiv_1308_5532.exists_projAxisAngle_of_isSlantHelixOn`,
  `Papers.arxiv_1308_5532.exists_projAxisAngle_of_isProperSlantHelixOn`,
  `Papers.arxiv_1308_5532.slant_helix_projection`,
  `Papers.arxiv_1308_5532.proper_slant_helix_projection`.

## Source correspondence

Corresponds to Section 3 (Theorems 3.1 and 3.2, equations (3.1)–(3.6)) of
`k__resel_slant.tex` (`arXiv:1308.5532`).

## Formalization notes

- Theorem 3.1 (lines 132–144): equivalence with the Menninger representations requires a *proper*
  slant helix ($\langle N, u \rangle \neq 0$), as `unitCircle3` is an improper slant helix
  admitting no constant Menninger vector (`not_menninger_rep_unitCircle3`); in (2) $\Rightarrow$
  (3), the constant Menninger vector carries $+a_0$ when $\theta'/(a_0\nu) < 0$ and $-a_0$ when
  $\theta'/(a_0\nu) > 0$.
- Theorem 3.2 (equation (3.2), line 155): the formula with $\sin\theta$ gives the signed
  planar curvature relative to $u$ (`curveProjOrth_signedCurvature`), while the nonnegative Frenet
  curvature carries $|\sin\theta|$ (`curveProjOrth_frenetCurvature`).
-/

public section

open Filter MeasureTheory Set Topology InnerProductGeometry
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_1308_5532

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Helpers -/

private lemma eq_of_hasDerivAt_zero_Ioo_proj {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]
  ext
  simp [(hf s hs).deriv]

private lemma mem_uIcc_Ioo_proj {a b t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hs : s ∈ uIcc t₁ t₂) : s ∈ Ioo a b :=
  ⟨lt_of_lt_of_le (lt_min ht₁.1 ht₂.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₁.2 ht₂.2)⟩

private lemma rpow_three_halves_eq_mul_sqrt_proj {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * √x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hxpos, Real.rpow_one,
      Real.sqrt_eq_rpow, one_div]

private lemma contDiffAt_cross3_proj {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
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

private lemma contDiffAt_curveTangent_of_reg {m : ℕ} {α : ℝ → ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) α s) (hreg : deriv α s ≠ 0) :
    ContDiffAt ℝ m (curveTangent α) s := by
  have hd1 : ContDiffAt ℝ m (deriv α) s := hα.derivWithin (m := m) (by norm_cast)
  rw [show curveTangent α = fun t ↦ ‖deriv α t‖⁻¹ • deriv α t from
    funext (curveTangent_def α)]
  exact ((hd1.norm ℝ hreg).inv (norm_ne_zero_iff.mpr hreg)).smul hd1

private lemma contDiffAt_curveBinormal_of_pos {m : ℕ} {α : ℝ → ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) α s) (hκ : 0 < frenetCurvature α s) :
    ContDiffAt ℝ m (curveBinormal α) s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (deriv α) s :=
    hα.derivWithin (m := (m + 1 : ℕ)) (by norm_cast)
  have hd2 : ContDiffAt ℝ m (deriv (deriv α)) s := hd1.derivWithin (m := m) (by norm_cast)
  have hW : ContDiffAt ℝ m (fun t ↦ cross3 (deriv α t) (deriv (deriv α) t)) s :=
    contDiffAt_cross3_proj (hd1.of_le (by exact_mod_cast Nat.le_succ m)) hd2
  have hW0 : cross3 (deriv α s) (deriv (deriv α) s) ≠ 0 := by
    rw [cross3_def]
    exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  rw [show curveBinormal α = fun t ↦ ‖cross3 (deriv α t) (deriv (deriv α) t)‖⁻¹ •
      cross3 (deriv α t) (deriv (deriv α) t) from funext fun t ↦ by
    rw [curveBinormal_eq_crossProduct_deriv, cross3_def]]
  exact ((hW.norm ℝ hW0).inv (norm_ne_zero_iff.mpr hW0)).smul hW

private lemma angle_lift_Ioo {k : ℕ} {a b : ℝ} (hab : a < b) {x y : ℝ → ℝ}
    (hx : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) x (Ioo a b))
    (hy : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) y (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, x t ^ 2 + y t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) θ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt θ (x t * deriv y t - y t * deriv x t) t) ∧
      ∀ t ∈ Ioo a b, x t = Real.cos (θ t) ∧ y t = Real.sin (θ t) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hx0_bd : -1 ≤ x t₀ ∧ x t₀ ≤ 1 := abs_le.mp <| by
    have hsq : x t₀ ^ 2 ≤ 1 := by nlinarith [hunit t₀ ht₀, sq_nonneg (y t₀)]
    nlinarith [sq_abs (x t₀), abs_nonneg (x t₀)]
  let θ₀ : ℝ := if 0 ≤ y t₀ then Real.arccos (x t₀) else -Real.arccos (x t₀)
  have hcos₀ : Real.cos θ₀ = x t₀ := by
    dsimp [θ₀]; split_ifs
    · exact Real.cos_arccos hx0_bd.1 hx0_bd.2
    · rw [Real.cos_neg, Real.cos_arccos hx0_bd.1 hx0_bd.2]
  have hsin₀ : Real.sin θ₀ = y t₀ := by
    have hsq : 1 - x t₀ ^ 2 = y t₀ ^ 2 := by linarith [hunit t₀ ht₀]
    dsimp [θ₀]; split_ifs with hy0
    · rw [Real.sin_arccos, hsq, Real.sqrt_sq hy0]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs,
        abs_of_neg (lt_of_not_ge hy0), neg_neg]
  let θ' : ℝ → ℝ := fun s ↦ x s * deriv y s - y s * deriv x s
  have hdx_ck : ContDiffOn ℝ k (deriv x) (Ioo a b) :=
    hx.deriv_of_isOpen hopen (by norm_cast)
  have hdy_ck : ContDiffOn ℝ k (deriv y) (Ioo a b) :=
    hy.deriv_of_isOpen hopen (by norm_cast)
  have hθ'_ck : ContDiffOn ℝ k θ' (Ioo a b) :=
    ((hx.of_le (by exact_mod_cast Nat.le_succ k)).mul hdy_ck).sub
      ((hy.of_le (by exact_mod_cast Nat.le_succ k)).mul hdx_ck)
  have hθ'_cont : ContinuousOn θ' (Ioo a b) := hθ'_ck.continuousOn
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, θ' s
  have hθ_deriv : ∀ t ∈ Ioo a b, HasDerivAt θ (θ' t) t := fun t ht ↦ by
    have hint :=
      (hθ'_cont.mono (fun _ hs ↦ mem_uIcc_Ioo_proj ht₀ ht hs)).intervalIntegrable (μ := volume)
    have hcont := hθ'_cont.continuousAt (hopen.mem_nhds ht)
    exact ((hasDerivAt_const t θ₀).add (intervalIntegral.integral_hasDerivAt_right hint
      (hθ'_cont.stronglyMeasurableAtFilter hopen t ht) hcont)).congr_deriv (by ring)
  have hθ_ck1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) θ (Ioo a b) := by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen hopen]
    refine ⟨fun t ht ↦ (hθ_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hθ'_ck.congr fun t ht ↦ (hθ_deriv t ht).deriv
  refine ⟨θ, hθ_ck1, hθ_deriv, fun t ht ↦ ?_⟩
  let p : ℝ → ℝ := fun s ↦ x s * Real.cos (θ s) + y s * Real.sin (θ s)
  let q : ℝ → ℝ := fun s ↦ y s * Real.cos (θ s) - x s * Real.sin (θ s)
  have hpq : ∀ s ∈ Ioo a b, HasDerivAt p 0 s ∧ HasDerivAt q 0 s := fun s hs ↦ by
    have hxs := ((hx.contDiffAt (hopen.mem_nhds hs)).differentiableAt
      (by norm_cast)).hasDerivAt
    have hys := ((hy.contDiffAt (hopen.mem_nhds hs)).differentiableAt
      (by norm_cast)).hasDerivAt
    have hθs := hθ_deriv s hs
    have horth : x s * deriv x s + y s * deriv y s = 0 := by
      have h1 := ((hxs.pow 2).add (hys.pow 2)).unique
        ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hs) hunit))
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1
      linarith
    have hxy := hunit s hs
    refine ⟨((hxs.mul hθs.cos).add (hys.mul hθs.sin)).congr_deriv ?_,
      ((hys.mul hθs.cos).sub (hxs.mul hθs.sin)).congr_deriv ?_⟩
    · dsimp [θ']
      linear_combination Real.cos (θ s) * (x s * horth - deriv x s * hxy) +
        Real.sin (θ s) * (y s * horth - deriv y s * hxy)
    · dsimp [θ']
      linear_combination Real.cos (θ s) * (y s * horth - deriv y s * hxy) -
        Real.sin (θ s) * (x s * horth - deriv x s * hxy)
  have hp1 : p t = 1 := by
    rw [eq_of_hasDerivAt_zero_Ioo_proj (fun s hs ↦ (hpq s hs).1) ht ht₀]
    simp only [p, show θ t₀ = θ₀ by simp [θ], hcos₀, hsin₀]
    linear_combination hunit t₀ ht₀
  have hq0 : q t = 0 := by
    rw [eq_of_hasDerivAt_zero_Ioo_proj (fun s hs ↦ (hpq s hs).2) ht ht₀]
    simp only [q, show θ t₀ = θ₀ by simp [θ], hcos₀, hsin₀]
    ring
  dsimp [p, q] at hp1 hq0
  have htrig := Real.sin_sq_add_cos_sq (θ t)
  exact ⟨by linear_combination -x t * htrig + Real.cos (θ t) * hp1 - Real.sin (θ t) * hq0,
    by linear_combination -y t * htrig + Real.sin (θ t) * hp1 + Real.cos (θ t) * hq0⟩

/-! ### Menninger's Characterization of Proper Slant Helices -/

/-- **Theorem 3.1** (Menninger characterization of proper slant helices,
`k__resel_slant.tex:132-144`) on $(a, b)$: equivalence of `IsProperSlantHelixOn`, the $C^2$
trigonometric angle parametrization of $\kappa$ and $\tau$, and constancy of `menningerVector`. -/
theorem menninger_proper_slant_helix_tfae {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) :
    List.TFAE
      [ IsProperSlantHelixOn α (Ioo a b)
      , ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ 2 θ (Ioo a b) ∧
          ∀ s ∈ Ioo a b,
            frenetCurvature α s = (a₀ * ‖deriv α s‖)⁻¹ * deriv θ s * Real.sin (θ s) ∧
            frenetTorsion α s = (a₀ * ‖deriv α s‖)⁻¹ * deriv θ s * Real.cos (θ s)
      , ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ s ∈ Ioo a b, menningerVector α a₀ s = U ] := by
  simpa only [menningerVector_def] using isProperSlantHelixOn_Ioo_tfae hab hα hκ

/-- Negative-sign branch of Menninger vector constancy: when
$\theta'(s) / (a_0 \|\alpha'(s)\|) < 0$, `menningerVector α a₀` has derivative $0$ at $s$. -/
theorem menningerVector_hasDerivAt_zero_of_neg {α : ℝ → ℝ³} {θ : ℝ → ℝ} {a₀ s : ℝ}
    (hα : ContDiffAt ℝ 3 α s) (hκ : 0 < frenetCurvature α s) (ha₀ : a₀ ≠ 0)
    (hθ : ContDiffAt ℝ 1 θ s) (hneg : deriv θ s / (a₀ * ‖deriv α s‖) < 0)
    (heq : ∀ᶠ t in nhds s,
      frenetCurvature α t = (a₀ * ‖deriv α t‖)⁻¹ * deriv θ t * Real.sin (θ t) ∧
      frenetTorsion α t = (a₀ * ‖deriv α t‖)⁻¹ * deriv θ t * Real.cos (θ t)) :
    HasDerivAt (menningerVector α a₀) 0 s :=
  hasDerivAt_menningerVector_eq_zero_of_neg hα hκ ha₀ hθ hneg heq

/-- Positive-sign branch of Menninger vector constancy: when
$0 < \theta'(s) / (a_0 \|\alpha'(s)\|)$, `menningerVector α (-a₀)` has derivative $0$ at $s$. -/
theorem menningerVector_neg_hasDerivAt_zero_of_pos {α : ℝ → ℝ³} {θ : ℝ → ℝ} {a₀ s : ℝ}
    (hα : ContDiffAt ℝ 3 α s) (hκ : 0 < frenetCurvature α s) (ha₀ : a₀ ≠ 0)
    (hθ : ContDiffAt ℝ 1 θ s) (hpos : 0 < deriv θ s / (a₀ * ‖deriv α s‖))
    (heq : ∀ᶠ t in nhds s,
      frenetCurvature α t = (a₀ * ‖deriv α t‖)⁻¹ * deriv θ t * Real.sin (θ t) ∧
      frenetTorsion α t = (a₀ * ‖deriv α t‖)⁻¹ * deriv θ t * Real.cos (θ t)) :
    HasDerivAt (menningerVector α (-a₀)) 0 s :=
  hasDerivAt_menningerVector_neg_eq_zero_of_pos hα hκ ha₀ hθ hpos heq

/-- For a $C^3$ curve on $(a, b)$ with $\kappa_\alpha > 0$ satisfying Menninger's angle equations
with $a_0 \neq 0$ and $C^1$ angle $\theta$, the ratio $\theta'/(a_0 \|\alpha'\|)$ has constant
nonzero sign on $(a, b)$, making either `menningerVector α a₀` or `menningerVector α (-a₀)`
constant on $(a, b)$. -/
theorem menningerVector_const_on_Ioo_of_angle {α : ℝ → ℝ³} {θ : ℝ → ℝ} {a b a₀ : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) (ha₀ : a₀ ≠ 0)
    (hθ : ContDiffOn ℝ 1 θ (Ioo a b))
    (heq : ∀ s ∈ Ioo a b,
      frenetCurvature α s = (a₀ * ‖deriv α s‖)⁻¹ * deriv θ s * Real.sin (θ s) ∧
      frenetTorsion α s = (a₀ * ‖deriv α s‖)⁻¹ * deriv θ s * Real.cos (θ s)) :
    (∀ s ∈ Ioo a b, deriv θ s / (a₀ * ‖deriv α s‖) < 0) ∧
        (∃ U : ℝ³, ∀ s ∈ Ioo a b, menningerVector α a₀ s = U) ∨
      (∀ s ∈ Ioo a b, 0 < deriv θ s / (a₀ * ‖deriv α s‖)) ∧
        (∃ U : ℝ³, ∀ s ∈ Ioo a b, menningerVector α (-a₀) s = U) := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let r : ℝ → ℝ := fun s ↦ deriv θ s / (a₀ * ‖deriv α s‖)
  have hr_cont : ContinuousOn r (Ioo a b) := by
    have hdθ := hθ.continuousOn_deriv_of_isOpen hopen le_rfl
    have hdα : ContinuousOn (fun s ↦ ‖deriv α s‖) (Ioo a b) := fun s hs ↦ by
      obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
      exact ((((hα.contDiffAt (hopen.mem_nhds hs)).derivWithin (m := 2)
        (by norm_num)).norm ℝ hreg).continuousAt).continuousWithinAt
    exact hdθ.div (continuousOn_const.mul hdα) fun s hs ↦
      mul_ne_zero ha₀ (norm_ne_zero_iff.mpr (frenetCurvature_pos_iff.mp (hκ s hs)).1)
  have hr_ne : ∀ s ∈ Ioo a b, r s ≠ 0 := fun s hs h0 ↦ by
    have hκs := hκ s hs
    have h1 : frenetCurvature α s = r s * Real.sin (θ s) := by
      dsimp [r]; rw [(heq s hs).1]; ring
    rw [h0, zero_mul] at h1
    linarith
  rcases lt_or_gt_of_ne (hr_ne t₀ ht₀) with h0 | h0
  · have hr_neg : ∀ s ∈ Ioo a b, r s < 0 := fun s hs ↦ by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
        (hr_cont.mono fun _ h ↦ mem_uIcc_Ioo_proj hs ht₀ h)
        ⟨min_le_iff.mpr (Or.inr h0.le), le_max_iff.mpr (Or.inl hle)⟩
      exact hr_ne u (mem_uIcc_Ioo_proj hs ht₀ hu) hu0
    exact Or.inl ⟨hr_neg, menningerVector α a₀ t₀, fun s hs ↦ eq_of_hasDerivAt_zero_Ioo_proj
      (fun w hw ↦ hasDerivAt_menningerVector_eq_zero_of_neg (hα.contDiffAt (hopen.mem_nhds hw))
        (hκ w hw) ha₀ (hθ.contDiffAt (hopen.mem_nhds hw)) (hr_neg w hw)
        (Filter.eventually_of_mem (hopen.mem_nhds hw) heq)) hs ht₀⟩
  · have hr_pos : ∀ s ∈ Ioo a b, 0 < r s := fun s hs ↦ by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
        (hr_cont.mono fun _ h ↦ mem_uIcc_Ioo_proj hs ht₀ h)
        ⟨min_le_iff.mpr (Or.inl hle), le_max_iff.mpr (Or.inr h0.le)⟩
      exact hr_ne u (mem_uIcc_Ioo_proj hs ht₀ hu) hu0
    exact Or.inr ⟨hr_pos, menningerVector α (-a₀) t₀, fun s hs ↦ eq_of_hasDerivAt_zero_Ioo_proj
      (fun w hw ↦ hasDerivAt_menningerVector_neg_eq_zero_of_pos (hα.contDiffAt (hopen.mem_nhds hw))
        (hκ w hw) ha₀ (hθ.contDiffAt (hopen.mem_nhds hw)) (hr_pos w hw)
        (Filter.eventually_of_mem (hopen.mem_nhds hw) heq)) hs ht₀⟩

/-- Any constant Menninger vector `menningerVector α a₀ s = U` ($a_0 \neq 0$) defines a unit
axis `u = ‖U‖⁻¹ • U` whose inner product with $N_\alpha(s)$ is the nonzero constant
$(1 + a_0^{-2})^{-1/2} \neq 0$, explaining why `IsProperSlantHelixOn` ($c \neq 0$) matches
Menninger's theorem. -/
theorem inner_principalNormal_menningerVector {α : ℝ → ℝ³} {U : ℝ³} {a₀ s : ℝ}
    (ha₀ : a₀ ≠ 0) (hκ : 0 < frenetCurvature α s) (hU : menningerVector α a₀ s = U) :
    ‖U‖ = √(1 + a₀⁻¹ ^ 2) ∧ ‖‖U‖⁻¹ • U‖ = 1 ∧
      ⟪principalNormal α s, ‖U‖⁻¹ • U⟫ = (√(1 + a₀⁻¹ ^ 2))⁻¹ ∧
      (√(1 + a₀⁻¹ ^ 2))⁻¹ ≠ 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  set w : ℝ := √(frenetCurvature α s ^ 2 + frenetTorsion α s ^ 2)
  have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w ^ 2 = frenetCurvature α s ^ 2 + frenetTorsion α s ^ 2 := Real.sq_sqrt (by positivity)
  have hUnorm : ‖U‖ = √(1 + a₀⁻¹ ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq, ← hU, menningerVector_def]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b,
      hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
    change (frenetTorsion α s / (a₀ * w)) * (frenetTorsion α s / (a₀ * w) * 1) +
        frenetTorsion α s / (a₀ * w) * 0 + frenetTorsion α s / (a₀ * w) *
          (frenetCurvature α s / (a₀ * w) * 0) +
        (frenetTorsion α s / (a₀ * w) * 0 + 1 + frenetCurvature α s / (a₀ * w) * 0) +
        (frenetCurvature α s / (a₀ * w) * (frenetTorsion α s / (a₀ * w) * 0) +
          frenetCurvature α s / (a₀ * w) * 0 +
          frenetCurvature α s / (a₀ * w) * (frenetCurvature α s / (a₀ * w) * 1)) =
      1 + a₀⁻¹ ^ 2
    field_simp [ha₀, hwpos.ne']
    linear_combination -hw2
  have hU0 : U ≠ 0 := by
    rw [← norm_ne_zero_iff, hUnorm]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hun : ‖‖U‖⁻¹ • U‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hU0)]
  have hNU : ⟪principalNormal α s, U⟫ = 1 := by
    rw [← hU, menningerVector_def]
    simp only [inner_add_right, real_inner_smul_right, hf.inner_n_t, hf.inner_n_n,
      hf.inner_n_b, mul_zero, zero_add, add_zero]
  refine ⟨hUnorm, hun, ?_, inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'⟩
  rw [real_inner_smul_right, hNU, hUnorm, mul_one]

/-- Planar curves ($\tau_\alpha \equiv 0$) fail `IsProperSlantHelixOn` and hence admit neither a
Menninger angle parametrization nor a constant Menninger vector for any $a_0 \neq 0$. -/
theorem not_menninger_rep_of_frenetTorsion_eq_zero {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (hτ : ∀ s ∈ Ioo a b, frenetTorsion α s = 0) :
    ¬ (∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ 2 θ (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          frenetCurvature α s = (a₀ * ‖deriv α s‖)⁻¹ * deriv θ s * Real.sin (θ s) ∧
          frenetTorsion α s = (a₀ * ‖deriv α s‖)⁻¹ * deriv θ s * Real.cos (θ s)) ∧
      ¬ (∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ s ∈ Ioo a b, menningerVector α a₀ s = U) := by
  have hnp := not_isProperSlantHelixOn_of_frenetTorsion_eq_zero hab (hα.of_le (by norm_num)) hτ
  have htfae := menninger_proper_slant_helix_tfae hab hα hκ
  exact ⟨fun h ↦ hnp (htfae.out 2 1 |>.mp h),
    fun h ↦ hnp (htfae.out 3 1 |>.mp h)⟩

/-- Separating witness: the unit circle `unitCircle3` is a slant helix (with $c = 0$) yet admits no
Menninger representation on $(0, 1)$. -/
theorem not_menninger_rep_unitCircle3 :
    IsSlantHelixOn unitCircle3 (Ioo 0 1) ∧
      ¬ (∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ U : ℝ³, ∀ s ∈ Ioo (0 : ℝ) 1,
        menningerVector unitCircle3 a₀ s = U) :=
  ⟨isSlantHelixOn_unitCircle3 (Ioo 0 1),
    (not_menninger_rep_of_frenetTorsion_eq_zero zero_lt_one contDiff_unitCircle3.contDiffOn
      (fun s _ ↦ by simp) (fun s _ ↦ frenetTorsion_unitCircle3 s)).2⟩

/-! ### Orthogonal Projection onto the Plane Normal to the Slant Axis -/

/-- Orthogonal projection of $\alpha$ onto $u^\perp$:
$\alpha_\pi(s) = \alpha(s) - \langle \alpha(s), u \rangle u$. -/
theorem curveProjOrth_eq (α : ℝ → ℝ³) (u : ℝ³) (s : ℝ) :
    curveProjOrth α u s = α s - ⟪α s, u⟫ • u :=
  curveProjOrth_apply α u s

/-- When $\|u\| = 1$, the orthogonal projection $\alpha_\pi(s)$ lies in the plane $u^\perp$. -/
theorem curveProjOrth_mem_perp {α : ℝ → ℝ³} {u : ℝ³} (hu : ‖u‖ = 1) (s : ℝ) :
    ⟪curveProjOrth α u s, u⟫ = 0 :=
  inner_curveProjOrth_eq_zero hu s

/-- Squared-norm coordinate identity in any right-handed orthonormal frame $(t, n, b)$:
$\langle t, u \rangle^2 + \langle n, u \rangle^2 + \langle b, u \rangle^2 = \|u\|^2$. -/
theorem projAxis_inner_sq_sum {t n b u : ℝ³} (hf : IsRightHandedFrame3 t n b) :
    ⟪t, u⟫ ^ 2 + ⟪n, u⟫ ^ 2 + ⟪b, u⟫ ^ 2 = ‖u‖ ^ 2 := by
  have hexp := hf.eq_inner_smul_add u
  have hsq : ⟪u, u⟫ = ⟪t, u⟫ ^ 2 + ⟪n, u⟫ ^ 2 + ⟪b, u⟫ ^ 2 := by
    conv_lhs => rw [hexp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b,
      hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
    ring
  rw [← real_inner_self_eq_norm_sq u, hsq]

/-- Verification that the coordinate triple $(-\cos\theta/\sqrt{1+a_0^2},\; a_0/\sqrt{1+a_0^2},\;
\sin\theta/\sqrt{1+a_0^2})$ in a right-handed frame $(t, n, b)$ automatically defines a unit
vector $u$ whose inner products with $(t, n, b)$ match $(\cos^2\theta + a_0^2 + \sin^2\theta) /
(1 + a_0^2) = 1$. -/
theorem projAxisAngle_inner_sq_eq_one {t n b : ℝ³} (hf : IsRightHandedFrame3 t n b)
    (a₀ θ : ℝ) :
    let u : ℝ³ := (-Real.cos θ / √(1 + a₀ ^ 2)) • t + (a₀ / √(1 + a₀ ^ 2)) • n +
      (Real.sin θ / √(1 + a₀ ^ 2)) • b
    ‖u‖ = 1 ∧ ⟪t, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2) ∧
      ⟪n, u⟫ = a₀ / √(1 + a₀ ^ 2) ∧ ⟪b, u⟫ = Real.sin θ / √(1 + a₀ ^ 2) ∧
      ⟪t, u⟫ ^ 2 + ⟪n, u⟫ ^ 2 + ⟪b, u⟫ ^ 2 = 1 := by
  intro u
  have h1a : 0 < 1 + a₀ ^ 2 := by positivity
  have hsq : √(1 + a₀ ^ 2) ^ 2 = 1 + a₀ ^ 2 := Real.sq_sqrt h1a.le
  have hT : ⟪t, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2) := by
    simp only [u, inner_add_right, real_inner_smul_right, hf.inner_t_t, hf.inner_t_n,
      hf.inner_t_b]
    ring
  have hN : ⟪n, u⟫ = a₀ / √(1 + a₀ ^ 2) := by
    simp only [u, inner_add_right, real_inner_smul_right, hf.inner_n_t, hf.inner_n_n,
      hf.inner_n_b]
    ring
  have hB : ⟪b, u⟫ = Real.sin θ / √(1 + a₀ ^ 2) := by
    simp only [u, inner_add_right, real_inner_smul_right, hf.inner_b_t, hf.inner_b_n,
      hf.inner_b_b]
    ring
  have hsum : ⟪t, u⟫ ^ 2 + ⟪n, u⟫ ^ 2 + ⟪b, u⟫ ^ 2 = 1 := by
    rw [hT, hN, hB]
    have htrig := Real.sin_sq_add_cos_sq θ
    field_simp [h1a.ne']
    nlinarith [hsq, htrig]
  have hun : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← projAxis_inner_sq_sum hf, hsum]
  exact ⟨hun, hT, hN, hB, hsum⟩

/-- Algebraic identity $\sqrt{1 - (-\cos\theta / \sqrt{1+a_0^2})^2} =
\sqrt{a_0^2 + \sin^2\theta} / \sqrt{1+a_0^2}$. -/
theorem sin_angle_tangent_axis_eq {a₀ θ : ℝ} :
    √(1 - (-Real.cos θ / √(1 + a₀ ^ 2)) ^ 2) =
      √(a₀ ^ 2 + Real.sin θ ^ 2) / √(1 + a₀ ^ 2) := by
  have h1a : 0 < 1 + a₀ ^ 2 := by positivity
  have hsq : √(1 + a₀ ^ 2) ^ 2 = 1 + a₀ ^ 2 := Real.sq_sqrt h1a.le
  have htrig := Real.sin_sq_add_cos_sq θ
  have hin : 1 - (-Real.cos θ / √(1 + a₀ ^ 2)) ^ 2 = (a₀ ^ 2 + Real.sin θ ^ 2) / (1 + a₀ ^ 2) := by
    field_simp [h1a.ne']
    nlinarith [hsq, htrig]
  rw [hin, Real.sqrt_div (by positivity)]

/-- First derivative of the orthogonal projection:
$\alpha_\pi'(s) = \nu(s) (T(s) - \langle T(s), u \rangle u)$. -/
theorem curveProjOrth_deriv {α : ℝ → ℝ³} {u : ℝ³} {s : ℝ}
    (hα : DifferentiableAt ℝ α s) :
    deriv (curveProjOrth α u) s =
      ‖deriv α s‖ • (curveTangent α s - ⟪curveTangent α s, u⟫ • u) := by
  rw [deriv_curveProjOrth hα]
  by_cases hreg : deriv α s = 0
  · simp [hreg]
  · have hds : deriv α s = ‖deriv α s‖ • curveTangent α s := by
      rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
    conv_lhs => rw [hds]
    rw [real_inner_smul_left, smul_sub, smul_smul]

/-- Speed of the orthogonal projection in directional-cosine form ($\|u\| = 1$):
$\|\alpha_\pi'(s)\| = \nu(s) \sqrt{1 - \langle T(s), u \rangle^2}$. -/
theorem curveProjOrth_speed {α : ℝ → ℝ³} {u : ℝ³} {s : ℝ}
    (hu : ‖u‖ = 1) (hα : DifferentiableAt ℝ α s) :
    ‖deriv (curveProjOrth α u) s‖ =
      ‖deriv α s‖ * √(1 - ⟪curveTangent α s, u⟫ ^ 2) := by
  by_cases hreg : deriv α s = 0
  · simp [deriv_curveProjOrth hα, hreg]
  · have hcs : ⟪curveTangent α s, u⟫ ^ 2 ≤ 1 := by
      have h := abs_real_inner_le_norm (curveTangent α s) u
      rw [norm_curveTangent hreg, hu, mul_one] at h
      nlinarith [sq_abs ⟪curveTangent α s, u⟫, abs_nonneg ⟪curveTangent α s, u⟫]
    have hnorm : ‖curveTangent α s - ⟪curveTangent α s, u⟫ • u‖ =
        √(1 - ⟪curveTangent α s, u⟫ ^ 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by linarith), ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_curveTangent hreg, hu,
        one_pow, real_inner_comm u (curveTangent α s)]
      ring
    rw [curveProjOrth_deriv hα, norm_smul, Real.norm_eq_abs, abs_norm, hnorm]

/-- Speed of the orthogonal projection in slant-angle form:
$\|\alpha_\pi'(s)\| = \nu(s) \sqrt{a_0^2 + \sin^2\theta} / \sqrt{1 + a_0^2}$. -/
theorem curveProjOrth_speed_angle {α : ℝ → ℝ³} {u : ℝ³} {s a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hα : DifferentiableAt ℝ α s)
    (hT : ⟪curveTangent α s, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2)) :
    ‖deriv (curveProjOrth α u) s‖ =
      ‖deriv α s‖ * √(a₀ ^ 2 + Real.sin θ ^ 2) / √(1 + a₀ ^ 2) :=
  norm_deriv_curveProjOrth hu hα hT

/-- Second derivative of the orthogonal projection in Frenet-frame coordinates:
$\alpha_\pi''(s) = \nu'(s) T + \nu^2 \kappa N - \nu'(s)\langle T, u \rangle u -
\nu^2 \kappa \langle N, u \rangle u$. -/
theorem curveProjOrth_deriv2 {α : ℝ → ℝ³} {u : ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ 2 α s) (hreg : deriv α s ≠ 0) :
    deriv (deriv (curveProjOrth α u)) s =
      deriv (fun r ↦ ‖deriv α r‖) s • curveTangent α s +
          (‖deriv α s‖ ^ 2 * frenetCurvature α s) • principalNormal α s -
        (deriv (fun r ↦ ‖deriv α r‖) s * ⟪curveTangent α s, u⟫) • u -
        (‖deriv α s‖ ^ 2 * frenetCurvature α s * ⟪principalNormal α s, u⟫) • u := by
  have hd1 : ContDiffAt ℝ 1 (deriv α) s := hα.derivWithin (m := 1) (by norm_num)
  have hν : HasDerivAt (fun r ↦ ‖deriv α r‖) (deriv (fun r ↦ ‖deriv α r‖) s) s :=
    ((hd1.norm ℝ hreg).differentiableAt one_ne_zero).hasDerivAt
  have hT := hasDerivAt_curveTangent hα hreg
  have heq : (fun r ↦ ‖deriv α r‖ • curveTangent α r) = deriv α := funext fun r ↦ by
    by_cases hr : deriv α r = 0
    · simp [hr]
    · rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_smul]
  have hd2 : deriv (deriv α) s =
      deriv (fun r ↦ ‖deriv α r‖) s • curveTangent α s +
        (‖deriv α s‖ ^ 2 * frenetCurvature α s) • principalNormal α s := by
    have h := (hν.smul hT).deriv
    change deriv (fun r ↦ ‖deriv α r‖ • curveTangent α r) s = _ at h
    rw [heq] at h
    rw [h, smul_smul, add_comm]
    congr 1
    congr 1
    ring
  rw [deriv_deriv_curveProjOrth hα, hd2]
  simp only [inner_add_left, real_inner_smul_left, add_smul]
  module

/-- Intermediate cross-product expansion for the orthogonal projection:
$\alpha_\pi' \times \alpha_\pi'' = \nu^3 \kappa (B - \langle N, u \rangle (T \times u) -
\langle T, u \rangle (u \times N))$. -/
theorem curveProjOrth_cross_frame {α : ℝ → ℝ³} {u : ℝ³} {s : ℝ}
    (hα : ContDiffAt ℝ 2 α s) (hκ : 0 < frenetCurvature α s) :
    cross3 (deriv (curveProjOrth α u) s) (deriv (deriv (curveProjOrth α u)) s) =
      (‖deriv α s‖ ^ 3 * frenetCurvature α s) •
        (curveBinormal α s -
          ⟪principalNormal α s, u⟫ • cross3 (curveTangent α s) u -
          ⟪curveTangent α s, u⟫ • cross3 u (principalNormal α s)) := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 := curveProjOrth_deriv (u := u) (hα.differentiableAt (by norm_num))
  have hd2 := curveProjOrth_deriv2 (u := u) hα hreg
  have hd2' : deriv (deriv (curveProjOrth α u)) s =
      deriv (fun r ↦ ‖deriv α r‖) s • (curveTangent α s - ⟪curveTangent α s, u⟫ • u) +
        (‖deriv α s‖ ^ 2 * frenetCurvature α s) •
          (principalNormal α s - ⟪principalNormal α s, u⟫ • u) := by
    rw [hd2]
    simp only [smul_sub, smul_smul]
    module
  rw [hd1, hd2', cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero,
    smul_zero, zero_add, cross3_smul_left, cross3_smul_right, smul_smul, cross3_sub_left,
    cross3_sub_right, cross3_sub_right, cross3_smul_left, cross3_smul_right, cross3_smul_left,
    cross3_smul_right, cross3_self, smul_zero, smul_zero, sub_zero, curveBinormal_eq_cross3]
  have hscal : ‖deriv α s‖ * (‖deriv α s‖ ^ 2 * frenetCurvature α s) =
      ‖deriv α s‖ ^ 3 * frenetCurvature α s := by ring
  rw [hscal]

/-- Simplified cross-product formula for the orthogonal projection:
$\alpha_\pi'(s) \times \alpha_\pi''(s) = (\|\alpha'(s)\|^3 \kappa_\alpha(s)
\langle B_\alpha(s), u \rangle) u$. -/
theorem curveProjOrth_cross {α : ℝ → ℝ³} {u : ℝ³} {s : ℝ}
    (hu : ‖u‖ = 1) (hα : ContDiffAt ℝ 2 α s) (hκ : 0 < frenetCurvature α s) :
    cross3 (deriv (curveProjOrth α u) s) (deriv (deriv (curveProjOrth α u)) s) =
      (‖deriv α s‖ ^ 3 * frenetCurvature α s * ⟪curveBinormal α s, u⟫) • u := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hexp := hf.eq_inner_smul_add u
  have hTu : cross3 (curveTangent α s) u =
      ⟪principalNormal α s, u⟫ • curveBinormal α s -
        ⟪curveBinormal α s, u⟫ • principalNormal α s := by
    nth_rw 1 [hexp]
    rw [cross3_add_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
      cross3_smul_right, cross3_self, smul_zero, zero_add, hf.cross3_t_n, hf.cross3_t_b,
      smul_neg, ← sub_eq_add_neg]
  have huN : cross3 u (principalNormal α s) =
      ⟪curveTangent α s, u⟫ • curveBinormal α s -
        ⟪curveBinormal α s, u⟫ • curveTangent α s := by
    nth_rw 1 [hexp]
    rw [cross3_add_left, cross3_add_left, cross3_smul_left, cross3_smul_left,
      cross3_smul_left, cross3_self, smul_zero, add_zero, hf.cross3_t_n, hf.cross3_b_n,
      smul_neg, ← sub_eq_add_neg]
  have hsum : ⟪curveTangent α s, u⟫ ^ 2 + ⟪principalNormal α s, u⟫ ^ 2 +
      ⟪curveBinormal α s, u⟫ ^ 2 = 1 := by
    rw [projAxis_inner_sq_sum hf, hu, one_pow]
  have hvec : curveBinormal α s -
      ⟪principalNormal α s, u⟫ • cross3 (curveTangent α s) u -
      ⟪curveTangent α s, u⟫ • cross3 u (principalNormal α s) =
      ⟪curveBinormal α s, u⟫ • u := by
    rw [hTu, huN]
    have hc : 1 - ⟪principalNormal α s, u⟫ ^ 2 - ⟪curveTangent α s, u⟫ ^ 2 =
        ⟪curveBinormal α s, u⟫ ^ 2 := by linarith
    simp only [smul_sub, smul_smul]
    calc
      curveBinormal α s -
          ((⟪principalNormal α s, u⟫ * ⟪principalNormal α s, u⟫) • curveBinormal α s -
            (⟪principalNormal α s, u⟫ * ⟪curveBinormal α s, u⟫) • principalNormal α s) -
          ((⟪curveTangent α s, u⟫ * ⟪curveTangent α s, u⟫) • curveBinormal α s -
            (⟪curveTangent α s, u⟫ * ⟪curveBinormal α s, u⟫) • curveTangent α s)
        = (⟪curveBinormal α s, u⟫ * ⟪curveTangent α s, u⟫) • curveTangent α s +
            (⟪curveBinormal α s, u⟫ * ⟪principalNormal α s, u⟫) • principalNormal α s +
            (1 - ⟪principalNormal α s, u⟫ ^ 2 - ⟪curveTangent α s, u⟫ ^ 2) •
              curveBinormal α s := by module
      _ = (⟪curveBinormal α s, u⟫ * ⟪curveTangent α s, u⟫) • curveTangent α s +
            (⟪curveBinormal α s, u⟫ * ⟪principalNormal α s, u⟫) • principalNormal α s +
            (⟪curveBinormal α s, u⟫ * ⟪curveBinormal α s, u⟫) • curveBinormal α s := by
          rw [hc, sq]
      _ = ⟪curveBinormal α s, u⟫ • u := by
          conv_rhs => arg 2; rw [hexp]
          simp only [smul_add, smul_smul]
  rw [curveProjOrth_cross_frame hα hκ, hvec, smul_smul]

/-- Cross-product formula for the orthogonal projection in slant-angle form:
$\alpha_\pi'(s) \times \alpha_\pi''(s) = (\|\alpha'(s)\|^3 \kappa_\alpha(s) \sin\theta /
\sqrt{1 + a_0^2}) u$. -/
theorem curveProjOrth_cross_angle {α : ℝ → ℝ³} {u : ℝ³} {s a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hα : ContDiffAt ℝ 2 α s) (hκ : 0 < frenetCurvature α s)
    (hB : ⟪curveBinormal α s, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    cross3 (deriv (curveProjOrth α u) s) (deriv (deriv (curveProjOrth α u)) s) =
      (‖deriv α s‖ ^ 3 * frenetCurvature α s * (Real.sin θ / √(1 + a₀ ^ 2))) • u := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  exact cross3_deriv_curveProjOrth hu hα hreg hacc hB

/-- The orthogonal projection onto $u^\perp$ ($\|u\| = 1$) has vanishing torsion. -/
theorem curveProjOrth_torsion_eq_zero {α : ℝ → ℝ³} {u : ℝ³} {s : ℝ}
    (hu : ‖u‖ = 1) (hα : ContDiffAt ℝ 3 α s) :
    frenetTorsion (curveProjOrth α u) s = 0 :=
  frenetTorsion_curveProjOrth hu hα

/-- Signed planar curvature of $\alpha_\pi$ in directional-cosine form:
$[\alpha_\pi', \alpha_\pi'', u] / \|\alpha_\pi'\|^3 = \frac{\langle B, u \rangle}
{(1 - \langle T, u \rangle^2)^{3/2}} \kappa$. -/
theorem curveProjOrth_signedCurvature_cos {α : ℝ → ℝ³} {u : ℝ³} {s : ℝ}
    (hu : ‖u‖ = 1) (hα : ContDiffAt ℝ 2 α s) (hκ : 0 < frenetCurvature α s)
    (hsin : 1 - ⟪curveTangent α s, u⟫ ^ 2 ≠ 0) :
    tripleProduct3 (deriv (curveProjOrth α u) s) (deriv (deriv (curveProjOrth α u)) s) u /
        ‖deriv (curveProjOrth α u) s‖ ^ 3 =
      ⟪curveBinormal α s, u⟫ / (1 - ⟪curveTangent α s, u⟫ ^ 2) ^ ((3 : ℝ) / 2) *
        frenetCurvature α s := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hcs : 0 ≤ 1 - ⟪curveTangent α s, u⟫ ^ 2 := by
    have h := abs_real_inner_le_norm (curveTangent α s) u
    rw [norm_curveTangent hreg, hu, mul_one] at h
    nlinarith [sq_abs ⟪curveTangent α s, u⟫, abs_nonneg ⟪curveTangent α s, u⟫]
  have hpos : 0 < 1 - ⟪curveTangent α s, u⟫ ^ 2 := lt_of_le_of_ne hcs hsin.symm
  rw [tripleProduct3_eq_inner_cross3_left, curveProjOrth_cross hu hα hκ,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    curveProjOrth_speed hu (hα.differentiableAt (by norm_num)), mul_pow,
    rpow_three_halves_eq_mul_sqrt_proj hpos.le,
    pow_succ √(1 - ⟪curveTangent α s, u⟫ ^ 2), Real.sq_sqrt hpos.le]
  have hn0 : ‖deriv α s‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hsq_ne : √(1 - ⟪curveTangent α s, u⟫ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hn0, hpos.ne', hsq_ne]

/-- Signed planar curvature of $\alpha_\pi$ in slant-angle form:
$\kappa_\pi = \frac{(1 + a_0^2) \sin\theta}{(a_0^2 + \sin^2\theta)^{3/2}} \kappa$. -/
theorem curveProjOrth_signedCurvature {α : ℝ → ℝ³} {u : ℝ³} {s a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hden : a₀ ^ 2 + Real.sin θ ^ 2 ≠ 0) (hα : ContDiffAt ℝ 2 α s)
    (hκ : 0 < frenetCurvature α s)
    (hT : ⟪curveTangent α s, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2))
    (hB : ⟪curveBinormal α s, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    tripleProduct3 (deriv (curveProjOrth α u) s) (deriv (deriv (curveProjOrth α u)) s) u /
        ‖deriv (curveProjOrth α u) s‖ ^ 3 =
      (1 + a₀ ^ 2) * Real.sin θ / (a₀ ^ 2 + Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
        frenetCurvature α s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  exact signedCurvature_curveProjOrth hu hden hα hreg hacc hT hB

/-- Unsigned Frenet curvature of $\alpha_\pi$ in slant-angle form (with $|\sin\theta|$):
$\kappa_{\alpha_\pi} = \frac{(1 + a_0^2) |\sin\theta|}{(a_0^2 + \sin^2\theta)^{3/2}} \kappa$. -/
theorem curveProjOrth_frenetCurvature {α : ℝ → ℝ³} {u : ℝ³} {s a₀ θ : ℝ}
    (hu : ‖u‖ = 1) (hden : a₀ ^ 2 + Real.sin θ ^ 2 ≠ 0) (hα : ContDiffAt ℝ 2 α s)
    (hκ : 0 < frenetCurvature α s)
    (hT : ⟪curveTangent α s, u⟫ = -Real.cos θ / √(1 + a₀ ^ 2))
    (hB : ⟪curveBinormal α s, u⟫ = Real.sin θ / √(1 + a₀ ^ 2)) :
    frenetCurvature (curveProjOrth α u) s =
      (1 + a₀ ^ 2) * |Real.sin θ| / (a₀ ^ 2 + Real.sin θ ^ 2) ^ ((3 : ℝ) / 2) *
        frenetCurvature α s := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  exact frenetCurvature_curveProjOrth hu hden hα hreg hacc hT hB

/-- For a $C^2$ curve on $(a, b)$ ($a < b$) with $\kappa_\alpha > 0$ and constant normal inner
product $\langle N_\alpha, u \rangle = c$ ($\|u\| = 1$), necessarily $c^2 < 1$. -/
theorem sq_inner_principalNormal_lt_one {α : ℝ → ℝ³} {u : ℝ³} {a b c : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 2 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) (hu : ‖u‖ = 1)
    (hc : ∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = c) :
    c ^ 2 < 1 := by
  by_cases hc0 : c = 0
  · rw [hc0]; norm_num
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  obtain ⟨hreg₀, hacc₀⟩ := frenetCurvature_pos_iff.mp (hκ t₀ ht₀)
  have hf₀ := isRightHandedFrame3_frenetFrame hreg₀ hacc₀
  have hsum := projAxis_inner_sq_sum hf₀ (u := u)
  rw [hu, one_pow, hc t₀ ht₀] at hsum
  have hle : c ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ⟪curveTangent α t₀, u⟫, sq_nonneg ⟪curveBinormal α t₀, u⟫]
  refine lt_of_le_of_ne hle fun h1 ↦ ?_
  have hT_zero : ∀ s ∈ Ioo a b, ⟪curveTangent α s, u⟫ = 0 := fun s hs ↦ by
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hs_sum := projAxis_inner_sq_sum (isRightHandedFrame3_frenetFrame hregs haccs) (u := u)
    rw [hu, one_pow, hc s hs, h1] at hs_sum
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ⟪curveBinormal α s, u⟫])
  have hT_has := hasDerivAt_curveTangent (hα.contDiffAt (hopen.mem_nhds ht₀)) hreg₀
  have hin := (hT_has.inner ℝ (hasDerivAt_const t₀ u)).unique
    ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ht₀) hT_zero))
  rw [inner_zero_right, zero_add, real_inner_smul_left, hc t₀ ht₀] at hin
  exact hc0 ((mul_eq_zero.mp hin).resolve_left
    (mul_ne_zero (norm_ne_zero_iff.mpr hreg₀) (hκ t₀ ht₀).ne'))

private lemma projAxisAngle_den_ne_zero {α : ℝ → ℝ³} {u : ℝ³} {a b a₀ : ℝ} {θ : ℝ → ℝ}
    (hα : ContDiffOn ℝ 2 α (Ioo a b)) (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s)
    (hu : ‖u‖ = 1) (hN : ∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2))
    (hT : ∀ s ∈ Ioo a b, ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    a₀ ^ 2 + Real.sin (θ s) ^ 2 ≠ 0 := by
  by_cases ha₀ : a₀ = 0
  · subst ha₀
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      pow_eq_zero_iff]
    intro hsin
    have hopen : IsOpen (Ioo a b) := isOpen_Ioo
    have hT_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun x ↦ ⟪curveTangent α x, u⟫) 0 t :=
      fun t ht ↦ by
        obtain ⟨hregt, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
        have hd := (hasDerivAt_curveTangent (hα.contDiffAt (hopen.mem_nhds ht)) hregt).inner ℝ
          (hasDerivAt_const t u)
        rw [inner_zero_right, zero_add, real_inner_smul_left, hN t ht] at hd
        simpa using hd
    have hTu_sq : ⟪curveTangent α s, u⟫ ^ 2 = 1 := by
      have hTs := hT s hs
      have hcos_sq : Real.cos (θ s) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq (θ s), hsin]
      simpa [hTs] using hcos_sq
    have hT_const : ∀ t ∈ Ioo a b, curveTangent α t = ⟪curveTangent α s, u⟫ • u := fun t ht ↦ by
      have hTut : ⟪curveTangent α t, u⟫ = ⟪curveTangent α s, u⟫ :=
        eq_of_hasDerivAt_zero_Ioo_proj hT_deriv ht hs
      obtain ⟨hregt, _⟩ := frenetCurvature_pos_iff.mp (hκ t ht)
      have hnorm_sq : ‖curveTangent α t - ⟪curveTangent α s, u⟫ • u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, norm_curveTangent hregt, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu, real_inner_comm (curveTangent α t) u, hTut]
        nlinarith [hTu_sq]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
    obtain ⟨hregs, _⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hT_has := hasDerivAt_curveTangent (hα.contDiffAt (hopen.mem_nhds hs)) hregs
    have hT_zero : HasDerivAt (curveTangent α) 0 s :=
      (hasDerivAt_const s (⟪curveTangent α s, u⟫ • u)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hs) hT_const)
    have heq := hT_has.unique hT_zero
    have hN_ne : principalNormal α s ≠ 0 := by
      intro h0
      have hnorm := norm_principalNormal (frenetCurvature_pos_iff.mp (hκ s hs)).2
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    exact hN_ne ((smul_eq_zero.mp heq).resolve_left
      (mul_ne_zero (norm_ne_zero_iff.mpr hregs) (hκ s hs).ne'))
  · positivity

private lemma projAxisAngle_aux_gen {k : ℕ} {α : ℝ → ℝ³} {u : ℝ³} {a b c : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ ((k + 3 : ℕ) : WithTop ℕ∞) α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) (hu : ‖u‖ = 1)
    (hc : ∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = c) :
    let a₀ := c / √(1 - c ^ 2)
    (∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2)) ∧
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) θ (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2) ∧
          ⟪curveBinormal α s, u⟫ = Real.sin (θ s) / √(1 + a₀ ^ 2) ∧
          a₀ ^ 2 + Real.sin (θ s) ^ 2 ≠ 0 := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hα2 : ContDiffOn ℝ 2 α (Ioo a b) :=
    hα.of_le (by exact_mod_cast Nat.le_add_left 2 (k + 1))
  have hc1 : 0 < 1 - c ^ 2 := sub_pos.mpr (sq_inner_principalNormal_lt_one hab hα2 hκ hu hc)
  let a₀ : ℝ := c / √(1 - c ^ 2)
  have h1a : 1 + a₀ ^ 2 = (1 - c ^ 2)⁻¹ := by
    dsimp [a₀]
    rw [div_pow, Real.sq_sqrt hc1.le]
    field_simp [hc1.ne']
    ring
  have hrt : √(1 + a₀ ^ 2) = (√(1 - c ^ 2))⁻¹ := by
    rw [h1a, Real.sqrt_inv]
  have hN_eq : ∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2) := fun s hs ↦ by
    rw [hc s hs, hrt, div_inv_eq_mul]
    dsimp [a₀]
    field_simp [(Real.sqrt_pos.mpr hc1).ne']
  let x : ℝ → ℝ := fun s ↦ -√(1 + a₀ ^ 2) * ⟪curveTangent α s, u⟫
  let y : ℝ → ℝ := fun s ↦ √(1 + a₀ ^ 2) * ⟪curveBinormal α s, u⟫
  have hT_ck1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (curveTangent α) (Ioo a b) :=
    fun s hs ↦ (contDiffAt_curveTangent_of_reg (m := k + 1)
      ((hα.contDiffAt (hopen.mem_nhds hs)).of_le (by norm_cast; omega))
      (frenetCurvature_pos_iff.mp (hκ s hs)).1).contDiffWithinAt
  have hB_ck1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (curveBinormal α) (Ioo a b) :=
    fun s hs ↦ (contDiffAt_curveBinormal_of_pos (m := k + 1)
      (hα.contDiffAt (hopen.mem_nhds hs)) (hκ s hs)).contDiffWithinAt
  have hx_ck1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) x (Ioo a b) :=
    contDiffOn_const.mul (hT_ck1.inner ℝ contDiffOn_const)
  have hy_ck1 : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) y (Ioo a b) :=
    contDiffOn_const.mul (hB_ck1.inner ℝ contDiffOn_const)
  have hunit : ∀ s ∈ Ioo a b, x s ^ 2 + y s ^ 2 = 1 := fun s hs ↦ by
    obtain ⟨hregs, haccs⟩ := frenetCurvature_pos_iff.mp (hκ s hs)
    have hsum := projAxis_inner_sq_sum (isRightHandedFrame3_frenetFrame hregs haccs) (u := u)
    rw [hu, one_pow, hc s hs] at hsum
    have hsq : √(1 + a₀ ^ 2) ^ 2 = (1 - c ^ 2)⁻¹ := by
      rw [Real.sq_sqrt (by positivity), h1a]
    dsimp [x, y]
    have htb : ⟪curveTangent α s, u⟫ ^ 2 + ⟪curveBinormal α s, u⟫ ^ 2 = 1 - c ^ 2 := by linarith
    calc
      (-√(1 + a₀ ^ 2) * ⟪curveTangent α s, u⟫) ^ 2 +
          (√(1 + a₀ ^ 2) * ⟪curveBinormal α s, u⟫) ^ 2
        = √(1 + a₀ ^ 2) ^ 2 * (⟪curveTangent α s, u⟫ ^ 2 + ⟪curveBinormal α s, u⟫ ^ 2) := by ring
      _ = (1 - c ^ 2)⁻¹ * (1 - c ^ 2) := by rw [hsq, htb]
      _ = 1 := inv_mul_cancel₀ hc1.ne'
  obtain ⟨θ, hθ_ck1, _, hθ_eq⟩ := angle_lift_Ioo (k := k) hab hx_ck1 hy_ck1 hunit
  have hT_eq : ∀ s ∈ Ioo a b, ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2) :=
    fun s hs ↦ by
      have hrt0 : √(1 + a₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc
        ⟪curveTangent α s, u⟫ = -((-√(1 + a₀ ^ 2) * ⟪curveTangent α s, u⟫) / √(1 + a₀ ^ 2)) := by
          field_simp [hrt0]
        _ = -Real.cos (θ s) / √(1 + a₀ ^ 2) := by
          rw [show -√(1 + a₀ ^ 2) * ⟪curveTangent α s, u⟫ = x s from rfl, (hθ_eq s hs).1]
          ring
  have hB_eq : ∀ s ∈ Ioo a b, ⟪curveBinormal α s, u⟫ = Real.sin (θ s) / √(1 + a₀ ^ 2) :=
    fun s hs ↦ by
      have hrt0 : √(1 + a₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc
        ⟪curveBinormal α s, u⟫ = (√(1 + a₀ ^ 2) * ⟪curveBinormal α s, u⟫) / √(1 + a₀ ^ 2) := by
          field_simp [hrt0]
        _ = Real.sin (θ s) / √(1 + a₀ ^ 2) := by
          rw [show √(1 + a₀ ^ 2) * ⟪curveBinormal α s, u⟫ = y s from rfl, (hθ_eq s hs).2]
  exact ⟨hN_eq, θ, hθ_ck1, fun s hs ↦
    ⟨hT_eq s hs, hB_eq s hs, projAxisAngle_den_ne_zero hα2 hκ hu hN_eq hT_eq hs⟩⟩

private lemma projAxisAngle_aux {k : ℕ} {α : ℝ → ℝ³} {u : ℝ³} {a b c : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ ((k + 3 : ℕ) : WithTop ℕ∞) α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) (hu : ‖u‖ = 1)
    (hc0 : c ≠ 0) (hc : ∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = c) :
    let a₀ := c / √(1 - c ^ 2)
    a₀ ≠ 0 ∧ (∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2)) ∧
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) θ (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2) ∧
          ⟪curveBinormal α s, u⟫ = Real.sin (θ s) / √(1 + a₀ ^ 2) := by
  have hc1 : 0 < 1 - c ^ 2 :=
    sub_pos.mpr (sq_inner_principalNormal_lt_one hab
      (hα.of_le (by exact_mod_cast Nat.le_add_left 2 (k + 1))) hκ hu hc)
  have ha₀ : c / √(1 - c ^ 2) ≠ 0 := div_ne_zero hc0 (Real.sqrt_pos.mpr hc1).ne'
  obtain ⟨hN, θ, hθ_ck1, hTB⟩ := projAxisAngle_aux_gen (k := k) hab hα hκ hu hc
  exact ⟨ha₀, hN, θ, hθ_ck1, fun s hs ↦ ⟨(hTB s hs).1, (hTB s hs).2.1⟩⟩

/-- Given a $C^3$ curve on $(a, b)$ ($a < b$) with $\kappa_\alpha > 0$ and
$\langle N_\alpha, u \rangle = c \neq 0$ ($\|u\| = 1$), setting $a_0 = c / \sqrt{1 - c^2}$ gives
$\langle N_\alpha, u \rangle = a_0 / \sqrt{1 + a_0^2}$ and a $C^1$ angle function $\theta$ on
$(a, b)$ satisfying $\langle T_\alpha, u \rangle = -\cos\theta / \sqrt{1 + a_0^2}$ and
$\langle B_\alpha, u \rangle = \sin\theta / \sqrt{1 + a_0^2}$. -/
theorem exists_projAxisAngle_of_inner_principalNormal_eq {α : ℝ → ℝ³} {u : ℝ³}
    {a b c : ℝ} (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) (hu : ‖u‖ = 1)
    (hc0 : c ≠ 0) (hc : ∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = c) :
    let a₀ := c / √(1 - c ^ 2)
    a₀ ≠ 0 ∧ (∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2)) ∧
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2) ∧
          ⟪curveBinormal α s, u⟫ = Real.sin (θ s) / √(1 + a₀ ^ 2) :=
  projAxisAngle_aux (k := 0) hab hα hκ hu hc0 hc

/-- $C^2$ angle extraction for $C^4$ curves with $\langle N_\alpha, u \rangle = c \neq 0$. -/
theorem exists_projAxisAngle_c2_of_inner_principalNormal_eq {α : ℝ → ℝ³} {u : ℝ³}
    {a b c : ℝ} (hab : a < b) (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hκ : ∀ s ∈ Ioo a b, 0 < frenetCurvature α s) (hu : ‖u‖ = 1)
    (hc0 : c ≠ 0) (hc : ∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = c) :
    let a₀ := c / √(1 - c ^ 2)
    a₀ ≠ 0 ∧ (∀ s ∈ Ioo a b, ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2)) ∧
      ∃ θ : ℝ → ℝ, ContDiffOn ℝ 2 θ (Ioo a b) ∧
        ∀ s ∈ Ioo a b,
          ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2) ∧
          ⟪curveBinormal α s, u⟫ = Real.sin (θ s) / √(1 + a₀ ^ 2) :=
  projAxisAngle_aux (k := 1) hab hα hκ hu hc0 hc

/-- Smooth ($C^1$) angle representation on $(a, b)$ for any $C^3$ slant helix (proper or improper):
there exist a unit axis $u$, $a_0 \in \mathbb{R}$, and $C^1$ angle $\theta$ with
$\langle T, u \rangle = -\cos\theta / \sqrt{1+a_0^2}$,
$\langle N, u \rangle = a_0 / \sqrt{1+a_0^2}$,
$\langle B, u \rangle = \sin\theta / \sqrt{1+a_0^2}$, and $a_0^2 + \sin^2\theta \neq 0$. -/
theorem exists_projAxisAngle_of_isSlantHelixOn {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hsl : IsSlantHelixOn α (Ioo a b)) :
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ a₀ : ℝ, ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ (Ioo a b) ∧
      ∀ s ∈ Ioo a b,
        ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2) ∧
        ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2) ∧
        ⟪curveBinormal α s, u⟫ = Real.sin (θ s) / √(1 + a₀ ^ 2) ∧
        a₀ ^ 2 + Real.sin (θ s) ^ 2 ≠ 0 := by
  rw [isSlantHelixOn_iff] at hsl
  rcases hsl with ⟨hκ, u, hu, c, hc⟩
  obtain ⟨hN, θ, hθ_c1, hTB⟩ := projAxisAngle_aux_gen (k := 0) hab hα hκ hu hc
  exact ⟨u, hu, c / √(1 - c ^ 2), θ, hθ_c1, fun s hs ↦
    ⟨(hTB s hs).1, hN s hs, (hTB s hs).2.1, (hTB s hs).2.2⟩⟩

/-- Smooth ($C^1$) angle representation on $(a, b)$ for any $C^3$ proper slant helix: there exist
a unit axis $u$, $a_0 \neq 0$, and $C^1$ angle $\theta$ with
$\langle T, u \rangle = -\cos\theta / \sqrt{1+a_0^2}$,
$\langle N, u \rangle = a_0 / \sqrt{1+a_0^2}$, and
$\langle B, u \rangle = \sin\theta / \sqrt{1+a_0^2}$. -/
theorem exists_projAxisAngle_of_isProperSlantHelixOn {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hsl : IsProperSlantHelixOn α (Ioo a b)) :
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ (Ioo a b) ∧
      ∀ s ∈ Ioo a b,
        ⟪curveTangent α s, u⟫ = -Real.cos (θ s) / √(1 + a₀ ^ 2) ∧
        ⟪principalNormal α s, u⟫ = a₀ / √(1 + a₀ ^ 2) ∧
        ⟪curveBinormal α s, u⟫ = Real.sin (θ s) / √(1 + a₀ ^ 2) := by
  rw [isProperSlantHelixOn_iff] at hsl
  rcases hsl with ⟨hκ, u, hu, c, hc0, hc⟩
  obtain ⟨ha₀, hN, θ, hθ_c1, hTB⟩ :=
    exists_projAxisAngle_of_inner_principalNormal_eq hab hα hκ hu hc0 hc
  exact ⟨u, hu, c / √(1 - c ^ 2), ha₀, θ, hθ_c1, fun s hs ↦
    ⟨(hTB s hs).1, hN s hs, (hTB s hs).2⟩⟩

/-- **Theorem 3.2** (orthogonal projection of a slant helix, Equations (3.1)–(3.2),
`k__resel_slant.tex:146-205`; full interval version covering both proper and improper slant
helices): for any $C^3$ slant helix $\alpha$ on $(a, b)$ ($a < b$), there exist a unit slant axis
$u$, a slant parameter $a_0 \in \mathbb{R}$, and a $C^1$ angle $\theta$ on $(a, b)$ with
$a_0^2 + \sin^2\theta(s) \neq 0$ such that the orthogonal projection
$\alpha_\pi(s) = \alpha(s) - \langle \alpha(s), u \rangle u$ lies in $u^\perp$, has vanishing
torsion, speed $\nu_\pi = \nu \sqrt{a_0^2 + \sin^2\theta}/\sqrt{1+a_0^2}$, signed planar curvature
$\frac{(1+a_0^2)\sin\theta}{(a_0^2+\sin^2\theta)^{3/2}}\kappa$, and Frenet curvature
$\frac{(1+a_0^2)|\sin\theta|}{(a_0^2+\sin^2\theta)^{3/2}}\kappa$. -/
theorem slant_helix_projection {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hsl : IsSlantHelixOn α (Ioo a b)) :
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ a₀ : ℝ, ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ (Ioo a b) ∧
      ∀ s ∈ Ioo a b,
        a₀ ^ 2 + Real.sin (θ s) ^ 2 ≠ 0 ∧
        ⟪curveProjOrth α u s, u⟫ = 0 ∧
        frenetTorsion (curveProjOrth α u) s = 0 ∧
        ‖deriv (curveProjOrth α u) s‖ =
          ‖deriv α s‖ * √(a₀ ^ 2 + Real.sin (θ s) ^ 2) / √(1 + a₀ ^ 2) ∧
        tripleProduct3 (deriv (curveProjOrth α u) s)
            (deriv (deriv (curveProjOrth α u)) s) u /
            ‖deriv (curveProjOrth α u) s‖ ^ 3 =
          (1 + a₀ ^ 2) * Real.sin (θ s) /
            (a₀ ^ 2 + Real.sin (θ s) ^ 2) ^ ((3 : ℝ) / 2) * frenetCurvature α s ∧
        frenetCurvature (curveProjOrth α u) s =
          (1 + a₀ ^ 2) * |Real.sin (θ s)| /
            (a₀ ^ 2 + Real.sin (θ s) ^ 2) ^ ((3 : ℝ) / 2) * frenetCurvature α s := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  obtain ⟨u, hu, a₀, θ, hθ_c1, hcoords⟩ := exists_projAxisAngle_of_isSlantHelixOn hab hα hsl
  refine ⟨u, hu, a₀, θ, hθ_c1, fun s hs ↦ ?_⟩
  have hαs : ContDiffAt ℝ 3 α s := hα.contDiffAt (hopen.mem_nhds hs)
  have hαs2 : ContDiffAt ℝ 2 α s := hαs.of_le (by norm_num)
  have hκs := hsl.frenetCurvature_pos hs
  obtain ⟨hT, _, hB, hden⟩ := hcoords s hs
  exact ⟨hden, curveProjOrth_mem_perp hu s,
    curveProjOrth_torsion_eq_zero hu hαs,
    curveProjOrth_speed_angle hu (hαs.differentiableAt (by norm_num)) hT,
    curveProjOrth_signedCurvature hu hden hαs2 hκs hT hB,
    curveProjOrth_frenetCurvature hu hden hαs2 hκs hT hB⟩

/-- **Theorem 3.2** (proper slant helix specialization, `k__resel_slant.tex:146-205`):
specialization of `slant_helix_projection` to proper slant helices, additionally recording
$a_0 \neq 0$. -/
theorem proper_slant_helix_projection {α : ℝ → ℝ³} {a b : ℝ}
    (hab : a < b) (hα : ContDiffOn ℝ 3 α (Ioo a b))
    (hsl : IsProperSlantHelixOn α (Ioo a b)) :
    ∃ u : ℝ³, ‖u‖ = 1 ∧ ∃ a₀ : ℝ, a₀ ≠ 0 ∧ ∃ θ : ℝ → ℝ, ContDiffOn ℝ 1 θ (Ioo a b) ∧
      ∀ s ∈ Ioo a b,
        ⟪curveProjOrth α u s, u⟫ = 0 ∧
        frenetTorsion (curveProjOrth α u) s = 0 ∧
        ‖deriv (curveProjOrth α u) s‖ =
          ‖deriv α s‖ * √(a₀ ^ 2 + Real.sin (θ s) ^ 2) / √(1 + a₀ ^ 2) ∧
        tripleProduct3 (deriv (curveProjOrth α u) s)
            (deriv (deriv (curveProjOrth α u)) s) u /
            ‖deriv (curveProjOrth α u) s‖ ^ 3 =
          (1 + a₀ ^ 2) * Real.sin (θ s) /
            (a₀ ^ 2 + Real.sin (θ s) ^ 2) ^ ((3 : ℝ) / 2) * frenetCurvature α s ∧
        frenetCurvature (curveProjOrth α u) s =
          (1 + a₀ ^ 2) * |Real.sin (θ s)| /
            (a₀ ^ 2 + Real.sin (θ s) ^ 2) ^ ((3 : ℝ) / 2) * frenetCurvature α s := by
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  obtain ⟨u, hu, a₀, ha₀, θ, hθ_c1, hcoords⟩ :=
    exists_projAxisAngle_of_isProperSlantHelixOn hab hα hsl
  refine ⟨u, hu, a₀, ha₀, θ, hθ_c1, fun s hs ↦ ?_⟩
  have hαs : ContDiffAt ℝ 3 α s := hα.contDiffAt (hopen.mem_nhds hs)
  have hαs2 : ContDiffAt ℝ 2 α s := hαs.of_le (by norm_num)
  have hκs := hsl.frenetCurvature_pos hs
  have hden : a₀ ^ 2 + Real.sin (θ s) ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, _, hB⟩ := hcoords s hs
  exact ⟨curveProjOrth_mem_perp hu s,
    curveProjOrth_torsion_eq_zero hu hαs,
    curveProjOrth_speed_angle hu (hαs.differentiableAt (by norm_num)) hT,
    curveProjOrth_signedCurvature hu hden hαs2 hκs hT hB,
    curveProjOrth_frenetCurvature hu hden hαs2 hκs hT hB⟩

end Papers.arxiv_1308_5532
