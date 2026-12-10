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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_1308_5532.Classification

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Closure, Sabban Indicatrices, and Salkowski Obstructions for Spherical Slant Helices

This module formalizes the remaining Section 4 results (Proposition 4.1, Definition 4.1,
Theorem 4.2, and Remark 4.1) of *On Spherical Slant Helices in Euclidean 3-Space*
(`arXiv:1308.5532`) by Çetin Camcı, Levent Kula, and Mesut Altınok in `EuclideanSpace ℝ (Fin 3)`:

- **Proposition 4.1 (closure / periodicity)**: rational $\sqrt{1 + a^2} / a = p / q$ gives
  positive period $2 \pi q$ (`slantHelixParam_periodic_of_div`, `slantHelixParam_periodic_of_rat`,
  witnessed at $a = 3 / 4$ by `slantHelixParam_periodic_three_quarters`), while irrational
  $\sqrt{1 + a^2} / a$ precludes any nonzero period (`not_periodic_slantHelixParam_of_irrational`).
- **Definition 4.1 and Theorem 4.2 (Sabban frame and Sabban indicatrix)**: right-handed
  orthonormality of the Sabban frame (`sabbanFrame_isRightHanded`), sphericality of $S_\gamma$
  (`sabbanBinormal_isSphericalCurveOn`), explicit curvature, signed torsion, and signed normal
  geodesic curvature of $S_\gamma$ for $\kappa_\gamma > 1$ (`sabbanBinormal_curvature`,
  `sabbanBinormal_torsion`, `sabbanBinormal_normalGeodesicCurvature`), slant-helix preservation
  (`sabbanBinormal_isSlantHelixOn`, `sabbanBinormal_isProperSlantHelixOn`,
  `sabbanBinormal_slantHelixParam_isProperSlantHelixOn`), and sharpness at $\kappa_\gamma \equiv 1$
  (`sabbanBinormal_const_of_curvature_eq_one`).
- **Remark 4.1 (Salkowski and anti-Salkowski obstructions)**: non-existence of spherical proper
  Salkowski curves (`no_spherical_proper_salkowski`) and spherical anti-Salkowski curves
  (`no_spherical_anti_salkowski`), together with the planar great-circle counterexample to the
  unqualified Salkowski wording (`spherical_salkowski_unitCircle3`).

## Main declarations

- `Papers.arxiv_1308_5532.slantHelixParam_periodic_of_div`,
  `Papers.arxiv_1308_5532.slantHelixParam_periodic_of_rat`,
  `Papers.arxiv_1308_5532.slantHelixParam_periodic_three_quarters`,
  `Papers.arxiv_1308_5532.not_periodic_slantHelixParam_of_irrational`.
- `Papers.arxiv_1308_5532.sabbanFrame_isRightHanded`,
  `Papers.arxiv_1308_5532.sabbanBinormal_isSphericalCurveOn`,
  `Papers.arxiv_1308_5532.sabbanBinormal_curvature`,
  `Papers.arxiv_1308_5532.sabbanBinormal_torsion`,
  `Papers.arxiv_1308_5532.sabbanBinormal_normalGeodesicCurvature`,
  `Papers.arxiv_1308_5532.sabbanBinormal_isSlantHelixOn`,
  `Papers.arxiv_1308_5532.sabbanBinormal_isProperSlantHelixOn`,
  `Papers.arxiv_1308_5532.sabbanBinormal_const_of_curvature_eq_one`,
  `Papers.arxiv_1308_5532.sabbanBinormal_slantHelixParam_isProperSlantHelixOn`.
- `Papers.arxiv_1308_5532.no_spherical_proper_salkowski`,
  `Papers.arxiv_1308_5532.no_spherical_anti_salkowski`,
  `Papers.arxiv_1308_5532.spherical_salkowski_unitCircle3`.

## Source correspondence

Corresponds to Section 4 (Proposition 4.1, Definition 4.1, Theorem 4.2, and Remark 4.1,
lines 308–348) of `k__resel_slant.tex` (`arXiv:1308.5532`).

## Formalization notes

- Theorem 4.2 (lines 316–334): the torsion and normal geodesic curvature of the Sabban indicatrix
  carry the orientation sign $-\mathrm{sgn}\langle\gamma, B_\gamma\rangle$, and regularity of
  $S_\gamma$ requires $\kappa_\gamma > 1$ (sharpness at $\kappa_\gamma = 1$ proved in
  `sabbanBinormal_const_of_curvature_eq_one`; smooth sign disproof on `example1CurveRev` proved
  in `Examples.lean`).
- Remark 4.1 (lines 336–348): non-existence of spherical Salkowski curves holds for *proper* slant
  helices ($c \neq 0$), whereas `unitCircle3` is an improper spherical Salkowski curve
  (`spherical_salkowski_unitCircle3`).
-/

public section

open Filter Function InnerProductGeometry Set Topology WithLp
open scoped ContDiff EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_1308_5532

section SphericalSlantProperties

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Helpers -/

private lemma inner_toLp_vec3_pr (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3_pr (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3_pr]; ring

private lemma ite_sgn_pos_pr {x : ℝ} (h : 0 < x) : (if 0 < x then (1 : ℝ) else -1) = 1 := by
  simp [h]

private lemma ite_sgn_neg_pr {x : ℝ} (h : x < 0) : (if 0 < x then (1 : ℝ) else -1) = -1 := by
  simp [not_lt.mpr h.le]

private lemma ite_sgn_nonpos_pr {x : ℝ} (h : ¬ 0 < x) :
    (if 0 < x then (1 : ℝ) else -1) = -1 := by
  simp [h]

private lemma eq_of_hasDerivAt_zero_Ioo_pr {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {a b : ℝ} (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

private lemma mem_uIcc_Ioo_pr {a b t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hs : s ∈ uIcc t₁ t₂) : s ∈ Ioo a b :=
  ⟨lt_of_lt_of_le (lt_min ht₁.1 ht₂.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₁.2 ht₂.2)⟩

private lemma continuousOn_sign_const_on_Ioo_pr {f : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hf_cont : ContinuousOn f (Ioo t₁ t₂)) (hf_ne : ∀ s ∈ Ioo t₁ t₂, f s ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s ∈ Ioo t₁ t₂, (if 0 < f s then (1 : ℝ) else -1) = ε := by
  rcases le_or_gt t₂ t₁ with hle | hlt
  · exact ⟨1, Or.inl rfl, fun _ hs ↦ False.elim (not_lt.mpr hle (hs.1.trans hs.2))⟩
  · let t₀ : ℝ := (t₁ + t₂) / 2
    have ht₀ : t₀ ∈ Ioo t₁ t₂ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    rcases lt_or_gt_of_ne (hf_ne t₀ ht₀) with hneg | hpos
    · refine ⟨-1, Or.inr rfl, fun s hs ↦ ite_sgn_nonpos_pr (not_lt.mpr ?_)⟩
      by_contra hlt'; rw [not_le] at hlt'
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
        (hf_cont.mono fun _ hu ↦ mem_uIcc_Ioo_pr ht₀ hs hu)
        ⟨min_le_iff.mpr (Or.inl hneg.le), le_max_iff.mpr (Or.inr hlt'.le)⟩
      exact hf_ne u (mem_uIcc_Ioo_pr ht₀ hs hu) hu0
    · refine ⟨1, Or.inl rfl, fun s hs ↦ ite_sgn_pos_pr ?_⟩
      by_contra hle'; rw [not_lt] at hle'
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc
        (hf_cont.mono fun _ hu ↦ mem_uIcc_Ioo_pr ht₀ hs hu)
        ⟨min_le_iff.mpr (Or.inr hle'), le_max_iff.mpr (Or.inl hpos.le)⟩
      exact hf_ne u (mem_uIcc_Ioo_pr ht₀ hs hu) hu0

private lemma contDiffAt_cross3_pr {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ cross3 (f s) (g s)) t := by
  have hfi := contDiffAt_euclidean.mp hf; have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_; fin_cases i
  · simpa [cross3_apply_zero] using ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simpa [cross3_apply_one] using ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simpa [cross3_apply_two] using ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma continuousAt_curveBinormal_pr {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContinuousAt (curveBinormal γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 := hd1.derivWithin (m := 1) (by norm_num)
  have hW := contDiffAt_cross3_pr (hd1.of_le (by norm_num)) hd2
  have hW0 : cross3 (deriv γ t) (deriv (deriv γ) t) ≠ 0 := by
    rw [cross3_def]; exact (curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  refine ((hW.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hW0)).smul hW.continuousAt).congr
    (Eventually.of_forall fun s ↦ ?_)
  simp [curveBinormal_eq_crossProduct_deriv, cross3_def]

private lemma continuousAt_frenetCurvature_pr {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    ContinuousAt (frenetCurvature γ) t := by
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκ
  have hd1 := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 := hd1.derivWithin (m := 1) (by norm_num)
  have hW := contDiffAt_cross3_pr (hd1.of_le (by norm_num)) hd2
  refine (hW.continuousAt.norm.div ((hd1.continuousAt.norm).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))).congr (Eventually.of_forall fun s ↦ ?_)
  simp [frenetCurvature_eq_norm_crossProduct_div, cross3_def]

/-! ### Proposition 4.1: Closure for Rational Ratios and Non-Periodicity for Irrational Ratios -/

/-- **Proposition 4.1** (rational periodicity, denominator form, `k__resel_slant.tex:308-310`): if
$\frac{\sqrt{1 + a^2}}{a} = \frac{p}{q}$ for integers $p \in \mathbb{Z}$ and $q \in \mathbb{N}$
with $q > 0$, then `slantHelixParam a A B` is periodic with positive period $2 \pi q$. -/
theorem slantHelixParam_periodic_of_div {a A B : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hω : √(1 + a ^ 2) / a = (p : ℝ) / q) :
    Function.Periodic (slantHelixParam a A B) (2 * Real.pi * q) := by
  intro θ
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hsin_per : Real.sin (θ + 2 * Real.pi * q) = Real.sin θ := by
    rw [show θ + 2 * Real.pi * q = θ + q * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi]
  have hcos_per : Real.cos (θ + 2 * Real.pi * q) = Real.cos θ := by
    rw [show θ + 2 * Real.pi * q = θ + q * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
  have hω_shift : √(1 + a ^ 2) / a * (θ + 2 * Real.pi * q) =
      √(1 + a ^ 2) / a * θ + (p : ℤ) * (2 * Real.pi) := by
    rw [mul_add, hω]; field_simp [hq0]
  have hsin_om : Real.sin (√(1 + a ^ 2) / a * (θ + 2 * Real.pi * q)) =
      Real.sin (√(1 + a ^ 2) / a * θ) := by rw [hω_shift, Real.sin_add_int_mul_two_pi]
  have hcos_om : Real.cos (√(1 + a ^ 2) / a * (θ + 2 * Real.pi * q)) =
      Real.cos (√(1 + a ^ 2) / a * θ) := by rw [hω_shift, Real.cos_add_int_mul_two_pi]
  ext i; fin_cases i <;> simp [hsin_per, hcos_per, hsin_om, hcos_om]

/-- **Proposition 4.1** (rational periodicity, `k__resel_slant.tex:308-310`): if
$\frac{\sqrt{1 + a^2}}{a}$ is rational ($= q \in \mathbb{Q}$), then `slantHelixParam a A B` is
periodic with positive period $2 \pi q.\mathrm{den}$. -/
theorem slantHelixParam_periodic_of_rat {a A B : ℝ} {q : ℚ}
    (hω : √(1 + a ^ 2) / a = (q : ℝ)) :
    Function.Periodic (slantHelixParam a A B) (2 * Real.pi * q.den) :=
  slantHelixParam_periodic_of_div q.pos (by simpa [Rat.cast_def] using hω)

/-- Explicit rational-closure witness: for $a = 3 / 4$, $\frac{\sqrt{1 + a^2}}{a} = \frac{5}{3}$,
so `slantHelixParam (3 / 4) A B` is $6\pi$-periodic. -/
theorem slantHelixParam_periodic_three_quarters (A B : ℝ) :
    Function.Periodic (slantHelixParam (3 / 4) A B) (6 * Real.pi) := by
  have hω : √(1 + (3 / 4 : ℝ) ^ 2) / (3 / 4) = ((5 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) + (3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  intro θ
  simpa [show θ + 6 * Real.pi = θ + 2 * Real.pi * ((3 : ℕ) : ℝ) by ring] using
    slantHelixParam_periodic_of_div (A := A) (B := B) (by decide : 0 < 3) hω θ

/-- **Proposition 4.1** (irrational non-periodicity, `k__resel_slant.tex:308-310`): if $a \neq 0$,
$A^2 + B^2 = 1$, and $\frac{\sqrt{1 + a^2}}{a}$ is irrational, then `slantHelixParam a A B` has no
nonzero period $T$. -/
theorem not_periodic_slantHelixParam_of_irrational {a A B T : ℝ} (ha : a ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = 1) (hirr : Irrational (√(1 + a ^ 2) / a)) (hT : T ≠ 0) :
    ¬ Function.Periodic (slantHelixParam a A B) T := by
  intro hper
  have hper_deriv : ∀ θ, deriv (slantHelixParam a A B) (θ + T) = deriv (slantHelixParam a A B) θ :=
    fun θ ↦ by
      have hdiff : DifferentiableAt ℝ (slantHelixParam a A B) (θ + T) :=
        ((contDiff_slantHelixParam (n := 1) a A B).differentiable one_ne_zero).differentiableAt
      have hs : HasDerivAt (fun s : ℝ ↦ s + T) 1 θ := by
        simpa using (hasDerivAt_id' θ).add_const T
      have hcomp := (hdiff.hasDerivAt.scomp θ hs).deriv
      change deriv (fun s ↦ slantHelixParam a A B (s + T)) θ = _ at hcomp
      rw [funext hper, one_smul] at hcomp; exact hcomp.symm
  have hper_tan : ∀ θ, curveTangent (slantHelixParam a A B) (θ + T) =
      curveTangent (slantHelixParam a A B) θ := fun θ ↦ by
    simp only [curveTangent_def, hper_deriv θ]
  have hper_nor : ∀ θ, principalNormal (slantHelixParam a A B) (θ + T) =
      principalNormal (slantHelixParam a A B) θ := fun θ ↦ by
    have hdiff2 : DifferentiableAt ℝ (deriv (slantHelixParam a A B)) (θ + T) :=
      ((contDiff_slantHelixParam (n := 2) a A B).contDiffAt.derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    have hs : HasDerivAt (fun s : ℝ ↦ s + T) 1 θ := by simpa using (hasDerivAt_id' θ).add_const T
    have hcomp := (hdiff2.hasDerivAt.scomp θ hs).deriv
    change deriv (fun s ↦ deriv (slantHelixParam a A B) (s + T)) θ = _ at hcomp
    have h2 : deriv (deriv (slantHelixParam a A B)) (θ + T) =
        deriv (deriv (slantHelixParam a A B)) θ := by
      rw [← one_smul ℝ (deriv (deriv (slantHelixParam a A B)) (θ + T)), ← hcomp,
        funext hper_deriv]
    simp only [principalNormal_def, curveNormalAccel_def, hper_deriv θ, h2]
  have hreg_pt : ∀ n : ℕ, 1 ≤ n →
      ∃ θ ∈ Ioo (Real.pi / 2) (Real.pi / 2 + 1 / (n : ℝ)),
        Real.sin θ ≠ 0 ∧ paramP a A B θ ≠ 0 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hinv_le : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast hn
    have hnot : ¬ ∀ θ ∈ Ioo (Real.pi / 2) (Real.pi / 2 + 1 / (n : ℝ)), paramP a A B θ = 0 := by
      intro hzero
      let θm : ℝ := Real.pi / 2 + 1 / (2 * (n : ℝ))
      have hθm : θm ∈ Ioo (Real.pi / 2) (Real.pi / 2 + 1 / (n : ℝ)) :=
        ⟨lt_add_of_pos_right _ (div_pos one_pos (mul_pos two_pos hn_pos)), by
          have : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
            rw [div_lt_div_iff₀ (by positivity) hn_pos]; linarith
          dsimp [θm]; linarith⟩
      have hev0 : paramP a A B =ᶠ[nhds θm] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθm] with s hs; exact hzero s hs
      have hderiv0 := (hasDerivAt_paramP a A B θm).unique
        ((hasDerivAt_const θm (0 : ℝ)).congr_of_eventuallyEq hev0)
      have hcos_neg := Real.cos_neg_of_pi_div_two_lt_of_lt hθm.1
        (by linarith [Real.two_le_pi, hθm.2, hinv_le])
      have hQ0 : paramQ a A B θm = 0 :=
        (mul_eq_zero.mp hderiv0).resolve_left (div_ne_zero hcos_neg.ne ha)
      have hsq := paramP_sq_add_paramQ_sq a A B θm
      rw [hzero θm hθm, hQ0, hAB] at hsq; norm_num at hsq
    push Not at hnot
    obtain ⟨θ, hθ, hP⟩ := hnot
    exact ⟨θ, hθ, (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1])
      (by linarith [Real.two_le_pi, hθ.2, hinv_le])).ne', hP⟩
  have hshift_reg : ∀ {θ : ℝ}, Real.sin θ ≠ 0 → paramP a A B θ ≠ 0 →
      Real.sin (θ + T) ≠ 0 ∧ paramP a A B (θ + T) ≠ 0 := fun {θ} hsin hP ↦ by
    have hne : deriv (slantHelixParam a A B) (θ + T) ≠ 0 := by
      rw [hper_deriv θ, deriv_slantHelixParam ha]
      exact smul_ne_zero (mul_ne_zero (div_ne_zero hsin ha) hP)
        (norm_ne_zero_iff.mp (by
          rw [(isRightHandedFrame3_paramFrame a θ).norm_t]; exact one_ne_zero))
    rw [deriv_slantHelixParam ha] at hne
    have hp : Real.sin (θ + T) / a * paramP a A B (θ + T) ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, zero_smul])
    exact ⟨fun h0 ↦ hp (by rw [h0, zero_div, zero_mul]), fun h0 ↦ hp (by rw [h0, mul_zero])⟩
  have hcos_half_pi : |Real.cos (Real.pi / 2 + T)| = |Real.cos (Real.pi / 2)| := by
    let g : ℝ → ℝ := fun t ↦ |Real.cos (t + T)| - |Real.cos t|
    have hg_cont : Continuous g :=
      ((Real.continuous_cos.comp (continuous_id.add continuous_const)).abs).sub
        Real.continuous_cos.abs
    refine sub_eq_zero.mp (by_contradiction fun hne ↦ ?_)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt _ (abs_pos.mpr hne)
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (1 / δ)
    obtain ⟨θ, hθ, hsin, hP⟩ := hreg_pt (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    obtain ⟨hsinT, hPT⟩ := hshift_reg hsin hP
    have hT_coord := congrArg (fun v : ℝ³ ↦ v.ofLp 2) (hper_tan θ)
    rw [(frenet_slantHelixParam ha hsinT hPT).1, (frenet_slantHelixParam ha hsin hP).1] at hT_coord
    simp only [PiLp.smul_apply, smul_eq_mul, frameT_apply_two] at hT_coord
    have habs := congrArg abs hT_coord
    simp only [abs_mul, abs_div, abs_neg] at habs
    have hs1 : |(if 0 < Real.sin (θ + T) / a * paramP a A B (θ + T) then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    have hs2 : |(if 0 < Real.sin θ / a * paramP a A B θ then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    rw [hs1, hs2, one_mul, one_mul] at habs
    have hr0 : |√(1 + a ^ 2)| ≠ 0 := abs_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hgθ : g θ = 0 := sub_eq_zero.mpr ((div_left_inj₀ hr0).mp habs)
    have hdist : dist θ (Real.pi / 2) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ.1)]
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h1 : 1 / ((n + 1 : ℕ) : ℝ) < δ := by
        rw [div_lt_iff₀ hn_pos]; rw [div_lt_iff₀ hδ] at hn_gt
        have hle : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
      linarith [hθ.2]
    have hlt := hδ_lt hdist
    rw [hgθ, Real.dist_eq, zero_sub, abs_neg] at hlt; exact hlt.false
  rw [Real.cos_pi_div_two, abs_zero, abs_eq_zero, add_comm, Real.cos_add_pi_div_two, neg_eq_zero]
    at hcos_half_pi
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hcos_half_pi
  have hm0 : m ≠ 0 := by rintro rfl; apply hT; simpa using hm.symm
  obtain ⟨θ₁, _, hsin₁, hP₁⟩ := hreg_pt 1 le_rfl
  obtain ⟨hsinT₁, hPT₁⟩ := hshift_reg hsin₁ hP₁
  have hN_coord := congrArg (fun v : ℝ³ ↦ v.ofLp 2) (hper_nor θ₁)
  rw [(frenet_slantHelixParam ha hsinT₁ hPT₁).2.2.1,
    (frenet_slantHelixParam ha hsin₁ hP₁).2.2.1] at hN_coord
  simp only [PiLp.smul_apply, smul_eq_mul, frameN_apply_two] at hN_coord
  have har0 : a / √(1 + a ^ 2) ≠ 0 := div_ne_zero ha (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsgn_eq := mul_right_cancel₀ har0 hN_coord
  have hN_frame : frameN a (θ₁ + T) = frameN a θ₁ := by
    have hN := hper_nor θ₁
    rw [(frenet_slantHelixParam ha hsinT₁ hPT₁).2.2.1,
      (frenet_slantHelixParam ha hsin₁ hP₁).2.2.1, hsgn_eq] at hN
    exact smul_right_injective ℝ³ (by split_ifs <;> norm_num) hN
  have hr0 : √(1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcos_om : Real.cos (√(1 + a ^ 2) / a * (θ₁ + T)) =
      Real.cos (√(1 + a ^ 2) / a * θ₁) := by
    have h0 := congrArg (fun v : ℝ³ ↦ v.ofLp 0) hN_frame
    simp only [frameN_apply_zero] at h0
    exact (div_left_inj₀ hr0).mp h0
  have hsin_om : Real.sin (√(1 + a ^ 2) / a * (θ₁ + T)) =
      Real.sin (√(1 + a ^ 2) / a * θ₁) := by
    have h1 := congrArg (fun v : ℝ³ ↦ v.ofLp 1) hN_frame
    simp only [frameN_apply_one] at h1
    exact (div_left_inj₀ hr0).mp h1
  have hcos_one : Real.cos (√(1 + a ^ 2) / a * T) = 1 := by
    calc Real.cos (√(1 + a ^ 2) / a * T)
        = Real.cos (√(1 + a ^ 2) / a * (θ₁ + T) - √(1 + a ^ 2) / a * θ₁) := by ring_nf
      _ = Real.cos (√(1 + a ^ 2) / a * (θ₁ + T)) * Real.cos (√(1 + a ^ 2) / a * θ₁) +
          Real.sin (√(1 + a ^ 2) / a * (θ₁ + T)) * Real.sin (√(1 + a ^ 2) / a * θ₁) :=
        Real.cos_sub _ _
      _ = 1 := by rw [hcos_om, hsin_om, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos_one
  refine hirr.ne_rational (2 * k) m ?_
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  rw [← hm] at hk
  have hk' : √(1 + a ^ 2) / a * ((m : ℝ) * Real.pi) = (k : ℝ) * (2 * Real.pi) := hk.symm
  push_cast; field_simp [hm_real, hpi0] at hk' ⊢; linarith

/-! ### Definition 4.1 & Theorem 4.2: Sabban Frame and Sabban Indicatrix -/

/-- **Definition 4.1** (Sabban frame right-handedness, `k__resel_slant.tex:312-314`): at any
differentiable regular point $t \in (t_1, t_2)$ of a unit-sphere curve $\gamma$, the triple
$(\gamma(t), T_\gamma(t), S_\gamma(t))$ with $S_\gamma(t) = \gamma(t) \times T_\gamma(t)$ is a
right-handed orthonormal frame. -/
theorem sabbanFrame_isRightHanded {γ : ℝ → ℝ³} {t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂)
    (hγ : DifferentiableAt ℝ γ t) (hsph : ∀ s ∈ Ioo t₁ t₂, ‖γ s‖ = 1) (hreg : deriv γ t ≠ 0) :
    IsRightHandedFrame3 (γ t) (curveTangent γ t) (sabbanBinormal γ t) := by
  refine isRightHandedFrame3_sabbanFrame (hsph t ht) hreg ?_
  simpa using inner_sub_curveTangent_eq_zero_of_isSpherical (c := (0 : ℝ³)) ht hγ
    (fun s hs ↦ by simpa using hsph s hs)

/-- The Sabban binormal indicatrix $S_\gamma$ of a regular differentiable unit-sphere curve on
$(t_1, t_2)$ lies on the unit sphere $S^2$. -/
theorem sabbanBinormal_isSphericalCurveOn {γ : ℝ → ℝ³} {t₁ t₂ : ℝ}
    (hγ : ∀ t ∈ Ioo t₁ t₂, DifferentiableAt ℝ γ t)
    (hsph : ∀ t ∈ Ioo t₁ t₂, ‖γ t‖ = 1) (hreg : ∀ t ∈ Ioo t₁ t₂, deriv γ t ≠ 0) :
    IsSphericalCurveOn (sabbanBinormal γ) 1 (Ioo t₁ t₂) :=
  isSphericalCurveOn_iff.mpr ⟨one_pos, 0, fun t ht ↦ by
    simpa using (sabbanFrame_isRightHanded ht (hγ t ht) hsph (hreg t ht)).norm_b⟩

/-- Curvature of the Sabban indicatrix $S_\gamma$ on $(t_1, t_2)$ when $\kappa_\gamma(t) > 1$
(Theorem 4.2 proof, `k__resel_slant.tex:330`). -/
theorem sabbanBinormal_curvature {γ : ℝ → ℝ³} {t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂)
    (hγ : ContDiffOn ℝ 3 γ (Ioo t₁ t₂)) (hsph : ∀ s ∈ Ioo t₁ t₂, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    frenetCurvature (sabbanBinormal γ) t =
      frenetCurvature γ t / √(frenetCurvature γ t ^ 2 - 1) :=
  frenetCurvature_sabbanBinormal ht hγ hsph hκ

/-- Signed torsion of the Sabban indicatrix $S_\gamma$ on $(t_1, t_2)$ when $\kappa_\gamma(t) > 1$
(Theorem 4.2 proof, `k__resel_slant.tex:331`):
$\tau_{S_\gamma}(t) = -\mathrm{sgn}\langle \gamma(t), B_\gamma(t) \rangle \tau_\gamma(t) /
\sqrt{\kappa_\gamma(t)^2 - 1}$. -/
theorem sabbanBinormal_torsion {γ : ℝ → ℝ³} {t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂)
    (hγ : ContDiffOn ℝ 3 γ (Ioo t₁ t₂)) (hsph : ∀ s ∈ Ioo t₁ t₂, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    frenetTorsion (sabbanBinormal γ) t =
      -(if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) * frenetTorsion γ t /
        √(frenetCurvature γ t ^ 2 - 1) :=
  frenetTorsion_sabbanBinormal ht hγ hsph hκ

/-- Exact normal geodesic curvature of the Sabban indicatrix $S_\gamma$ on $(t_1, t_2)$ when
$\kappa_\gamma(t) > 1$ (Theorem 4.2 proof, `k__resel_slant.tex:333`):
$\sigma_{S_\gamma}(t) = -\mathrm{sgn}\langle \gamma(t), B_\gamma(t) \rangle \sigma_\gamma(t)$. -/
theorem sabbanBinormal_normalGeodesicCurvature {γ : ℝ → ℝ³} {t₁ t₂ t : ℝ} (ht : t ∈ Ioo t₁ t₂)
    (hγ : ContDiffOn ℝ 3 γ (Ioo t₁ t₂)) (hsph : ∀ s ∈ Ioo t₁ t₂, ‖γ s‖ = 1)
    (hκ : 1 < frenetCurvature γ t) :
    normalGeodesicCurvature (sabbanBinormal γ) t =
      -(if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) * normalGeodesicCurvature γ t := by
  have hopen : IsOpen (Ioo t₁ t₂) := isOpen_Ioo
  have hγt : ContDiffAt ℝ 3 γ t := hγ.contDiffAt (hopen.mem_nhds ht)
  have hκpos : 0 < frenetCurvature γ t := lt_trans zero_lt_one hκ
  have hκ_cont : ContinuousAt (frenetCurvature γ) t := continuousAt_frenetCurvature_pr hγt hκpos
  have hB_cont : ContinuousAt (fun s ↦ ⟪γ s, curveBinormal γ s⟫) t :=
    hγt.continuousAt.inner (continuousAt_curveBinormal_pr hγt hκpos)
  have hBt_ne : ⟪γ t, curveBinormal γ t⟫ ≠ 0 :=
    inner_curveBinormal_ne_zero_of_unitSphere ht (hγ.of_le (by norm_num)) hsph hκ
  let ε : ℝ := if 0 < ⟪γ t, curveBinormal γ t⟫ then 1 else -1
  have hε_ev : ∀ᶠ s in nhds t, (if 0 < ⟪γ s, curveBinormal γ s⟫ then (1 : ℝ) else -1) = ε := by
    rcases lt_or_gt_of_ne hBt_ne with hlt | hgt
    · filter_upwards [hB_cont.eventually (Iio_mem_nhds hlt)] with s hs
      rw [ite_sgn_neg_pr hs, show ε = -1 from ite_sgn_neg_pr hlt]
    · filter_upwards [hB_cont.eventually (Ioi_mem_nhds hgt)] with s hs
      rw [ite_sgn_pos_pr hs, show ε = 1 from ite_sgn_pos_pr hgt]
  have hev_rat : (fun s ↦ frenetTorsion (sabbanBinormal γ) s /
        frenetCurvature (sabbanBinormal γ) s) =ᶠ[nhds t]
      fun s ↦ -ε * (frenetTorsion γ s / frenetCurvature γ s) := by
    filter_upwards [hopen.mem_nhds ht, hκ_cont.eventually (Ioi_mem_nhds hκ), hε_ev] with
      s hs hsκ hεs
    rw [frenetTorsion_sabbanBinormal hs hγ hsph hsκ,
      frenetCurvature_sabbanBinormal hs hγ hsph hsκ, hεs]
    have hs1 : 0 < frenetCurvature γ s ^ 2 - 1 := by nlinarith
    field_simp [(Real.sqrt_pos.mpr hs1).ne']
  have hdrv_rat : deriv (fun s ↦ frenetTorsion (sabbanBinormal γ) s /
        frenetCurvature (sabbanBinormal γ) s) t =
      -ε * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t := by
    rw [hev_rat.deriv_eq]; dsimp only [ε]; split_ifs
    · simp only [neg_one_mul]
      exact deriv.neg (f := fun s ↦ frenetTorsion γ s / frenetCurvature γ s)
    · simp only [neg_neg, one_mul]
  have hnorm_S := norm_deriv_sabbanBinormal ht (hγ.of_le (by norm_num)) hsph hκ
  have hκ_S := frenetCurvature_sabbanBinormal ht hγ hsph hκ
  have hτ_S := frenetTorsion_sabbanBinormal ht hγ hsph hκ
  have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
  have hk1 : 0 < frenetCurvature γ t ^ 2 - 1 := by nlinarith
  have hsum_S : frenetCurvature (sabbanBinormal γ) t ^ 2 +
      frenetTorsion (sabbanBinormal γ) t ^ 2 =
      (frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) / (frenetCurvature γ t ^ 2 - 1) := by
    rw [hκ_S, hτ_S]
    change (frenetCurvature γ t / √(frenetCurvature γ t ^ 2 - 1)) ^ 2 +
      (-ε * frenetTorsion γ t / √(frenetCurvature γ t ^ 2 - 1)) ^ 2 = _
    rw [div_pow, div_pow, Real.sq_sqrt hk1.le, mul_pow, neg_sq, hε_sq, one_mul, ← add_div]
  have hrt_S : √(frenetCurvature (sabbanBinormal γ) t ^ 2 +
      frenetTorsion (sabbanBinormal γ) t ^ 2) =
      √(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) / √(frenetCurvature γ t ^ 2 - 1) := by
    rw [hsum_S, Real.sqrt_div (by positivity)]
  rw [normalGeodesicCurvature_def, normalGeodesicCurvature_def, hdrv_rat, hnorm_S, hrt_S, hsum_S,
    hκ_S]
  have hsq1 : √(frenetCurvature γ t ^ 2 - 1) ^ 2 = frenetCurvature γ t ^ 2 - 1 :=
    Real.sq_sqrt hk1.le
  obtain ⟨hreg, _⟩ := frenetCurvature_pos_iff.mp hκpos
  have hsum_pos : 0 < frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2 := by positivity
  change (frenetCurvature γ t / √(frenetCurvature γ t ^ 2 - 1)) ^ 2 /
    (‖deriv γ t‖ * √(frenetCurvature γ t ^ 2 - 1) *
      ((frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) / (frenetCurvature γ t ^ 2 - 1)) *
      (√(frenetCurvature γ t ^ 2 + frenetTorsion γ t ^ 2) / √(frenetCurvature γ t ^ 2 - 1))) *
    (-ε * deriv (fun s ↦ frenetTorsion γ s / frenetCurvature γ s) t) = _
  rw [div_pow, show √(frenetCurvature γ t ^ 2 - 1) ^ 2 = frenetCurvature γ t ^ 2 - 1 from hsq1]
  field_simp [(Real.sqrt_pos.mpr hk1).ne', hk1.ne', norm_ne_zero_iff.mpr hreg,
    hsum_pos.ne', (Real.sqrt_pos.mpr hsum_pos).ne']
  dsimp only [ε]; ring

private lemma sabbanBinormal_sign_const {γ : ℝ → ℝ³} {t₁ t₂ : ℝ}
    (hγ : ContDiffOn ℝ 3 γ (Ioo t₁ t₂)) (hsph : ∀ t ∈ Ioo t₁ t₂, ‖γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo t₁ t₂, 1 < frenetCurvature γ t) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ t ∈ Ioo t₁ t₂, (if 0 < ⟪γ t, curveBinormal γ t⟫ then (1 : ℝ) else -1) = ε := by
  refine continuousOn_sign_const_on_Ioo_pr (fun t ht ↦ ?_) (fun t ht ↦
    inner_curveBinormal_ne_zero_of_unitSphere ht (hγ.of_le (by norm_num)) hsph (hκ t ht))
  have hγt := hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)
  exact (hγt.continuousAt.inner
    (continuousAt_curveBinormal_pr hγt (lt_trans zero_lt_one (hκ t ht)))).continuousWithinAt

/-- **Theorem 4.2** (Sabban indicatrix of a spherical slant helix,
`k__resel_slant.tex:316-334`): if $\gamma$ is $C^3$ on $(t_1, t_2)$, lies on the unit sphere $S^2$
with $\kappa_\gamma(t) > 1$ on $(t_1, t_2)$, and is a slant helix on $(t_1, t_2)$, then its Sabban
binormal indicatrix $S_\gamma$ is a slant helix on $(t_1, t_2)$. -/
theorem sabbanBinormal_isSlantHelixOn {γ : ℝ → ℝ³} {t₁ t₂ : ℝ}
    (hγ : ContDiffOn ℝ 3 γ (Ioo t₁ t₂)) (hsph : ∀ t ∈ Ioo t₁ t₂, ‖γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo t₁ t₂, 1 < frenetCurvature γ t) (hsl : IsSlantHelixOn γ (Ioo t₁ t₂)) :
    IsSlantHelixOn (sabbanBinormal γ) (Ioo t₁ t₂) := by
  obtain ⟨ε, _, hε⟩ := sabbanBinormal_sign_const hγ hsph hκ
  obtain ⟨_, u, hu, c, hc⟩ := isSlantHelixOn_iff.mp hsl
  refine isSlantHelixOn_iff.mpr ⟨fun t ht ↦ ?_, u, hu, -ε * c, fun t ht ↦ ?_⟩
  · rw [frenetCurvature_sabbanBinormal ht hγ hsph (hκ t ht)]
    exact div_pos (lt_trans zero_lt_one (hκ t ht))
      (Real.sqrt_pos.mpr (by have := hκ t ht; nlinarith))
  · rw [principalNormal_sabbanBinormal ht hγ hsph (hκ t ht), hε t ht,
      real_inner_smul_left, hc t ht]

/-- **Theorem 4.2** (proper slant helix refinement, `k__resel_slant.tex:316-334`): under the
hypotheses of `sabbanBinormal_isSlantHelixOn`, if $\gamma$ is a proper slant helix on $(t_1, t_2)$,
then $S_\gamma$ is a proper spherical slant helix on $(t_1, t_2)$. -/
theorem sabbanBinormal_isProperSlantHelixOn {γ : ℝ → ℝ³} {t₁ t₂ : ℝ}
    (hγ : ContDiffOn ℝ 3 γ (Ioo t₁ t₂)) (hsph : ∀ t ∈ Ioo t₁ t₂, ‖γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo t₁ t₂, 1 < frenetCurvature γ t)
    (hprop : IsProperSlantHelixOn γ (Ioo t₁ t₂)) :
    IsProperSlantHelixOn (sabbanBinormal γ) (Ioo t₁ t₂) := by
  obtain ⟨ε, hε_eq, hε⟩ := sabbanBinormal_sign_const hγ hsph hκ
  obtain ⟨_, u, hu, c, hc0, hc⟩ := isProperSlantHelixOn_iff.mp hprop
  have hε0 : ε ≠ 0 := by rcases hε_eq with rfl | rfl <;> norm_num
  refine isProperSlantHelixOn_iff.mpr
    ⟨fun t ht ↦ ?_, u, hu, -ε * c, mul_ne_zero (neg_ne_zero.mpr hε0) hc0, fun t ht ↦ ?_⟩
  · rw [frenetCurvature_sabbanBinormal ht hγ hsph (hκ t ht)]
    exact div_pos (lt_trans zero_lt_one (hκ t ht))
      (Real.sqrt_pos.mpr (by have := hκ t ht; nlinarith))
  · rw [principalNormal_sabbanBinormal ht hγ hsph (hκ t ht), hε t ht,
      real_inner_smul_left, hc t ht]

/-- Sharpness of $\kappa_\gamma > 1$ for Sabban indicatrices: if a $C^2$ unit-sphere curve has
$\kappa_\gamma \equiv 1$ on $(t_1, t_2)$, then its Sabban binormal $S_\gamma$ is constant on
$(t_1, t_2)$ and fails to be a slant helix whenever $t_1 < t_2$. -/
theorem sabbanBinormal_const_of_curvature_eq_one {γ : ℝ → ℝ³} {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (hγ : ContDiffOn ℝ 2 γ (Ioo t₁ t₂)) (hsph : ∀ t ∈ Ioo t₁ t₂, ‖γ t‖ = 1)
    (hκ : ∀ t ∈ Ioo t₁ t₂, frenetCurvature γ t = 1) :
    (∀ s t, s ∈ Ioo t₁ t₂ → t ∈ Ioo t₁ t₂ → sabbanBinormal γ s = sabbanBinormal γ t) ∧
      ¬ IsSlantHelixOn (sabbanBinormal γ) (Ioo t₁ t₂) := by
  have hhas : ∀ t ∈ Ioo t₁ t₂, HasDerivAt (sabbanBinormal γ) 0 t := fun t ht ↦ by
    have hκpos : 0 < frenetCurvature γ t := by rw [hκ t ht]; exact one_pos
    have hBsq := inner_curveBinormal_sq_of_unitSphere ht hγ hsph hκpos
    rw [hκ t ht, inv_one, one_pow, sub_self] at hBsq
    simpa [sq_eq_zero_iff.mp hBsq] using hasDerivAt_sabbanBinormal_of_unitSphere ht hγ hsph hκpos
  have hconst : ∀ s t, s ∈ Ioo t₁ t₂ → t ∈ Ioo t₁ t₂ →
      sabbanBinormal γ s = sabbanBinormal γ t :=
    fun s t hs ht ↦ eq_of_hasDerivAt_zero_Ioo_pr hhas hs ht
  refine ⟨hconst, fun hsl ↦ ?_⟩
  let t₀ : ℝ := (t₁ + t₂) / 2
  have ht₀ : t₀ ∈ Ioo t₁ t₂ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hκ0 := hsl.frenetCurvature_pos ht₀
  have hev : sabbanBinormal γ =ᶠ[nhds t₀] fun _ ↦ sabbanBinormal γ t₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs; exact hconst s t₀ hs ht₀
  have hd0 : deriv (sabbanBinormal γ) t₀ = 0 := by rw [hev.deriv_eq, deriv_const]
  rw [frenetCurvature_def, hd0, norm_zero, sq, zero_mul, inv_zero, zero_mul] at hκ0
  exact lt_irrefl 0 hκ0

/-- Sabban indicatrix preservation for `slantHelixParam a A B`: when $a \neq 0$, $A^2 + B^2 = 1$,
and $\sin\theta$, $P(\theta)$, and $Q(\theta)$ are all nonzero on $(t_1, t_2)$,
`sabbanBinormal (slantHelixParam a A B)` is a proper spherical slant helix on $(t_1, t_2)$. -/
theorem sabbanBinormal_slantHelixParam_isProperSlantHelixOn {a A B t₁ t₂ : ℝ} (ha : a ≠ 0)
    (hAB : A ^ 2 + B ^ 2 = 1) (hsin : ∀ θ ∈ Ioo t₁ t₂, Real.sin θ ≠ 0)
    (hP : ∀ θ ∈ Ioo t₁ t₂, paramP a A B θ ≠ 0)
    (hQ : ∀ θ ∈ Ioo t₁ t₂, paramQ a A B θ ≠ 0) :
    IsProperSlantHelixOn (sabbanBinormal (slantHelixParam a A B)) (Ioo t₁ t₂) := by
  refine sabbanBinormal_isProperSlantHelixOn (contDiff_slantHelixParam a A B).contDiffOn
    (fun θ _ ↦ norm_slantHelixParam hAB θ) (fun θ hθ ↦ ?_)
    (isProperSlantHelixOn_slantHelixParam ha hsin hP)
  rw [(frenet_slantHelixParam ha (hsin θ hθ) (hP θ hθ)).2.1]
  have hPQ : paramP a A B θ ^ 2 + paramQ a A B θ ^ 2 = 1 := by
    rw [paramP_sq_add_paramQ_sq, hAB]
  have hP_sq_lt : paramP a A B θ ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero (hQ θ hθ)]
  have hP_abs_lt : |paramP a A B θ| < 1 := by
    rw [← sq_abs] at hP_sq_lt; nlinarith [abs_nonneg (paramP a A B θ)]
  exact one_lt_inv_iff₀.mpr ⟨abs_pos.mpr (hP θ hθ), hP_abs_lt⟩

/-! ### Remark 4.1: Spherical Salkowski and Anti-Salkowski Obstructions -/

/-- **Remark 4.1** (non-existence of spherical proper Salkowski curves,
`k__resel_slant.tex:336-348`): no $C^4$ spherical curve on $(a, b)$ ($a < b$) with constant unit
curvature $\kappa_\gamma = 1$ can be a proper slant helix. -/
theorem no_spherical_proper_salkowski {γ : ℝ → ℝ³} {a b r : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 4 γ (Ioo a b)) (hsph : IsSphericalCurveOn γ r (Ioo a b))
    (hκ : ∀ t ∈ Ioo a b, frenetCurvature γ t = 1) :
    ¬ IsProperSlantHelixOn γ (Ioo a b) := by
  obtain ⟨hr, hc⟩ := isSphericalCurveOn_iff.mp hsph
  exact fun hprop ↦
    not_exists_sphere_of_isProperSlantHelix_curvature_one hab hγ hprop hκ ⟨r, hr, hc⟩

/-- **Remark 4.1** (non-existence of spherical anti-Salkowski curves,
`k__resel_slant.tex:336-348`): no $C^4$ slant helix on $(a, b)$ ($a < b$) with constant unit
torsion $\tau_\gamma = 1$ can lie on any sphere. -/
theorem no_spherical_anti_salkowski {γ : ℝ → ℝ³} {a b r : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 4 γ (Ioo a b)) (hsph : IsSphericalCurveOn γ r (Ioo a b))
    (hτ : ∀ t ∈ Ioo a b, frenetTorsion γ t = 1) :
    ¬ IsSlantHelixOn γ (Ioo a b) := by
  obtain ⟨hr, hc⟩ := isSphericalCurveOn_iff.mp hsph
  exact fun hsl ↦ not_exists_sphere_of_isSlantHelix_torsion_one hab hγ hsl hτ ⟨r, hr, hc⟩

/-- **Improper spherical Salkowski witness**: `InnerProductGeometry.unitCircle3` is $C^\infty$,
lies on the unit sphere $S^2$, has $\kappa \equiv 1$, and is a Salkowski curve (an improper slant
helix with $c = 0$ and axis $e_3$). -/
theorem spherical_salkowski_unitCircle3 :
    ContDiff ℝ ⊤ unitCircle3 ∧ IsSphericalCurveOn unitCircle3 1 univ ∧
      IsSalkowskiCurveOn unitCircle3 univ := by
  refine ⟨contDiff_unitCircle3, isSphericalCurveOn_iff.mpr ⟨one_pos, 0, fun t _ ↦ ?_⟩,
    isSalkowskiCurveOn_unitCircle3 univ⟩
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  simp only [sub_zero, one_pow, unitCircle3_def, norm_sq_toLp_vec3_pr]
  linear_combination Real.cos_sq_add_sin_sq t

end SphericalSlantProperties

end Papers.arxiv_1308_5532
