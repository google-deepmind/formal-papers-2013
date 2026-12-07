module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v2), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1306_5879.LimitGeometries

import Mathlib.Tactic

/-!
# Affine Renormalization Transition Maps and Conjugation Identity

This module constructs the invertible affine renormalization transition maps
$F^{\underline{\theta} a_1} : I(a_1) \to k^{\underline{\theta}}(I(\theta_0, a_1))$ of a
`TypeSigmaExpandingMap B`, proves continuity in $\underline{\theta} \in \Sigma^-$, proves the
Moreira–Yoccoz conjugation identity
$k^{\underline{\theta}} \circ f_{\theta_0, a_1} = F^{\underline{\theta} a_1} \circ
k^{\underline{\theta} a_1}$, and derives the Section 3 affine formula
$F^{\underline{\theta} a_1}(x) = \frac{1}{p} x - \frac{q}{p}$, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.transitionAffineSlope`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.transitionAffine`: affine transition maps
  $F^{\underline{\theta} a_1} : I(a_1) \to k^{\underline{\theta}}(I(\theta_0, a_1))$ with
  nonzero slope, continuity in $\underline{\theta}$, and exact image identity.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitGeom_comp_invBranch_eq_transitionAffine`:
  fundamental Moreira–Yoccoz renormalization equation
  $k^{\underline{\theta}} \circ f_{\theta_0, a_1} = F^{\underline{\theta} a_1} \circ
  k^{\underline{\theta} a_1}$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.transitionAffine_eq_of_isAffine`: Section 3
  explicit formula $F^{\underline{\theta}\theta_1}(x) = \frac{1}{p} x - \frac{q}{p}$ in both
  orientations.

## Source correspondence

* Section 2, Part 1 (`H.tex`, lines 239–240): affine transition maps $F^{\underline{\theta} a_1}$
  using the Moreira–Yoccoz target $k^{\underline{\theta}}(I(\theta_0, a_1))$.
* Section 3, Part 1 (`H.tex`, lines 276–308): explicit formula
  $F^{\underline{\theta}\theta_1}(x) = \frac{1}{p} x - \frac{q}{p}$ for affine expanding maps in
  both orientations.

## Formalization Notes

See `SourceErrata.lean` and `README.md` (`## Formalization Notes`) for the nonlinear target
$k^{\underline{\theta}}(I(\theta_0, a_1))$ vs. raw $I(\theta_0, a_1)$ in Section 2
(`H.tex`, lines 239–240).
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set intervalIntegral
open scoped NNReal ENNReal Topology Affine

namespace TypeSigmaExpandingMap

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

/-- Slope of the affine renormalization transition map
$F^{\underline{\theta} a_1} : I(a_1) \to k^{\underline{\theta}}(I(\theta_0, a_1))$. -/
noncomputable def transitionAffineSlope (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) : ℝ :=
  let e : B := ⟨(thetaZero θ, a₁), h⟩
  (g.limitGeom θ (g.invBranch e (g.baseRight a₁)) -
      g.limitGeom θ (g.invBranch e (g.baseLeft a₁))) / g.baseLength a₁

lemma transitionAffineSlope_def (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) :
    g.transitionAffineSlope θ a₁ h =
      (g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseRight a₁)) -
        g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseLeft a₁))) /
      g.baseLength a₁ := rfl

lemma transitionAffineSlope_ne_zero (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) : g.transitionAffineSlope θ a₁ h ≠ 0 := by
  let e : B := ⟨(thetaZero θ, a₁), h⟩
  have hle : g.baseLeft a₁ ≤ g.baseRight a₁ := (g.lt_base a₁).le
  have hL : g.invBranch e (g.baseLeft a₁) ∈ g.baseInterval (thetaZero θ) :=
    g.sub_subset_base e (g.mapsTo_invBranch e (left_mem_Icc.mpr hle))
  have hR : g.invBranch e (g.baseRight a₁) ∈ g.baseInterval (thetaZero θ) :=
    g.sub_subset_base e (g.mapsTo_invBranch e (right_mem_Icc.mpr hle))
  have hne : g.limitGeom θ (g.invBranch e (g.baseRight a₁)) -
      g.limitGeom θ (g.invBranch e (g.baseLeft a₁)) ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ (g.lt_base a₁).ne'
      ((g.bijOn_invBranch e).injOn (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
        ((g.strictMonoOn_limitGeom θ).injOn hR hL heq))
  exact div_ne_zero hne (g.baseLength_pos a₁).ne'

/-- Affine renormalization transition map
$F^{\underline{\theta} a_1} : I(a_1) \to k^{\underline{\theta}}(I(\theta_0, a_1))$. -/
noncomputable def transitionAffine (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) : ℝ →ᵃ[ℝ] ℝ :=
  { toFun := fun x ↦ g.transitionAffineSlope θ a₁ h * (x - g.baseLeft a₁) +
      g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseLeft a₁))
    linear := (g.transitionAffineSlope θ a₁ h) • LinearMap.id
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring }

@[simp, grind =] lemma transitionAffine_apply (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) (x : ℝ) :
    g.transitionAffine θ a₁ h x = g.transitionAffineSlope θ a₁ h * (x - g.baseLeft a₁) +
      g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseLeft a₁)) := rfl

lemma transitionAffine_baseLeft (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) :
    g.transitionAffine θ a₁ h (g.baseLeft a₁) =
      g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseLeft a₁)) := by simp

lemma transitionAffine_baseRight (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) :
    g.transitionAffine θ a₁ h (g.baseRight a₁) =
      g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseRight a₁)) := by
  rw [transitionAffine_apply, transitionAffineSlope_def, ← baseLength_def,
    div_mul_cancel₀ _ (g.baseLength_pos a₁).ne']
  ring

theorem continuous_transitionAffineSlope (g : TypeSigmaExpandingMap B) (a₀ a₁ : A)
    (h : (a₀, a₁) ∈ B) :
    Continuous (fun θ : {θ : LeftShiftSpace B // thetaZero θ = a₀} ↦
      g.transitionAffineSlope θ.1 a₁ (θ.2.symm ▸ h)) := by
  let e : B := ⟨(a₀, a₁), h⟩
  have hle : g.baseLeft a₁ ≤ g.baseRight a₁ := (g.lt_base a₁).le
  have hL : g.invBranch e (g.baseLeft a₁) ∈ g.baseInterval a₀ :=
    g.sub_subset_base e (g.mapsTo_invBranch e (left_mem_Icc.mpr hle))
  have hR : g.invBranch e (g.baseRight a₁) ∈ g.baseInterval a₀ :=
    g.sub_subset_base e (g.mapsTo_invBranch e (right_mem_Icc.mpr hle))
  refine Continuous.div_const (Continuous.sub ?_ ?_) (g.baseLength a₁)
  · refine (g.continuous_limitGeom_eval hR).congr fun θ ↦ ?_; congr 1
    exact congrArg (fun e' ↦ g.invBranch e' (g.baseRight a₁))
      (Subtype.ext (Prod.ext θ.2.symm rfl))
  · refine (g.continuous_limitGeom_eval hL).congr fun θ ↦ ?_; congr 1
    exact congrArg (fun e' ↦ g.invBranch e' (g.baseLeft a₁))
      (Subtype.ext (Prod.ext θ.2.symm rfl))

theorem continuous_transitionAffine_baseLeft (g : TypeSigmaExpandingMap B) (a₀ a₁ : A)
    (h : (a₀, a₁) ∈ B) :
    Continuous (fun θ : {θ : LeftShiftSpace B // thetaZero θ = a₀} ↦
      g.transitionAffine θ.1 a₁ (θ.2.symm ▸ h) (g.baseLeft a₁)) := by
  let e : B := ⟨(a₀, a₁), h⟩
  have hL : g.invBranch e (g.baseLeft a₁) ∈ g.baseInterval a₀ :=
    g.sub_subset_base e (g.mapsTo_invBranch e (left_mem_Icc.mpr (g.lt_base a₁).le))
  refine (g.continuous_limitGeom_eval hL).congr fun θ ↦ ?_
  rw [transitionAffine_baseLeft]
  exact congrArg (fun e' ↦ g.limitGeom θ.1 (g.invBranch e' (g.baseLeft a₁)))
    (Subtype.ext (Prod.ext θ.2.symm rfl))

theorem image_transitionAffine (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) :
    g.transitionAffine θ a₁ h '' g.baseInterval a₁ =
      g.limitGeom θ '' g.subInterval ⟨(thetaZero θ, a₁), h⟩ := by
  let e : B := ⟨(thetaZero θ, a₁), h⟩
  have hle : g.baseLeft a₁ ≤ g.baseRight a₁ := (g.lt_base a₁).le
  have hcont_aff : ContinuousOn (g.transitionAffine θ a₁ h) (g.baseInterval a₁) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const).continuousOn
  have hL_sub : g.invBranch e (g.baseLeft a₁) ∈ g.baseInterval (thetaZero θ) :=
    g.sub_subset_base e (g.mapsTo_invBranch e (left_mem_Icc.mpr hle))
  have hR_sub : g.invBranch e (g.baseRight a₁) ∈ g.baseInterval (thetaZero θ) :=
    g.sub_subset_base e (g.mapsTo_invBranch e (right_mem_Icc.mpr hle))
  rw [(g.image_invBranch_baseInterval e).symm, ← image_comp]
  have hcont_comp : ContinuousOn (g.limitGeom θ ∘ g.invBranch e) (g.baseInterval a₁) :=
    (g.continuousOn_limitGeom θ).comp (g.continuousOn_invBranch e)
      (fun _ hx ↦ g.sub_subset_base e (g.mapsTo_invBranch e hx))
  rcases g.strictMonoOn_or_strictAntiOn_invBranch e with hmono | hanti
  · have hslope_pos : 0 < g.transitionAffineSlope θ a₁ h := by
      rw [transitionAffineSlope_def]
      exact div_pos (sub_pos.mpr ((g.strictMonoOn_limitGeom θ) hL_sub hR_sub
        (hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (g.lt_base a₁))))
        (g.baseLength_pos a₁)
    have hm1 : MonotoneOn (g.transitionAffine θ a₁ h) (g.baseInterval a₁) := by
      intro x _ y _ hxy; rw [transitionAffine_apply, transitionAffine_apply]; nlinarith
    have hm2 : MonotoneOn (g.limitGeom θ ∘ g.invBranch e) (g.baseInterval a₁) :=
      fun x hx y hy hxy ↦ (g.strictMonoOn_limitGeom θ).monotoneOn
        (g.sub_subset_base e (g.mapsTo_invBranch e hx))
        (g.sub_subset_base e (g.mapsTo_invBranch e hy)) (hmono.monotoneOn hx hy hxy)
    rw [baseInterval_def, hcont_aff.image_Icc_of_monotoneOn hle hm1,
      hcont_comp.image_Icc_of_monotoneOn hle hm2, g.transitionAffine_baseLeft,
      g.transitionAffine_baseRight]; rfl
  · have hslope_neg : g.transitionAffineSlope θ a₁ h < 0 := by
      rw [transitionAffineSlope_def]
      exact div_neg_of_neg_of_pos (sub_neg.mpr ((g.strictMonoOn_limitGeom θ) hR_sub hL_sub
        (hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (g.lt_base a₁))))
        (g.baseLength_pos a₁)
    have ha1 : AntitoneOn (g.transitionAffine θ a₁ h) (g.baseInterval a₁) := by
      intro x _ y _ hxy; rw [transitionAffine_apply, transitionAffine_apply]; nlinarith
    have ha2 : AntitoneOn (g.limitGeom θ ∘ g.invBranch e) (g.baseInterval a₁) :=
      fun x hx y hy hxy ↦ (g.strictMonoOn_limitGeom θ).monotoneOn
        (g.sub_subset_base e (g.mapsTo_invBranch e hy))
        (g.sub_subset_base e (g.mapsTo_invBranch e hx)) (hanti.antitoneOn hx hy hxy)
    rw [baseInterval_def, hcont_aff.image_Icc_of_antitoneOn hle ha1,
      hcont_comp.image_Icc_of_antitoneOn hle ha2, g.transitionAffine_baseLeft,
      g.transitionAffine_baseRight]; rfl

private lemma limitLogDeriv_appendRight_eq (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) {x : ℝ}
    (hx : x ∈ g.baseInterval a₁) :
    g.limitLogDeriv (appendRight θ a₁ h) x =
      (Real.log |derivWithin (g.invBranch ⟨(thetaZero θ, a₁), h⟩) (g.baseInterval a₁) x| -
        Real.log |derivWithin (g.invBranch ⟨(thetaZero θ, a₁), h⟩) (g.baseInterval a₁)
          (g.baseLeft a₁)|) +
      (g.limitLogDeriv θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ x) -
        g.limitLogDeriv θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ (g.baseLeft a₁))) := by
  let θ' := appendRight θ a₁ h
  let e : B := ⟨(thetaZero θ, a₁), h⟩
  have hL1 : g.baseLeft a₁ ∈ g.baseInterval a₁ := left_mem_Icc.mpr (g.lt_base a₁).le
  have hfx : g.invBranch e x ∈ g.baseInterval (thetaZero θ) :=
    g.sub_subset_base e (g.mapsTo_invBranch e hx)
  have hfL : g.invBranch e (g.baseLeft a₁) ∈ g.baseInterval (thetaZero θ) :=
    g.sub_subset_base e (g.mapsTo_invBranch e hL1)
  have hsum_θ' := g.summable_limitGeomStep θ' (by simpa [θ'] using hx)
  have hsum_fx := g.summable_limitGeomStep θ hfx
  have hsum_fL := g.summable_limitGeomStep θ hfL
  rw [limitLogDeriv_def, hsum_θ'.tsum_eq_zero_add, limitLogDeriv_def, limitLogDeriv_def,
    ← hsum_fx.tsum_sub hsum_fL]
  have h0 : g.limitGeomStep θ' 0 x =
      Real.log |derivWithin (g.invBranch e) (g.baseInterval a₁) x| -
        Real.log |derivWithin (g.invBranch e) (g.baseInterval a₁) (g.baseLeft a₁)| := by
    have hw0 : thetaSuffix θ' 0 = AdmissibleWord.nil B a₁ := by simp [θ']
    have he0 : (⟨(thetaSuffix θ' 1 0, thetaSuffix θ' 1 1),
        (thetaSuffix θ' 1).step_mem 0⟩ : B) = e := by
      have ha : thetaSuffix θ' 1 0 = thetaZero θ := by
        rw [thetaSuffix_apply, appendRight_def]; split_ifs with hz
        · exfalso; revert hz; decide
        · rw [thetaZero_def]; exact congrArg _ (Subtype.ext (by simp))
      have hb : thetaSuffix θ' 1 1 = a₁ := by
        rw [thetaSuffix_apply, appendRight_def]; split_ifs with hz
        · rfl
        · exfalso; revert hz; decide
      exact Subtype.ext (Prod.ext ha hb)
    rw [limitGeomStep_def]
    simp only [θ', hw0, wordInvBranch_zero_apply, thetaZero_appendRight, he0]
    rfl
  have hstep : ∀ n : ℕ, g.limitGeomStep θ' (n + 1) x =
      g.limitGeomStep θ n (g.invBranch e x) -
        g.limitGeomStep θ n (g.invBranch e (g.baseLeft a₁)) := fun n ↦ by
    have he_eq : (⟨(thetaSuffix θ' (n + 2) 0, thetaSuffix θ' (n + 2) 1),
          (thetaSuffix θ' (n + 2)).step_mem 0⟩ : B) =
        ⟨(thetaSuffix θ (n + 1) 0, thetaSuffix θ (n + 1) 1),
          (thetaSuffix θ (n + 1)).step_mem 0⟩ := by
      have ha : thetaSuffix θ' (n + 2) 0 = thetaSuffix θ (n + 1) 0 := by
        rw [thetaSuffix_apply, thetaSuffix_apply, appendRight_def]; split_ifs with hz
        · exfalso; revert hz; dsimp; omega
        · exact congrArg _ (Subtype.ext (by dsimp; omega))
      have hb : thetaSuffix θ' (n + 2) 1 = thetaSuffix θ (n + 1) 1 := by
        rw [thetaSuffix_apply, thetaSuffix_apply, appendRight_def]; split_ifs with hz
        · exfalso; revert hz; dsimp
          rw [Int.emod_eq_of_lt zero_le_one (by omega)]; omega
        · refine congrArg _ (Subtype.ext ?_); dsimp
          rw [Int.emod_eq_of_lt zero_le_one (by omega), Int.emod_eq_of_lt zero_le_one (by omega)]
          omega
      exact Subtype.ext (Prod.ext ha hb)
    have hcomp_val : ∀ y : ℝ,
        g.wordInvBranch (thetaSuffix θ' (n + 1)) y =
          g.wordInvBranch (thetaSuffix θ n) (g.invBranch e y) := fun y ↦ by
      rw [g.wordInvBranch_init_comp (thetaSuffix θ' (n + 1)),
        thetaSuffix_succ_appendRight θ a₁ h n]
      have hlast : (⟨(thetaSuffix θ' (n + 1) (Fin.last n).castSucc,
            thetaSuffix θ' (n + 1) (Fin.last n).succ),
          (thetaSuffix θ' (n + 1)).step_mem (Fin.last n)⟩ : B) = e := by
        have ha : thetaSuffix θ' (n + 1) (Fin.last n).castSucc = thetaZero θ := by
          rw [thetaSuffix_apply, appendRight_def]
          have hne : (⟨(((Fin.last n).castSucc.val : ℤ) - ((n + 1 : ℕ) : ℤ)),
              by simp [Fin.val_castSucc]⟩ : {z : ℤ // z ≤ 0}).1 ≠ 0 := by
            simp [Fin.val_castSucc]
          rw [dite_eq_right hne, thetaZero_def]
          exact congrArg _ (Subtype.ext (by simp [Fin.val_castSucc]))
        have hb : thetaSuffix θ' (n + 1) (Fin.last n).succ = a₁ := by
          rw [thetaSuffix_apply, appendRight_def]
          have heq : (⟨(((Fin.last n).succ.val : ℤ) - ((n + 1 : ℕ) : ℤ)),
              by simp⟩ : {z : ℤ // z ≤ 0}).1 = 0 := by simp
          rw [dite_eq_left heq]
        exact Subtype.ext (Prod.ext ha hb)
      rw [hlast]; rfl
    simp only [limitGeomStep_def, θ', thetaZero_appendRight, he_eq, hcomp_val]
    have h1 : thetaSuffix θ' (n + 2) 1 = thetaSuffix θ (n + 1) 1 := by
      have := congrArg (fun p : B ↦ p.1.2) he_eq; simpa using this
    rw [h1]; ring
  rw [h0]; simp_rw [hstep]; rfl

/-- Fundamental Moreira–Yoccoz conjugation identity
$k^{\underline{\theta}} \circ f_{\theta_0, a_1} = F^{\underline{\theta} a_1} \circ
k^{\underline{\theta} a_1}$ on $I(a_1)$. -/
theorem limitGeom_comp_invBranch_eq_transitionAffine (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) {x : ℝ}
    (hx : x ∈ g.baseInterval a₁) :
    g.limitGeom θ (g.invBranch ⟨(thetaZero θ, a₁), h⟩ x) =
      g.transitionAffine θ a₁ h (g.limitGeom (appendRight θ a₁ h) x) := by
  classical
  let θ' := appendRight θ a₁ h
  let e : B := ⟨(thetaZero θ, a₁), h⟩
  have hle : g.baseLeft a₁ ≤ g.baseRight a₁ := (g.lt_base a₁).le
  have hL1 : g.baseLeft a₁ ∈ g.baseInterval a₁ := left_mem_Icc.mpr hle
  have hR1 : g.baseRight a₁ ∈ g.baseInterval a₁ := right_mem_Icc.mpr hle
  have hfx_sub : ∀ y ∈ g.baseInterval a₁, g.invBranch e y ∈ g.baseInterval (thetaZero θ) :=
    fun y hy ↦ g.sub_subset_base e (g.mapsTo_invBranch e hy)
  have h_dens : ∀ y ∈ g.baseInterval a₁,
      g.limitDensity θ' y =
        (g.limitDensity θ (g.invBranch e y) *
            |derivWithin (g.invBranch e) (g.baseInterval a₁) y|) /
          (g.limitDensity θ (g.invBranch e (g.baseLeft a₁)) *
            |derivWithin (g.invBranch e) (g.baseInterval a₁) (g.baseLeft a₁)|) := fun y hy ↦ by
    rw [limitDensity_def, g.limitLogDeriv_appendRight_eq θ a₁ h hy, Real.exp_add, Real.exp_sub,
      Real.exp_sub]
    have hd_y := g.minContractionRate_pos.trans_le (g.abs_derivWithin_invBranch_bounds e hy).1
    have hd_L := g.minContractionRate_pos.trans_le (g.abs_derivWithin_invBranch_bounds e hL1).1
    rw [Real.exp_log hd_y, Real.exp_log hd_L, ← limitDensity_def, ← limitDensity_def]; ring
  set σ : ℝ := if ∀ y ∈ g.baseInterval a₁,
      0 < derivWithin (g.invBranch e) (g.baseInterval a₁) y then 1 else -1
  have hσ_abs : ∀ y ∈ g.baseInterval a₁,
      derivWithin (g.invBranch e) (g.baseInterval a₁) y =
        σ * |derivWithin (g.invBranch e) (g.baseInterval a₁) y| := by
    have hsign : (∀ y ∈ g.baseInterval a₁,
          0 < derivWithin (g.invBranch e) (g.baseInterval a₁) y) ∨
        (∀ y ∈ g.baseInterval a₁,
          derivWithin (g.invBranch e) (g.baseInterval a₁) y < 0) := by
      rcases g.strictMonoOn_or_strictAntiOn_invBranch e with hm | ha
      · left; intro y hy
        exact lt_of_le_of_ne (hm.monotoneOn.derivWithin_nonneg)
          (abs_pos.mp (g.minContractionRate_pos.trans_le
            (g.abs_derivWithin_invBranch_bounds e hy).1)).symm
      · right; intro y hy
        exact lt_of_le_of_ne (ha.antitoneOn.derivWithin_nonpos)
          (abs_pos.mp (g.minContractionRate_pos.trans_le
            (g.abs_derivWithin_invBranch_bounds e hy).1))
    rcases hsign with hp | hn
    · intro y hy; dsimp [σ]
      rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hp h0, one_mul, abs_of_pos (hp y hy)]
    · intro y hy
      have hnot : ¬ ∀ z ∈ g.baseInterval a₁,
          0 < derivWithin (g.invBranch e) (g.baseInterval a₁) z :=
        fun h0 ↦ (hn y hy).not_gt (h0 y hy)
      dsimp [σ]
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnot, neg_one_mul, abs_of_neg (hn y hy), neg_neg]
  set c0 := g.limitDensity θ (g.invBranch e (g.baseLeft a₁)) *
    |derivWithin (g.invBranch e) (g.baseInterval a₁) (g.baseLeft a₁)|
  set C1 := (g.baseLength (thetaZero θ) / g.limitGeomNorm θ) * σ * c0
  set C2 := g.transitionAffineSlope θ a₁ h * (g.baseLength a₁ / g.limitGeomNorm θ')
  let L : ℝ → ℝ := fun y ↦ g.limitGeom θ (g.invBranch e y)
  let R : ℝ → ℝ := fun y ↦ g.transitionAffine θ a₁ h (g.limitGeom θ' y)
  have hL_deriv : ∀ y ∈ g.baseInterval a₁,
      HasDerivWithinAt L (C1 * g.limitDensity θ' y) (g.baseInterval a₁) y := fun y hy ↦ by
    have h1 := g.hasDerivWithinAt_limitGeom θ (hfx_sub y hy)
    have h2 : HasDerivWithinAt (g.invBranch e)
        (derivWithin (g.invBranch e) (g.baseInterval a₁) y) (g.baseInterval a₁) y := by
      rw [g.derivWithin_invBranch e hy]; exact g.hasDerivWithinAt_invBranch e hy
    have hc := h1.comp y h2 (fun z hz ↦ hfx_sub z hz)
    have hd_L_ne : |derivWithin (g.invBranch e) (g.baseInterval a₁) (g.baseLeft a₁)| ≠ 0 :=
      (g.minContractionRate_pos.trans_le (g.abs_derivWithin_invBranch_bounds e hL1).1).ne'
    have hρ_ne : g.limitDensity θ (g.invBranch e (g.baseLeft a₁)) ≠ 0 :=
      (g.limitDensity_pos _ _).ne'
    have hc0 : c0 ≠ 0 := mul_ne_zero hρ_ne hd_L_ne
    have hN_ne : g.limitGeomNorm θ ≠ 0 := (g.limitGeomNorm_pos θ).ne'
    have hval : (g.baseLength (thetaZero θ) * g.limitDensity θ (g.invBranch e y) /
          g.limitGeomNorm θ) * derivWithin (g.invBranch e) (g.baseInterval a₁) y =
        C1 * g.limitDensity θ' y := by
      rw [hσ_abs y hy, h_dens y hy]; dsimp [C1, c0]
      field_simp [hc0, hd_L_ne, hρ_ne, hN_ne]
    exact hval ▸ hc
  have hC1_int : ∀ y ∈ g.baseInterval a₁,
      L y - L (g.baseLeft a₁) = C1 * ∫ t in g.baseLeft a₁..y, g.limitDensity θ' t := fun y hy ↦ by
    have hint_diff : ∀ t ∈ Ioo (g.baseLeft a₁) y,
        HasDerivWithinAt L (C1 * g.limitDensity θ' t) (Ioi t) t := fun t ht ↦
      (hL_deriv t ⟨ht.1.le, ht.2.le.trans hy.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2)))
    have hcont_L : ContinuousOn L (Icc (g.baseLeft a₁) y) :=
      ((g.continuousOn_limitGeom θ).comp (g.continuousOn_invBranch e)
        (fun z hz ↦ hfx_sub z hz)).mono (Icc_subset_Icc le_rfl hy.2)
    have hint_dens : IntervalIntegrable (fun t ↦ C1 * g.limitDensity θ' t) volume
        (g.baseLeft a₁) y := by
      have hc : ContinuousOn (fun t ↦ C1 * g.limitDensity θ' t) (g.baseInterval a₁) :=
        continuousOn_const.mul (by simpa [θ'] using g.continuousOn_limitDensity θ')
      exact (hc.mono (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy.1 hcont_L hint_diff
      hint_dens).symm
  have hθ'_left : g.limitGeom θ' (g.baseLeft a₁) = g.baseLeft a₁ := by
    simpa [θ'] using g.limitGeom_baseLeft θ'
  have hθ'_right : g.limitGeom θ' (g.baseRight a₁) = g.baseRight a₁ := by
    simpa [θ'] using g.limitGeom_baseRight θ'
  have hC2_int : ∀ y ∈ g.baseInterval a₁,
      R y - R (g.baseLeft a₁) = C2 * ∫ t in g.baseLeft a₁..y, g.limitDensity θ' t := fun y hy ↦ by
    have hRL : R (g.baseLeft a₁) = g.limitGeom θ (g.invBranch e (g.baseLeft a₁)) := by
      change g.transitionAffine θ a₁ h (g.limitGeom θ' (g.baseLeft a₁)) = _
      rw [hθ'_left, g.transitionAffine_baseLeft]
    change g.transitionAffineSlope θ a₁ h * (g.limitGeom θ' y - g.baseLeft a₁) +
        g.limitGeom θ (g.invBranch e (g.baseLeft a₁)) - R (g.baseLeft a₁) = _
    rw [hRL, add_sub_cancel_right, limitGeom_def]
    simp only [θ', thetaZero_appendRight, add_sub_cancel_left, C2]; ring
  have hL_end : L (g.baseLeft a₁) = R (g.baseLeft a₁) := by
    change g.limitGeom θ (g.invBranch e (g.baseLeft a₁)) =
      g.transitionAffine θ a₁ h (g.limitGeom θ' (g.baseLeft a₁))
    rw [hθ'_left, g.transitionAffine_baseLeft]
  have hR_end : L (g.baseRight a₁) = R (g.baseRight a₁) := by
    change g.limitGeom θ (g.invBranch e (g.baseRight a₁)) =
      g.transitionAffine θ a₁ h (g.limitGeom θ' (g.baseRight a₁))
    rw [hθ'_right, g.transitionAffine_baseRight]
  have hN_ne : ∫ t in g.baseLeft a₁..g.baseRight a₁, g.limitDensity θ' t ≠ 0 := by
    simpa [θ', limitGeomNorm_def] using (g.limitGeomNorm_pos θ').ne'
  have hC12 : C1 = C2 := mul_right_cancel₀ hN_ne
    ((hC1_int _ hR1).symm.trans (by rw [hL_end, hR_end, hC2_int _ hR1]))
  have hsub_eq := (hC1_int x hx).trans (hC12 ▸ (hC2_int x hx).symm)
  linarith [hsub_eq, hL_end]

/-- Section 3 affine specialization (`H.tex`, lines 287–306): if `g.IsAffine` and `g.branch e`
equals $x \mapsto p x + q$ on $I(e)$, then $F^{\underline{\theta} a_1}(x) = \frac{1}{p} x -
\frac{q}{p}$ in both orientations ($p > 1$ and $p < -1$). -/
theorem transitionAffine_eq_of_isAffine (g : TypeSigmaExpandingMap B) (hg : g.IsAffine)
    (θ : LeftShiftSpace B) (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) {p q : ℝ}
    (hpq : ∀ t ∈ g.subInterval ⟨(thetaZero θ, a₁), h⟩,
      g.branch ⟨(thetaZero θ, a₁), h⟩ t = p * t + q) (x : ℝ) :
    g.transitionAffine θ a₁ h x = p⁻¹ * x - q / p := by
  let e : B := ⟨(thetaZero θ, a₁), h⟩
  have hle : g.baseLeft a₁ ≤ g.baseRight a₁ := (g.lt_base a₁).le
  have hL1 : g.baseLeft a₁ ∈ g.baseInterval a₁ := left_mem_Icc.mpr hle
  have hR1 : g.baseRight a₁ ∈ g.baseInterval a₁ := right_mem_Icc.mpr hle
  have hp_ne : p ≠ 0 := by
    intro hp0; subst hp0
    have hL := g.branch_invBranch e hL1
    have hR := g.branch_invBranch e hR1
    rw [hpq _ (g.mapsTo_invBranch e hL1), zero_mul, zero_add] at hL
    rw [hpq _ (g.mapsTo_invBranch e hR1), zero_mul, zero_add] at hR
    exact (g.lt_base a₁).ne (hL.symm.trans hR)
  have hinv_eq : ∀ y ∈ g.baseInterval a₁, g.invBranch e y = (y - q) / p := fun y hy ↦ by
    have hy_br := g.branch_invBranch e hy
    rw [hpq _ (g.mapsTo_invBranch e hy)] at hy_br
    exact eq_div_of_mul_eq hp_ne (by linarith)
  have hk_L : g.limitGeom θ (g.invBranch e (g.baseLeft a₁)) = (g.baseLeft a₁ - q) / p := by
    rw [g.limitGeom_eq_id_of_isAffine hg θ (g.sub_subset_base e (g.mapsTo_invBranch e hL1)),
      hinv_eq _ hL1]
  have hk_R : g.limitGeom θ (g.invBranch e (g.baseRight a₁)) = (g.baseRight a₁ - q) / p := by
    rw [g.limitGeom_eq_id_of_isAffine hg θ (g.sub_subset_base e (g.mapsTo_invBranch e hR1)),
      hinv_eq _ hR1]
  have hslope : g.transitionAffineSlope θ a₁ h = p⁻¹ := by
    rw [transitionAffineSlope_def, hk_L, hk_R, baseLength_def]
    have hlen_ne : g.baseRight a₁ - g.baseLeft a₁ ≠ 0 := (g.baseLength_pos a₁).ne'
    field_simp [hp_ne, hlen_ne]; ring
  rw [transitionAffine_apply, hslope, hk_L]
  field_simp [hp_ne]; ring

end TypeSigmaExpandingMap

end Papers.arxiv_1306_5879
