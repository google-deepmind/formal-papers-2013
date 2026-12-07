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

public import Papers.arxiv_1306_5879.ExpandingMaps

import Mathlib.Tactic

/-!
# Bounded Distortion and Log-Derivative Series for Type-$\Sigma$ Limit Geometries

This module develops the one-dimensional bounded-distortion machinery required to construct the
limit geometries $k^{\underline{\theta}}$ of a $C^{1+\varepsilon}$ expanding map of type $\Sigma$
(`TypeSigmaExpandingMap B`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.derivWithin_wordInvBranch_succ`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.derivWithin_wordInvBranch_init_comp`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.derivWithin_wordInvBranch_ne_zero`:
  chain-rule factorizations and nonvanishing of derivatives of word inverse branches
  $f_{\underline{a}}$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.rescalingAffine`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.approxWordGeom`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.approxLimitGeom`: orientation-preserving affine
  rescalings $B(\underline{a}) : I(\underline{a}) \to I(a_n)$ and approximate limit geometries
  $k_n^{\underline{\theta}} = B(\underline{\theta}^n) \circ f_{\underline{\theta}^n}$ with
  their normalized positive density integral formula.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitGeomStep`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitLogDeriv`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.abs_limitLogDeriv_sub_partial_le`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.holderOnWith_limitLogDeriv`: telescoping
  log-derivative ratio series converging geometrically uniformly in $(\underline{\theta}, x)$,
  uniform Hölder regularity, and vanishing under `IsAffine`.

## Source correspondence

* Section 2, Part 1 (`H.tex`, lines 226–228): rescaled maps $B(\underline{\theta}^n)$,
  approximate limit geometries $k_n^{\underline{\theta}}$, and uniform convergence setup.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set intervalIntegral
open scoped NNReal ENNReal Topology Affine

section SymbolicSuffixes

variable {A : Type*}

@[simp, grind =] lemma thetaSuffix_succ_tail {B : Finset (A × A)} (θ : LeftShiftSpace B)
    (n : ℕ) : (thetaSuffix θ (n + 1)).tail = thetaSuffix θ n := by
  ext i; simp only [AdmissibleWord.tail_apply, thetaSuffix_apply, Fin.val_succ]
  exact congrArg _ (Subtype.ext (by dsimp; omega))

@[simp, grind =] lemma thetaSuffix_succ_init {B : Finset (A × A)} (θ : LeftShiftSpace B)
    (n : ℕ) : (thetaSuffix θ (n + 1)).init = thetaSuffix (shiftLeft θ) n := by
  ext i; simp only [AdmissibleWord.init_apply, thetaSuffix_apply, shiftLeft_apply,
    Fin.val_castSucc]
  exact congrArg _ (Subtype.ext (by dsimp; omega))

lemma thetaSuffix_eq_of_thetaAt_eq {B : Finset (A × A)} {θ₁ θ₂ : LeftShiftSpace B} {n : ℕ}
    (h : ∀ k ≤ n, thetaAt θ₁ k = thetaAt θ₂ k) : thetaSuffix θ₁ n = thetaSuffix θ₂ n := by
  ext i
  have hk := h (n - i.val) (by omega)
  simp only [thetaSuffix_apply, thetaAt_apply] at hk ⊢
  have hz₁ : (⟨(i.val : ℤ) - (n : ℤ), by omega⟩ : {z : ℤ // z ≤ 0}) =
      ⟨-((n - i.val : ℕ) : ℤ), by omega⟩ := Subtype.ext (by dsimp; omega)
  rwa [hz₁]

end SymbolicSuffixes

namespace TypeSigmaExpandingMap

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

/-! ### 1. Derivatives and orientation of word inverse branches -/

lemma hasDerivWithinAt_wordInvBranch (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    HasDerivWithinAt (g.wordInvBranch w)
      (derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x)
      (g.baseInterval w.last) x :=
  ((g.contDiffOn_wordInvBranch w x hx).differentiableWithinAt one_ne_zero).hasDerivWithinAt

lemma continuousOn_derivWithin_wordInvBranch (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) :
    ContinuousOn (derivWithin (g.wordInvBranch w) (g.baseInterval w.last))
      (g.baseInterval w.last) := by
  rw [baseInterval_def]
  exact ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (g.lt_base w.last))).mp
    (g.baseInterval_def w.last ▸ g.contDiffOn_wordInvBranch w)).2

/-- Chain-rule factorization of `derivWithin (g.wordInvBranch w)` from the left head step. -/
theorem derivWithin_wordInvBranch_succ (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B (n + 1)) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x =
      derivWithin (g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩) (g.baseInterval (w 1))
        (g.wordInvBranch w.tail x) *
      derivWithin (g.wordInvBranch w.tail) (g.baseInterval w.last) x := by
  let e : B := ⟨(w 0, w 1), w.step_mem 0⟩
  have hx_tail : x ∈ g.baseInterval w.tail.last := by simpa using hx
  have hm : MapsTo (g.wordInvBranch w.tail) (g.baseInterval w.last) (g.baseInterval e.1.2) := by
    simpa [e] using g.mapsTo_wordInvBranch w.tail
  have h_inv_x := g.hasDerivWithinAt_invBranch e (hm hx)
  have h1 : HasDerivWithinAt (g.invBranch e)
      (derivWithin (g.invBranch e) (g.baseInterval e.1.2) (g.wordInvBranch w.tail x))
      (g.baseInterval e.1.2) (g.wordInvBranch w.tail x) := by
    rwa [g.derivWithin_invBranch e (hm hx)]
  have h2 : HasDerivWithinAt (g.wordInvBranch w.tail)
      (derivWithin (g.wordInvBranch w.tail) (g.baseInterval w.last) x)
      (g.baseInterval w.last) x := by
    simpa using g.hasDerivWithinAt_wordInvBranch w.tail hx_tail
  have hc := h1.comp x h2 hm
  have h_eq : g.wordInvBranch w = g.invBranch e ∘ g.wordInvBranch w.tail := rfl
  rw [h_eq]
  exact hc.derivWithin (uniqueDiffOn_Icc (g.lt_base w.last) x hx)

/-- Right-end chain-rule factorization matching `wordInvBranch_init_comp`. -/
theorem derivWithin_wordInvBranch_init_comp (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B (n + 1)) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x =
      derivWithin (g.wordInvBranch w.init) (g.baseInterval w.init.last)
        (g.invBranch ⟨(w (Fin.last n).castSucc, w (Fin.last n).succ),
          w.step_mem (Fin.last n)⟩ x) *
      derivWithin (g.invBranch ⟨(w (Fin.last n).castSucc, w (Fin.last n).succ),
          w.step_mem (Fin.last n)⟩) (g.baseInterval w.last) x := by
  let e : B := ⟨(w (Fin.last n).castSucc, w (Fin.last n).succ), w.step_mem (Fin.last n)⟩
  have he2 : e.1.2 = w.last := rfl
  have he1 : e.1.1 = w.init.last := rfl
  have hx_e : x ∈ g.baseInterval e.1.2 := he2 ▸ hx
  have h2 : HasDerivWithinAt (g.invBranch e)
      (derivWithin (g.invBranch e) (g.baseInterval w.last) x) (g.baseInterval w.last) x := by
    have h2' := g.hasDerivWithinAt_invBranch e hx_e
    rw [← g.derivWithin_invBranch e hx_e, he2] at h2'
    exact h2'
  have hm : MapsTo (g.invBranch e) (g.baseInterval w.last) (g.baseInterval w.init.last) :=
    fun y hy ↦ he1 ▸ g.sub_subset_base e (g.mapsTo_invBranch e (he2 ▸ hy))
  have h1 := g.hasDerivWithinAt_wordInvBranch w.init (hm hx)
  have hc := h1.comp x h2 hm
  rw [g.wordInvBranch_init_comp w]
  exact hc.derivWithin (uniqueDiffOn_Icc (g.lt_base w.last) x hx)

/-- `derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x` is nonzero on `baseInterval`. -/
theorem derivWithin_wordInvBranch_ne_zero (g : TypeSigmaExpandingMap B) :
    ∀ {n : ℕ} (w : AdmissibleWord B n) {x : ℝ}, x ∈ g.baseInterval w.last →
      derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x ≠ 0
  | 0, w, x, hx => by
      have hid : derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x = 1 := by
        rw [g.wordInvBranch_zero w,
          derivWithin_id x (g.baseInterval w.last) (uniqueDiffOn_Icc (g.lt_base w.last) x hx)]
      rw [hid]; exact one_ne_zero
  | n + 1, w, x, hx => by
      rw [g.derivWithin_wordInvBranch_succ w hx]
      refine mul_ne_zero ?_ (g.derivWithin_wordInvBranch_ne_zero w.tail (by simpa using hx))
      have hm : g.wordInvBranch w.tail x ∈ g.baseInterval (w 1) := by
        simpa using g.mapsTo_wordInvBranch w.tail (by simpa using hx)
      have hpos : 0 < |derivWithin (g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩)
          (g.baseInterval (w 1)) (g.wordInvBranch w.tail x)| :=
        g.minContractionRate_pos.trans_le
          (g.abs_derivWithin_invBranch_bounds ⟨(w 0, w 1), w.step_mem 0⟩ hm).1
      exact abs_pos.mp hpos

lemma abs_derivWithin_wordInvBranch_pos (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    0 < |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x| :=
  abs_pos.mpr (g.derivWithin_wordInvBranch_ne_zero w hx)

/-- Every word inverse branch has constant nonzero derivative sign on `g.baseInterval w.last`. -/
theorem derivWithin_wordInvBranch_sign_dichotomy (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) :
    (∀ x ∈ g.baseInterval w.last,
      0 < derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x) ∨
    (∀ x ∈ g.baseInterval w.last,
      derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x < 0) := by
  let D := derivWithin (g.wordInvBranch w) (g.baseInterval w.last)
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr (g.lt_base w.last).le
  have hconn : IsPreconnected (D '' g.baseInterval w.last) :=
    isPreconnected_Icc.image _ (g.continuousOn_derivWithin_wordInvBranch w)
  rcases (g.derivWithin_wordInvBranch_ne_zero w hL).lt_or_gt with hneg | hpos
  · right; intro x hx
    rcases (g.derivWithin_wordInvBranch_ne_zero w hx).lt_or_gt with hxneg | hxpos
    · exact hxneg
    · exfalso
      rcases hconn.ordConnected.out (mem_image_of_mem _ hL) (mem_image_of_mem _ hx)
        ⟨hneg.le, hxpos.le⟩ with ⟨z, hz, hz0⟩
      exact g.derivWithin_wordInvBranch_ne_zero w hz hz0
  · left; intro x hx
    rcases (g.derivWithin_wordInvBranch_ne_zero w hx).lt_or_gt with hxneg | hxpos
    · exfalso
      rcases hconn.ordConnected.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hL)
        ⟨hxneg.le, hpos.le⟩ with ⟨z, hz, hz0⟩
      exact g.derivWithin_wordInvBranch_ne_zero w hz hz0
    · exact hxpos

/-- FTC-2 for `wordInvBranch w` over subintervals `[u, v] ⊆ g.baseInterval w.last`. -/
lemma integral_derivWithin_wordInvBranch (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) {u v : ℝ} (hu : u ∈ g.baseInterval w.last)
    (hv : v ∈ g.baseInterval w.last) (huv : u ≤ v) :
    ∫ t in u..v, derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t =
      g.wordInvBranch w v - g.wordInvBranch w u := by
  have hcont_uv : ContDiffOn ℝ 1 (g.wordInvBranch w) (Icc u v) :=
    (g.contDiffOn_wordInvBranch w).mono (Icc_subset_Icc hu.1 hv.2)
  rw [← intervalIntegral.integral_deriv_of_contDiffOn_Icc hcont_uv huv]
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
  apply MeasureTheory.integral_congr_ae
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  exact derivWithin_of_mem_nhds (Icc_mem_nhds (hu.1.trans_lt ht.1) (ht.2.trans_le hv.2))

/-! ### 2. Affine rescalings $B(\underline{a})$ and approximate geometries
$k_n^{\underline{\theta}}$ -/

/-- Slope of the orientation-preserving affine rescaling $B(\underline{a}) : I(\underline{a}) \to
I(a_n)$. -/
noncomputable def rescalingSlope (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) : ℝ :=
  g.baseLength w.last /
    (g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last))

lemma rescalingSlope_def (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.rescalingSlope w = g.baseLength w.last /
      (g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last)) := rfl

lemma rescalingSlope_ne_zero (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.rescalingSlope w ≠ 0 := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hne : g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (g.lt_base w.last).ne'
      (g.injOn_wordInvBranch w (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle) h)
  exact div_ne_zero (g.baseLength_pos w.last).ne' hne

lemma abs_rescalingSlope (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    |g.rescalingSlope w| = g.baseLength w.last / g.wordLength w := by
  rw [rescalingSlope_def, abs_div, abs_of_pos (g.baseLength_pos w.last), g.wordLength_eq_abs_sub]

/-- Affine map $B(\underline{a}) : \mathbb{R} \to \mathbb{R}$ mapping $I(\underline{a})$ onto
$I(a_n)$ so that $B(\underline{a}) \circ f_{\underline{a}}$ is orientation preserving. -/
noncomputable def rescalingAffine (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) : ℝ →ᵃ[ℝ] ℝ :=
  { toFun := fun y ↦ g.rescalingSlope w * (y - g.wordInvBranch w (g.baseLeft w.last)) +
      g.baseLeft w.last
    linear := (g.rescalingSlope w) • LinearMap.id
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring }

@[simp, grind =] lemma rescalingAffine_apply (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) (y : ℝ) :
    g.rescalingAffine w y =
      g.rescalingSlope w * (y - g.wordInvBranch w (g.baseLeft w.last)) + g.baseLeft w.last :=
  rfl

lemma rescalingAffine_baseLeft (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.rescalingAffine w (g.wordInvBranch w (g.baseLeft w.last)) = g.baseLeft w.last := by simp

lemma rescalingAffine_baseRight (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.rescalingAffine w (g.wordInvBranch w (g.baseRight w.last)) = g.baseRight w.last := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hne : g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (g.lt_base w.last).ne'
      (g.injOn_wordInvBranch w (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle) h)
  rw [rescalingAffine_apply, rescalingSlope_def, div_mul_cancel₀ _ hne, baseLength_def]
  ring

/-- Approximate limit geometry $k_{\underline{a}} := B(\underline{a}) \circ f_{\underline{a}}$
associated with a finite word $\underline{a}$. -/
noncomputable def approxWordGeom (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) (x : ℝ) : ℝ :=
  g.rescalingAffine w (g.wordInvBranch w x)

lemma approxWordGeom_def (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n)
    (x : ℝ) : g.approxWordGeom w x = g.rescalingAffine w (g.wordInvBranch w x) := rfl

@[grind =] lemma approxWordGeom_baseLeft (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) : g.approxWordGeom w (g.baseLeft w.last) = g.baseLeft w.last :=
  g.rescalingAffine_baseLeft w

@[grind =] lemma approxWordGeom_baseRight (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) : g.approxWordGeom w (g.baseRight w.last) = g.baseRight w.last :=
  g.rescalingAffine_baseRight w

/-- Normalized word density ratio $|Df_w(x)| / |Df_w(a_n^{\min})|$. -/
noncomputable def wordDensityRatio (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) (x : ℝ) : ℝ :=
  |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x| /
    |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) (g.baseLeft w.last)|

lemma wordDensityRatio_def (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n)
    (x : ℝ) :
    g.wordDensityRatio w x =
      |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x| /
        |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) (g.baseLeft w.last)| := rfl

lemma wordDensityRatio_pos (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n)
    {x : ℝ} (hx : x ∈ g.baseInterval w.last) : 0 < g.wordDensityRatio w x := by
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr (g.lt_base w.last).le
  exact div_pos (g.abs_derivWithin_wordInvBranch_pos w hx)
    (g.abs_derivWithin_wordInvBranch_pos w hL)

lemma continuousOn_wordDensityRatio (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) :
    ContinuousOn (g.wordDensityRatio w) (g.baseInterval w.last) := by
  unfold wordDensityRatio
  exact (g.continuousOn_derivWithin_wordInvBranch w).abs.div_const _

lemma integral_abs_derivWithin_wordInvBranch (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) :
    ∫ t in g.baseLeft w.last..g.baseRight w.last,
        |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t| =
      g.wordLength w := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr hle
  have hR : g.baseRight w.last ∈ g.baseInterval w.last := right_mem_Icc.mpr hle
  have hint := g.integral_derivWithin_wordInvBranch w hL hR hle
  rcases g.derivWithin_wordInvBranch_sign_dichotomy w with hpos | hneg
  · have heq : ∫ t in g.baseLeft w.last..g.baseRight w.last,
        |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t| =
        ∫ t in g.baseLeft w.last..g.baseRight w.last,
          derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      exact abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩)
    rw [heq, hint, g.wordLength_eq_abs_sub, abs_of_pos]
    rw [← hint, intervalIntegral.integral_of_le hle]
    have hint_ioc : IntegrableOn
        (derivWithin (g.wordInvBranch w) (g.baseInterval w.last))
        (Ioc (g.baseLeft w.last) (g.baseRight w.last)) :=
      (g.continuousOn_derivWithin_wordInvBranch w).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_ioc |>.mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hpos t ⟨ht.1.le, ht.2⟩).le
    · have hsub : Ioc (g.baseLeft w.last) (g.baseRight w.last) ⊆
          Function.support (derivWithin (g.wordInvBranch w) (g.baseInterval w.last)) :=
        fun t ht ↦ (hpos t ⟨ht.1.le, ht.2⟩).ne'
      rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (g.lt_base w.last))
  · have heq : ∫ t in g.baseLeft w.last..g.baseRight w.last,
        |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t| =
        -(∫ t in g.baseLeft w.last..g.baseRight w.last,
          derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t) := by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_of_le hle]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      exact abs_of_neg (hneg t ⟨ht.1.le, ht.2⟩)
    rw [heq, hint, g.wordLength_eq_abs_sub, ← neg_sub, abs_of_neg]
    have hpos_int : 0 < ∫ t in g.baseLeft w.last..g.baseRight w.last,
        -(derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t) := by
      rw [intervalIntegral.integral_of_le hle]
      have hint_ioc : IntegrableOn
          (fun t ↦ -(derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t))
          (Ioc (g.baseLeft w.last) (g.baseRight w.last)) :=
        (g.continuousOn_derivWithin_wordInvBranch w).neg.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      refine MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_ioc |>.mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact neg_nonneg.mpr (hneg t ⟨ht.1.le, ht.2⟩).le
      · have hsub : Ioc (g.baseLeft w.last) (g.baseRight w.last) ⊆
            Function.support fun t ↦
              -(derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t) :=
          fun t ht ↦ neg_ne_zero.mpr (hneg t ⟨ht.1.le, ht.2⟩).ne
        rw [inter_eq_self_of_subset_right hsub, Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (g.lt_base w.last))
    rw [intervalIntegral.integral_neg] at hpos_int
    linarith

/-- Normalized positive-density integral representation for `approxWordGeom g w x`. -/
theorem approxWordGeom_eq_integral (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    g.approxWordGeom w x = g.baseLeft w.last +
      g.baseLength w.last *
        (∫ t in g.baseLeft w.last..x, g.wordDensityRatio w t) /
        (∫ t in g.baseLeft w.last..g.baseRight w.last, g.wordDensityRatio w t) := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr hle
  have hR : g.baseRight w.last ∈ g.baseInterval w.last := right_mem_Icc.mpr hle
  set d0 := |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) (g.baseLeft w.last)|
  have hd0 : 0 < d0 := g.abs_derivWithin_wordInvBranch_pos w hL
  have hden : ∫ t in g.baseLeft w.last..g.baseRight w.last, g.wordDensityRatio w t =
      g.wordLength w / d0 := by
    have hcongr : ∫ t in g.baseLeft w.last..g.baseRight w.last, g.wordDensityRatio w t =
        (∫ t in g.baseLeft w.last..g.baseRight w.last,
          |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t|) / d0 := by
      simp only [wordDensityRatio_def, d0, intervalIntegral.integral_div]
    rw [hcongr, g.integral_abs_derivWithin_wordInvBranch w]
  have hnum_abs : ∫ t in g.baseLeft w.last..x, g.wordDensityRatio w t =
      (∫ t in g.baseLeft w.last..x,
        |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t|) / d0 := by
    simp only [wordDensityRatio_def, d0, intervalIntegral.integral_div]
  have hx_int := g.integral_derivWithin_wordInvBranch w hL hx hx.1
  have hR_int := g.integral_derivWithin_wordInvBranch w hL hR hle
  have hwlen_ne : g.wordLength w ≠ 0 := (g.wordLength_pos w).ne'
  rw [approxWordGeom_def, rescalingAffine_apply, rescalingSlope_def, hden, hnum_abs]
  rcases g.derivWithin_wordInvBranch_sign_dichotomy w with hpos | hneg
  · have h_int_x : ∫ t in g.baseLeft w.last..x,
        |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t| =
        g.wordInvBranch w x - g.wordInvBranch w (g.baseLeft w.last) := by
      rw [← hx_int, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        abs_of_pos (hpos t ⟨ht.1.le, ht.2.trans hx.2⟩)
    have h_int_R : g.wordInvBranch w (g.baseRight w.last) -
        g.wordInvBranch w (g.baseLeft w.last) = g.wordLength w := by
      rw [← g.integral_abs_derivWithin_wordInvBranch w, ← hR_int,
        intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        (abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩)).symm
    rw [h_int_x, h_int_R]; field_simp [hwlen_ne, hd0.ne']; ring
  · have h_int_x : ∫ t in g.baseLeft w.last..x,
        |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) t| =
        -(g.wordInvBranch w x - g.wordInvBranch w (g.baseLeft w.last)) := by
      rw [← hx_int, ← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        abs_of_neg (hneg t ⟨ht.1.le, ht.2.trans hx.2⟩)
    have h_int_R : g.wordInvBranch w (g.baseRight w.last) -
        g.wordInvBranch w (g.baseLeft w.last) = -g.wordLength w := by
      have heq : g.wordLength w =
          -(g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last)) := by
        rw [← g.integral_abs_derivWithin_wordInvBranch w, ← hR_int,
          ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_of_le hle]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          abs_of_neg (hneg t ⟨ht.1.le, ht.2⟩)
      linarith
    rw [h_int_x, h_int_R]; field_simp [hwlen_ne, hd0.ne']; ring

/-- Derivative of `approxWordGeom g w` on `g.baseInterval w.last`. -/
theorem hasDerivWithinAt_approxWordGeom (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    HasDerivWithinAt (g.approxWordGeom w)
      (g.baseLength w.last * g.wordDensityRatio w x /
        ∫ t in g.baseLeft w.last..g.baseRight w.last, g.wordDensityRatio w t)
      (g.baseInterval w.last) x := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr hle
  set d0 := |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) (g.baseLeft w.last)|
  have hd0 : 0 < d0 := g.abs_derivWithin_wordInvBranch_pos w hL
  have hden : ∫ t in g.baseLeft w.last..g.baseRight w.last, g.wordDensityRatio w t =
      g.wordLength w / d0 := by
    simp only [wordDensityRatio_def, d0, intervalIntegral.integral_div,
      g.integral_abs_derivWithin_wordInvBranch w]
  have hf := g.hasDerivWithinAt_wordInvBranch w hx
  have ha : HasDerivWithinAt (fun y ↦ g.rescalingAffine w (g.wordInvBranch w y))
      (g.rescalingSlope w * derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x)
      (g.baseInterval w.last) x := by
    have hlin0 : HasDerivAt (fun y ↦ g.rescalingSlope w *
        (y - g.wordInvBranch w (g.baseLeft w.last)) + g.baseLeft w.last)
        (g.rescalingSlope w * 1) (g.wordInvBranch w x) :=
      (((hasDerivAt_id (g.wordInvBranch w x)).sub_const
        (g.wordInvBranch w (g.baseLeft w.last))).const_mul (g.rescalingSlope w)).add_const
        (g.baseLeft w.last)
    rw [mul_one] at hlin0
    have hlin : HasDerivAt (g.rescalingAffine w) (g.rescalingSlope w) (g.wordInvBranch w x) :=
      hlin0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        (g.rescalingAffine_apply w y).symm)
    exact hlin.comp_hasDerivWithinAt x hf
  have hslope_eq : g.rescalingSlope w *
        derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x =
      g.baseLength w.last * g.wordDensityRatio w x /
        ∫ t in g.baseLeft w.last..g.baseRight w.last, g.wordDensityRatio w t := by
    have hden' : ∫ t in g.baseLeft w.last..g.baseRight w.last, g.wordDensityRatio w t =
        g.wordLength w /
          |derivWithin (g.wordInvBranch w) (g.baseInterval w.last) (g.baseLeft w.last)| := hden
    rw [hden', wordDensityRatio_def, rescalingSlope_def]
    have hwlen_ne : g.wordLength w ≠ 0 := (g.wordLength_pos w).ne'
    have hne_d0 : |derivWithin (g.wordInvBranch w) (g.baseInterval w.last)
        (g.baseLeft w.last)| ≠ 0 := hd0.ne'
    rcases g.derivWithin_wordInvBranch_sign_dichotomy w with hpos | hneg
    · have hR_pos : g.wordInvBranch w (g.baseRight w.last) -
          g.wordInvBranch w (g.baseLeft w.last) = g.wordLength w := by
        have hR_int := g.integral_derivWithin_wordInvBranch w hL (right_mem_Icc.mpr hle) hle
        rw [← g.integral_abs_derivWithin_wordInvBranch w, ← hR_int,
          intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          (abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩)).symm
      rw [hR_pos, abs_of_pos (hpos x hx)]; field_simp [hwlen_ne, hne_d0]
    · have hR_neg : g.wordInvBranch w (g.baseRight w.last) -
          g.wordInvBranch w (g.baseLeft w.last) = -g.wordLength w := by
        have hR_int := g.integral_derivWithin_wordInvBranch w hL (right_mem_Icc.mpr hle) hle
        have heq : g.wordLength w =
            -(g.wordInvBranch w (g.baseRight w.last) -
              g.wordInvBranch w (g.baseLeft w.last)) := by
          rw [← g.integral_abs_derivWithin_wordInvBranch w, ← hR_int,
            ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle,
            intervalIntegral.integral_of_le hle]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
            abs_of_neg (hneg t ⟨ht.1.le, ht.2⟩)
        linarith
      rw [hR_neg, abs_of_neg (hneg x hx)]; field_simp [hwlen_ne, hne_d0]
  have hfn : (fun y ↦ g.rescalingAffine w (g.wordInvBranch w y)) = g.approxWordGeom w := rfl
  rw [hfn] at ha
  exact hslope_eq ▸ ha

/-- Approximate limit geometry $k_n^{\underline{\theta}} := B(\underline{\theta}^n) \circ
f_{\underline{\theta}^n}$. -/
noncomputable def approxLimitGeom (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (n : ℕ) (x : ℝ) : ℝ :=
  g.approxWordGeom (thetaSuffix θ n) x

lemma approxLimitGeom_def (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (n : ℕ)
    (x : ℝ) : g.approxLimitGeom θ n x = g.approxWordGeom (thetaSuffix θ n) x := rfl

end TypeSigmaExpandingMap

end Papers.arxiv_1306_5879
