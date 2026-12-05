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

public import Papers.arxiv_1306_5879.LimitGeometryDistortion

import Mathlib.Tactic

/-!
# Telescoping Log-Derivative Series and Limiting Densities

This module constructs the telescoping log-density series `limitLogDeriv` and the exponentiated
Radon–Nikodym limiting density `limitDensity` for a `TypeSigmaExpandingMap B`, establishing
uniform geometric convergence, uniform Hölder continuity, continuity with respect to
`LeftShiftSpace B`, and identity specialization for affine maps, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.wordLogDerivRatio`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitGeomStep`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitLogDeriv`: telescoping log-derivative
  distortion series $\sum_{n=0}^{\infty} \Delta_n^{\underline{\theta}}(x)$.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.abs_limitLogDeriv_sub_partial_le`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.holderOnWith_limitLogDeriv`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitLogDeriv_eq_zero_of_isAffine`: uniform
  geometric tail bound, Hölder regularity, and affine vanishing.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.limitDensity`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.abs_wordDensityRatio_sub_limitDensity_le`,
  `Papers.arxiv_1306_5879.TypeSigmaExpandingMap.abs_limitDensity_sub_le_of_thetaAt_eq`:
  positive limiting density $\rho^{\underline{\theta}}$ with uniform exponential approximation
  and shift-coordinate Lipschitz-type decay.

## Source correspondence

* Section 2, Part 1 (`H.tex`, lines 226–228): bounded distortion and uniform convergence of the
  log-derivative densities underlying $k_n^{\underline{\theta}} \to k^{\underline{\theta}}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set intervalIntegral
open scoped NNReal ENNReal Topology Affine

namespace TypeSigmaExpandingMap

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

/-- Log-density ratio $\log(|Df_{\underline{a}}(x)| / |Df_{\underline{a}}(a_n^{\min})|)$. -/
noncomputable def wordLogDerivRatio (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) (x : ℝ) : ℝ :=
  Real.log (g.wordDensityRatio w x)

lemma wordLogDerivRatio_def (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n)
    (x : ℝ) : wordLogDerivRatio g w x = Real.log (g.wordDensityRatio w x) := rfl

lemma exp_wordLogDerivRatio (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n)
    {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    Real.exp (g.wordLogDerivRatio w x) = g.wordDensityRatio w x :=
  Real.exp_log (g.wordDensityRatio_pos w hx)

lemma wordLogDerivRatio_zero (g : TypeSigmaExpandingMap B) (w : AdmissibleWord B 0)
    {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    g.wordLogDerivRatio w x = 0 := by
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr (g.lt_base w.last).le
  have h1 : derivWithin (g.wordInvBranch w) (g.baseInterval w.last) x = 1 := by
    rw [g.wordInvBranch_zero w,
      derivWithin_id x (g.baseInterval w.last) (uniqueDiffOn_Icc (g.lt_base w.last) x hx)]
  have h2 : derivWithin (g.wordInvBranch w) (g.baseInterval w.last) (g.baseLeft w.last) = 1 := by
    rw [g.wordInvBranch_zero w,
      derivWithin_id _ (g.baseInterval w.last) (uniqueDiffOn_Icc (g.lt_base w.last) _ hL)]
  rw [wordLogDerivRatio_def, wordDensityRatio_def, h1, h2]
  simp

/-- Step-$n$ distortion increment $\Delta_n^{\underline{\theta}}(x)$ in the telescoping log-ratio
expansion. -/
noncomputable def limitGeomStep (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (n : ℕ) (x : ℝ) : ℝ :=
  let w := thetaSuffix θ (n + 1)
  let e : B := ⟨(w 0, w 1), w.step_mem 0⟩
  Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2)
      (g.wordInvBranch (thetaSuffix θ n) x)| -
    Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2)
      (g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)))|

lemma limitGeomStep_def (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (n : ℕ) (x : ℝ) :
    g.limitGeomStep θ n x =
      Real.log |derivWithin (g.invBranch ⟨((thetaSuffix θ (n + 1)) 0,
            (thetaSuffix θ (n + 1)) 1), (thetaSuffix θ (n + 1)).step_mem 0⟩)
          (g.baseInterval (thetaSuffix θ (n + 1) 1))
          (g.wordInvBranch (thetaSuffix θ n) x)| -
        Real.log |derivWithin (g.invBranch ⟨((thetaSuffix θ (n + 1)) 0,
            (thetaSuffix θ (n + 1)) 1), (thetaSuffix θ (n + 1)).step_mem 0⟩)
          (g.baseInterval (thetaSuffix θ (n + 1) 1))
          (g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)))| := rfl

@[simp, grind =] lemma limitGeomStep_baseLeft (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) (n : ℕ) : g.limitGeomStep θ n (g.baseLeft (thetaZero θ)) = 0 := by
  simp [limitGeomStep]

omit [Fintype A] [DecidableEq A] in
private lemma thetaSuffix_succ_one_eq_head (θ : LeftShiftSpace B) (n : ℕ) :
    (thetaSuffix θ (n + 1)) 1 = (thetaSuffix θ n).head := by
  rw [AdmissibleWord.head_def, thetaSuffix_apply, thetaSuffix_apply]
  refine congrArg _ (Subtype.ext ?_)
  dsimp; rw [Int.emod_eq_of_lt zero_le_one (by omega)]; omega

lemma wordLogDerivRatio_thetaSuffix_eq_sum (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (n : ℕ) {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    g.wordLogDerivRatio (thetaSuffix θ n) x = ∑ k ∈ Finset.range n, g.limitGeomStep θ k x := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact g.wordLogDerivRatio_zero (thetaSuffix θ 0) ((thetaSuffix_last θ 0).symm ▸ hx)
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    let w := thetaSuffix θ (n + 1)
    let e : B := ⟨(w 0, w 1), w.step_mem 0⟩
    have hw_last : w.last = thetaZero θ := thetaSuffix_last θ (n + 1)
    have hwn_last : (thetaSuffix θ n).last = thetaZero θ := thetaSuffix_last θ n
    have hx_w : x ∈ g.baseInterval w.last := hw_last ▸ hx
    have hL : g.baseLeft (thetaZero θ) ∈ g.baseInterval (thetaZero θ) :=
      left_mem_Icc.mpr (g.lt_base _).le
    have hL_w : g.baseLeft w.last ∈ g.baseInterval w.last := hw_last ▸ hL
    have hw_tail : w.tail = thetaSuffix θ n := thetaSuffix_succ_tail θ n
    have he2 : e.1.2 = (thetaSuffix θ n).head := thetaSuffix_succ_one_eq_head θ n
    have hm_x : g.wordInvBranch (thetaSuffix θ n) x ∈ g.baseInterval e.1.2 :=
      he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hx)
    have hm_L : g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)) ∈
        g.baseInterval e.1.2 :=
      he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hL)
    have hd_x := g.derivWithin_wordInvBranch_succ w hx_w
    have hd_L := g.derivWithin_wordInvBranch_succ w hL_w
    rw [hw_last, hw_tail] at hd_x hd_L
    have he1_eq : (⟨(w 0, w 1), w.step_mem 0⟩ : B) = e := rfl
    change derivWithin (g.wordInvBranch w) (g.baseInterval (thetaZero θ)) x =
        derivWithin (g.invBranch e) (g.baseInterval e.1.2)
          (g.wordInvBranch (thetaSuffix θ n) x) *
        derivWithin (g.wordInvBranch (thetaSuffix θ n)) (g.baseInterval (thetaZero θ)) x at hd_x
    change derivWithin (g.wordInvBranch w) (g.baseInterval (thetaZero θ))
          (g.baseLeft (thetaZero θ)) =
        derivWithin (g.invBranch e) (g.baseInterval e.1.2)
          (g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ))) *
        derivWithin (g.wordInvBranch (thetaSuffix θ n)) (g.baseInterval (thetaZero θ))
          (g.baseLeft (thetaZero θ)) at hd_L
    have hne_inv_x : derivWithin (g.invBranch e) (g.baseInterval e.1.2)
        (g.wordInvBranch (thetaSuffix θ n) x) ≠ 0 :=
      abs_pos.mp (g.minContractionRate_pos.trans_le
        (g.abs_derivWithin_invBranch_bounds e hm_x).1)
    have hne_inv_L : derivWithin (g.invBranch e) (g.baseInterval e.1.2)
        (g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ))) ≠ 0 :=
      abs_pos.mp (g.minContractionRate_pos.trans_le
        (g.abs_derivWithin_invBranch_bounds e hm_L).1)
    have hne_tail_x : derivWithin (g.wordInvBranch (thetaSuffix θ n))
        (g.baseInterval (thetaZero θ)) x ≠ 0 :=
      hwn_last ▸ g.derivWithin_wordInvBranch_ne_zero (thetaSuffix θ n) (hwn_last.symm ▸ hx)
    have hne_tail_L : derivWithin (g.wordInvBranch (thetaSuffix θ n))
        (g.baseInterval (thetaZero θ)) (g.baseLeft (thetaZero θ)) ≠ 0 :=
      hwn_last ▸ g.derivWithin_wordInvBranch_ne_zero (thetaSuffix θ n) (hwn_last.symm ▸ hL)
    rw [wordLogDerivRatio_def, wordDensityRatio_def, hw_last, hd_x, hd_L]
    rw [abs_mul, abs_mul, Real.log_div (mul_ne_zero (abs_ne_zero.mpr hne_inv_x)
        (abs_ne_zero.mpr hne_tail_x)) (mul_ne_zero (abs_ne_zero.mpr hne_inv_L)
        (abs_ne_zero.mpr hne_tail_L)),
      Real.log_mul (abs_ne_zero.mpr hne_inv_x) (abs_ne_zero.mpr hne_tail_x),
      Real.log_mul (abs_ne_zero.mpr hne_inv_L) (abs_ne_zero.mpr hne_tail_L),
      wordLogDerivRatio_def, wordDensityRatio_def, hwn_last,
      Real.log_div (abs_ne_zero.mpr hne_tail_x) (abs_ne_zero.mpr hne_tail_L)]
    change _ = _ + (Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2)
        (g.wordInvBranch (thetaSuffix θ n) x)| -
      Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2)
        (g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)))|)
    ring

lemma abs_limitGeomStep_le (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (n : ℕ)
    {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    |g.limitGeomStep θ n x| ≤
      (g.logDerivHolderConst : ℝ) * g.maxBaseLength ^ g.holderExp *
        (g.contractionRate ^ g.holderExp) ^ n := by
  let w := thetaSuffix θ (n + 1)
  let e : B := ⟨(w 0, w 1), w.step_mem 0⟩
  have hwn_last : (thetaSuffix θ n).last = thetaZero θ := thetaSuffix_last θ n
  have he2 : e.1.2 = (thetaSuffix θ n).head := thetaSuffix_succ_one_eq_head θ n
  have hL : g.baseLeft (thetaZero θ) ∈ g.baseInterval (thetaZero θ) :=
    left_mem_Icc.mpr (g.lt_base _).le
  have hm_x : g.wordInvBranch (thetaSuffix θ n) x ∈ g.baseInterval e.1.2 :=
    he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hx)
  have hm_L : g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)) ∈
      g.baseInterval e.1.2 :=
    he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hL)
  have hhol := g.abs_log_abs_derivWithin_invBranch_sub_le e hm_x hm_L
  have hdist : |g.wordInvBranch (thetaSuffix θ n) x -
        g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ))| ≤
      g.contractionRate ^ n * g.maxBaseLength := by
    refine (g.dist_wordInvBranch_le (thetaSuffix θ n) (hwn_last.symm ▸ hx)
      (hwn_last.symm ▸ hL)).trans ?_
    have hxd : |x - g.baseLeft (thetaZero θ)| ≤ g.baseLength (thetaZero θ) := by
      rw [mem_baseInterval_iff] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1), baseLength_def]
      linarith [hx.2]
    exact mul_le_mul_of_nonneg_left (hxd.trans (g.baseLength_le_maxBaseLength _))
      (pow_nonneg g.contractionRate_pos.le n)
  have hpow : |g.wordInvBranch (thetaSuffix θ n) x -
        g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ))| ^ g.holderExp ≤
      (g.contractionRate ^ n * g.maxBaseLength) ^ g.holderExp :=
    Real.rpow_le_rpow (abs_nonneg _) hdist g.holderExp_pos.le
  have hrhs : (g.logDerivHolderConst : ℝ) *
        (g.contractionRate ^ n * g.maxBaseLength) ^ g.holderExp =
      (g.logDerivHolderConst : ℝ) * g.maxBaseLength ^ g.holderExp *
        (g.contractionRate ^ g.holderExp) ^ n := by
    rw [Real.mul_rpow (pow_nonneg g.contractionRate_pos.le n) g.maxBaseLength_pos.le,
      ← Real.rpow_natCast g.contractionRate n, ← Real.rpow_mul g.contractionRate_pos.le,
      mul_comm (n : ℝ) g.holderExp, Real.rpow_mul g.contractionRate_pos.le,
      Real.rpow_natCast]
    ring
  calc
    |g.limitGeomStep θ n x|
      ≤ (g.logDerivHolderConst : ℝ) * |g.wordInvBranch (thetaSuffix θ n) x -
          g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ))| ^ g.holderExp := hhol
    _ ≤ (g.logDerivHolderConst : ℝ) *
          (g.contractionRate ^ n * g.maxBaseLength) ^ g.holderExp :=
        mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg _)
    _ = (g.logDerivHolderConst : ℝ) * g.maxBaseLength ^ g.holderExp *
          (g.contractionRate ^ g.holderExp) ^ n := hrhs

lemma abs_limitGeomStep_sub_le (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (n : ℕ)
    {x y : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) (hy : y ∈ g.baseInterval (thetaZero θ)) :
    |g.limitGeomStep θ n x - g.limitGeomStep θ n y| ≤
      (g.logDerivHolderConst : ℝ) * (g.contractionRate ^ g.holderExp) ^ n *
        |x - y| ^ g.holderExp := by
  let w := thetaSuffix θ (n + 1)
  let e : B := ⟨(w 0, w 1), w.step_mem 0⟩
  have hwn_last : (thetaSuffix θ n).last = thetaZero θ := thetaSuffix_last θ n
  have he2 : e.1.2 = (thetaSuffix θ n).head := thetaSuffix_succ_one_eq_head θ n
  have hm_x : g.wordInvBranch (thetaSuffix θ n) x ∈ g.baseInterval e.1.2 :=
    he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hx)
  have hm_y : g.wordInvBranch (thetaSuffix θ n) y ∈ g.baseInterval e.1.2 :=
    he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hy)
  have hsub : g.limitGeomStep θ n x - g.limitGeomStep θ n y =
      Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2)
          (g.wordInvBranch (thetaSuffix θ n) x)| -
        Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2)
          (g.wordInvBranch (thetaSuffix θ n) y)| := by
    simp only [limitGeomStep, e, w]; ring
  rw [hsub]
  have hhol := g.abs_log_abs_derivWithin_invBranch_sub_le e hm_x hm_y
  have hdist := g.dist_wordInvBranch_le (thetaSuffix θ n) (hwn_last.symm ▸ hx)
    (hwn_last.symm ▸ hy)
  have hpow : |g.wordInvBranch (thetaSuffix θ n) x -
        g.wordInvBranch (thetaSuffix θ n) y| ^ g.holderExp ≤
      (g.contractionRate ^ n * |x - y|) ^ g.holderExp :=
    Real.rpow_le_rpow (abs_nonneg _) hdist g.holderExp_pos.le
  have hrhs : (g.logDerivHolderConst : ℝ) * (g.contractionRate ^ n * |x - y|) ^ g.holderExp =
      (g.logDerivHolderConst : ℝ) * (g.contractionRate ^ g.holderExp) ^ n *
        |x - y| ^ g.holderExp := by
    rw [Real.mul_rpow (pow_nonneg g.contractionRate_pos.le n) (abs_nonneg _),
      ← Real.rpow_natCast g.contractionRate n, ← Real.rpow_mul g.contractionRate_pos.le,
      mul_comm (n : ℝ) g.holderExp, Real.rpow_mul g.contractionRate_pos.le,
      Real.rpow_natCast]
    ring
  exact hhol.trans ((mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg _)).trans_eq hrhs)

lemma contractionRate_rpow_holderExp_lt_one (g : TypeSigmaExpandingMap B) :
    g.contractionRate ^ g.holderExp < 1 :=
  Real.rpow_lt_one g.contractionRate_pos.le g.contractionRate_lt_one g.holderExp_pos

lemma contractionRate_rpow_holderExp_pos (g : TypeSigmaExpandingMap B) :
    0 < g.contractionRate ^ g.holderExp :=
  Real.rpow_pos_of_pos g.contractionRate_pos g.holderExp

/-- Uniform geometric distortion tail constant
$\frac{C_{\log} L_{\max}^\varepsilon}{1 - \lambda^\varepsilon}$. -/
noncomputable def distortionTailConst (g : TypeSigmaExpandingMap B) : ℝ :=
  (g.logDerivHolderConst : ℝ) * g.maxBaseLength ^ g.holderExp /
    (1 - g.contractionRate ^ g.holderExp)

lemma distortionTailConst_def (g : TypeSigmaExpandingMap B) :
    g.distortionTailConst = (g.logDerivHolderConst : ℝ) * g.maxBaseLength ^ g.holderExp /
      (1 - g.contractionRate ^ g.holderExp) := rfl

lemma distortionTailConst_nonneg (g : TypeSigmaExpandingMap B) : 0 ≤ g.distortionTailConst := by
  unfold distortionTailConst
  have h1 : 0 < 1 - g.contractionRate ^ g.holderExp :=
    sub_pos.mpr g.contractionRate_rpow_holderExp_lt_one
  exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
    (Real.rpow_nonneg g.maxBaseLength_pos.le _)) h1.le

/-- Limiting log-density $\log \rho^{\underline{\theta}}(x) := \sum_{n=0}^{\infty}
\Delta_n^{\underline{\theta}}(x)$. -/
noncomputable def limitLogDeriv (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (x : ℝ) : ℝ :=
  ∑' n : ℕ, g.limitGeomStep θ n x

lemma limitLogDeriv_def (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (x : ℝ) :
    g.limitLogDeriv θ x = ∑' n : ℕ, g.limitGeomStep θ n x := rfl

lemma summable_limitGeomStep (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) {x : ℝ}
    (hx : x ∈ g.baseInterval (thetaZero θ)) : Summable (fun n ↦ g.limitGeomStep θ n x) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one g.contractionRate_rpow_holderExp_pos.le
      g.contractionRate_rpow_holderExp_lt_one).mul_left _)
    fun n ↦ by simpa [Real.norm_eq_abs] using g.abs_limitGeomStep_le θ n hx

@[simp, grind =] lemma limitLogDeriv_baseLeft (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) : g.limitLogDeriv θ (g.baseLeft (thetaZero θ)) = 0 := by
  simp [limitLogDeriv_def, g.limitGeomStep_baseLeft]

/-- Uniform exponential approximation error for the partial log-density sums. -/
theorem abs_limitLogDeriv_sub_partial_le (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (n : ℕ) {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    |g.limitLogDeriv θ x - g.wordLogDerivRatio (thetaSuffix θ n) x| ≤
      g.distortionTailConst * (g.contractionRate ^ g.holderExp) ^ n := by
  rw [g.wordLogDerivRatio_thetaSuffix_eq_sum θ n hx, limitLogDeriv_def]
  have hsum := g.summable_limitGeomStep θ hx
  rw [← hsum.sum_add_tsum_nat_add n, add_sub_cancel_left]
  set r := g.contractionRate ^ g.holderExp
  set C0 := (g.logDerivHolderConst : ℝ) * g.maxBaseLength ^ g.holderExp
  have hr0 : 0 ≤ r := g.contractionRate_rpow_holderExp_pos.le
  have hr1 : r < 1 := g.contractionRate_rpow_holderExp_lt_one
  have hmaj : Summable fun k : ℕ ↦ C0 * r ^ (k + n) := by
    have hpow : (fun k : ℕ ↦ C0 * r ^ (k + n)) = fun k : ℕ ↦ (C0 * r ^ n) * r ^ k := by
      ext k; rw [pow_add]; ring
    rw [hpow]; exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle_sum := (norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective n)).norm).trans
    ((hsum.comp_injective (add_left_injective n)).norm.tsum_le_tsum
      (fun k ↦ by simpa [Real.norm_eq_abs] using g.abs_limitGeomStep_le θ (k + n) hx) hmaj)
  have htsum_eq : ∑' k : ℕ, C0 * r ^ (k + n) = g.distortionTailConst * r ^ n := by
    have hpow : (fun k : ℕ ↦ C0 * r ^ (k + n)) = fun k : ℕ ↦ (C0 * r ^ n) * r ^ k := by
      ext k; rw [pow_add]; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, distortionTailConst_def]; ring
  simpa [Real.norm_eq_abs, htsum_eq] using hle_sum

lemma abs_limitLogDeriv_le (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) {x : ℝ}
    (hx : x ∈ g.baseInterval (thetaZero θ)) :
    |g.limitLogDeriv θ x| ≤ g.distortionTailConst := by
  have h0 := g.abs_limitLogDeriv_sub_partial_le θ 0 hx
  rw [g.wordLogDerivRatio_zero (thetaSuffix θ 0) ((thetaSuffix_last θ 0).symm ▸ hx), sub_zero,
    pow_zero, mul_one] at h0
  exact h0

/-- Uniform Hölder constant for `g.limitLogDeriv θ` on `g.baseInterval (thetaZero θ)`. -/
noncomputable def limitLogDerivHolderConst (g : TypeSigmaExpandingMap B) : ℝ≥0 :=
  g.logDerivHolderConst / Real.toNNReal (1 - g.contractionRate ^ g.holderExp)

/-- Uniform Hölder regularity of `g.limitLogDeriv θ` on `g.baseInterval (thetaZero θ)`. -/
theorem holderOnWith_limitLogDeriv (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    HolderOnWith g.limitLogDerivHolderConst (Real.toNNReal g.holderExp)
      (g.limitLogDeriv θ) (g.baseInterval (thetaZero θ)) := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow,
    coe_nndist, coe_nndist, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ g.holderExp_pos.le]
  set r := g.contractionRate ^ g.holderExp
  have hr0 : 0 ≤ r := g.contractionRate_rpow_holderExp_pos.le
  have hr1 : r < 1 := g.contractionRate_rpow_holderExp_lt_one
  have hsum_x := g.summable_limitGeomStep θ hx
  have hsum_y := g.summable_limitGeomStep θ hy
  rw [limitLogDeriv_def, limitLogDeriv_def, ← hsum_x.tsum_sub hsum_y]
  have hmaj : Summable fun n : ℕ ↦ (g.logDerivHolderConst : ℝ) * r ^ n * |x - y| ^ g.holderExp := by
    have h_eq : (fun n : ℕ ↦ (g.logDerivHolderConst : ℝ) * r ^ n * |x - y| ^ g.holderExp) =
        fun n ↦ ((g.logDerivHolderConst : ℝ) * |x - y| ^ g.holderExp) * r ^ n := by
      ext n; ring
    rw [h_eq]; exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hbound : |∑' n : ℕ, (g.limitGeomStep θ n x - g.limitGeomStep θ n y)| ≤
      ∑' n : ℕ, (g.logDerivHolderConst : ℝ) * r ^ n * |x - y| ^ g.holderExp :=
    (norm_tsum_le_tsum_norm (hsum_x.sub hsum_y).norm).trans
      ((hsum_x.sub hsum_y).norm.tsum_le_tsum
        (fun n ↦ by simpa [Real.norm_eq_abs] using g.abs_limitGeomStep_sub_le θ n hx hy) hmaj)
  have hsum_val : ∑' n : ℕ, (g.logDerivHolderConst : ℝ) * r ^ n * |x - y| ^ g.holderExp =
      (g.limitLogDerivHolderConst : ℝ) * |x - y| ^ g.holderExp := by
    have h_eq : (fun n : ℕ ↦ (g.logDerivHolderConst : ℝ) * r ^ n * |x - y| ^ g.holderExp) =
        fun n ↦ ((g.logDerivHolderConst : ℝ) * |x - y| ^ g.holderExp) * r ^ n := by
      ext n; ring
    rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, limitLogDerivHolderConst,
      NNReal.coe_div, Real.coe_toNNReal _ (sub_pos.mpr hr1).le]
    ring
  exact hbound.trans_eq hsum_val

lemma continuousOn_limitLogDeriv (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    ContinuousOn (g.limitLogDeriv θ) (g.baseInterval (thetaZero θ)) :=
  (g.holderOnWith_limitLogDeriv θ).continuousOn (Real.toNNReal_pos.mpr g.holderExp_pos)

/-- Distance-to-word-length bound: `|g.limitLogDeriv θ₁ x - g.limitLogDeriv θ₂ x|` decays
geometrically in common suffix length `n`. -/
theorem abs_limitLogDeriv_sub_le_of_thetaAt_eq (g : TypeSigmaExpandingMap B)
    {θ₁ θ₂ : LeftShiftSpace B} (n : ℕ) (h : ∀ j ≤ n + 1, thetaAt θ₁ j = thetaAt θ₂ j)
    {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ₁)) :
    |g.limitLogDeriv θ₁ x - g.limitLogDeriv θ₂ x| ≤
      2 * g.distortionTailConst * (g.contractionRate ^ g.holderExp) ^ (n + 1) := by
  have hz : thetaZero θ₁ = thetaZero θ₂ := h 0 (Nat.zero_le _)
  have hx₂ : x ∈ g.baseInterval (thetaZero θ₂) := hz ▸ hx
  have hpart : g.wordLogDerivRatio (thetaSuffix θ₁ (n + 1)) x =
      g.wordLogDerivRatio (thetaSuffix θ₂ (n + 1)) x := by
    rw [thetaSuffix_eq_of_thetaAt_eq h]
  have h1 := g.abs_limitLogDeriv_sub_partial_le θ₁ (n + 1) hx
  have h2 := g.abs_limitLogDeriv_sub_partial_le θ₂ (n + 1) hx₂
  rw [← hpart] at h2
  calc
    |g.limitLogDeriv θ₁ x - g.limitLogDeriv θ₂ x|
      = |(g.limitLogDeriv θ₁ x - g.wordLogDerivRatio (thetaSuffix θ₁ (n + 1)) x) -
          (g.limitLogDeriv θ₂ x - g.wordLogDerivRatio (thetaSuffix θ₁ (n + 1)) x)| := by
        ring_nf
    _ ≤ |g.limitLogDeriv θ₁ x - g.wordLogDerivRatio (thetaSuffix θ₁ (n + 1)) x| +
          |g.limitLogDeriv θ₂ x - g.wordLogDerivRatio (thetaSuffix θ₁ (n + 1)) x| :=
        abs_sub _ _
    _ ≤ g.distortionTailConst * (g.contractionRate ^ g.holderExp) ^ (n + 1) +
          g.distortionTailConst * (g.contractionRate ^ g.holderExp) ^ (n + 1) :=
        add_le_add h1 h2
    _ = 2 * g.distortionTailConst * (g.contractionRate ^ g.holderExp) ^ (n + 1) := by ring

/-- When `g` is affine, every distortion step and the entire series `limitLogDeriv` vanish. -/
theorem limitLogDeriv_eq_zero_of_isAffine (g : TypeSigmaExpandingMap B) (hg : g.IsAffine)
    (θ : LeftShiftSpace B) {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    g.limitLogDeriv θ x = 0 := by
  have hstep : ∀ n : ℕ, g.limitGeomStep θ n x = 0 := fun n ↦ by
    let w := thetaSuffix θ (n + 1)
    let e : B := ⟨(w 0, w 1), w.step_mem 0⟩
    have hwn_last : (thetaSuffix θ n).last = thetaZero θ := thetaSuffix_last θ n
    have he2 : e.1.2 = (thetaSuffix θ n).head := thetaSuffix_succ_one_eq_head θ n
    rcases hg e with ⟨p, q, hpq⟩
    have hm_x : g.wordInvBranch (thetaSuffix θ n) x ∈ g.baseInterval e.1.2 :=
      he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hx)
    have hL : g.baseLeft (thetaZero θ) ∈ g.baseInterval (thetaZero θ) :=
      left_mem_Icc.mpr (g.lt_base _).le
    have hm_L : g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)) ∈
        g.baseInterval e.1.2 :=
      he2 ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) (hwn_last.symm ▸ hL)
    have hderiv_const : ∀ u ∈ g.baseInterval e.1.2,
        derivWithin (g.invBranch e) (g.baseInterval e.1.2) u = p⁻¹ := fun u hu ↦ by
      rw [g.derivWithin_invBranch e hu]
      have ht := g.mapsTo_invBranch e hu
      have hdw : derivWithin (g.branch e) (g.subInterval e) (g.invBranch e u) =
          deriv (g.branch e) (g.invBranch e u) :=
        (g.differentiableAt_branch e ht).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (g.lt_sub e) _ ht)
      have haff0 : HasDerivWithinAt (fun t : ℝ ↦ p * t + q) (p * 1) (g.subInterval e)
          (g.invBranch e u) :=
        (((hasDerivAt_id (g.invBranch e u)).const_mul p).add_const q).hasDerivWithinAt
      rw [mul_one] at haff0
      have haff : derivWithin (fun t ↦ p * t + q) (g.subInterval e) (g.invBranch e u) = p :=
        haff0.derivWithin (uniqueDiffOn_Icc (g.lt_sub e) _ ht)
      have hcongr : derivWithin (g.branch e) (g.subInterval e) (g.invBranch e u) =
          derivWithin (fun t ↦ p * t + q) (g.subInterval e) (g.invBranch e u) :=
        derivWithin_congr hpq (hpq _ ht)
      rw [← hdw, hcongr, haff]
    simp only [limitGeomStep, e, w, hderiv_const _ hm_x, hderiv_const _ hm_L, sub_self]
  simp only [limitLogDeriv_def, hstep, tsum_zero]

/-- Limiting positive density $\rho^{\underline{\theta}}(x) :=
\exp(\mathrm{limitLogDeriv}\ g\ \theta\ x)$. -/
noncomputable def limitDensity (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B)
    (x : ℝ) : ℝ :=
  Real.exp (g.limitLogDeriv θ x)

lemma limitDensity_def (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (x : ℝ) :
    g.limitDensity θ x = Real.exp (g.limitLogDeriv θ x) := rfl

lemma limitDensity_pos (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (x : ℝ) :
    0 < g.limitDensity θ x :=
  Real.exp_pos _

@[simp, grind =] lemma limitDensity_baseLeft (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) : g.limitDensity θ (g.baseLeft (thetaZero θ)) = 1 := by
  simp [limitDensity_def]

lemma continuousOn_limitDensity (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    ContinuousOn (g.limitDensity θ) (g.baseInterval (thetaZero θ)) :=
  Real.continuous_exp.comp_continuousOn (g.continuousOn_limitLogDeriv θ)

lemma limitDensity_bounds (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) {x : ℝ}
    (hx : x ∈ g.baseInterval (thetaZero θ)) :
    Real.exp (-g.distortionTailConst) ≤ g.limitDensity θ x ∧
      g.limitDensity θ x ≤ Real.exp g.distortionTailConst := by
  have hb := abs_le.mp (g.abs_limitLogDeriv_le θ hx)
  exact ⟨Real.exp_le_exp.mpr hb.1, Real.exp_le_exp.mpr hb.2⟩

lemma limitDensity_eq_one_of_isAffine (g : TypeSigmaExpandingMap B) (hg : g.IsAffine)
    (θ : LeftShiftSpace B) {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    g.limitDensity θ x = 1 := by
  simp [limitDensity_def, g.limitLogDeriv_eq_zero_of_isAffine hg θ hx]

private lemma abs_exp_sub_exp_le {D u v : ℝ} (hu : |u| ≤ D) (hv : |v| ≤ D) :
    |Real.exp u - Real.exp v| ≤ Real.exp D * |u - v| := by
  have hD : 0 ≤ D := (abs_nonneg u).trans hu
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · have hu0 : u = 0 := abs_nonpos_iff.mp hu
    have hv0 : v = 0 := abs_nonpos_iff.mp hv
    simp [hu0, hv0]
  · have hlip : LipschitzOnWith (Real.toNNReal (Real.exp D)) Real.exp (Icc (-D) D) := by
      refine Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Icc (-D) D)
        (fun t _ ↦ Real.differentiableAt_exp.differentiableWithinAt) fun t ht ↦ ?_
      have hdw : derivWithin Real.exp (Icc (-D) D) t = Real.exp t := by
        rw [Real.differentiableAt_exp.hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by linarith) t ht), Real.deriv_exp]
      rw [hdw, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
        Real.coe_toNNReal _ (Real.exp_pos D).le]
      exact Real.exp_le_exp.mpr ht.2
    simpa [Real.dist_eq, Real.coe_toNNReal _ (Real.exp_pos D).le] using
      hlip.dist_le_mul u (abs_le.mp hu) v (abs_le.mp hv)

lemma abs_wordLogDerivRatio_le (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) (n : ℕ)
    {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    |g.wordLogDerivRatio (thetaSuffix θ n) x| ≤ g.distortionTailConst := by
  rw [g.wordLogDerivRatio_thetaSuffix_eq_sum θ n hx]
  set r := g.contractionRate ^ g.holderExp
  set C0 := (g.logDerivHolderConst : ℝ) * g.maxBaseLength ^ g.holderExp
  have hr0 : 0 ≤ r := g.contractionRate_rpow_holderExp_pos.le
  have hr1 : r < 1 := g.contractionRate_rpow_holderExp_lt_one
  have hsum_maj : Summable fun k : ℕ ↦ C0 * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C0
  have h1 : |∑ k ∈ Finset.range n, g.limitGeomStep θ k x| ≤
      ∑ k ∈ Finset.range n, C0 * r ^ k :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ g.abs_limitGeomStep_le θ k hx)
  have h2 : ∑ k ∈ Finset.range n, C0 * r ^ k ≤ ∑' k : ℕ, C0 * r ^ k :=
    hsum_maj.sum_le_tsum (Finset.range n) fun k _ ↦
      mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg g.maxBaseLength_pos.le _))
        (pow_nonneg hr0 k)
  have h3 : ∑' k : ℕ, C0 * r ^ k = g.distortionTailConst := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, distortionTailConst_def]; ring
  exact (h1.trans h2).trans_eq h3

lemma abs_wordDensityRatio_sub_limitDensity_le (g : TypeSigmaExpandingMap B)
    (θ : LeftShiftSpace B) (n : ℕ) {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) :
    |g.wordDensityRatio (thetaSuffix θ n) x - g.limitDensity θ x| ≤
      Real.exp g.distortionTailConst * g.distortionTailConst *
        (g.contractionRate ^ g.holderExp) ^ n := by
  rw [← g.exp_wordLogDerivRatio (thetaSuffix θ n) ((thetaSuffix_last θ n).symm ▸ hx),
    limitDensity_def]
  have hlip := abs_exp_sub_exp_le (g.abs_wordLogDerivRatio_le θ n hx)
    (g.abs_limitLogDeriv_le θ hx)
  have herr := g.abs_limitLogDeriv_sub_partial_le θ n hx
  rw [abs_sub_comm] at herr
  exact hlip.trans ((mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le).trans_eq (by ring))

lemma abs_limitDensity_sub_le_of_thetaAt_eq (g : TypeSigmaExpandingMap B)
    {θ₁ θ₂ : LeftShiftSpace B} (n : ℕ) (h : ∀ j ≤ n + 1, thetaAt θ₁ j = thetaAt θ₂ j)
    {x : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ₁)) :
    |g.limitDensity θ₁ x - g.limitDensity θ₂ x| ≤
      2 * Real.exp g.distortionTailConst * g.distortionTailConst *
        (g.contractionRate ^ g.holderExp) ^ (n + 1) := by
  have hz : thetaZero θ₁ = thetaZero θ₂ := h 0 (Nat.zero_le _)
  have hlip := abs_exp_sub_exp_le (g.abs_limitLogDeriv_le θ₁ hx)
    (g.abs_limitLogDeriv_le θ₂ (hz ▸ hx))
  exact hlip.trans ((mul_le_mul_of_nonneg_left
    (g.abs_limitLogDeriv_sub_le_of_thetaAt_eq n h hx) (Real.exp_pos _).le).trans_eq (by ring))

end TypeSigmaExpandingMap

end Papers.arxiv_1306_5879
