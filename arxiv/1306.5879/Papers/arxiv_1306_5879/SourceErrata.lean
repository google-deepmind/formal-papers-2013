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

public import Papers.arxiv_1306_5879.ConfigurationSpace
public import Papers.arxiv_1306_5879.PresentationForward

import Mathlib.Tactic

/-!
# Counterexamples for Compiled Source Statement Discrepancies

Formalizes compiling counterexamples on genuine carriers for the two statement discrepancies
found in Section 2 (`arXiv:1306.5879v1`, `H.tex`) of M. Pourbarat, *Stable intersection of
middle-$\alpha$ Cantor sets*, under standard Lean axioms:

1. Nonlinear transition map target (`H.tex`, lines 239–240): the source specifies
   $F^{\underline{\theta}}$ onto $I(\theta_{-1}, \theta_0)$ rather than the limit-geometry
   image $k^{\underline{\theta}}(I(\theta_{-1}, \theta_0))$, which fails for non-affine
   type-$\Sigma$ expanding maps (`errExpandingMap`).
2. Universal quantifier in recurrent compact set definition (`H.tex`, lines 252–259): the source
   quantifies universally over all $(\ell, \ell')$ with $\ell + \ell' > 0$ rather than
   existentially (`IsRecurrentCompact`, cf. [MY] §2.3), which no nonempty compact set in
   $\mathcal{C}$ satisfies (`not_universalRecurrentCompact_middleAlpha`).

## Main declarations

* `Papers.arxiv_1306_5879.errExpandingMap`, `Papers.arxiv_1306_5879.errConstZero`,
  `Papers.arxiv_1306_5879.errExpandingMap_limitGeom_quarter_gt`,
  `Papers.arxiv_1306_5879.errExpandingMap_rawTransition_ne`,
  `Papers.arxiv_1306_5879.errExpandingMap_standing_hypotheses`: explicit non-affine
  counterexample to the raw $I(\theta_{-1}, \theta_0)$ transition target (`H.tex`, lines 239–240)
  together with standing-hypothesis and non-affinity verification.
* `Papers.arxiv_1306_5879.UniversalRecurrentCompact`,
  `Papers.arxiv_1306_5879.not_universalRecurrentCompact_middleAlpha`,
  `Papers.arxiv_1306_5879.exists_nonempty_isCompact_middleAlphaQuotient`: universal disproof of
  the $(\forall \ell, \ell')$ recurrent compact set definition (`H.tex`, lines 252–259) on all
  pairs of middle-$\alpha$ presentations, with standing-hypothesis non-vacuity witness.

## Source correspondence

* Section 2, Part 1 (`H.tex`, lines 239–240): transition map $F^{\underline{\theta}}$.
* Section 2, Part 2 (`H.tex`, lines 252–259): definition of recurrent compact sets in $\mathcal{C}$.
-/

public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

/-! ### 1. Counterexample to raw transition target (`H.tex`, lines 239–240) -/

section NonlinearTransitionErratum

/-- Full transition set on `{0, 1} : Fin 2` for the nonlinear counterexample. -/
@[expose] def errFullTransitions : Finset (Fin 2 × Fin 2) := Finset.univ

lemma errFullTransitions_def : errFullTransitions = (Finset.univ : Finset (Fin 2 × Fin 2)) := rfl

private lemma err_branch_left_contDiff : ContDiff ℝ 1 (fun t : ℝ ↦ 3 * t + 4 * t ^ 2) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))

private lemma err_branch_left_deriv (t : ℝ) :
    deriv (fun u : ℝ ↦ 3 * u + 4 * u ^ 2) t = 3 + 8 * t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 3 * u) (3 * 1) t := (hasDerivAt_id t).const_mul 3
  have h2 : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 2) (4 * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 4
  have h : HasDerivAt (fun u : ℝ ↦ 3 * u + 4 * u ^ 2) (3 * 1 + 4 * (2 * t ^ (2 - 1))) t :=
    h1.add h2
  rw [h.deriv]; ring

private lemma err_branch_right_deriv (t : ℝ) :
    deriv (fun u : ℝ ↦ 4 * u - 3) t = 4 := by
  have h : HasDerivAt (fun u : ℝ ↦ 4 * u - 3) (4 * 1) t :=
    ((hasDerivAt_id t).const_mul 4).sub_const 3
  rw [h.deriv, mul_one]

/-- Explicit smooth non-affine full-shift `TypeSigmaExpandingMap` on `Fin 2` with left branch
$3t + 4t^2$ on $[0, 1/4]$ and right branch $4t - 3$ on $[3/4, 1]$. -/
@[expose] noncomputable def errExpandingMap : TypeSigmaExpandingMap errFullTransitions where
  baseLeft _ := 0
  baseRight _ := 1
  lt_base _ := zero_lt_one
  subLeft e := if e.1.2 = 0 then 0 else 3 / 4
  subRight e := if e.1.2 = 0 then 1 / 4 else 1
  lt_sub e := by rcases e with ⟨⟨a, b⟩, _⟩; fin_cases b <;> dsimp <;> norm_num
  sub_subset_base e := by
    intro x hx; rcases e with ⟨⟨a, b⟩, _⟩; fin_cases b <;> dsimp at hx ⊢ <;>
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  pairwise_disjoint_sub := by
    intro e₁ e₂ hne heq
    rcases e₁ with ⟨⟨a₁, b₁⟩, h₁⟩; rcases e₂ with ⟨⟨a₂, b₂⟩, h₂⟩
    change a₁ = a₂ at heq; subst heq
    have hb : b₁ ≠ b₂ := fun h ↦ hne (Subtype.ext (Prod.ext rfl h))
    fin_cases b₁ <;> fin_cases b₂
    · exact absurd rfl hb
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by dsimp at hx₁ hx₂; linarith [hx₁.2, hx₂.1]
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by dsimp at hx₁ hx₂; linarith [hx₁.1, hx₂.2]
    · exact absurd rfl hb
  branch e t := if e.1.2 = 0 then 3 * t + 4 * t ^ 2 else 4 * t - 3
  branchNbhd _ := Set.univ
  isOpen_branchNbhd _ := isOpen_univ
  sub_subset_branchNbhd _ := Set.subset_univ _
  holderExp := 1
  holderExp_pos := zero_lt_one
  holderConst := 8
  contDiffOn_branch e := by
    by_cases hb : e.1.2 = 0
    · simp only [hb, ↓reduceIte]; exact err_branch_left_contDiff.contDiffOn
    · simp only [hb, ↓reduceIte]
      exact ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
  holderOn_deriv e := by
    intro x _ y _
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
      NNReal.coe_rpow, coe_nndist, coe_nndist, Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ zero_le_one, Real.rpow_one]
    by_cases hb : e.1.2 = 0
    · simp only [hb, ↓reduceIte, err_branch_left_deriv]
      rw [show (3 + 8 * x) - (3 + 8 * y) = 8 * (x - y) by ring, abs_mul]
      norm_num
    · simp only [hb, ↓reduceIte, err_branch_right_deriv, sub_self, abs_zero]
      positivity
  one_lt_abs_deriv e t ht := by
    by_cases hb : e.1.2 = 0
    · simp only [hb, ↓reduceIte, err_branch_left_deriv]
      simp only [hb, ↓reduceIte, Set.mem_Icc] at ht
      rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    · simp only [hb, ↓reduceIte, err_branch_right_deriv]; norm_num
  image_branch e := by
    by_cases hb : e.1.2 = 0
    · simp only [hb, ↓reduceIte]
      ext y; simp only [Set.mem_image, Set.mem_Icc]
      refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩, ?_⟩
      intro ⟨hy0, hy1⟩
      have hdisc : 0 ≤ (3 : ℝ) ^ 2 + 16 * y := by linarith
      let t := (-3 + Real.sqrt (9 + 16 * y)) / 8
      have hsq : Real.sqrt (9 + 16 * y) ^ 2 = 9 + 16 * y := Real.sq_sqrt (by linarith)
      have hsqrt_lo : 3 ≤ Real.sqrt (9 + 16 * y) := by
        nlinarith [Real.sqrt_nonneg (9 + 16 * y)]
      have hsqrt_hi : Real.sqrt (9 + 16 * y) ≤ 5 := by
        nlinarith [Real.sqrt_nonneg (9 + 16 * y)]
      refine ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, ?_⟩
      dsimp [t]; linarith [hsq]
    · simp only [hb, ↓reduceIte]
      ext y; simp only [Set.mem_image, Set.mem_Icc]
      refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      intro ⟨hy0, hy1⟩
      exact ⟨(y + 3) / 4, ⟨by linarith, by linarith⟩, by ring⟩

/-- Constant all-`0` left-infinite shift sequence in `LeftShiftSpace errFullTransitions`. -/
@[expose] def errConstZero : LeftShiftSpace errFullTransitions :=
  ⟨fun _ ↦ 0, fun _ _ ↦ Finset.mem_univ _⟩

@[simp, grind =] lemma thetaZero_errConstZero : thetaZero errConstZero = 0 := rfl

@[simp, grind =] lemma errExpandingMap_baseLeft (a : Fin 2) :
    errExpandingMap.baseLeft a = 0 := rfl

@[simp, grind =] lemma errExpandingMap_baseRight (a : Fin 2) :
    errExpandingMap.baseRight a = 1 := rfl

@[simp, grind =] lemma errExpandingMap_baseInterval (a : Fin 2) :
    errExpandingMap.baseInterval a = Set.Icc 0 1 := rfl

/-- Transition edge `(0, 0)` in `errFullTransitions`. -/
@[expose] def errEdge00 : errFullTransitions := ⟨(0, 0), Finset.mem_univ _⟩

private lemma errExpandingMap_subInterval_00 :
    errExpandingMap.subInterval errEdge00 = Set.Icc 0 (1 / 4) := rfl

private lemma errExpandingMap_strictMonoOn_invBranch_00 :
    StrictMonoOn (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1) := by
  have hmono := errExpandingMap.strictMonoOn_or_strictAntiOn_invBranch errEdge00
  rw [errExpandingMap_baseInterval] at hmono
  rcases hmono with hm | ha
  · exact hm
  · exfalso
    have h0_mem : (0 : ℝ) ∈ errExpandingMap.baseInterval errEdge00.1.2 := by
      rw [errExpandingMap_baseInterval]; exact left_mem_Icc.mpr zero_le_one
    have h1_mem : (1 : ℝ) ∈ errExpandingMap.baseInterval errEdge00.1.2 := by
      rw [errExpandingMap_baseInterval]; exact right_mem_Icc.mpr zero_le_one
    have hL : errExpandingMap.invBranch errEdge00 0 = 0 := by
      apply errExpandingMap.injOn_branch errEdge00
      · exact errExpandingMap.mapsTo_invBranch errEdge00 h0_mem
      · rw [errExpandingMap_subInterval_00]; exact ⟨le_rfl, by norm_num⟩
      · rw [errExpandingMap.branch_invBranch errEdge00 h0_mem]
        change 0 = (if (errEdge00.1.2 : Fin 2) = 0 then (3 : ℝ) * 0 + 4 * 0 ^ 2 else 4 * 0 - 3)
        simp [errEdge00]
    have hR : errExpandingMap.invBranch errEdge00 1 = 1 / 4 := by
      apply errExpandingMap.injOn_branch errEdge00
      · exact errExpandingMap.mapsTo_invBranch errEdge00 h1_mem
      · rw [errExpandingMap_subInterval_00]; exact ⟨by norm_num, le_rfl⟩
      · rw [errExpandingMap.branch_invBranch errEdge00 h1_mem]
        change 1 = (if (errEdge00.1.2 : Fin 2) = 0 then (3 : ℝ) * (1 / 4) + 4 * (1 / 4) ^ 2
          else 4 * (1 / 4) - 3)
        simp [errEdge00]; norm_num
    have hlt := ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    linarith [hL, hR]

private lemma errExpandingMap_strictMonoOn_wordInvBranch_constZero (n : ℕ) :
    StrictMonoOn (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n)) (Set.Icc 0 1) := by
  have hmono := errExpandingMap.strictMonoOn_or_strictAntiOn_wordInvBranch
    (thetaSuffix errConstZero n)
  rw [errExpandingMap_baseInterval] at hmono
  rcases hmono with hm | ha
  · exact hm
  · exfalso
    induction n with
    | zero =>
      have hlt := ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
      simp at hlt; linarith
    | succ m ih =>
      have hprev := errExpandingMap.strictMonoOn_or_strictAntiOn_wordInvBranch
        (thetaSuffix errConstZero m)
      rw [errExpandingMap_baseInterval] at hprev
      rcases hprev with hm_prev | ha_prev
      · have he_eq : (⟨((thetaSuffix errConstZero (m + 1)) 0,
            (thetaSuffix errConstZero (m + 1)) 1),
            (thetaSuffix errConstZero (m + 1)).step_mem 0⟩ : errFullTransitions) = errEdge00 := by
          ext <;> rfl
        have hsucc : errExpandingMap.wordInvBranch (thetaSuffix errConstZero (m + 1)) =
            errExpandingMap.invBranch errEdge00 ∘
              errExpandingMap.wordInvBranch (thetaSuffix errConstZero m) := by
          rw [TypeSigmaExpandingMap.wordInvBranch_succ, he_eq, thetaSuffix_succ_tail]
        have hlt := ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
        rw [hsucc, Function.comp_apply, Function.comp_apply] at hlt
        have h0_mem : errExpandingMap.wordInvBranch (thetaSuffix errConstZero m) 0 ∈
            Set.Icc (0 : ℝ) 1 := by
          have := errExpandingMap.mapsTo_wordInvBranch (thetaSuffix errConstZero m)
            (by rw [errExpandingMap_baseInterval]; exact left_mem_Icc.mpr zero_le_one)
          rwa [errExpandingMap_baseInterval] at this
        have h1_mem : errExpandingMap.wordInvBranch (thetaSuffix errConstZero m) 1 ∈
            Set.Icc (0 : ℝ) 1 := by
          have := errExpandingMap.mapsTo_wordInvBranch (thetaSuffix errConstZero m)
            (by rw [errExpandingMap_baseInterval]; exact right_mem_Icc.mpr zero_le_one)
          rwa [errExpandingMap_baseInterval] at this
        have hmono_lt := errExpandingMap_strictMonoOn_invBranch_00 h0_mem h1_mem
          (hm_prev (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one)
        linarith
      · exact ih ha_prev

private lemma errExpandingMap_invBranch_00_one :
    errExpandingMap.invBranch errEdge00 1 = 1 / 4 := by
  have h1_mem : (1 : ℝ) ∈ errExpandingMap.baseInterval errEdge00.1.2 := by
    rw [errExpandingMap_baseInterval]; exact right_mem_Icc.mpr zero_le_one
  apply errExpandingMap.injOn_branch errEdge00
  · exact errExpandingMap.mapsTo_invBranch errEdge00 h1_mem
  · rw [errExpandingMap_subInterval_00]; exact ⟨by norm_num, le_rfl⟩
  · rw [errExpandingMap.branch_invBranch errEdge00 h1_mem]
    change 1 = (if (errEdge00.1.2 : Fin 2) = 0 then (3 : ℝ) * (1 / 4) + 4 * (1 / 4) ^ 2
      else 4 * (1 / 4) - 3)
    simp [errEdge00]; norm_num

private lemma errExpandingMap_limitDensity_strictAntiOn :
    StrictAntiOn (errExpandingMap.limitDensity errConstZero) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [TypeSigmaExpandingMap.limitDensity_def, TypeSigmaExpandingMap.limitDensity_def,
    Real.exp_lt_exp]
  have hsum_x := errExpandingMap.summable_limitGeomStep errConstZero hx
  have hsum_y := errExpandingMap.summable_limitGeomStep errConstZero hy
  rw [TypeSigmaExpandingMap.limitLogDeriv_def, TypeSigmaExpandingMap.limitLogDeriv_def]
  have hstep_le : ∀ n : ℕ,
      errExpandingMap.limitGeomStep errConstZero n y ≤
        errExpandingMap.limitGeomStep errConstZero n x := fun n ↦ by
    have he_eq : (⟨((thetaSuffix errConstZero (n + 1)) 0,
          (thetaSuffix errConstZero (n + 1)) 1),
          (thetaSuffix errConstZero (n + 1)).step_mem 0⟩ : errFullTransitions) = errEdge00 := by
      ext <;> rfl
    have hx_mem : errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x ∈
        Set.Icc (0 : ℝ) 1 := by
      simpa using errExpandingMap.mapsTo_wordInvBranch (thetaSuffix errConstZero n) hx
    have hy_mem : errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y ∈
        Set.Icc (0 : ℝ) 1 := by
      simpa using errExpandingMap.mapsTo_wordInvBranch (thetaSuffix errConstZero n) hy
    have hfw_lt : errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x <
        errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y :=
      errExpandingMap_strictMonoOn_wordInvBranch_constZero n hx hy hxy
    have hinv_lt : errExpandingMap.invBranch errEdge00
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x) <
        errExpandingMap.invBranch errEdge00
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y) :=
      errExpandingMap_strictMonoOn_invBranch_00 hx_mem hy_mem hfw_lt
    have hd_x := errExpandingMap.derivWithin_invBranch errEdge00 hx_mem
    have hd_y := errExpandingMap.derivWithin_invBranch errEdge00 hy_mem
    have hx_sub := errExpandingMap.mapsTo_invBranch errEdge00 hx_mem
    have hy_sub := errExpandingMap.mapsTo_invBranch errEdge00 hy_mem
    have hbx : deriv (errExpandingMap.branch errEdge00) (errExpandingMap.invBranch errEdge00
        (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x)) =
        3 + 8 * errExpandingMap.invBranch errEdge00
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x) := by
      have hfn : errExpandingMap.branch errEdge00 = fun u : ℝ ↦ 3 * u + 4 * u ^ 2 := by
        ext u; simp [errExpandingMap, errEdge00]
      rw [hfn, err_branch_left_deriv]
    have hby : deriv (errExpandingMap.branch errEdge00) (errExpandingMap.invBranch errEdge00
        (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y)) =
        3 + 8 * errExpandingMap.invBranch errEdge00
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y) := by
      have hfn : errExpandingMap.branch errEdge00 = fun u : ℝ ↦ 3 * u + 4 * u ^ 2 := by
        ext u; simp [errExpandingMap, errEdge00]
      rw [hfn, err_branch_left_deriv]
    have hx_nn : 0 ≤ errExpandingMap.invBranch errEdge00
        (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x) := by
      rw [errExpandingMap_subInterval_00] at hx_sub
      exact hx_sub.1
    have hpos_denx : 0 < 3 + 8 * errExpandingMap.invBranch errEdge00
        (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x) := by linarith
    have hpos_deny : 0 < 3 + 8 * errExpandingMap.invBranch errEdge00
        (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y) := by linarith
    have hlt_log : Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1)
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y)| <
        Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1)
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x)| := by
      rw [show (Set.Icc 0 1 : Set ℝ) = errExpandingMap.baseInterval errEdge00.1.2 from rfl,
        hd_x, hd_y, hbx, hby, abs_inv, abs_inv, abs_of_pos hpos_denx, abs_of_pos hpos_deny,
        Real.log_inv, Real.log_inv]
      refine neg_lt_neg (Real.log_lt_log hpos_denx (by linarith))
    simp only [TypeSigmaExpandingMap.limitGeomStep_def]
    rw [he_eq]
    have he2 : thetaSuffix errConstZero (n + 1) 1 = errEdge00.1.2 := rfl
    rw [he2]
    change Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1)
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) y)| - _ ≤
        Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1)
          (errExpandingMap.wordInvBranch (thetaSuffix errConstZero n) x)| - _
    linarith [hlt_log]
  have hstep_0 : errExpandingMap.limitGeomStep errConstZero 0 y <
      errExpandingMap.limitGeomStep errConstZero 0 x := by
    have he_eq : (⟨((thetaSuffix errConstZero 1) 0, (thetaSuffix errConstZero 1) 1),
        (thetaSuffix errConstZero 1).step_mem 0⟩ : errFullTransitions) = errEdge00 := by
      ext <;> rfl
    have hd_x := errExpandingMap.derivWithin_invBranch errEdge00 hx
    have hd_y := errExpandingMap.derivWithin_invBranch errEdge00 hy
    have hinv_lt := errExpandingMap_strictMonoOn_invBranch_00 hx hy hxy
    have hx_sub := errExpandingMap.mapsTo_invBranch errEdge00 hx
    have hbx : deriv (errExpandingMap.branch errEdge00) (errExpandingMap.invBranch errEdge00 x) =
        3 + 8 * errExpandingMap.invBranch errEdge00 x := by
      have hfn : errExpandingMap.branch errEdge00 = fun u : ℝ ↦ 3 * u + 4 * u ^ 2 := by
        ext u; simp [errExpandingMap, errEdge00]
      rw [hfn, err_branch_left_deriv]
    have hby : deriv (errExpandingMap.branch errEdge00) (errExpandingMap.invBranch errEdge00 y) =
        3 + 8 * errExpandingMap.invBranch errEdge00 y := by
      have hfn : errExpandingMap.branch errEdge00 = fun u : ℝ ↦ 3 * u + 4 * u ^ 2 := by
        ext u; simp [errExpandingMap, errEdge00]
      rw [hfn, err_branch_left_deriv]
    have hx_nn : 0 ≤ errExpandingMap.invBranch errEdge00 x := by
      rw [errExpandingMap_subInterval_00] at hx_sub
      exact hx_sub.1
    have hpos_denx : 0 < 3 + 8 * errExpandingMap.invBranch errEdge00 x := by linarith
    have hpos_deny : 0 < 3 + 8 * errExpandingMap.invBranch errEdge00 y := by linarith
    have hlt_log : Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1) y| <
        Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1) x| := by
      rw [show (Set.Icc 0 1 : Set ℝ) = errExpandingMap.baseInterval errEdge00.1.2 from rfl,
        hd_x, hd_y, hbx, hby, abs_inv, abs_inv, abs_of_pos hpos_denx, abs_of_pos hpos_deny,
        Real.log_inv, Real.log_inv]
      refine neg_lt_neg (Real.log_lt_log hpos_denx (by linarith))
    simp only [TypeSigmaExpandingMap.limitGeomStep_def, thetaSuffix_zero,
      TypeSigmaExpandingMap.wordInvBranch_zero_apply]
    rw [he_eq]
    have he2 : thetaSuffix errConstZero 1 1 = errEdge00.1.2 := rfl
    rw [he2]
    change Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1) y| - _ <
        Real.log |derivWithin (errExpandingMap.invBranch errEdge00) (Set.Icc 0 1) x| - _
    linarith [hlt_log]
  rw [hsum_x.tsum_eq_zero_add, hsum_y.tsum_eq_zero_add]
  have hsx := (summable_nat_add_iff 1).mpr hsum_x
  have hsy := (summable_nat_add_iff 1).mpr hsum_y
  have htail := hsy.tsum_le_tsum (fun n ↦ hstep_le (n + 1)) hsx
  linarith

/-- On `errExpandingMap` and `errConstZero`, $k^{\underline{\theta}}(1/4) > 1/4$, so
$k^{\underline{\theta}}(I(0, 0)) \neq I(0, 0)$. -/
theorem errExpandingMap_limitGeom_quarter_gt :
    1 / 4 < errExpandingMap.limitGeom errConstZero (1 / 4) := by
  let ρ := errExpandingMap.limitDensity errConstZero
  let M := ρ (1 / 4)
  let M₁ := ρ (1 / 8)
  have hanti := errExpandingMap_limitDensity_strictAntiOn
  have hM₁ : M < M₁ := hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hcont : ContinuousOn ρ (Set.Icc 0 1) := by
    simpa [errExpandingMap_baseInterval] using
      errExpandingMap.continuousOn_limitDensity errConstZero
  have hint_0_8 : IntervalIntegrable ρ volume 0 (1 / 8) :=
    (hcont.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hint_8_4 : IntervalIntegrable ρ volume (1 / 8) (1 / 4) :=
    (hcont.mono (Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc
      (by norm_num)
  have hint_0_4 : IntervalIntegrable ρ volume 0 (1 / 4) :=
    (hcont.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hint_4_1 : IntervalIntegrable ρ volume (1 / 4) 1 :=
    (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  have hI1 : (1 / 8 : ℝ) * M₁ ≤ ∫ t in (0 : ℝ)..(1 / 8), ρ t := by
    have hlo := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 8)
      intervalIntegrable_const hint_0_8 fun t ht ↦
        hanti.antitoneOn ⟨ht.1, by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo
    exact hlo
  have hI2 : (1 / 8 : ℝ) * M ≤ ∫ t in (1 / 8 : ℝ)..(1 / 4), ρ t := by
    have hlo := intervalIntegral.integral_mono_on (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
      intervalIntegrable_const hint_8_4 fun t ht ↦
        hanti.antitoneOn ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (1 / 4 : ℝ) - 1 / 8 = 1 / 8 by norm_num] at hlo
    exact hlo
  have hA_gt : (1 / 4 : ℝ) * M < ∫ t in (0 : ℝ)..(1 / 4), ρ t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_8 hint_8_4]
    linarith
  have hB_le : ∫ t in (1 / 4 : ℝ)..1, ρ t ≤ (3 / 4 : ℝ) * M := by
    have hhi := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1)
      hint_4_1 intervalIntegrable_const fun t ht ↦
        hanti.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hhi
    exact hhi
  have hN_eq : errExpandingMap.limitGeomNorm errConstZero =
      (∫ t in (0 : ℝ)..(1 / 4), ρ t) + ∫ t in (1 / 4 : ℝ)..1, ρ t := by
    rw [TypeSigmaExpandingMap.limitGeomNorm_def, errExpandingMap_baseLeft,
      errExpandingMap_baseRight]
    exact (intervalIntegral.integral_add_adjacent_intervals hint_0_4 hint_4_1).symm
  have hN_pos : 0 < errExpandingMap.limitGeomNorm errConstZero :=
    errExpandingMap.limitGeomNorm_pos errConstZero
  rw [TypeSigmaExpandingMap.limitGeom_def]
  simp only [errExpandingMap_baseLeft, errExpandingMap_baseRight,
    TypeSigmaExpandingMap.baseLength_def, sub_zero, zero_add, one_mul]
  rw [lt_div_iff₀ hN_pos, hN_eq]
  linarith

/-- Explicit counterexample to `H.tex` lines 239–240: the raw affine transition map
$F_{\mathrm{raw}}(x) = x / 4$ mapping $I(0) = [0, 1]$ onto $I(0, 0) = [0, 1/4]$ fails both
$k^{\underline{\theta}}(I(0, 0)) = I(0, 0)$ and
$k^{\underline{\theta}} \circ f_{0, 0} = F_{\mathrm{raw}} \circ k^{\underline{\theta} 0}$. -/
theorem errExpandingMap_rawTransition_ne :
    errExpandingMap.limitGeom errConstZero '' errExpandingMap.subInterval errEdge00 ≠
      errExpandingMap.subInterval errEdge00 ∧
    ∃ x ∈ errExpandingMap.baseInterval 0,
      errExpandingMap.limitGeom errConstZero (errExpandingMap.invBranch errEdge00 x) ≠
        (1 / 4 : ℝ) *
          errExpandingMap.limitGeom (appendRight errConstZero 0 (Finset.mem_univ _)) x := by
  have hgt := errExpandingMap_limitGeom_quarter_gt
  have h1_mem : (1 : ℝ) ∈ errExpandingMap.baseInterval 0 := by
    rw [errExpandingMap_baseInterval]; exact right_mem_Icc.mpr zero_le_one
  refine ⟨fun heq ↦ ?_, 1, h1_mem, ?_⟩
  · have hmem : errExpandingMap.limitGeom errConstZero (1 / 4) ∈
        errExpandingMap.subInterval errEdge00 := by
      rw [← heq]
      refine Set.mem_image_of_mem _ ?_
      rw [errExpandingMap_subInterval_00]
      norm_num
    rw [errExpandingMap_subInterval_00] at hmem
    linarith [hmem.2]
  · rw [errExpandingMap_invBranch_00_one]
    have hR : errExpandingMap.limitGeom
        (appendRight errConstZero 0 (Finset.mem_univ _)) 1 = 1 := by
      simpa using errExpandingMap.limitGeom_baseRight
        (appendRight errConstZero 0 (Finset.mem_univ _))
    rw [hR, mul_one]
    exact hgt.ne'

/-- Standing-hypothesis and non-affinity verification for `errExpandingMap`: the underlying full
shift satisfies both `H.tex` line 186 standing hypotheses (`EveryLetterOccurs` and `IsMixingSFT`)
and `errExpandingMap` is genuinely non-affine. -/
theorem errExpandingMap_standing_hypotheses :
    EveryLetterOccurs errFullTransitions ∧ IsMixingSFT errFullTransitions ∧
      ¬ errExpandingMap.IsAffine := by
  refine ⟨fun a ↦ ⟨fun _ ↦ a, fun _ ↦ Finset.mem_univ _, 0, rfl⟩,
    ⟨1, le_rfl, fun n hn a b ↦ ⟨⟨fun i ↦ if i.1 = 0 then a else b,
      fun _ ↦ Finset.mem_univ _⟩, by simp,
      by simp [Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn)]⟩⟩,
    fun haff ↦ ?_⟩
  obtain ⟨c, d, hcd⟩ := haff errEdge00
  have h0 : errExpandingMap.branch errEdge00 0 = c * 0 + d :=
    hcd 0 (by rw [errExpandingMap_subInterval_00]; norm_num)
  have h8 : errExpandingMap.branch errEdge00 (1 / 8) = c * (1 / 8) + d :=
    hcd (1 / 8) (by rw [errExpandingMap_subInterval_00]; norm_num)
  have h4 : errExpandingMap.branch errEdge00 (1 / 4) = c * (1 / 4) + d :=
    hcd (1 / 4) (by rw [errExpandingMap_subInterval_00]; norm_num)
  have hb0 : errExpandingMap.branch errEdge00 0 = 0 := by
    change (if (errEdge00.1.2 : Fin 2) = 0 then (3 : ℝ) * 0 + 4 * 0 ^ 2 else 4 * 0 - 3) = 0
    simp [errEdge00]
  have hb8 : errExpandingMap.branch errEdge00 (1 / 8) = 7 / 16 := by
    change (if (errEdge00.1.2 : Fin 2) = 0 then
      (3 : ℝ) * (1 / 8) + 4 * (1 / 8) ^ 2 else 4 * (1 / 8) - 3) = 7 / 16
    simp [errEdge00]; norm_num
  have hb4 : errExpandingMap.branch errEdge00 (1 / 4) = 1 := by
    change (if (errEdge00.1.2 : Fin 2) = 0 then
      (3 : ℝ) * (1 / 4) + 4 * (1 / 4) ^ 2 else 4 * (1 / 4) - 3) = 1
    simp [errEdge00]; norm_num
  linarith

end NonlinearTransitionErratum

/-! ### 2. Universal quantifier counterexample (`H.tex`, lines 252–259) -/

section UniversalRecurrentErratum

/-- Erroneous universally quantified recurrent compact set predicate from `H.tex` lines 252–259
(`∀ ℓ ℓ', 0 < ℓ + ℓ' → ...`). Compare `IsRecurrentCompact`, which quantifies existentially over
`(ℓ, ℓ')` (matching `H.tex` line 513 and Moreira–Yoccoz §2.3). -/
@[expose] def UniversalRecurrentCompact {A A' : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] {B : Finset (A × A)} {B' : Finset (A' × A')}
    (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (L : Set (AffinePairQuotient B B')) : Prop :=
  L.Nonempty ∧ IsCompact L ∧
    ∀ u ∈ L, ∀ ℓ ℓ' : ℕ, 0 < ℓ + ℓ' →
      ∃ (w : AdmissibleWord B ℓ) (w' : AdmissibleWord B' ℓ')
        (hw : w.head = thetaZero (leftShiftProj u))
        (hw' : w'.head = thetaZero (rightShiftProj u)),
        quotientRenormWord g g' u w w' hw hw' ∈ interior L

/-- Every `middleAlphaPresentation` branch is affine with constant derivative `p` on every
transition subinterval. -/
private lemma middleAlphaPresentation_branch_linear {p : ℝ} (hp : 2 < p)
    (e : presentationTransitions (middleAlphaPresentation p hp)) :
    ∀ x ∈ (middleAlphaPresentation p hp).toTypeSigmaExpandingMap.subInterval e,
      (middleAlphaPresentation p hp).toTypeSigmaExpandingMap.branch e x =
        p * x + (if e.1.1.1 = 0 then 0 else 1 - p) := by
  intro x hx
  have hsub := (middleAlphaPresentation p hp).toTypeSigmaExpandingMap.sub_subset_base e hx
  rw [RegularCantorPresentation.toTypeSigmaExpandingMap_branch,
    middleAlphaPresentation_expandingMap]
  simp only [RegularCantorPresentation.toTypeSigmaExpandingMap_baseLeft,
    RegularCantorPresentation.toTypeSigmaExpandingMap_baseRight,
    middleAlphaPresentation_leftEnd, middleAlphaPresentation_rightEnd, Set.mem_Icc] at hsub
  rcases e with ⟨⟨a, b⟩, he⟩
  fin_cases a
  · simp only [↓reduceIte, add_zero] at hsub ⊢
    exact middleAlphaMap_eq_left hp hsub
  · simp only [one_ne_zero, ↓reduceIte] at hsub ⊢
    rw [middleAlphaMap_eq_right hp hsub]; ring

private lemma middleAlphaPresentation_toSigma_isAffine {p : ℝ} (hp : 2 < p) :
    (middleAlphaPresentation p hp).toTypeSigmaExpandingMap.IsAffine := by
  intro e
  exact ⟨p, if e.1.1.1 = 0 then 0 else 1 - p, middleAlphaPresentation_branch_linear hp e⟩

/-- **Refutation of `UniversalRecurrentCompact`** (`H.tex`, lines 252–259): for every pair of
middle-$\alpha$ parameters $p, q > 2$, no nonempty compact subset $L \subseteq \mathcal{C}$
satisfies universal quantification over all $(\ell, \ell')$ with $\ell + \ell' > 0$. -/
theorem not_universalRecurrentCompact_middleAlpha {p q : ℝ} (hp : 2 < p) (hq : 2 < q)
    (L : Set (AffinePairQuotient (presentationTransitions (middleAlphaPresentation p hp))
      (presentationTransitions (middleAlphaPresentation q hq)))) :
    ¬ UniversalRecurrentCompact
      (middleAlphaPresentation p hp).toTypeSigmaExpandingMap
      (middleAlphaPresentation q hq).toTypeSigmaExpandingMap L := by
  intro ⟨hLne, hLcomp, hrec⟩
  let g := (middleAlphaPresentation p hp).toTypeSigmaExpandingMap
  let g' := (middleAlphaPresentation q hq).toTypeSigmaExpandingMap
  let φ : AffinePairQuotient (presentationTransitions (middleAlphaPresentation p hp))
      (presentationTransitions (middleAlphaPresentation q hq)) → ℝ :=
    fun u ↦ |(relativeHomeomorph _ _ u).2.2.1.1|
  have hcont : Continuous φ :=
    (continuous_subtype_val.comp (continuous_fst.comp
      ((continuous_snd.comp continuous_snd).comp (relativeHomeomorph _ _).continuous))).abs
  obtain ⟨u₀, hu₀, hmax⟩ := hLcomp.exists_isMaxOn hLne hcont.continuousOn
  obtain ⟨w, w', hw, hw', hint⟩ := hrec u₀ hu₀ 1 0 (by omega)
  let v := quotientRenormWord g g' u₀ w w' hw hw'
  have hvL : v ∈ L := interior_subset hint
  have hle_max : φ v ≤ φ u₀ := hmax hvL
  let θ := (relativeHomeomorph _ _ u₀).1
  let θ' := (relativeHomeomorph _ _ u₀).2.1
  let s := (relativeHomeomorph _ _ u₀).2.2.1
  let t := (relativeHomeomorph _ _ u₀).2.2.2
  have hθ : θ = leftShiftProj u₀ := relativeHomeomorph_fst u₀
  have hθ' : θ' = rightShiftProj u₀ := relativeHomeomorph_snd_fst u₀
  have hu₀_eq : u₀ = affinePairMk _ _ ((θ, 1), (θ', mkAffineEquiv s.1 s.2 t)) := by
    have h : (relativeHomeomorph _ _).symm (relativeHomeomorph _ _ u₀) = u₀ :=
      (relativeHomeomorph _ _).symm_apply_apply u₀
    rw [relativeHomeomorph_symm_apply] at h
    exact h.symm
  have hw_single : w = AdmissibleWord.single (thetaZero θ) (w 1) (by
      have h0 : w 0 = thetaZero θ := by
        rw [hθ]; simpa [AdmissibleWord.head_def] using hw
      simpa [h0] using w.step_mem 0) := by
    refine AdmissibleWord.ext fun i ↦ ?_
    have hi : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hi with h0 | h1
    · have hi0 : i = 0 := Fin.ext h0; subst hi0
      change w 0 = thetaZero θ
      exact hw.trans (congrArg thetaZero hθ.symm)
    · have hi1 : i = 1 := Fin.ext h1; subst hi1; rfl
  have he_step : (thetaZero θ, w 1) ∈ presentationTransitions (middleAlphaPresentation p hp) := by
    have h0 : w 0 = thetaZero θ := by
      rw [hθ]; simpa [AdmissibleWord.head_def] using hw
    simpa [h0] using w.step_mem 0
  let e_step : presentationTransitions (middleAlphaPresentation p hp) :=
    ⟨(thetaZero θ, w 1), he_step⟩
  have hlin := middleAlphaPresentation_branch_linear hp e_step
  have hv_eq : v = affinePairMk _ _ (g.renormStep (θ, 1) (w 1) he_step,
      (θ', mkAffineEquiv s.1 s.2 t)) := by
    have htmp : v = quotientRenormWord g g'
        (affinePairMk _ _ ((θ, 1), (θ', mkAffineEquiv s.1 s.2 t))) w w'
        (by rw [← hu₀_eq]; exact hw) (by rw [← hu₀_eq]; exact hw') := by
      dsimp only [v]; congr 1
    rw [htmp, quotientRenormWord_mk]
    refine congrArg (affinePairMk _ _) (Prod.ext ?_ ?_)
    · dsimp only
      refine (g.renormWord_congr (θ, 1) hw_single _ rfl).trans ?_
      exact g.renormWord_single (θ, 1) (w 1) he_step rfl
    · dsimp only
      exact g'.renormWord_zero (θ', mkAffineEquiv s.1 s.2 t) w' _
  have hrel := relativeHomeomorph_renormLeftOnly_of_isAffine (B' :=
      presentationTransitions (middleAlphaPresentation q hq))
    g (middleAlphaPresentation_toSigma_isAffine hp) θ θ' s t (w 1) he_step hlin (by linarith)
  have hφv : φ v = p * φ u₀ := by
    dsimp only [φ]
    rw [hv_eq, hrel, abs_mul, abs_of_pos (by linarith)]
  have hs_pos : 0 < φ u₀ := abs_pos.mpr s.2
  nlinarith [hp]

/-- Non-vacuity witness for `not_universalRecurrentCompact_middleAlpha`: for every $p, q > 2$,
both middle-$\alpha$ presentations satisfy the `H.tex` line 186 standing hypotheses
(`EveryLetterOccurs` and `IsMixingSFT`), and their relative configuration space $\mathcal{C}$
contains a nontrivial compact subset $L$ with nonempty interior (which fails
`UniversalRecurrentCompact`). -/
theorem exists_nonempty_isCompact_middleAlphaQuotient {p q : ℝ} (hp : 2 < p) (hq : 2 < q) :
    EveryLetterOccurs (presentationTransitions (middleAlphaPresentation p hp)) ∧
    IsMixingSFT (presentationTransitions (middleAlphaPresentation p hp)) ∧
    EveryLetterOccurs (presentationTransitions (middleAlphaPresentation q hq)) ∧
    IsMixingSFT (presentationTransitions (middleAlphaPresentation q hq)) ∧
    ∃ L : Set (AffinePairQuotient (presentationTransitions (middleAlphaPresentation p hp))
      (presentationTransitions (middleAlphaPresentation q hq))),
      L.Nontrivial ∧ (interior L).Nonempty ∧ IsCompact L ∧
      ¬ UniversalRecurrentCompact
        (middleAlphaPresentation p hp).toTypeSigmaExpandingMap
        (middleAlphaPresentation q hq).toTypeSigmaExpandingMap L := by
  have hP := (middleAlphaPresentation p hp).everyLetterOccurs_presentationTransitions
  have hPmix := RegularCantorPresentation.isMixingSFT_presentationTransitions
    (by norm_num : 0 < 2) (middleAlphaPresentation p hp)
  have hQ := (middleAlphaPresentation q hq).everyLetterOccurs_presentationTransitions
  have hQmix := RegularCantorPresentation.isMixingSFT_presentationTransitions
    (by norm_num : 0 < 2) (middleAlphaPresentation q hq)
  obtain ⟨ω, hω, _, _⟩ := hP 0
  obtain ⟨ω', hω', _, _⟩ := hQ 0
  let B := presentationTransitions (middleAlphaPresentation p hp)
  let B' := presentationTransitions (middleAlphaPresentation q hq)
  let θ : LeftShiftSpace B := ⟨fun z ↦ ω z.1, fun z _ ↦ hω z⟩
  let θ' : LeftShiftSpace B' := ⟨fun z ↦ ω' z.1, fun z _ ↦ hω' z⟩
  let S : Set {s : ℝ // s ≠ 0} := Subtype.val ⁻¹' Set.Icc 1 2
  let K : Set (LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ) :=
    Set.univ ×ˢ (Set.univ ×ˢ (S ×ˢ Set.Icc (0 : ℝ) 1))
  let e := relativeHomeomorph B B'
  let L : Set (AffinePairQuotient B B') := e.symm '' K
  have hS_comp : IsCompact S := by
    have himg : Subtype.val '' S = Set.Icc (1 : ℝ) 2 := by
      ext s; simp only [Set.mem_image, S, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxs⟩ ↦ hxs ▸ hx, fun hs ↦ ⟨⟨s, by linarith [hs.1]⟩, hs, rfl⟩⟩
    exact (Topology.IsInducing.isCompact_iff (f := (Subtype.val : {s : ℝ // s ≠ 0} → ℝ))
      ⟨rfl⟩).mpr (himg ▸ isCompact_Icc)
  have hK_comp : IsCompact K :=
    isCompact_univ.prod (isCompact_univ.prod (hS_comp.prod isCompact_Icc))
  have hL_comp : IsCompact L := hK_comp.image e.symm.continuous
  let u₁ : AffinePairQuotient B B' := e.symm (θ, θ', ⟨1, one_ne_zero⟩, 0)
  let u₂ : AffinePairQuotient B B' := e.symm (θ, θ', ⟨2, two_ne_zero⟩, 0)
  have hu₁ : u₁ ∈ L := ⟨_, ⟨trivial, trivial, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  have hu₂ : u₂ ∈ L := ⟨_, ⟨trivial, trivial, ⟨by norm_num, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
  have hne : u₁ ≠ u₂ := by
    intro h
    have hv := congrArg (fun u ↦ (e u).2.2.1.1) h
    simp [u₁, u₂] at hv
  have hint : (interior L).Nonempty := by
    let U : Set (LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ) :=
      Set.univ ×ˢ (Set.univ ×ˢ ((Subtype.val ⁻¹' Set.Ioo 1 2) ×ˢ Set.Ioo (0 : ℝ) 1))
    have hU_open : IsOpen U :=
      isOpen_univ.prod (isOpen_univ.prod
        ((isOpen_Ioo.preimage continuous_subtype_val).prod isOpen_Ioo))
    have hU_sub : U ⊆ K := by
      rintro ⟨a, b, s, t⟩ ⟨_, _, hs, ht⟩
      exact ⟨trivial, trivial, Set.Ioo_subset_Icc_self hs, Set.Ioo_subset_Icc_self ht⟩
    have hpt : (θ, θ', ⟨(3 : ℝ) / 2, by norm_num⟩, (1 : ℝ) / 2) ∈ U :=
      ⟨trivial, trivial, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    refine ⟨e.symm (θ, θ', ⟨(3 : ℝ) / 2, by norm_num⟩, (1 : ℝ) / 2), ?_⟩
    exact mem_interior.mpr ⟨e.symm '' U, Set.image_mono hU_sub,
      e.symm.isOpenMap U hU_open, ⟨_, hpt, rfl⟩⟩
  exact ⟨hP, hPmix, hQ, hQmix, L, ⟨u₁, hu₁, u₂, hu₂, hne⟩, hint, hL_comp,
    not_universalRecurrentCompact_middleAlpha hp hq L⟩

end UniversalRecurrentErratum

end Papers.arxiv_1306_5879
