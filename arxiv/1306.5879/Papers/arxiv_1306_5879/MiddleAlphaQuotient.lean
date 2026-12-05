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

public import Papers.arxiv_1306_5879.AffineStabilityBridge
public import Papers.arxiv_1306_5879.RecurrentConstruction

import Mathlib.Tactic

/-!
# Quotient Lift and Recurrence of $\mathcal{L}$ for Middle-$\alpha$ Presentations

This module lifts the planar recurrent compact set `recurrentSetL` from Section 4 (`H.tex`,
lines 446–465) to a recurrent compact subset `L_quot` of `AffinePairQuotient B_p B_q` for the
canonical two-branch presentations `presP` and `presQ`, and verifies that the initial word
`(0^{27}, 0^{35})` maps `((θ₀, 1), (θ'₀, 1))` into `interior L_quot`.

## Main declarations

* `Papers.arxiv_1306_5879.presP`, `Papers.arxiv_1306_5879.presQ`: canonical two-branch affine
  presentations of $C_\alpha$ ($p = \gamma^{40}$) and $C_\beta$ ($q = \gamma^{31}$).
* `Papers.arxiv_1306_5879.liftHomeomorph`: homeomorphism
  `(Σ⁻ × Σ'⁻ × ℝ* × ℝ) ≃ₜ AffinePairQuotient B_p B_q`.
* `Papers.arxiv_1306_5879.L_quot`, `Papers.arxiv_1306_5879.isRecurrentCompact_L_quot`:
  the lifted recurrent compact set in `AffinePairQuotient B_p B_q`.
* `Papers.arxiv_1306_5879.init_zero_word_mem_interior_L_quot`: initial entry of `(0^{27}, 0^{35})`
  into `interior L_quot`.
-/

public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

/-! ### 1. Full-shift structure and lift of `recurrentSetL` to `AffinePairQuotient` -/

/-- Canonical two-branch presentation of $C_\alpha$ with $p = \gamma^{40}$. -/
@[expose] noncomputable def presP : RegularCantorPresentation 2 :=
  middleAlphaPresentation pParam two_lt_pParam

/-- Canonical two-branch presentation of $C_\beta$ with $q = \gamma^{31}$. -/
@[expose] noncomputable def presQ : RegularCantorPresentation 2 :=
  middleAlphaPresentation qParam two_lt_qParam

@[simp, grind =] lemma presP_cantorSet : presP.cantorSet = middleAlphaCantor pParam :=
  cantorSet_middleAlphaPresentation two_lt_pParam

@[simp, grind =] lemma presQ_cantorSet : presQ.cantorSet = middleAlphaCantor qParam :=
  cantorSet_middleAlphaPresentation two_lt_qParam

lemma presP_isAffine : presP.IsAffine := isAffine_middleAlphaPresentation two_lt_pParam
lemma presQ_isAffine : presQ.IsAffine := isAffine_middleAlphaPresentation two_lt_qParam

lemma presentationTransitions_middleAlphaPresentation {p : ℝ} (hp : 2 < p) :
    presentationTransitions (middleAlphaPresentation p hp) = Finset.univ := by
  ext ⟨i, j⟩
  simp only [mem_presentationTransitions_iff, Finset.mem_univ, iff_true]
  intro y hy
  have hp0 : 0 < p := by linarith
  have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [RegularCantorPresentation.markovInterval_apply, middleAlphaPresentation_leftEnd,
      middleAlphaPresentation_rightEnd] at hy
    fin_cases i <;> fin_cases j <;> dsimp at hy
    · exact ⟨hy.1, hy.2.trans ((div_le_one hp0).mpr (by linarith))⟩
    · exact ⟨(sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))).trans hy.1, hy.2⟩
    · exact ⟨hy.1, hy.2.trans ((div_le_one hp0).mpr (by linarith))⟩
    · exact ⟨(sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))).trans hy.1, hy.2⟩
  rw [RegularCantorPresentation.markovInterval_apply, middleAlphaPresentation_leftEnd,
    middleAlphaPresentation_rightEnd, middleAlphaPresentation_expandingMap]
  fin_cases i
  · have hm : y / p ∈ Set.Icc 0 (1 / p) :=
      ⟨div_nonneg hy01.1 hp0.le, div_le_div_of_nonneg_right hy01.2 hp0.le⟩
    exact ⟨y / p, hm, by rw [middleAlphaMap_eq_left hp hm, mul_div_cancel₀ _ hp0.ne']⟩
  · have hm : y / p + (1 - 1 / p) ∈ Set.Icc (1 - 1 / p) 1 :=
      ⟨by linarith [div_nonneg hy01.1 hp0.le],
       by linarith [div_le_div_of_nonneg_right hy01.2 hp0.le]⟩
    refine ⟨y / p + (1 - 1 / p), hm, ?_⟩
    rw [middleAlphaMap_eq_right hp hm]; field_simp [hp0.ne']; ring

lemma presentationTransitions_presP : presentationTransitions presP = Finset.univ :=
  presentationTransitions_middleAlphaPresentation two_lt_pParam

lemma presentationTransitions_presQ : presentationTransitions presQ = Finset.univ :=
  presentationTransitions_middleAlphaPresentation two_lt_qParam

private lemma middleAlpha_branch_eq {p : ℝ} (hp : 2 < p)
    (e : presentationTransitions (middleAlphaPresentation p hp))
    {x : ℝ} (hx : x ∈ (middleAlphaPresentation p hp).toTypeSigmaExpandingMap.subInterval e) :
    (middleAlphaPresentation p hp).toTypeSigmaExpandingMap.branch e x =
      p * x + (if e.1.1.1 = 0 then 0 else 1 - p) := by
  have hsub : x ∈ (middleAlphaPresentation p hp).markovInterval e.1.1 := by
    rw [RegularCantorPresentation.toTypeSigmaExpandingMap_subInterval] at hx
    exact hx.1
  rw [RegularCantorPresentation.toTypeSigmaExpandingMap_branch,
    middleAlphaPresentation_expandingMap]
  rw [RegularCantorPresentation.markovInterval_apply,
    middleAlphaPresentation_leftEnd, middleAlphaPresentation_rightEnd] at hsub
  have h01 : e.1.1 = 0 ∨ e.1.1 = 1 := by
    obtain ⟨v, hv⟩ := e.1.1
    interval_cases v
    · left; rfl
    · right; rfl
  rcases h01 with h0 | h1
  · rw [h0] at hsub ⊢
    simp only [Fin.val_zero, ↓reduceIte, Set.mem_Icc] at hsub ⊢
    rw [middleAlphaMap_eq_left hp hsub]; ring
  · rw [h1] at hsub ⊢
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Set.mem_Icc] at hsub ⊢
    rw [middleAlphaMap_eq_right hp hsub]; ring

/-- Canonical affine rescaling mapping `presP.markovInterval i` onto `[0, 1]`. -/
noncomputable def leftLift (i : Fin 2) : ℝ ≃ᵃ[ℝ] ℝ :=
  if i.1 = 0 then mkAffineEquiv pParam pParam_ne_zero 0
  else mkAffineEquiv pParam pParam_ne_zero (1 - pParam)

/-- Canonical affine rescaling mapping `presQ.markovInterval j` onto `[0, 1]`. -/
noncomputable def rightLift (j : Fin 2) : ℝ ≃ᵃ[ℝ] ℝ :=
  if j.1 = 0 then mkAffineEquiv qParam qParam_ne_zero 0
  else mkAffineEquiv qParam qParam_ne_zero (1 - qParam)

lemma leftLift_apply (i : Fin 2) (x : ℝ) :
    leftLift i x = if i.1 = 0 then pParam * x else pParam * x + (1 - pParam) := by
  unfold leftLift; split_ifs <;> simp [mkAffineEquiv_apply]

lemma rightLift_apply (j : Fin 2) (x : ℝ) :
    rightLift j x = if j.1 = 0 then qParam * x else qParam * x + (1 - qParam) := by
  unfold rightLift; split_ifs <;> simp [mkAffineEquiv_apply]

private lemma affineSlope_leftLift (i : Fin 2) : affineSlope (leftLift i) = pParam := by
  unfold leftLift; split_ifs <;> exact affineSlope_mkAffineEquiv _ _ _

private lemma affineSlope_rightLift (j : Fin 2) : affineSlope (rightLift j) = qParam := by
  unfold rightLift; split_ifs <;> exact affineSlope_mkAffineEquiv _ _ _

private lemma affineOffset_leftLift (i : Fin 2) :
    affineOffset (leftLift i) = if i.1 = 0 then 0 else 1 - pParam := by
  unfold leftLift; split_ifs <;> simp [affineOffset_mkAffineEquiv]

private lemma affineOffset_rightLift (j : Fin 2) :
    affineOffset (rightLift j) = if j.1 = 0 then 0 else 1 - qParam := by
  unfold rightLift; split_ifs <;> simp [affineOffset_mkAffineEquiv]

private lemma leftLift_comp_transition {θ : LeftShiftSpace (presentationTransitions presP)}
    {a₁ : Fin 2} (h : (thetaZero θ, a₁) ∈ presentationTransitions presP) :
    leftLift (thetaZero θ) *
      presP.toTypeSigmaExpandingMap.transitionAffineEquiv θ a₁ h = 1 := by
  have htr : presP.toTypeSigmaExpandingMap.transitionAffineEquiv θ a₁ h =
      mkAffineEquiv pParam⁻¹ (inv_ne_zero pParam_ne_zero)
        (-(if (thetaZero θ).1 = 0 then 0 else 1 - pParam) / pParam) :=
    transitionAffineEquiv_eq_of_isAffine presP.toTypeSigmaExpandingMap
      (presP.isAffine_toTypeSigmaExpandingMap presP_isAffine) θ a₁ h
      (fun t ht ↦ middleAlpha_branch_eq two_lt_pParam ⟨(thetaZero θ, a₁), h⟩ ht) pParam_ne_zero
  apply affineEquiv_ext_slope_offset
  · rw [affineSlope_mul, affineSlope_leftLift, htr, affineSlope_mkAffineEquiv, affineSlope_one,
      mul_inv_cancel₀ pParam_ne_zero]
  · rw [affineOffset_mul, affineSlope_leftLift, affineOffset_leftLift, htr,
      affineOffset_mkAffineEquiv, affineOffset_one]
    field_simp [pParam_ne_zero]; ring

private lemma rightLift_comp_transition {θ' : LeftShiftSpace (presentationTransitions presQ)}
    {b₁ : Fin 2} (h : (thetaZero θ', b₁) ∈ presentationTransitions presQ) :
    rightLift (thetaZero θ') *
      presQ.toTypeSigmaExpandingMap.transitionAffineEquiv θ' b₁ h = 1 := by
  have htr : presQ.toTypeSigmaExpandingMap.transitionAffineEquiv θ' b₁ h =
      mkAffineEquiv qParam⁻¹ (inv_ne_zero qParam_ne_zero)
        (-(if (thetaZero θ').1 = 0 then 0 else 1 - qParam) / qParam) :=
    transitionAffineEquiv_eq_of_isAffine presQ.toTypeSigmaExpandingMap
      (presQ.isAffine_toTypeSigmaExpandingMap presQ_isAffine) θ' b₁ h
      (fun t ht ↦ middleAlpha_branch_eq two_lt_qParam ⟨(thetaZero θ', b₁), h⟩ ht) qParam_ne_zero
  apply affineEquiv_ext_slope_offset
  · rw [affineSlope_mul, affineSlope_rightLift, htr, affineSlope_mkAffineEquiv, affineSlope_one,
      mul_inv_cancel₀ qParam_ne_zero]
  · rw [affineOffset_mul, affineSlope_rightLift, affineOffset_rightLift, htr,
      affineOffset_mkAffineEquiv, affineOffset_one]
    field_simp [qParam_ne_zero]; ring

private noncomputable def liftConfigFun
    (x : LeftShiftSpace (presentationTransitions presP) ×
      LeftShiftSpace (presentationTransitions presQ) × {s : ℝ // s ≠ 0} × ℝ) :
    AffinePairQuotient (presentationTransitions presP) (presentationTransitions presQ) :=
  affinePairMk _ _
    ((x.1, leftLift (thetaZero x.1)),
     (x.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2 * rightLift (thetaZero x.2.1)))

private noncomputable def unliftConfigFun
    (u : AffinePairQuotient (presentationTransitions presP) (presentationTransitions presQ)) :
    LeftShiftSpace (presentationTransitions presP) ×
      LeftShiftSpace (presentationTransitions presQ) × {s : ℝ // s ≠ 0} × ℝ :=
  let z := relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ) u
  let s : {s : ℝ // s ≠ 0} :=
    ⟨z.2.2.1.1 * (pParam / qParam),
     mul_ne_zero z.2.2.1.2 (div_ne_zero pParam_ne_zero qParam_ne_zero)⟩
  let t : ℝ := pParam * z.2.2.2 + affineOffset (leftLift (thetaZero z.1)) -
    s.1 * affineOffset (rightLift (thetaZero z.2.1))
  (z.1, z.2.1, s, t)

private lemma unliftConfigFun_left_inv (x) : unliftConfigFun (liftConfigFun x) = x := by
  rcases x with ⟨θ, θ', s, t⟩
  let pL : LeftShiftSpace (presentationTransitions presP) × (ℝ ≃ᵃ[ℝ] ℝ) :=
    (θ, leftLift (thetaZero θ))
  let pR : LeftShiftSpace (presentationTransitions presQ) × (ℝ ≃ᵃ[ℝ] ℝ) :=
    (θ', mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ'))
  have hrel : relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (liftConfigFun (θ, θ', s, t)) =
      (pL.1, pR.1,
        ⟨affineSlope pR.2 / affineSlope pL.2,
          div_ne_zero (affineSlope_ne_zero pR.2) (affineSlope_ne_zero pL.2)⟩,
        (affineOffset pR.2 - affineOffset pL.2) / affineSlope pL.2) :=
    relativeHomeomorph_mk (pL, pR)
  have hz1 : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (liftConfigFun (θ, θ', s, t))).1 = θ := by
    rw [hrel]
  have hz21 : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (liftConfigFun (θ, θ', s, t))).2.1 = θ' := by
    rw [hrel]
  have hzs : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (liftConfigFun (θ, θ', s, t))).2.2.1.1 = s.1 * qParam / pParam := by
    rw [hrel]
    simp [pL, pR, affineSlope_mul, affineSlope_leftLift, affineSlope_rightLift,
      affineSlope_mkAffineEquiv]
  have hzt : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (liftConfigFun (θ, θ', s, t))).2.2.2 =
      (s.1 * affineOffset (rightLift (thetaZero θ')) + t -
        affineOffset (leftLift (thetaZero θ))) / pParam := by
    rw [hrel]
    simp [pL, pR, affineSlope_leftLift, affineOffset_mul, affineSlope_mkAffineEquiv,
      affineOffset_mkAffineEquiv]
  dsimp only [unliftConfigFun]
  refine Prod.ext hz1 (Prod.ext hz21 (Prod.ext (Subtype.ext ?_) ?_))
  · dsimp only
    rw [hzs]
    field_simp [pParam_ne_zero, qParam_ne_zero]
  · dsimp only
    rw [hz1, hz21, hzs, hzt]
    have hs : (s.1 * qParam / pParam) * (pParam / qParam) = s.1 := by
      field_simp [pParam_ne_zero, qParam_ne_zero]
    rw [hs]
    field_simp [pParam_ne_zero]; ring

private lemma unliftConfigFun_right_inv (u) : liftConfigFun (unliftConfigFun u) = u := by
  let z := relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ) u
  have hu : u = (relativeHomeomorph _ _).symm z :=
    ((relativeHomeomorph _ _).left_inv u).symm
  rw [hu]
  let pL : LeftShiftSpace (presentationTransitions presP) × (ℝ ≃ᵃ[ℝ] ℝ) := (z.1, 1)
  let pR : LeftShiftSpace (presentationTransitions presQ) × (ℝ ≃ᵃ[ℝ] ℝ) :=
    (z.2.1, mkAffineEquiv z.2.2.1.1 z.2.2.1.2 z.2.2.2)
  have hsymm : (relativeHomeomorph (presentationTransitions presP)
      (presentationTransitions presQ)).symm z =
      affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR) :=
    relativeHomeomorph_symm_apply z
  have hrel : relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR)) =
      z := by
    rw [← hsymm]
    exact (relativeHomeomorph (presentationTransitions presP)
      (presentationTransitions presQ)).apply_symm_apply z
  rw [hsymm]
  dsimp only [unliftConfigFun, liftConfigFun]
  have hz1 : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
        (pL, pR))).1 = z.1 := by rw [hrel]
  have hz21 : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
        (pL, pR))).2.1 = z.2.1 := by rw [hrel]
  have hzs : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
        (pL, pR))).2.2.1.1 = z.2.2.1.1 := by rw [hrel]
  have hzt : (relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
        (pL, pR))).2.2.2 = z.2.2.2 := by rw [hrel]
  rw [affinePairMk_eq_iff]
  refine ⟨hz1, hz21, (leftLift (thetaZero z.1))⁻¹, ?_, ?_⟩
  · apply affineEquiv_ext_slope_offset
    · simp only [pL, affineSlope_mul, affineSlope_inv, affineSlope_one]
      rw [hz1, inv_mul_cancel₀ (affineSlope_ne_zero _)]
    · simp only [pL, affineOffset_mul, affineSlope_inv, affineOffset_inv, affineOffset_one]
      rw [hz1]; ring
  · apply affineEquiv_ext_slope_offset
    · simp only [pR, affineSlope_mul, affineSlope_inv, affineSlope_leftLift,
        affineSlope_rightLift, affineSlope_mkAffineEquiv]
      rw [hzs]
      field_simp [pParam_ne_zero, qParam_ne_zero]
    · simp only [pR, affineOffset_mul, affineSlope_inv, affineOffset_inv, affineSlope_leftLift,
        affineOffset_mkAffineEquiv]
      rw [affineSlope_mkAffineEquiv, hz1, hz21, hzs, hzt]
      field_simp [pParam_ne_zero, qParam_ne_zero]; ring

private lemma continuous_thetaZero {B : Finset (Fin 2 × Fin 2)} :
    @Continuous (LeftShiftSpace B) (Fin 2) (instTopologicalSpaceLeftShiftSpace B) ⊥
      (fun θ : LeftShiftSpace B ↦ thetaZero θ) :=
  continuous_eval_leftShift ⟨0, le_rfl⟩

private lemma continuous_of_discrete_comp_thetaZero {B : Finset (Fin 2 × Fin 2)}
    {Y : Type*} [TopologicalSpace Y] (f : Fin 2 → Y) :
    Continuous (fun θ : LeftShiftSpace B ↦ f (thetaZero θ)) := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  have _ : DiscreteTopology (Fin 2) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := f)).comp continuous_thetaZero

private lemma continuous_liftConfigFun : Continuous liftConfigFun := by
  have hL : Continuous (fun θ : LeftShiftSpace (presentationTransitions presP) ↦
      leftLift (thetaZero θ)) :=
    continuous_of_discrete_comp_thetaZero leftLift
  have hR : Continuous (fun θ' : LeftShiftSpace (presentationTransitions presQ) ↦
      rightLift (thetaZero θ')) :=
    continuous_of_discrete_comp_thetaZero rightLift
  have hM : Continuous (fun x : {s : ℝ // s ≠ 0} × ℝ ↦
      mkAffineEquiv x.1.1 x.1.2 x.2) :=
    affineEquivRealHomeomorph.symm.continuous
  refine continuous_affinePairMk.comp (Continuous.prodMk
    (continuous_fst.prodMk (hL.comp continuous_fst))
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_affineEquiv_mul.comp
        ((hM.comp (continuous_snd.comp continuous_snd)).prodMk
          (hR.comp (continuous_fst.comp continuous_snd))))))

private lemma continuous_unliftConfigFun : Continuous unliftConfigFun := by
  have hrel := (relativeHomeomorph (presentationTransitions presP)
    (presentationTransitions presQ)).continuous
  have h1 : Continuous (fun u ↦ (relativeHomeomorph (presentationTransitions presP)
      (presentationTransitions presQ) u).1) := continuous_fst.comp hrel
  have h2 : Continuous (fun u ↦ (relativeHomeomorph (presentationTransitions presP)
      (presentationTransitions presQ) u).2.1) := continuous_fst.comp (continuous_snd.comp hrel)
  have hs_val : Continuous (fun u ↦ (relativeHomeomorph (presentationTransitions presP)
      (presentationTransitions presQ) u).2.2.1.1 * (pParam / qParam)) :=
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp hrel)))).mul continuous_const
  have hs : Continuous (fun u ↦ (unliftConfigFun u).2.2.1) :=
    Continuous.subtype_mk hs_val _
  have ht_z : Continuous (fun u ↦ (relativeHomeomorph (presentationTransitions presP)
      (presentationTransitions presQ) u).2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hrel))
  have hoL : Continuous (fun θ : LeftShiftSpace (presentationTransitions presP) ↦
      affineOffset (leftLift (thetaZero θ))) :=
    continuous_of_discrete_comp_thetaZero (fun i ↦ affineOffset (leftLift i))
  have hoR : Continuous (fun θ' : LeftShiftSpace (presentationTransitions presQ) ↦
      affineOffset (rightLift (thetaZero θ'))) :=
    continuous_of_discrete_comp_thetaZero (fun j ↦ affineOffset (rightLift j))
  have ht : Continuous (fun u ↦ (unliftConfigFun u).2.2.2) :=
    ((continuous_const.mul ht_z).add (hoL.comp h1)).sub (hs_val.mul (hoR.comp h2))
  exact h1.prodMk (h2.prodMk (hs.prodMk ht))

/-- Homeomorphism identifying `AffinePairQuotient B_p B_q` with
`Σ⁻ × Σ'⁻ × ℝ* × ℝ` where `(s, t)` encodes `C_α` vs `s C_β + t`. -/
noncomputable def liftHomeomorph :
    (LeftShiftSpace (presentationTransitions presP) ×
      LeftShiftSpace (presentationTransitions presQ) × {s : ℝ // s ≠ 0} × ℝ) ≃ₜ
      AffinePairQuotient (presentationTransitions presP) (presentationTransitions presQ) where
  toFun := liftConfigFun
  invFun := unliftConfigFun
  left_inv := unliftConfigFun_left_inv
  right_inv := unliftConfigFun_right_inv
  continuous_toFun := continuous_liftConfigFun
  continuous_invFun := continuous_unliftConfigFun

lemma liftHomeomorph_apply
    (θ : LeftShiftSpace (presentationTransitions presP))
    (θ' : LeftShiftSpace (presentationTransitions presQ))
    (s : {s : ℝ // s ≠ 0}) (t : ℝ) :
    liftHomeomorph (θ, θ', s, t) = affinePairMk _ _
      ((θ, leftLift (thetaZero θ)),
       (θ', mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ'))) := by
  change liftConfigFun (θ, θ', s, t) = _
  rfl

private noncomputable def recurrentNumSet : Set ({s : ℝ // s ≠ 0} × ℝ) :=
  {p | (p.1.1, p.2) ∈ recurrentSetL}

/-- Lift of the planar recurrent compact set `recurrentSetL` into `AffinePairQuotient B_p B_q`. -/
noncomputable def L_quot :
    Set (AffinePairQuotient (presentationTransitions presP) (presentationTransitions presQ)) :=
  liftHomeomorph '' (Set.univ ×ˢ Set.univ ×ˢ recurrentNumSet)

lemma mem_L_quot_of_mem_recurrentSetL
    (θ : LeftShiftSpace (presentationTransitions presP))
    (θ' : LeftShiftSpace (presentationTransitions presQ))
    {s : {s : ℝ // s ≠ 0}} {t : ℝ} (hst : (s.1, t) ∈ recurrentSetL) :
    liftHomeomorph (θ, θ', s, t) ∈ L_quot :=
  Set.mem_image_of_mem _ ⟨trivial, trivial, hst⟩

private lemma isCompact_recurrentNumSet : IsCompact recurrentNumSet := by
  have hemb : Topology.IsEmbedding (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2)) :=
    Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
  rw [hemb.isCompact_iff]
  have him : (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2)) '' recurrentNumSet = recurrentSetL := by
    ext ⟨s, t⟩; simp only [Set.mem_image, Prod.exists, recurrentNumSet, Set.mem_ofPred_eq]
    refine ⟨?_, fun hst ↦ ?_⟩
    · rintro ⟨⟨s', _⟩, t', h, heq⟩; cases heq; exact h
    · have hbox := hst
      rw [mem_recurrentSetL_iff, deltaBox_def] at hbox
      have hs_pos : 0 < s := by
        have hpos : 0 < gammaParam⁻¹ * s2Param := mul_pos (inv_pos.mpr gammaParam_pos) s2Param_pos
        linarith [hbox.1.1]
      exact ⟨⟨s, hs_pos.ne'⟩, t, hst, rfl⟩
  rw [him]
  exact isCompact_recurrentSetL

private lemma nonempty_recurrentNumSet : recurrentNumSet.Nonempty := by
  obtain ⟨⟨s, t⟩, hst⟩ := recurrentSetL_nonempty
  have hbox := hst
  rw [mem_recurrentSetL_iff, deltaBox_def] at hbox
  have hs_pos : 0 < s := by
    have hpos : 0 < gammaParam⁻¹ * s2Param := mul_pos (inv_pos.mpr gammaParam_pos) s2Param_pos
    linarith [hbox.1.1]
  exact ⟨(⟨s, hs_pos.ne'⟩, t), hst⟩

/-- Constant all-zero sequence in `LeftShiftSpace B`. -/
@[expose] noncomputable def constZeroShift (B : Finset (Fin 2 × Fin 2))
    (h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ B) : LeftShiftSpace B :=
  ⟨fun _ ↦ 0, fun _ _ ↦ h00⟩

lemma thetaZero_constZeroShift {B : Finset (Fin 2 × Fin 2)}
    (h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ B) :
    thetaZero (constZeroShift B h00) = 0 := by
  change (constZeroShift B h00) ⟨0, le_rfl⟩ = 0
  rfl

private lemma leftShiftSpace_nonempty_of_univ {B : Finset (Fin 2 × Fin 2)} (hB : B = Finset.univ) :
    Nonempty (LeftShiftSpace B) :=
  ⟨constZeroShift B (hB ▸ Finset.mem_univ _)⟩

private lemma isCompact_L_quot : IsCompact L_quot :=
  (isCompact_univ.prod (isCompact_univ.prod isCompact_recurrentNumSet)).image
    liftHomeomorph.continuous

private lemma nonempty_L_quot : L_quot.Nonempty := by
  have : Nonempty (LeftShiftSpace (presentationTransitions presP)) :=
    leftShiftSpace_nonempty_of_univ presentationTransitions_presP
  have : Nonempty (LeftShiftSpace (presentationTransitions presQ)) :=
    leftShiftSpace_nonempty_of_univ presentationTransitions_presQ
  obtain ⟨θ⟩ := ‹Nonempty (LeftShiftSpace (presentationTransitions presP))›
  obtain ⟨θ'⟩ := ‹Nonempty (LeftShiftSpace (presentationTransitions presQ))›
  obtain ⟨st, hst⟩ := nonempty_recurrentNumSet
  exact ⟨liftHomeomorph (θ, θ', st), Set.mem_image_of_mem _ ⟨trivial, trivial, hst⟩⟩

lemma interior_L_quot_eq :
    interior L_quot =
      liftHomeomorph '' (Set.univ ×ˢ Set.univ ×ˢ {p : {s : ℝ // s ≠ 0} × ℝ |
        (p.1.1, p.2) ∈ interior recurrentSetL}) := by
  have h1 : interior L_quot =
    liftHomeomorph '' interior (Set.univ ×ˢ Set.univ ×ˢ recurrentNumSet) :=
    (liftHomeomorph.image_interior _).symm
  rw [h1, interior_prod_eq, interior_univ, interior_prod_eq, interior_univ]
  have h_sub : interior recurrentNumSet =
      {p : {s : ℝ // s ≠ 0} × ℝ | (p.1.1, p.2) ∈ interior recurrentSetL} := by
    have hemb : Topology.IsEmbedding (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2)) :=
      Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id
    have hopen : IsOpen (Set.range (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2))) := by
      have hr : Set.range (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2)) =
          {st : ℝ × ℝ | st.1 ≠ 0} := by
        ext ⟨s, t⟩; simp only [Set.mem_range, Prod.exists, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, hs⟩, _, he⟩ ↦ by cases he; exact hs, fun hs ↦ ⟨⟨s, hs⟩, t, rfl⟩⟩
      rw [hr]
      exact isOpen_ne.preimage continuous_fst
    have h_open_map : IsOpenMap (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2)) :=
      hemb.isOpenMap hopen
    ext ⟨s, t⟩
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have him_open := h_open_map _ (isOpen_interior (s := recurrentNumSet))
      have hsub : (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2)) '' interior recurrentNumSet ⊆
          recurrentSetL := by
        rintro _ ⟨p, hp, rfl⟩
        exact @interior_subset _ _ recurrentNumSet _ hp
      exact interior_maximal hsub him_open (Set.mem_image_of_mem _ h)
    · have hpre : (fun p : {s : ℝ // s ≠ 0} × ℝ ↦ (p.1.1, p.2)) ⁻¹' interior recurrentSetL ⊆
          recurrentNumSet := fun p hp ↦ @interior_subset _ _ recurrentSetL _ hp
      exact interior_maximal hpre (isOpen_interior.preimage hemb.continuous) h
  rw [h_sub]

/-! ### 2. Compatibility of `liftHomeomorph` with planar renormalization words -/

private noncomputable def wordOfLeft {m : ℕ} (a : Fin m → ℝ) (i₀ : Fin 2) :
    AdmissibleWord (presentationTransitions presP) m where
  toFun k := if hk : k.1 = 0 then i₀ else if a ⟨k.1 - 1, by omega⟩ = 0 then 0 else 1
  step_mem _ := by
    rw [presentationTransitions_presP]
    exact Finset.mem_univ _

private lemma wordOfLeft_head {m : ℕ} (a : Fin m → ℝ) (i₀ : Fin 2) :
    (wordOfLeft a i₀).head = i₀ := by
  change (wordOfLeft a i₀).toFun 0 = i₀; simp [wordOfLeft]

private noncomputable def wordOfRight {n : ℕ} (b : Fin n → ℝ) (j₀ : Fin 2) :
    AdmissibleWord (presentationTransitions presQ) n where
  toFun k := if hk : k.1 = 0 then j₀ else if b ⟨k.1 - 1, by omega⟩ = 0 then 0 else 1
  step_mem _ := by
    rw [presentationTransitions_presQ]
    exact Finset.mem_univ _

private lemma wordOfRight_head {n : ℕ} (b : Fin n → ℝ) (j₀ : Fin 2) :
    (wordOfRight b j₀).head = j₀ := by
  change (wordOfRight b j₀).toFun 0 = j₀; simp [wordOfRight]

private lemma admissibleWord_concat_apply {A : Type*} {B : Finset (A × A)} {m n : ℕ}
    (w₁ : AdmissibleWord B m) (w₂ : AdmissibleWord B n) (hc : w₁.last = w₂.head)
    (i : Fin (m + n + 1)) :
    (w₁.concat w₂ hc) i =
      if hi : i.val ≤ m then w₁ ⟨i.val, by omega⟩ else w₂ ⟨i.val - m, by omega⟩ := rfl

private lemma renormLeftWord_zero' (a : Fin 0 → ℝ) (st : ℝ × ℝ) :
    renormLeftWord a st = st := by
  rw [renormLeftWord_eq_seq, renormLeftSeq_zero]

private lemma renormLeftWord_snoc' {m : ℕ} (a : Fin (m + 1) → ℝ) (st : ℝ × ℝ) :
    renormLeftWord a st =
      renormLeft (a (Fin.last m)) (renormLeftWord (fun k ↦ a k.castSucc) st) := by
  rw [renormLeftWord_eq_seq, renormLeftSeq_succ, renormLeftWord_eq_seq]
  simp only [lt_add_iff_pos_right, zero_lt_one, dite_true, Fin.last]
  congr 1
  have hcongr : ∀ j ≤ m,
      renormLeftSeq (fun k ↦ if h : k < m + 1 then a ⟨k, h⟩ else 0) j st =
        renormLeftSeq (fun k ↦ if h : k < m then a ⟨k, Nat.lt_succ_of_lt h⟩ else 0) j st := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ihj =>
      have hltm : j < m := Nat.lt_of_succ_le hj
      simp only [renormLeftSeq_succ, ihj hltm.le, hltm, Nat.lt_succ_of_lt hltm, dite_true]
  exact hcongr m le_rfl

private lemma renormRightWord_zero' (b : Fin 0 → ℝ) (st : ℝ × ℝ) :
    renormRightWord b st = st := by
  rw [renormRightWord_eq_seq, renormRightSeq_zero]

private lemma renormRightWord_snoc' {n : ℕ} (b : Fin (n + 1) → ℝ) (st : ℝ × ℝ) :
    renormRightWord b st =
      renormRight (b (Fin.last n)) (renormRightWord (fun k ↦ b k.castSucc) st) := by
  rw [renormRightWord_eq_seq, renormRightSeq_succ, renormRightWord_eq_seq]
  simp only [lt_add_iff_pos_right, zero_lt_one, dite_true, Fin.last]
  congr 1
  have hcongr : ∀ j ≤ n,
      renormRightSeq (fun k ↦ if h : k < n + 1 then b ⟨k, h⟩ else 0) j st =
        renormRightSeq (fun k ↦ if h : k < n then b ⟨k, Nat.lt_succ_of_lt h⟩ else 0) j st := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ihj =>
      have hltn : j < n := Nat.lt_of_succ_le hj
      simp only [renormRightSeq_succ, ihj hltn.le, hltn, Nat.lt_succ_of_lt hltn, dite_true]
  exact hcongr n le_rfl

private lemma quotientRenormWord_single_left
    (θ : LeftShiftSpace (presentationTransitions presP))
    (θ' : LeftShiftSpace (presentationTransitions presQ))
    (s : {s : ℝ // s ≠ 0}) (t : ℝ) (a_val : ℝ) (ha : a_val = 0 ∨ a_val = 1) :
    let d : Fin 2 := if a_val = 0 then 0 else 1
    let h_tr : (thetaZero θ, d) ∈ presentationTransitions presP := by
      have hmem : (thetaZero θ, d) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) := Finset.mem_univ _
      rw [← presentationTransitions_presP] at hmem
      exact hmem
    let w := AdmissibleWord.single (thetaZero θ) d h_tr
    let w' := AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')
    let st' := renormLeft a_val (s.1, t)
    have hs' : st'.1 ≠ 0 := (renormLeft_fst_ne_zero a_val (s.1, t)).mpr s.2
    quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t)) w w'
      (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
      (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) =
      liftHomeomorph (appendRight θ d h_tr, θ', ⟨st'.1, hs'⟩, st'.2) := by
  intro d h_tr w w' st' hs'
  let pL : LeftShiftSpace (presentationTransitions presP) × (ℝ ≃ᵃ[ℝ] ℝ) :=
    (θ, leftLift (thetaZero θ))
  let pR : LeftShiftSpace (presentationTransitions presQ) × (ℝ ≃ᵃ[ℝ] ℝ) :=
    (θ', mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ'))
  have hw_p : w.head = thetaZero (leftShiftProj
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR))) := by
    rw [leftShiftProj_mk]; rfl
  have hw'_p : w'.head = thetaZero (rightShiftProj
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR))) := by
    rw [rightShiftProj_mk]; rfl
  have hq : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t)) w w'
      (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
      (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) =
      affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
        (presP.toTypeSigmaExpandingMap.renormWord pL w (leftShiftProj_mk (pL, pR) ▸ hw_p),
          presQ.toTypeSigmaExpandingMap.renormWord pR w' (rightShiftProj_mk (pL, pR) ▸ hw'_p)) := by
    calc quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ, θ', s, t)) w w'
          (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
          (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl)
        = quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
            (affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR))
            w w' hw_p hw'_p := by congr 1
      _ = affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
            (presP.toTypeSigmaExpandingMap.renormWord pL w (leftShiftProj_mk (pL, pR) ▸ hw_p),
              presQ.toTypeSigmaExpandingMap.renormWord pR w'
                (rightShiftProj_mk (pL, pR) ▸ hw'_p)) :=
            quotientRenormWord_mk presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
              (pL, pR) w w' hw_p hw'_p
  rw [hq, liftHomeomorph_apply, TypeSigmaExpandingMap.renormWord_zero,
    TypeSigmaExpandingMap.renormWord_single, TypeSigmaExpandingMap.renormStep_def,
    affinePairMk_eq_iff]
  have hcomp : leftLift (thetaZero θ) *
      presP.toTypeSigmaExpandingMap.transitionAffineEquiv θ d h_tr = 1 :=
    leftLift_comp_transition h_tr
  refine ⟨rfl, rfl, leftLift d, ?_, ?_⟩
  · change leftLift (thetaZero (appendRight θ d h_tr)) =
      leftLift d * (leftLift (thetaZero θ) *
        presP.toTypeSigmaExpandingMap.transitionAffineEquiv θ d h_tr)
    rw [thetaZero_appendRight, hcomp, mul_one]
  · change mkAffineEquiv st'.1 hs' st'.2 * rightLift (thetaZero θ') =
      leftLift d * (mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ'))
    rw [← mul_assoc]
    congr 1
    apply affineEquiv_ext_slope_offset
    · rw [affineSlope_mkAffineEquiv, affineSlope_mul, affineSlope_leftLift,
        affineSlope_mkAffineEquiv]
      exact renormLeft_fst a_val (s.1, t)
    · rw [affineOffset_mkAffineEquiv, affineOffset_mul, affineSlope_leftLift,
        affineOffset_leftLift, affineOffset_mkAffineEquiv]
      have hst_snd : st'.2 = pParam * t - (pParam - 1) * a_val := renormLeft_snd a_val (s.1, t)
      rw [hst_snd]
      rcases ha with rfl | rfl
      · dsimp [d]; simp
      · have hd : d = 1 := by dsimp [d]; split_ifs <;> simp_all
        rw [hd]; simp; ring

private lemma quotientRenormWord_single_right
    (θ : LeftShiftSpace (presentationTransitions presP))
    (θ' : LeftShiftSpace (presentationTransitions presQ))
    (s : {s : ℝ // s ≠ 0}) (t : ℝ) (b_val : ℝ) (hb : b_val = 0 ∨ b_val = 1) :
    let d : Fin 2 := if b_val = 0 then 0 else 1
    let h_tr : (thetaZero θ', d) ∈ presentationTransitions presQ := by
      have hmem : (thetaZero θ', d) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) := Finset.mem_univ _
      rw [← presentationTransitions_presQ] at hmem
      exact hmem
    let w := AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)
    let w' := AdmissibleWord.single (thetaZero θ') d h_tr
    let st' := renormRight b_val (s.1, t)
    have hs' : st'.1 ≠ 0 := (renormRight_fst_ne_zero b_val (s.1, t)).mpr s.2
    quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t)) w w'
      (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
      (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) =
      liftHomeomorph (θ, appendRight θ' d h_tr, ⟨st'.1, hs'⟩, st'.2) := by
  intro d h_tr w w' st' hs'
  let pL : LeftShiftSpace (presentationTransitions presP) × (ℝ ≃ᵃ[ℝ] ℝ) :=
    (θ, leftLift (thetaZero θ))
  let pR : LeftShiftSpace (presentationTransitions presQ) × (ℝ ≃ᵃ[ℝ] ℝ) :=
    (θ', mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ'))
  have hw_p : w.head = thetaZero (leftShiftProj
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR))) := by
    rw [leftShiftProj_mk]; rfl
  have hw'_p : w'.head = thetaZero (rightShiftProj
      (affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR))) := by
    rw [rightShiftProj_mk]; rfl
  have hq : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t)) w w'
      (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
      (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) =
      affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
        (presP.toTypeSigmaExpandingMap.renormWord pL w (leftShiftProj_mk (pL, pR) ▸ hw_p),
          presQ.toTypeSigmaExpandingMap.renormWord pR w' (rightShiftProj_mk (pL, pR) ▸ hw'_p)) := by
    calc quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ, θ', s, t)) w w'
          (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
          (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl)
        = quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
            (affinePairMk (presentationTransitions presP) (presentationTransitions presQ) (pL, pR))
            w w' hw_p hw'_p := by congr 1
      _ = affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
            (presP.toTypeSigmaExpandingMap.renormWord pL w (leftShiftProj_mk (pL, pR) ▸ hw_p),
              presQ.toTypeSigmaExpandingMap.renormWord pR w'
                (rightShiftProj_mk (pL, pR) ▸ hw'_p)) :=
            quotientRenormWord_mk presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
              (pL, pR) w w' hw_p hw'_p
  rw [hq, liftHomeomorph_apply, TypeSigmaExpandingMap.renormWord_zero,
    TypeSigmaExpandingMap.renormWord_single, TypeSigmaExpandingMap.renormStep_def,
    affinePairMk_eq_iff]
  have hcomp : rightLift (thetaZero θ') *
      presQ.toTypeSigmaExpandingMap.transitionAffineEquiv θ' d h_tr = 1 :=
    rightLift_comp_transition h_tr
  refine ⟨rfl, rfl, 1, ?_, ?_⟩
  · rfl
  · change mkAffineEquiv st'.1 hs' st'.2 * rightLift (thetaZero (appendRight θ' d h_tr)) =
      1 * ((mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ')) *
        presQ.toTypeSigmaExpandingMap.transitionAffineEquiv θ' d h_tr)
    rw [one_mul, mul_assoc, hcomp, mul_one, thetaZero_appendRight]
    apply affineEquiv_ext_slope_offset
    · rw [affineSlope_mul, affineSlope_mkAffineEquiv, affineSlope_rightLift,
        affineSlope_mkAffineEquiv]
      have hst_fst : st'.1 = s.1 / qParam := renormRight_fst b_val (s.1, t)
      rw [hst_fst, div_mul_cancel₀ _ qParam_ne_zero]
    · rw [affineOffset_mul, affineSlope_mkAffineEquiv, affineOffset_mkAffineEquiv,
        affineOffset_rightLift, affineOffset_mkAffineEquiv]
      have hst_fst : st'.1 = s.1 / qParam := renormRight_fst b_val (s.1, t)
      have hst_snd : st'.2 = t + ((qParam - 1) / qParam) * b_val * s.1 :=
        renormRight_snd b_val (s.1, t)
      rw [hst_fst, hst_snd]
      rcases hb with rfl | rfl
      · dsimp [d]; simp
      · dsimp [d]; simp; field_simp [qParam_ne_zero]; ring

private lemma admissibleWord_nil_head {A : Type*} (B : Finset (A × A)) (a : A) :
    (AdmissibleWord.nil B a).head = a := rfl

@[elab_as_elim]
private lemma affinePair_inductionOn'
    {A A' : Type*} {B : Finset (A × A)} {B' : Finset (A' × A')}
    {motive : AffinePairQuotient B B' → Prop}
    (u : AffinePairQuotient B B') (h : ∀ p, motive (affinePairMk B B' p)) : motive u :=
  Quotient.inductionOn u h

private lemma quotientRenormWord_nil_nil
    {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    {B : Finset (A × A)} {B' : Finset (A' × A')}
    (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (u : AffinePairQuotient B B')
    (hw : (AdmissibleWord.nil B (thetaZero (leftShiftProj u))).head = thetaZero (leftShiftProj u))
    (hw' : (AdmissibleWord.nil B' (thetaZero (rightShiftProj u))).head =
      thetaZero (rightShiftProj u)) :
    quotientRenormWord g g' u
      (AdmissibleWord.nil B (thetaZero (leftShiftProj u)))
      (AdmissibleWord.nil B' (thetaZero (rightShiftProj u))) hw hw' = u := by
  induction u using affinePair_inductionOn' with
  | h p =>
    rw [quotientRenormWord_mk, g.renormWord_zero, g'.renormWord_zero]

private lemma quotientRenormWord_wordOfLeft {m : ℕ}
    (a : Fin m → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (θ : LeftShiftSpace (presentationTransitions presP))
    (θ' : LeftShiftSpace (presentationTransitions presQ))
    (s : {s : ℝ // s ≠ 0}) (t : ℝ) :
    ∃ (θ₁ : LeftShiftSpace (presentationTransitions presP))
      (hs' : (renormLeftWord a (s.1, t)).1 ≠ 0),
      quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t)) (wordOfLeft a (thetaZero θ))
        (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ'))
        (by rw [liftHomeomorph_apply, leftShiftProj_mk]; exact wordOfLeft_head a (thetaZero θ))
        (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) =
        liftHomeomorph (θ₁, θ', ⟨(renormLeftWord a (s.1, t)).1, hs'⟩,
          (renormLeftWord a (s.1, t)).2) := by
  induction m generalizing θ s t with
  | zero =>
    have hw0 : wordOfLeft a (thetaZero θ) =
        AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ) := by
      apply AdmissibleWord.ext; intro i
      have : i = 0 := Fin.ext (by omega); subst this; rfl
    have hst : renormLeftWord a (s.1, t) = (s.1, t) := renormLeftWord_zero' a (s.1, t)
    refine ⟨θ, by rw [hst]; exact s.2, ?_⟩
    have hs_eq : (⟨(renormLeftWord a (s.1, t)).1, by rw [hst]; exact s.2⟩ :
        {x : ℝ // x ≠ 0}) = s := Subtype.ext (congrArg Prod.fst hst)
    have ht_eq : (renormLeftWord a (s.1, t)).2 = t := congrArg Prod.snd hst
    rw [hs_eq, ht_eq]
    have hq_congr : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t)) (wordOfLeft a (thetaZero θ))
        (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ'))
        (by rw [liftHomeomorph_apply, leftShiftProj_mk]; exact wordOfLeft_head a (thetaZero θ))
        (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) =
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ, θ', s, t))
          (AdmissibleWord.nil (presentationTransitions presP)
            (thetaZero (leftShiftProj (liftHomeomorph (θ, θ', s, t)))))
          (AdmissibleWord.nil (presentationTransitions presQ)
            (thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t)))))
          (admissibleWord_nil_head _ _) (admissibleWord_nil_head _ _) := by
      congr 1
    rw [hq_congr, quotientRenormWord_nil_nil]
  | succ m ih =>
    let a_init : Fin m → ℝ := fun k ↦ a k.castSucc
    have ha_init : ∀ k, a_init k = 0 ∨ a_init k = 1 := fun k ↦ ha k.castSucc
    let d : Fin 2 := if a (Fin.last m) = 0 then 0 else 1
    let w_init := wordOfLeft a_init (thetaZero θ)
    have hlast_tr : (w_init.last, d) ∈ presentationTransitions presP := by
      have hmem : (w_init.last, d) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) := Finset.mem_univ _
      rw [← presentationTransitions_presP] at hmem
      exact hmem
    let w_step := AdmissibleWord.single w_init.last d hlast_tr
    have h_step_head : w_init.last = w_step.head := (AdmissibleWord.single_head _ _ _).symm
    have hconcat : wordOfLeft a (thetaZero θ) = w_init.concat w_step h_step_head := by
      apply AdmissibleWord.ext; intro i
      by_cases hi : i.1 ≤ m
      · have hi' : i.1 < m + 1 := Nat.lt_succ_of_le hi
        have hL : (wordOfLeft a (thetaZero θ)) i = w_init ⟨i.1, hi'⟩ := by
          dsimp [wordOfLeft, w_init, a_init]
        have hR : (w_init.concat w_step h_step_head) i = w_init ⟨i.1, hi'⟩ := by
          rw [admissibleWord_concat_apply, dite_eq_left hi]
        exact hL.trans hR.symm
      · have him : i.1 = m + 1 := by omega
        have hL : (wordOfLeft a (thetaZero θ)) i = d := by
          dsimp [wordOfLeft]
          have h0 : i.1 ≠ 0 := by omega
          rw [dite_eq_right h0]
          have h_last : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
            ext; simp [him]
          rw [h_last]
        have hR : (w_init.concat w_step h_step_head) i = d := by
          rw [admissibleWord_concat_apply, dite_eq_right hi]
          have h1 : (⟨i.1 - m, by omega⟩ : Fin 2) = 1 := by ext; simp [him]
          rw [h1]; rfl
        exact hL.trans hR.symm
    obtain ⟨θ_mid, hs_mid, h_ih⟩ := ih a_init ha_init θ s t
    have h_step := quotientRenormWord_single_left θ_mid θ'
      ⟨(renormLeftWord a_init (s.1, t)).1, hs_mid⟩ (renormLeftWord a_init (s.1, t)).2
      (a (Fin.last m)) (ha (Fin.last m))
    have hw_init_last : w_init.last = thetaZero θ_mid := by
      have h1 : leftShiftProj (liftHomeomorph (θ_mid, θ',
          ⟨(renormLeftWord a_init (s.1, t)).1, hs_mid⟩, (renormLeftWord a_init (s.1, t)).2)) =
          θ_mid := by
        rw [liftHomeomorph_apply, leftShiftProj_mk]
      rw [← h_ih, leftShiftProj_quotientRenormWord] at h1
      rw [← h1, thetaZero_appendWord]
    have hlast_tr' : (thetaZero θ_mid, d) ∈ presentationTransitions presP := by
      have hmem : (thetaZero θ_mid, d) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) :=
        Finset.mem_univ _
      rw [← presentationTransitions_presP] at hmem
      exact hmem
    have h_step_w : w_step = AdmissibleWord.single (thetaZero θ_mid) d hlast_tr' := by
      apply AdmissibleWord.ext; intro k
      fin_cases k
      · change w_init.last = thetaZero θ_mid; exact hw_init_last
      · rfl
    have hfold : renormLeftWord a (s.1, t) =
        renormLeft (a (Fin.last m)) (renormLeftWord a_init (s.1, t)) :=
      renormLeftWord_snoc' a (s.1, t)
    have hfold1 : (renormLeft (a (Fin.last m))
        ((⟨(renormLeftWord a_init (s.1, t)).1, hs_mid⟩ : {x : ℝ // x ≠ 0}).1,
          (renormLeftWord a_init (s.1, t)).2)).1 = (renormLeftWord a (s.1, t)).1 :=
      congrArg Prod.fst hfold.symm
    have hfold2 : (renormLeft (a (Fin.last m))
        ((⟨(renormLeftWord a_init (s.1, t)).1, hs_mid⟩ : {x : ℝ // x ≠ 0}).1,
          (renormLeftWord a_init (s.1, t)).2)).2 = (renormLeftWord a (s.1, t)).2 :=
      congrArg Prod.snd hfold.symm
    refine ⟨appendRight θ_mid d hlast_tr',
      by rw [hfold]; exact (renormLeft_fst_ne_zero _ _).mpr hs_mid, ?_⟩
    have h_nil_hc : (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')).last =
        (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')).head := rfl
    have h_qcon : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t)) (wordOfLeft a (thetaZero θ))
        (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ'))
        (by rw [liftHomeomorph_apply, leftShiftProj_mk]; exact wordOfLeft_head a (thetaZero θ))
        (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) =
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ, θ', s, t)) (w_init.concat w_step h_step_head)
          ((AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')).concat
            (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')) h_nil_hc)
          (by rw [← hconcat, liftHomeomorph_apply, leftShiftProj_mk];
              exact wordOfLeft_head a (thetaZero θ))
          (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) := by
      congr 1
      apply AdmissibleWord.ext; intro i
      have : i = 0 := Fin.ext (by omega); subst this; rfl
    have hw1 : w_init.head = thetaZero (leftShiftProj (liftHomeomorph (θ, θ', s, t))) := by
      rw [liftHomeomorph_apply, leftShiftProj_mk]; exact wordOfLeft_head a_init (thetaZero θ)
    have hw'1 : (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')).head =
        thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t))) := by
      rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl
    have hw2 : w_step.head = thetaZero (leftShiftProj (quotientRenormWord
        presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap (liftHomeomorph (θ, θ', s, t))
        w_init (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')) hw1 hw'1)) := by
      rw [leftShiftProj_quotientRenormWord, thetaZero_appendWord]; exact h_step_head.symm
    have hw'2 : (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')).head =
        thetaZero (rightShiftProj (quotientRenormWord
          presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap (liftHomeomorph (θ, θ', s, t))
          w_init (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')) hw1 hw'1))
            := by
      rw [rightShiftProj_quotientRenormWord, thetaZero_appendWord]; rfl
    rw [h_qcon, quotientRenormWord_concat
      presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t)) w_init w_step
      (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ'))
      (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ'))
      h_step_head h_nil_hc hw1 hw'1 _ _ hw2 hw'2]
    have h_ih' : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t)) w_init
        (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')) hw1 hw'1 =
        liftHomeomorph (θ_mid, θ', ⟨(renormLeftWord a_init (s.1, t)).1, hs_mid⟩,
          (renormLeftWord a_init (s.1, t)).2) := h_ih
    have h_single_eq :
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
            (liftHomeomorph (θ, θ', s, t)) w_init
            (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')) hw1 hw'1)
          w_step (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ')) hw2 hw'2 =
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ_mid, θ', ⟨(renormLeftWord a_init (s.1, t)).1, hs_mid⟩,
            (renormLeftWord a_init (s.1, t)).2))
          (AdmissibleWord.single (thetaZero θ_mid) d hlast_tr')
          (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ'))
          (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
          (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) := by
      congr 1
    rw [h_single_eq, h_step]
    congr 1; ext1
    · rfl
    · ext1
      · rfl
      · ext1
        · exact Subtype.ext hfold1
        · exact hfold2

private lemma quotientRenormWord_wordOfRight {n : ℕ}
    (b : Fin n → ℝ) (hb : ∀ j, b j = 0 ∨ b j = 1)
    (θ : LeftShiftSpace (presentationTransitions presP))
    (θ' : LeftShiftSpace (presentationTransitions presQ))
    (s : {s : ℝ // s ≠ 0}) (t : ℝ) :
    ∃ (θ'₁ : LeftShiftSpace (presentationTransitions presQ))
      (hs' : (renormRightWord b (s.1, t)).1 ≠ 0),
      quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t))
        (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ))
        (wordOfRight b (thetaZero θ'))
        (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
        (by rw [liftHomeomorph_apply, rightShiftProj_mk]; exact wordOfRight_head b (thetaZero θ')) =
        liftHomeomorph (θ, θ'₁, ⟨(renormRightWord b (s.1, t)).1, hs'⟩,
          (renormRightWord b (s.1, t)).2) := by
  induction n generalizing θ' s t with
  | zero =>
    have hw0 : wordOfRight b (thetaZero θ') =
        AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ') := by
      apply AdmissibleWord.ext; intro i
      have : i = 0 := Fin.ext (by omega); subst this; rfl
    have hst : renormRightWord b (s.1, t) = (s.1, t) := renormRightWord_zero' b (s.1, t)
    refine ⟨θ', by rw [hst]; exact s.2, ?_⟩
    have hs_eq : (⟨(renormRightWord b (s.1, t)).1, by rw [hst]; exact s.2⟩ :
        {x : ℝ // x ≠ 0}) = s := Subtype.ext (congrArg Prod.fst hst)
    have ht_eq : (renormRightWord b (s.1, t)).2 = t := congrArg Prod.snd hst
    rw [hs_eq, ht_eq]
    have hq_congr : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t))
        (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ))
        (wordOfRight b (thetaZero θ'))
        (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
        (by rw [liftHomeomorph_apply, rightShiftProj_mk]; exact wordOfRight_head b (thetaZero θ')) =
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ, θ', s, t))
          (AdmissibleWord.nil (presentationTransitions presP)
            (thetaZero (leftShiftProj (liftHomeomorph (θ, θ', s, t)))))
          (AdmissibleWord.nil (presentationTransitions presQ)
            (thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t)))))
          (admissibleWord_nil_head _ _) (admissibleWord_nil_head _ _) := by
      congr 1
    rw [hq_congr, quotientRenormWord_nil_nil]
  | succ n ih =>
    let b_init : Fin n → ℝ := fun k ↦ b k.castSucc
    have hb_init : ∀ k, b_init k = 0 ∨ b_init k = 1 := fun k ↦ hb k.castSucc
    let d : Fin 2 := if b (Fin.last n) = 0 then 0 else 1
    let w'_init := wordOfRight b_init (thetaZero θ')
    have hlast_tr : (w'_init.last, d) ∈ presentationTransitions presQ := by
      have hmem : (w'_init.last, d) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) := Finset.mem_univ _
      rw [← presentationTransitions_presQ] at hmem
      exact hmem
    let w'_step := AdmissibleWord.single w'_init.last d hlast_tr
    have h_step_head : w'_init.last = w'_step.head := (AdmissibleWord.single_head _ _ _).symm
    have hconcat : wordOfRight b (thetaZero θ') = w'_init.concat w'_step h_step_head := by
      apply AdmissibleWord.ext; intro i
      by_cases hi : i.1 ≤ n
      · have hi' : i.1 < n + 1 := Nat.lt_succ_of_le hi
        have hL : (wordOfRight b (thetaZero θ')) i = w'_init ⟨i.1, hi'⟩ := by
          dsimp [wordOfRight, w'_init, b_init]
        have hR : (w'_init.concat w'_step h_step_head) i = w'_init ⟨i.1, hi'⟩ := by
          rw [admissibleWord_concat_apply, dite_eq_left hi]
        exact hL.trans hR.symm
      · have hin : i.1 = n + 1 := by omega
        have hL : (wordOfRight b (thetaZero θ')) i = d := by
          dsimp [wordOfRight]
          have h0 : i.1 ≠ 0 := by omega
          rw [dite_eq_right h0]
          have h_last : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
            ext; simp [hin]
          rw [h_last]
        have hR : (w'_init.concat w'_step h_step_head) i = d := by
          rw [admissibleWord_concat_apply, dite_eq_right hi]
          have h1 : (⟨i.1 - n, by omega⟩ : Fin 2) = 1 := by ext; simp [hin]
          rw [h1]; rfl
        exact hL.trans hR.symm
    obtain ⟨θ'_mid, hs_mid, h_ih⟩ := ih b_init hb_init θ' s t
    have h_step := quotientRenormWord_single_right θ θ'_mid
      ⟨(renormRightWord b_init (s.1, t)).1, hs_mid⟩ (renormRightWord b_init (s.1, t)).2
      (b (Fin.last n)) (hb (Fin.last n))
    have hw'_init_last : w'_init.last = thetaZero θ'_mid := by
      have h1 : rightShiftProj (liftHomeomorph (θ, θ'_mid,
          ⟨(renormRightWord b_init (s.1, t)).1, hs_mid⟩, (renormRightWord b_init (s.1, t)).2)) =
          θ'_mid := by
        rw [liftHomeomorph_apply, rightShiftProj_mk]
      rw [← h_ih, rightShiftProj_quotientRenormWord] at h1
      rw [← h1, thetaZero_appendWord]
    have hlast_tr' : (thetaZero θ'_mid, d) ∈ presentationTransitions presQ := by
      have hmem : (thetaZero θ'_mid, d) ∈ (Finset.univ : Finset (Fin 2 × Fin 2)) :=
        Finset.mem_univ _
      rw [← presentationTransitions_presQ] at hmem
      exact hmem
    have h_step_w' : w'_step = AdmissibleWord.single (thetaZero θ'_mid) d hlast_tr' := by
      apply AdmissibleWord.ext; intro k
      fin_cases k
      · change w'_init.last = thetaZero θ'_mid; exact hw'_init_last
      · rfl
    have hfold : renormRightWord b (s.1, t) =
        renormRight (b (Fin.last n)) (renormRightWord b_init (s.1, t)) :=
      renormRightWord_snoc' b (s.1, t)
    have hfold1 : (renormRight (b (Fin.last n))
        ((⟨(renormRightWord b_init (s.1, t)).1, hs_mid⟩ : {x : ℝ // x ≠ 0}).1,
          (renormRightWord b_init (s.1, t)).2)).1 = (renormRightWord b (s.1, t)).1 :=
      congrArg Prod.fst hfold.symm
    have hfold2 : (renormRight (b (Fin.last n))
        ((⟨(renormRightWord b_init (s.1, t)).1, hs_mid⟩ : {x : ℝ // x ≠ 0}).1,
          (renormRightWord b_init (s.1, t)).2)).2 = (renormRightWord b (s.1, t)).2 :=
      congrArg Prod.snd hfold.symm
    refine ⟨appendRight θ'_mid d hlast_tr',
      by rw [hfold]; exact (renormRight_fst_ne_zero _ _).mpr hs_mid, ?_⟩
    have h_nil_hc : (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)).last =
        (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)).head := rfl
    have h_qcon : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t))
        (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ))
        (wordOfRight b (thetaZero θ'))
        (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
        (by rw [liftHomeomorph_apply, rightShiftProj_mk]; exact wordOfRight_head b (thetaZero θ')) =
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ, θ', s, t))
          ((AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)).concat
            (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)) h_nil_hc)
          (w'_init.concat w'_step h_step_head)
          (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
          (by rw [← hconcat, liftHomeomorph_apply, rightShiftProj_mk];
              exact wordOfRight_head b (thetaZero θ')) := by
      congr 1
      apply AdmissibleWord.ext; intro i
      have : i = 0 := Fin.ext (by omega); subst this; rfl
    have hw1 : (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)).head =
        thetaZero (leftShiftProj (liftHomeomorph (θ, θ', s, t))) := by
      rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl
    have hw'1 : w'_init.head = thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t))) := by
      rw [liftHomeomorph_apply, rightShiftProj_mk]; exact wordOfRight_head b_init (thetaZero θ')
    have hw2 : (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)).head =
        thetaZero (leftShiftProj (quotientRenormWord
          presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap (liftHomeomorph (θ, θ', s, t))
          (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)) w'_init hw1 hw'1))
            := by
      rw [leftShiftProj_quotientRenormWord, thetaZero_appendWord]; rfl
    have hw'2 : w'_step.head = thetaZero (rightShiftProj (quotientRenormWord
        presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap (liftHomeomorph (θ, θ', s, t))
        (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)) w'_init hw1 hw'1)) := by
      rw [rightShiftProj_quotientRenormWord, thetaZero_appendWord]; exact h_step_head.symm
    rw [h_qcon, quotientRenormWord_concat
      presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t))
      (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ))
      (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ))
      w'_init w'_step h_nil_hc h_step_head hw1 hw'1 _ _ hw2 hw'2]
    have h_ih' : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t))
        (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ))
        w'_init hw1 hw'1 =
        liftHomeomorph (θ, θ'_mid, ⟨(renormRightWord b_init (s.1, t)).1, hs_mid⟩,
          (renormRightWord b_init (s.1, t)).2) := h_ih
    have h_single_eq :
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
            (liftHomeomorph (θ, θ', s, t))
            (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)) w'_init hw1 hw'1)
          (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ)) w'_step hw2 hw'2 =
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ, θ'_mid, ⟨(renormRightWord b_init (s.1, t)).1, hs_mid⟩,
            (renormRightWord b_init (s.1, t)).2))
          (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ))
          (AdmissibleWord.single (thetaZero θ'_mid) d hlast_tr')
          (by rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl)
          (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) := by
      congr 1
    rw [h_single_eq, h_step]
    congr 1; ext1
    · rfl
    · ext1
      · rfl
      · ext1
        · exact Subtype.ext hfold1
        · exact hfold2

private lemma quotientRenormWord_congr_u
    {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    {B : Finset (A × A)} {B' : Finset (A' × A')}
    (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    {u₁ u₂ : AffinePairQuotient B B'} (hu : u₁ = u₂)
    {m n : ℕ} (w₁ w₂ : AdmissibleWord B m) (hw_eq : w₁ = w₂)
    (w'₁ w'₂ : AdmissibleWord B' n) (hw'_eq : w'₁ = w'₂)
    (hw₁ : w₁.head = thetaZero (leftShiftProj u₁)) (hw'₁ : w'₁.head = thetaZero (rightShiftProj u₁))
    (hw₂ : w₂.head = thetaZero (leftShiftProj u₂)) (hw'₂ : w'₂.head =
      thetaZero (rightShiftProj u₂)) :
    quotientRenormWord g g' u₁ w₁ w'₁ hw₁ hw'₁ = quotientRenormWord g g' u₂ w₂ w'₂ hw₂ hw'₂ := by
  subst hu hw_eq hw'_eq; rfl

private lemma quotientRenormWord_left_then_right
    {A A' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    {B : Finset (A × A)} {B' : Finset (A' × A')}
    (g : TypeSigmaExpandingMap B) (g' : TypeSigmaExpandingMap B')
    (u : AffinePairQuotient B B') {m n : ℕ}
    (w : AdmissibleWord B m) (w' : AdmissibleWord B' n)
    (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u)) :
    quotientRenormWord g g' u w w' hw hw' =
      quotientRenormWord g g'
        (quotientRenormWord g g' u w (AdmissibleWord.nil B' (thetaZero (rightShiftProj u)))
          hw (admissibleWord_nil_head _ _))
        (AdmissibleWord.nil B (thetaZero (leftShiftProj (quotientRenormWord g g' u w
          (AdmissibleWord.nil B' (thetaZero (rightShiftProj u)))
          hw (admissibleWord_nil_head _ _)))))
        w' (admissibleWord_nil_head _ _)
        (by rw [rightShiftProj_quotientRenormWord, thetaZero_appendWord]; exact hw') := by
  induction u using affinePair_inductionOn' with
  | h p =>
    have hw_p : w.head = thetaZero p.1.1 := leftShiftProj_mk p ▸ hw
    have hw'_p : w'.head = thetaZero p.2.1 := rightShiftProj_mk p ▸ hw'
    have hL : quotientRenormWord g g' (affinePairMk B B' p) w w' hw hw' =
        affinePairMk B B' (g.renormWord p.1 w hw_p, g'.renormWord p.2 w' hw'_p) :=
      quotientRenormWord_mk g g' p w w' hw hw'
    have h0 : g'.renormWord p.2
        (AdmissibleWord.nil B' (thetaZero (rightShiftProj (affinePairMk B B' p))))
        (rightShiftProj_mk p ▸ admissibleWord_nil_head _ _) = p.2 :=
      g'.renormWord_zero p.2 _ (rightShiftProj_mk p ▸ admissibleWord_nil_head _ _)
    have hM : quotientRenormWord g g' (affinePairMk B B' p) w
        (AdmissibleWord.nil B' (thetaZero (rightShiftProj (affinePairMk B B' p))))
        hw (admissibleWord_nil_head _ _) =
        affinePairMk B B' (g.renormWord p.1 w hw_p, p.2) := by
      rw [quotientRenormWord_mk, h0]
    let uM := affinePairMk B B' (g.renormWord p.1 w hw_p, p.2)
    have hM_eq : quotientRenormWord g g' (affinePairMk B B' p) w
        (AdmissibleWord.nil B' (thetaZero (rightShiftProj (affinePairMk B B' p))))
        hw (admissibleWord_nil_head _ _) = uM := hM
    have hw_nil : (AdmissibleWord.nil B (thetaZero (leftShiftProj uM))).head =
        thetaZero (leftShiftProj uM) := rfl
    have hw'_step : w'.head = thetaZero (rightShiftProj uM) := by
      rw [rightShiftProj_mk]; exact hw'_p
    have hcongr_R :
        quotientRenormWord g g'
          (quotientRenormWord g g' (affinePairMk B B' p) w
            (AdmissibleWord.nil B' (thetaZero (rightShiftProj (affinePairMk B B' p))))
            hw (admissibleWord_nil_head _ _))
          (AdmissibleWord.nil B (thetaZero (leftShiftProj (quotientRenormWord g g'
            (affinePairMk B B' p) w
            (AdmissibleWord.nil B' (thetaZero (rightShiftProj (affinePairMk B B' p))))
            hw (admissibleWord_nil_head _ _)))))
          w' (admissibleWord_nil_head _ _)
          (by rw [rightShiftProj_quotientRenormWord, thetaZero_appendWord]; exact hw') =
        quotientRenormWord g g' uM (AdmissibleWord.nil B (thetaZero (leftShiftProj uM)))
          w' hw_nil hw'_step :=
      quotientRenormWord_congr_u g g' hM_eq _ _
        (congrArg (fun u ↦ AdmissibleWord.nil B (thetaZero (leftShiftProj u))) hM_eq) _ _ rfl
        _ _ _ _
    rw [hL, hcongr_R, quotientRenormWord_mk, g.renormWord_zero]

/-- `L_quot` is a recurrent compact set in `AffinePairQuotient B_p B_q` for `(presP, presQ)`. -/
theorem isRecurrentCompact_L_quot :
    IsRecurrentCompact presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap L_quot := by
  refine ⟨nonempty_L_quot, isCompact_L_quot, fun u hu ↦ ?_⟩
  rcases hu with ⟨⟨θ, θ', s, t⟩, ⟨_, _, hst⟩, rfl⟩
  obtain ⟨m, n, a, b, hpos, ha, hb, hmem_int⟩ := recurrentSetL_planar_recurrent (s.1, t) hst
  let w := wordOfLeft a (thetaZero θ)
  let w' := wordOfRight b (thetaZero θ')
  have hw : w.head = thetaZero (leftShiftProj (liftHomeomorph (θ, θ', s, t))) := by
    rw [liftHomeomorph_apply, leftShiftProj_mk]; exact wordOfLeft_head a (thetaZero θ)
  have hw' : w'.head = thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t))) := by
    rw [liftHomeomorph_apply, rightShiftProj_mk]; exact wordOfRight_head b (thetaZero θ')
  refine ⟨m, n, w, w', hw, hw', hpos, ?_⟩
  obtain ⟨θ₁, hs1, hL⟩ := quotientRenormWord_wordOfLeft a ha θ θ' s t
  obtain ⟨θ'₁, hs2, hR⟩ :=
    quotientRenormWord_wordOfRight b hb θ₁ θ' ⟨(renormLeftWord a (s.1, t)).1, hs1⟩
      (renormLeftWord a (s.1, t)).2
  have h_eq : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t)) w w' hw hw' =
      liftHomeomorph (θ₁, θ'₁, ⟨(renormRightWord b (renormLeftWord a (s.1, t))).1, hs2⟩,
        (renormRightWord b (renormLeftWord a (s.1, t))).2) := by
    rw [quotientRenormWord_left_then_right]
    have hL' : quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
        (liftHomeomorph (θ, θ', s, t)) w
        (AdmissibleWord.nil (presentationTransitions presQ)
          (thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t))))) hw
          (admissibleWord_nil_head _ _) =
        liftHomeomorph (θ₁, θ', ⟨(renormLeftWord a (s.1, t)).1, hs1⟩,
          (renormLeftWord a (s.1, t)).2) := by
      have h_eq_nil :
          quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
            (liftHomeomorph (θ, θ', s, t)) w
            (AdmissibleWord.nil (presentationTransitions presQ)
              (thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t))))) hw
              (admissibleWord_nil_head _ _) =
          quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
            (liftHomeomorph (θ, θ', s, t)) w
            (AdmissibleWord.nil (presentationTransitions presQ) (thetaZero θ'))
            hw (by rw [liftHomeomorph_apply, rightShiftProj_mk]; rfl) := by
        congr 1
      exact h_eq_nil.trans hL
    have hw_nil_step : (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ₁)).head =
        thetaZero (leftShiftProj (liftHomeomorph (θ₁, θ',
          ⟨(renormLeftWord a (s.1, t)).1, hs1⟩, (renormLeftWord a (s.1, t)).2))) := by
      rw [liftHomeomorph_apply, leftShiftProj_mk]; rfl
    have hw'_step : w'.head = thetaZero (rightShiftProj (liftHomeomorph (θ₁, θ',
        ⟨(renormLeftWord a (s.1, t)).1, hs1⟩, (renormLeftWord a (s.1, t)).2))) := by
      rw [liftHomeomorph_apply, rightShiftProj_mk]; exact wordOfRight_head b (thetaZero θ')
    have h_step_R :
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
            (liftHomeomorph (θ, θ', s, t)) w
            (AdmissibleWord.nil (presentationTransitions presQ)
              (thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t))))) hw
              (admissibleWord_nil_head _ _))
          (AdmissibleWord.nil (presentationTransitions presP)
            (thetaZero (leftShiftProj (quotientRenormWord presP.toTypeSigmaExpandingMap
              presQ.toTypeSigmaExpandingMap (liftHomeomorph (θ, θ', s, t)) w
              (AdmissibleWord.nil (presentationTransitions presQ)
                (thetaZero (rightShiftProj (liftHomeomorph (θ, θ', s, t))))) hw
                (admissibleWord_nil_head _ _)))))
          w' (admissibleWord_nil_head _ _)
          (by rw [rightShiftProj_quotientRenormWord, thetaZero_appendWord]; exact hw') =
        quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
          (liftHomeomorph (θ₁, θ', ⟨(renormLeftWord a (s.1, t)).1, hs1⟩,
            (renormLeftWord a (s.1, t)).2))
          (AdmissibleWord.nil (presentationTransitions presP) (thetaZero θ₁))
          w' hw_nil_step hw'_step :=
      quotientRenormWord_congr_u presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap hL' _ _
        ((congrArg (fun u ↦ AdmissibleWord.nil (presentationTransitions presP)
          (thetaZero (leftShiftProj u))) hL').trans
          (by rw [liftHomeomorph_apply, leftShiftProj_mk])) _ _ rfl _ _ _ _
    exact h_step_R.trans hR
  rw [h_eq, interior_L_quot_eq]
  exact Set.mem_image_of_mem _ ⟨trivial, trivial, hmem_int⟩

/-! ### 3. Initial word `(0^{27}, 0^{35})` mapping into `interior L_quot` -/

/-- Constant all-zero admissible word of length `m`. -/
@[expose] noncomputable def constZeroWord {B : Finset (Fin 2 × Fin 2)}
    (h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ B) (m : ℕ) : AdmissibleWord B m where
  toFun _ := 0
  step_mem _ := h00

private lemma renormWord_constZeroWord_presP (m : ℕ)
    (θ₀ : LeftShiftSpace (presentationTransitions presP))
    (h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ presentationTransitions presP)
    (hw : (constZeroWord h00 m).head = thetaZero θ₀) :
    (presP.toTypeSigmaExpandingMap.renormWord (θ₀, 1) (constZeroWord h00 m) hw).2 =
      mkAffineEquiv (pParam⁻¹ ^ m) (pow_ne_zero m (inv_ne_zero pParam_ne_zero)) 0 := by
  induction m with
  | zero =>
    rw [presP.toTypeSigmaExpandingMap.renormWord_zero]
    apply affineEquiv_ext_slope_offset <;> simp
  | succ m ih =>
    have hw_init : (constZeroWord h00 m).head = thetaZero θ₀ := hw
    have hinit : (constZeroWord h00 (m + 1)).init = constZeroWord h00 m := by ext; rfl
    have hcon := presP.toTypeSigmaExpandingMap.renormWord_succ (θ₀, 1) (constZeroWord h00 (m +
      1)) hw
    rw [hcon, TypeSigmaExpandingMap.renormStep_snd]
    let θ_init := (presP.toTypeSigmaExpandingMap.renormWord (θ₀, 1)
      (constZeroWord h00 (m + 1)).init (by simpa using hw)).1
    have hinit_val : (presP.toTypeSigmaExpandingMap.renormWord (θ₀, 1)
        (constZeroWord h00 (m + 1)).init (by simpa using hw)).2 =
        mkAffineEquiv (pParam⁻¹ ^ m) (pow_ne_zero m (inv_ne_zero pParam_ne_zero)) 0 := by
      have hcg := presP.toTypeSigmaExpandingMap.renormWord_congr (θ₀, 1) hinit (by simpa using hw)
        hw_init
      rw [hcg]; exact ih hw_init
    have hθ_zero : thetaZero θ_init = 0 := by
      dsimp [θ_init]; rw [presP.toTypeSigmaExpandingMap.thetaZero_renormWord]; rfl
    have hmem_tr : (thetaZero θ_init, (constZeroWord h00 (m + 1)).last) ∈
        presentationTransitions presP := by
      rw [hθ_zero]
      have hmem : ((0 : Fin 2), (constZeroWord h00 (m + 1)).last) ∈
          (Finset.univ : Finset (Fin 2 × Fin 2)) := Finset.mem_univ _
      rw [← presentationTransitions_presP] at hmem
      exact hmem
    have htr : presP.toTypeSigmaExpandingMap.transitionAffineEquiv
        θ_init (constZeroWord h00 (m + 1)).last hmem_tr =
        mkAffineEquiv pParam⁻¹ (inv_ne_zero pParam_ne_zero) 0 := by
      have h_eq := transitionAffineEquiv_eq_of_isAffine presP.toTypeSigmaExpandingMap
        (presP.isAffine_toTypeSigmaExpandingMap presP_isAffine) θ_init
        (constZeroWord h00 (m + 1)).last hmem_tr
        (fun t ht ↦ middleAlpha_branch_eq two_lt_pParam ⟨_, hmem_tr⟩ ht) pParam_ne_zero
      have h_if : (if (⟨(thetaZero θ_init, (constZeroWord h00 (m + 1)).last), hmem_tr⟩ :
          presentationTransitions (middleAlphaPresentation pParam two_lt_pParam)).1.1.1 = 0
          then (0 : ℝ) else 1 - pParam) = 0 := by
        change (if (thetaZero θ_init).1 = 0 then (0 : ℝ) else 1 - pParam) = 0
        rw [hθ_zero]; rfl
      rw [h_eq, h_if]; simp
    rw [hinit_val, htr]
    apply affineEquiv_ext_slope_offset
    · simp only [affineSlope_mul, affineSlope_mkAffineEquiv, pow_succ]
    · simp only [affineOffset_mul, affineSlope_mkAffineEquiv, affineOffset_mkAffineEquiv]; ring

private lemma renormWord_constZeroWord_presQ (n : ℕ)
    (θ'₀ : LeftShiftSpace (presentationTransitions presQ))
    (h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ presentationTransitions presQ)
    (hw' : (constZeroWord h00 n).head = thetaZero θ'₀) :
    (presQ.toTypeSigmaExpandingMap.renormWord (θ'₀, 1) (constZeroWord h00 n) hw').2 =
      mkAffineEquiv (qParam⁻¹ ^ n) (pow_ne_zero n (inv_ne_zero qParam_ne_zero)) 0 := by
  induction n with
  | zero =>
    rw [presQ.toTypeSigmaExpandingMap.renormWord_zero]
    apply affineEquiv_ext_slope_offset <;> simp
  | succ n ih =>
    have hw_init : (constZeroWord h00 n).head = thetaZero θ'₀ := hw'
    have hinit : (constZeroWord h00 (n + 1)).init = constZeroWord h00 n := by ext; rfl
    have hcon := presQ.toTypeSigmaExpandingMap.renormWord_succ (θ'₀, 1)
      (constZeroWord h00 (n + 1)) hw'
    rw [hcon, TypeSigmaExpandingMap.renormStep_snd]
    let θ'_init := (presQ.toTypeSigmaExpandingMap.renormWord (θ'₀, 1)
      (constZeroWord h00 (n + 1)).init (by simpa using hw')).1
    have hinit_val : (presQ.toTypeSigmaExpandingMap.renormWord (θ'₀, 1)
        (constZeroWord h00 (n + 1)).init (by simpa using hw')).2 =
        mkAffineEquiv (qParam⁻¹ ^ n) (pow_ne_zero n (inv_ne_zero qParam_ne_zero)) 0 := by
      have hcg := presQ.toTypeSigmaExpandingMap.renormWord_congr (θ'₀, 1) hinit
        (by simpa using hw') hw_init
      rw [hcg]; exact ih hw_init
    have hθ_zero : thetaZero θ'_init = 0 := by
      dsimp [θ'_init]; rw [presQ.toTypeSigmaExpandingMap.thetaZero_renormWord]; rfl
    have hmem_tr : (thetaZero θ'_init, (constZeroWord h00 (n + 1)).last) ∈
        presentationTransitions presQ := by
      rw [hθ_zero]
      have hmem : ((0 : Fin 2), (constZeroWord h00 (n + 1)).last) ∈
          (Finset.univ : Finset (Fin 2 × Fin 2)) := Finset.mem_univ _
      rw [← presentationTransitions_presQ] at hmem
      exact hmem
    have htr : presQ.toTypeSigmaExpandingMap.transitionAffineEquiv
        θ'_init (constZeroWord h00 (n + 1)).last hmem_tr =
        mkAffineEquiv qParam⁻¹ (inv_ne_zero qParam_ne_zero) 0 := by
      have h_eq := transitionAffineEquiv_eq_of_isAffine presQ.toTypeSigmaExpandingMap
        (presQ.isAffine_toTypeSigmaExpandingMap presQ_isAffine) θ'_init
        (constZeroWord h00 (n + 1)).last hmem_tr
        (fun t ht ↦ middleAlpha_branch_eq two_lt_qParam ⟨_, hmem_tr⟩ ht) qParam_ne_zero
      have h_if : (if (⟨(thetaZero θ'_init, (constZeroWord h00 (n + 1)).last), hmem_tr⟩ :
          presentationTransitions (middleAlphaPresentation qParam two_lt_qParam)).1.1.1 = 0
          then (0 : ℝ) else 1 - qParam) = 0 := by
        change (if (thetaZero θ'_init).1 = 0 then (0 : ℝ) else 1 - qParam) = 0
        rw [hθ_zero]; rfl
      rw [h_eq, h_if]; simp
    rw [hinit_val, htr]
    apply affineEquiv_ext_slope_offset
    · simp only [affineSlope_mul, affineSlope_mkAffineEquiv, pow_succ]
    · simp only [affineOffset_mul, affineSlope_mkAffineEquiv, affineOffset_mkAffineEquiv]; ring

private lemma gammaParam_pow_four_zero_mem_interior_recurrentSetL :
    (gammaParam ^ 4, (0 : ℝ)) ∈ interior recurrentSetL := by
  refine mem_interior_recurrentSetL_of_mem_wings (Or.inl ⟨sParam_chain_bounds.1,
    sParam_chain_bounds.2.1⟩) ?_
  rw [sliceA1_eq, sliceB3_eq, Set.mem_Ioo]
  have h39 := one_div_qParam_pow_39_bounds
  have hq_inv : 1 / qParam < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two two_lt_qParam
  have hq : 0 < 1 - 1 / qParam := by linarith
  have hq1 : 1 - 1 / qParam < 1 := by linarith [one_div_pos.mpr qParam_pos]
  have hg4_gt : 1 < gammaParam ^ 4 := by linarith [gammaParam_pow_four_bounds.1]
  have hg4_pos : 0 < gammaParam ^ 4 := by linarith
  have hg4_lt : gammaParam ^ 4 < 2 := by linarith [gammaParam_pow_four_bounds.2]
  have hq39_pos : 0 < qParam ^ 39 := pow_pos qParam_pos 39
  have hmul_pos : 0 < (1 - 1 / qParam) * gammaParam ^ 4 / qParam ^ 39 := by positivity
  have hmul_lt : (1 - 1 / qParam) * gammaParam ^ 4 / qParam ^ 39 < 1 / 1000000 := by
    have h1 : (1 - 1 / qParam) * gammaParam ^ 4 < 2 := by nlinarith
    have h2 : (1 - 1 / qParam) * gammaParam ^ 4 / qParam ^ 39 < 2 * (1 / 2000000) := by
      rw [div_eq_mul_one_div]
      exact mul_lt_mul' h1.le h39.2 (one_div_pos.mpr hq39_pos).le two_pos
    linarith
  exact ⟨by linarith, by linarith⟩

/-- The word `(0^{27}, 0^{35})` maps `((θ₀, 1), (θ'₀, 1))` into `interior L_quot`. -/
lemma init_zero_word_mem_interior_L_quot :
    let h00P : ((0 : Fin 2), (0 : Fin 2)) ∈ presentationTransitions presP := by
      rw [presentationTransitions_presP]; exact Finset.mem_univ _
    let h00Q : ((0 : Fin 2), (0 : Fin 2)) ∈ presentationTransitions presQ := by
      rw [presentationTransitions_presQ]; exact Finset.mem_univ _
    let θ₀ := constZeroShift (presentationTransitions presP) h00P
    let θ'₀ := constZeroShift (presentationTransitions presQ) h00Q
    let w₀ := constZeroWord h00P 27
    let w'₀ := constZeroWord h00Q 35
    quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (affinePairMk _ _ ((θ₀, 1), (θ'₀, 1))) w₀ w'₀
      (by rw [leftShiftProj_mk]; rfl) (by rw [rightShiftProj_mk]; rfl) ∈ interior L_quot := by
  intro h00P h00Q θ₀ θ'₀ w₀ w'₀
  rw [quotientRenormWord_mk]
  have hw0 : w₀.head = thetaZero θ₀ := rfl
  have hw'0 : w'₀.head = thetaZero θ'₀ := rfl
  let θ₁ := (presP.toTypeSigmaExpandingMap.renormWord (θ₀, 1) w₀ hw0).1
  let θ'₁ := (presQ.toTypeSigmaExpandingMap.renormWord (θ'₀, 1) w'₀ hw'0).1
  have hP_rw : presP.toTypeSigmaExpandingMap.renormWord (θ₀, 1) w₀
      (leftShiftProj_mk ((θ₀, 1), (θ'₀, 1)) ▸ (by rw [leftShiftProj_mk]; rfl)) =
      (θ₁, mkAffineEquiv (pParam⁻¹ ^ 27) (pow_ne_zero 27 (inv_ne_zero pParam_ne_zero)) 0) :=
    Prod.ext rfl (renormWord_constZeroWord_presP 27 θ₀ h00P hw0)
  have hQ_rw : presQ.toTypeSigmaExpandingMap.renormWord (θ'₀, 1) w'₀
      (rightShiftProj_mk ((θ₀, 1), (θ'₀, 1)) ▸ (by rw [rightShiftProj_mk]; rfl)) =
      (θ'₁, mkAffineEquiv (qParam⁻¹ ^ 35) (pow_ne_zero 35 (inv_ne_zero qParam_ne_zero)) 0) :=
    Prod.ext rfl (renormWord_constZeroWord_presQ 35 θ'₀ h00Q hw'0)
  rw [hP_rw, hQ_rw]
  have hθ1 : thetaZero θ₁ = 0 := by
    dsimp [θ₁]; rw [presP.toTypeSigmaExpandingMap.thetaZero_renormWord]; rfl
  have hθ'1 : thetaZero θ'₁ = 0 := by
    dsimp [θ'₁]; rw [presQ.toTypeSigmaExpandingMap.thetaZero_renormWord]; rfl
  have hg4_ne : gammaParam ^ 4 ≠ 0 := pow_ne_zero 4 gammaParam_ne_zero
  have h_eq : affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
      ((θ₁, mkAffineEquiv (pParam⁻¹ ^ 27) (pow_ne_zero 27 (inv_ne_zero pParam_ne_zero)) 0),
       (θ'₁, mkAffineEquiv (qParam⁻¹ ^ 35) (pow_ne_zero 35 (inv_ne_zero qParam_ne_zero)) 0)) =
      liftHomeomorph (θ₁, θ'₁, ⟨gammaParam ^ 4, hg4_ne⟩, 0) := by
    rw [liftHomeomorph_apply, affinePairMk_eq_iff]
    refine ⟨rfl, rfl, mkAffineEquiv (pParam ^ 28) (pow_ne_zero 28 pParam_ne_zero) 0, ?_, ?_⟩
    · apply affineEquiv_ext_slope_offset
      · dsimp only
        rw [affineSlope_leftLift, affineSlope_mul, affineSlope_mkAffineEquiv,
          affineSlope_mkAffineEquiv, inv_pow, show pParam ^ 28 * (pParam ^ 27)⁻¹ = pParam by
          rw [pow_succ]; field_simp [pow_ne_zero 27 pParam_ne_zero]]
      · dsimp only
        rw [affineOffset_leftLift, hθ1, affineOffset_mul, affineOffset_mkAffineEquiv,
          affineOffset_mkAffineEquiv]
        simp
    · apply affineEquiv_ext_slope_offset
      · dsimp only
        rw [affineSlope_mul, affineSlope_mul, affineSlope_rightLift,
          affineSlope_mkAffineEquiv, affineSlope_mkAffineEquiv, affineSlope_mkAffineEquiv]
        have h28 : pParam ^ 28 / qParam ^ 36 = gammaParam ^ 4 := pParam_pow_28_div_qParam_pow_36
        rw [inv_pow]
        calc (gammaParam ^ 4 * qParam) = (pParam ^ 28 / qParam ^ 36) * qParam := by rw [h28]
          _ = pParam ^ 28 * (qParam ^ 35)⁻¹ := by
              rw [show qParam ^ 36 = qParam ^ 35 * qParam by rw [← pow_succ]]
              field_simp [pow_ne_zero 35 qParam_ne_zero, qParam_ne_zero]
      · dsimp only
        rw [affineOffset_mul, affineOffset_mul, affineOffset_rightLift, hθ'1,
          affineOffset_mkAffineEquiv, affineOffset_mkAffineEquiv, affineOffset_mkAffineEquiv]
        simp
  rw [h_eq, interior_L_quot_eq]
  exact Set.mem_image_of_mem _ ⟨trivial, trivial,
    gammaParam_pow_four_zero_mem_interior_recurrentSetL⟩

end Papers.arxiv_1306_5879
