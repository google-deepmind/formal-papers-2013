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

public import Papers.arxiv_1306_5879.MiddleAlphaQuotient

import Mathlib.Tactic

/-!
# Main Results: Stable Intersection of Middle-$\alpha$ Cantor Sets

Formalizes the main theorems of M. Pourbarat, *Stable intersection of middle-$\alpha$ Cantor sets*
(`arXiv:1306.5879v1`), in Lean with standard axioms:

* **Theorem 2** (`H.tex`, lines 400–432): `theorem2_middleAlpha_stableIntersection_small_thickness`
  — the pair of middle-$\alpha$ Cantor sets `(C_α, C_β)` with $p = \gamma^{40}$, $q = \gamma^{31}$
  ($\gamma = 1.0321$) has stable intersection while $\tau(C_\alpha) \cdot \tau(C_\beta) < 1$.
* **Problem 1** (`H.tex`, lines 161–165): `problem1_affirmative_open_affine_set` — affirmative
  resolution via a nonempty $C^{1+\varepsilon}$ open ball of two-branch affine presentations inside
  `{(K, K') | τ_R(K) · τ_L(K') < 1 ∧ τ_L(K) · τ_R(K') < 1}` whose elements all have stable
  intersection.
* **Proposition 3** (`H.tex`, lines 731–733): `proposition3_difference_contains_interval` — for
  every $\lambda \neq 0$, $C_\alpha - \lambda C_\beta$ contains a nonempty open interval.
* **Open Problem 1** (`H.tex`, lines 736–740): `omegaRegion`, `mem_omegaRegion_pParam_qParam`,
  and `OpenProblem1Statement`.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine Pointwise

/-! ### 1. Theorem 2 (`H.tex`, lines 400–432) -/

private lemma mem_transitions_presP_00 :
    ((0 : Fin 2), (0 : Fin 2)) ∈ presentationTransitions presP := by
  rw [presentationTransitions_presP]; exact Finset.mem_univ _

private lemma mem_transitions_presQ_00 :
    ((0 : Fin 2), (0 : Fin 2)) ∈ presentationTransitions presQ := by
  rw [presentationTransitions_presQ]; exact Finset.mem_univ _

/-- **Theorem 2** (`H.tex`, lines 400–432): for $p = \gamma^{40}$ and $q = \gamma^{31}$
($\gamma = 1.0321$), the middle-$\alpha$ Cantor presentations `(presP, presQ)` have stable
intersection while their Newhouse and lateral thickness products are strictly less than `1`. -/
theorem theorem2_middleAlpha_stableIntersection_small_thickness :
    HasStableIntersection presP presQ ∧
    newhouseThickness presP.cantorSet * newhouseThickness presQ.cantorSet < 1 ∧
    rightThickness presP.cantorSet * leftThickness presQ.cantorSet < 1 ∧
    leftThickness presP.cantorSet * rightThickness presQ.cantorSet < 1 := by
  let θ₀ := constZeroShift (presentationTransitions presP) mem_transitions_presP_00
  let θ'₀ := constZeroShift (presentationTransitions presQ) mem_transitions_presQ_00
  let w₀ := constZeroWord mem_transitions_presP_00 27
  let w'₀ := constZeroWord mem_transitions_presQ_00 35
  have hst : HasStableIntersection presP presQ :=
    hasStableIntersection_of_isRecurrentCompact_of_isAffine presP presQ presP_isAffine
      presQ_isAffine presP.everyLetterOccurs_presentationTransitions
      presQ.everyLetterOccurs_presentationTransitions isRecurrentCompact_L_quot θ₀ θ'₀ w₀ w'₀
      rfl rfl init_zero_word_mem_interior_L_quot
  have h_tau : newhouseThickness presP.cantorSet * newhouseThickness presQ.cantorSet < 1 := by
    rw [presP_cantorSet, presQ_cantorSet,
      newhouseThickness_middleAlphaCantor_mul_lt_one_iff two_lt_pParam two_lt_qParam]
    exact thickness_denom_bounds.1
  have h_rl : rightThickness presP.cantorSet * leftThickness presQ.cantorSet < 1 := by
    rw [presP_cantorSet, presQ_cantorSet,
      rightThickness_mul_leftThickness_middleAlphaCantor_lt_one_iff two_lt_pParam two_lt_qParam]
    exact thickness_denom_bounds.1
  have h_lr : leftThickness presP.cantorSet * rightThickness presQ.cantorSet < 1 := by
    rw [presP_cantorSet, presQ_cantorSet, leftThickness_middleAlphaCantor two_lt_pParam,
      rightThickness_middleAlphaCantor two_lt_qParam, one_div_mul_one_div,
      div_lt_one (mul_pos (sub_pos.mpr two_lt_pParam) (sub_pos.mpr two_lt_qParam))]
    exact thickness_denom_bounds.1
  exact ⟨hst, h_tau, h_rl, h_lr⟩

/-! ### 2. Affirmative resolution of Problem 1 (`H.tex`, lines 161–165) -/

private lemma hasStableIntersection_of_isRecurrentCompact_on
    {r r' : ℕ} (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r')
    {B : Finset (Fin r × Fin r)} {B' : Finset (Fin r' × Fin r')}
    (hB : presentationTransitions Q = B) (hB' : presentationTransitions Q' = B')
    (hQ_aff : Q.IsAffine) (hQ'_aff : Q'.IsAffine)
    (hB_occ : EveryLetterOccurs B) (hB'_occ : EveryLetterOccurs B')
    {L : Set (AffinePairQuotient B B')}
    (hL : IsRecurrentCompact (toTypeSigmaExpandingMapOn Q hB)
      (toTypeSigmaExpandingMapOn Q' hB') L)
    (θ₀ : LeftShiftSpace B) (θ'₀ : LeftShiftSpace B')
    {m₀ n₀ : ℕ} (w₀ : AdmissibleWord B m₀) (w'₀ : AdmissibleWord B' n₀)
    (hw₀ : w₀.head = thetaZero θ₀) (hw'₀ : w'₀.head = thetaZero θ'₀)
    (h_init : quotientRenormWord (toTypeSigmaExpandingMapOn Q hB)
      (toTypeSigmaExpandingMapOn Q' hB')
      (affinePairMk B B' ((θ₀, 1), (θ'₀, 1))) w₀ w'₀
      (by rw [leftShiftProj_mk]; exact hw₀)
      (by rw [rightShiftProj_mk]; exact hw'₀) ∈ interior L) :
    HasStableIntersection Q Q' := by
  subst hB; subst hB'
  exact hasStableIntersection_of_isRecurrentCompact_of_isAffine Q Q' hQ_aff hQ'_aff
    hB_occ hB'_occ hL θ₀ θ'₀ w₀ w'₀ hw₀ hw'₀ h_init

private lemma thickness_le_close_middleAlpha {p δ : ℝ} (hp : 2 < p) (hδ_pos : 0 < δ)
    (hδ_gp : 2 * δ < 1 - 2 / p) {Q : RegularCantorPresentation 2}
    (hQ : IsCloseRegularCantor (middleAlphaPresentation p hp) Q δ) :
    0 ≤ leftThickness Q.cantorSet ∧
    0 ≤ rightThickness Q.cantorSet ∧
    leftThickness Q.cantorSet ≤ (1 / p + 2 * δ) / ((1 - 2 / p) - 2 * δ) ∧
    rightThickness Q.cantorSet ≤ (1 / p + 2 * δ) / ((1 - 2 / p) - 2 * δ) := by
  let P := middleAlphaPresentation p hp
  have hp0 : 0 < p := by linarith
  have hL0 := (hQ.1 0).1
  have hR0 := (hQ.1 0).2
  have hL1 := (hQ.1 1).1
  have hR1 := (hQ.1 1).2
  rw [middleAlphaPresentation_leftEnd] at hL0 hL1
  rw [middleAlphaPresentation_rightEnd] at hR0 hR1
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hL0 hL1 hR0 hR1
  have hL0' : |Q.leftEnd 0 - 0| < δ := hL0
  have hR0' : |Q.rightEnd 0 - 1 / p| < δ := hR0
  have hL1' : |Q.leftEnd 1 - (1 - 1 / p)| < δ := hL1
  have hR1' : |Q.rightEnd 1 - 1| < δ := hR1
  rw [abs_sub_lt_iff] at hL0' hR0' hL1' hR1'
  have hgap_ge : (1 - 2 / p) - 2 * δ ≤ Q.leftEnd 1 - Q.rightEnd 0 := by
    have h2 : (1 : ℝ) - 2 / p = (1 - 1 / p) - 1 / p := by ring
    linarith [hR0'.1, hL1'.2, h2]
  have hgap_pos : 0 < Q.leftEnd 1 - Q.rightEnd 0 := by linarith
  have hord : Q.rightEnd 0 < Q.leftEnd 1 := sub_pos.mp hgap_pos
  have hlen0 : Q.rightEnd 0 - Q.leftEnd 0 ≤ 1 / p + 2 * δ := by linarith
  have hlen1 : Q.rightEnd 1 - Q.leftEnd 1 ≤ 1 / p + 2 * δ := by linarith
  have hlen0_nn : 0 ≤ Q.rightEnd 0 - Q.leftEnd 0 := sub_nonneg.mpr (Q.lt_end 0).le
  have hlen1_nn : 0 ≤ Q.rightEnd 1 - Q.leftEnd 1 := sub_nonneg.mpr (Q.lt_end 1).le
  have hden_pos : 0 < (1 - 2 / p) - 2 * δ := sub_pos.mpr hδ_gp
  have hLT := (Q.leftThickness_le_central_gap hord).trans
    (div_le_div₀ (by positivity) hlen0 hden_pos hgap_ge)
  have hRT := (Q.rightThickness_le_central_gap hord).trans
    (div_le_div₀ (by positivity) hlen1 hden_pos hgap_ge)
  exact ⟨leftThickness_nonneg_of_isCantorSet Q.isCantorSet,
    rightThickness_nonneg_of_isCantorSet Q.isCantorSet, hLT, hRT⟩

private lemma exists_delta_lateral_thickness_lt {p q : ℝ} (hp : 2 < p) (hq : 2 < q)
    (hpq : 1 < (p - 2) * (q - 2)) :
    ∃ δ > 0, ∀ (Q Q' : RegularCantorPresentation 2),
      IsCloseRegularCantor (middleAlphaPresentation p hp) Q δ →
      IsCloseRegularCantor (middleAlphaPresentation q hq) Q' δ →
      rightThickness Q.cantorSet * leftThickness Q'.cantorSet < 1 ∧
      leftThickness Q.cantorSet * rightThickness Q'.cantorSet < 1 := by
  have hp_pos : 0 < p - 2 := sub_pos.mpr hp
  have hq_pos : 0 < q - 2 := sub_pos.mpr hq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let gp : ℝ := 1 - 2 / p
  let gq : ℝ := 1 - 2 / q
  have hgp_pos : 0 < gp := by dsimp [gp]; rw [sub_pos, div_lt_one hp0]; exact hp
  have hgq_pos : 0 < gq := by dsimp [gq]; rw [sub_pos, div_lt_one hq0]; exact hq
  have hprod_lt : (1 / (p - 2)) * (1 / (q - 2)) < 1 := by
    rw [one_div_mul_one_div, div_lt_one (mul_pos hp_pos hq_pos)]; exact hpq
  have htend_p : Tendsto (fun t : ℝ ↦ (1 / p + 2 * t) / (gp - 2 * t)) (𝓝 0)
      (𝓝 ((1 / p + 2 * 0) / (gp - 2 * 0))) :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simpa using hgp_pos.ne')
  have hlim_p : (1 / p + 2 * 0) / (gp - 2 * 0) = 1 / (p - 2) := by
    dsimp [gp]; field_simp [hp0.ne', hp_pos.ne']; ring
  have htend_q : Tendsto (fun t : ℝ ↦ (1 / q + 2 * t) / (gq - 2 * t)) (𝓝 0)
      (𝓝 ((1 / q + 2 * 0) / (gq - 2 * 0))) :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simpa using hgq_pos.ne')
  have hlim_q : (1 / q + 2 * 0) / (gq - 2 * 0) = 1 / (q - 2) := by
    dsimp [gq]; field_simp [hq0.ne', hq_pos.ne']; ring
  have htend_prod : Tendsto (fun t : ℝ ↦
      ((1 / p + 2 * t) / (gp - 2 * t)) * ((1 / q + 2 * t) / (gq - 2 * t))) (𝓝 0)
      (𝓝 ((1 / (p - 2)) * (1 / (q - 2)))) := by
    rw [← hlim_p, ← hlim_q]; exact htend_p.mul htend_q
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (htend_prod.eventually (gt_mem_nhds hprod_lt))
  let δ : ℝ := min (r₁ / 2) (min (gp / 4) (gq / 4))
  have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun Q Q' hQ hQ' ↦ ?_⟩
  have hδ_r : dist δ 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hδ_gp : 2 * δ < gp := by
    have : δ ≤ gp / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hgp_pos]
  have hδ_gq : 2 * δ < gq := by
    have : δ ≤ gq / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hgq_pos]
  obtain ⟨hLQ_nn, hRQ_nn, hLQ_le, hRQ_le⟩ := thickness_le_close_middleAlpha hp hδ_pos hδ_gp hQ
  obtain ⟨hLQ'_nn, hRQ'_nn, hLQ'_le, hRQ'_le⟩ := thickness_le_close_middleAlpha hq hδ_pos hδ_gq hQ'
  have h_ub_lt : ((1 / p + 2 * δ) / (gp - 2 * δ)) * ((1 / q + 2 * δ) / (gq - 2 * δ)) < 1 :=
    hr₁ hδ_r
  have hq_rhs_nn : 0 ≤ (1 / q + 2 * δ) / (gq - 2 * δ) :=
    div_nonneg (by positivity) (sub_pos.mpr hδ_gq).le
  exact ⟨(mul_le_mul hRQ_le hLQ'_le hLQ'_nn
      (div_nonneg (by positivity) (sub_pos.mpr hδ_gp).le)).trans_lt h_ub_lt,
    (mul_le_mul hLQ_le hRQ'_le hRQ'_nn
      (div_nonneg (by positivity) (sub_pos.mpr hδ_gp).le)).trans_lt h_ub_lt⟩

/-- **Problem 1** (`H.tex`, lines 161–165): there exists a nonempty open set in the space of affine
regular Cantor presentations with two branches contained in
`{(K, K') | τ_R(K) · τ_L(K') < 1 ∧ τ_L(K) · τ_R(K') < 1}` whose elements have stable
intersection. -/
theorem problem1_affirmative_open_affine_set :
    ∃ (P₀ P'₀ : RegularCantorPresentation 2) (δ : ℝ), 0 < δ ∧
      P₀.IsAffine ∧ P'₀.IsAffine ∧
      ∀ (Q Q' : RegularCantorPresentation 2),
        Q.IsAffine → Q'.IsAffine →
        IsCloseRegularCantor P₀ Q δ → IsCloseRegularCantor P'₀ Q' δ →
        rightThickness Q.cantorSet * leftThickness Q'.cantorSet < 1 ∧
        leftThickness Q.cantorSet * rightThickness Q'.cantorSet < 1 ∧
        HasStableIntersection Q Q' := by
  obtain ⟨δ₁, hδ₁_pos, hrec⟩ := isRecurrentCompact_of_isCloseRegularCantor presP presQ
    isRecurrentCompact_L_quot
  obtain ⟨δ₂, hδ₂_pos, hthick⟩ := exists_delta_lateral_thickness_lt two_lt_pParam two_lt_qParam
    thickness_denom_bounds.1
  let θ₀ := constZeroShift (presentationTransitions presP) mem_transitions_presP_00
  let θ'₀ := constZeroShift (presentationTransitions presQ) mem_transitions_presQ_00
  let w₀ := constZeroWord mem_transitions_presP_00 27
  let w'₀ := constZeroWord mem_transitions_presQ_00 35
  let u₀ := affinePairMk (presentationTransitions presP) (presentationTransitions presQ)
    ((θ₀, 1), (θ'₀, 1))
  have hw₀ : w₀.head = thetaZero (leftShiftProj u₀) := by rw [leftShiftProj_mk]; rfl
  have hw'₀ : w'₀.head = thetaZero (rightShiftProj u₀) := by rw [rightShiftProj_mk]; rfl
  let Φ := relativeHomeomorph (presentationTransitions presP) (presentationTransitions presQ)
  let O' := Φ '' interior L_quot
  have hO'_open : IsOpen O' := Φ.isOpen_image.mpr isOpen_interior
  let v₀ := quotientRenormWord presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
    u₀ w₀ w'₀ hw₀ hw'₀
  have hv₀_mem : v₀ ∈ interior L_quot := init_zero_word_mem_interior_L_quot
  let Ψ : (LeftShiftSpace (presentationTransitions presP) ×
      LeftShiftSpace (presentationTransitions presQ)) × ({s : ℝ // s ≠ 0} × ℝ) →
      LeftShiftSpace (presentationTransitions presP) ×
        LeftShiftSpace (presentationTransitions presQ) × {s : ℝ // s ≠ 0} × ℝ :=
    fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2)
  have hΨ_cont : Continuous Ψ :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨U_sym, U_num, _, hU_num_open, hz_sym, hz_num, hprod⟩ :=
    isOpen_prod_iff.mp (hO'_open.preimage hΨ_cont) ((Φ v₀).1, (Φ v₀).2.1)
      ((Φ v₀).2.2.1, (Φ v₀).2.2.2) (Set.mem_image_of_mem Φ hv₀_mem)
  obtain ⟨U_s, U_t, hU_s_open, hU_t_open, hzs, hzt, hprod_num⟩ :=
    isOpen_prod_iff.mp hU_num_open (Φ v₀).2.2.1 (Φ v₀).2.2.2 hz_num
  obtain ⟨rs, hrs_pos, hrs_sub⟩ := Metric.isOpen_iff.mp hU_s_open (Φ v₀).2.2.1 hzs
  obtain ⟨rt, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp hU_t_open (Φ v₀).2.2.2 hzt
  let ε := min rs rt
  have hε_pos : 0 < ε := lt_min hrs_pos hrt_pos
  obtain ⟨δ₃, hδ₃_pos, hren⟩ := exists_isClose_quotientRenormWord_uniform presP presQ 27 35
    zero_lt_one le_rfl le_rfl hε_pos
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  refine ⟨presP, presQ, δ, hδ_pos, presP_isAffine, presQ_isAffine,
    fun Q Q' hQ_aff hQ'_aff hQ hQ' ↦ ?_⟩
  have hQ1 : IsCloseRegularCantor presP Q δ₁ := isCloseRegularCantor_mono' hQ (min_le_left _ _)
  have hQ'1 : IsCloseRegularCantor presQ Q' δ₁ := isCloseRegularCantor_mono' hQ' (min_le_left _ _)
  have hQ2 : IsCloseRegularCantor presP Q δ₂ :=
    isCloseRegularCantor_mono' hQ ((min_le_right _ _).trans (min_le_left _ _))
  have hQ'2 : IsCloseRegularCantor presQ Q' δ₂ :=
    isCloseRegularCantor_mono' hQ' ((min_le_right _ _).trans (min_le_left _ _))
  have hQ3 : IsCloseRegularCantor presP Q δ₃ :=
    isCloseRegularCantor_mono' hQ ((min_le_right _ _).trans (min_le_right _ _))
  have hQ'3 : IsCloseRegularCantor presQ Q' δ₃ :=
    isCloseRegularCantor_mono' hQ' ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hB1, hB'1, hrec_Q⟩ := hrec Q Q' hQ1 hQ'1
  obtain ⟨h_rl, h_lr⟩ := hthick Q Q' hQ2 hQ'2
  obtain ⟨hB3, hB'3, hren_Q⟩ := hren Q Q' hQ3 hQ'3
  have hx_s : (Φ u₀).2.2.1.1 = 1 := by
    simp [Φ, u₀, relativeHomeomorph_mk]
  have hx_t : (Φ u₀).2.2.2 = 0 := by
    simp [Φ, u₀, relativeHomeomorph_mk]
  obtain ⟨hy1, hy2, hys, hyt⟩ := hren_Q u₀ w₀ w'₀ hw₀ hw'₀
    (by simp [Φ, hx_s]) (by simp [Φ, hx_s]) (by simp [Φ, hx_t])
  let vQ := quotientRenormWord (toTypeSigmaExpandingMapOn Q hB3)
    (toTypeSigmaExpandingMapOn Q' hB'3) u₀ w₀ w'₀ hw₀ hw'₀
  have hs_mem : (Φ vQ).2.2.1 ∈ U_s := by
    apply hrs_sub
    rw [Metric.mem_ball]
    change dist (Φ vQ).2.2.1.1 (Φ v₀).2.2.1.1 < rs
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hys (min_le_left _ _)
  have ht_mem : (Φ vQ).2.2.2 ∈ U_t := by
    apply hrt_sub
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hyt (min_le_right _ _)
  have hsym_mem : ((Φ vQ).1, (Φ vQ).2.1) ∈ U_sym := by
    rw [hy1, hy2]; exact hz_sym
  have hvQ_O' : Φ vQ ∈ O' :=
    hprod (Set.mk_mem_prod hsym_mem (hprod_num (Set.mk_mem_prod hs_mem ht_mem)))
  rcases hvQ_O' with ⟨w_in, hw_in, hΦ_eq⟩
  have hvQ_int : vQ ∈ interior L_quot := (Φ.injective hΦ_eq.symm) ▸ hw_in
  have hst_Q : HasStableIntersection Q Q' :=
    hasStableIntersection_of_isRecurrentCompact_on Q Q' hB1 hB'1 hQ_aff hQ'_aff
      presP.everyLetterOccurs_presentationTransitions
      presQ.everyLetterOccurs_presentationTransitions hrec_Q θ₀ θ'₀ w₀ w'₀ rfl rfl hvQ_int
  exact ⟨h_rl, h_lr, hst_Q⟩

/-! ### 3. Proposition 3 (`H.tex`, lines 731–733) and Open Problem 1 (`H.tex`, lines 736–740) -/

private lemma div_pow_mem_middleAlphaCantor {p : ℝ} (hp : 2 < p) :
    ∀ (m : ℕ) {x : ℝ}, x ∈ middleAlphaCantor p → x / p ^ m ∈ middleAlphaCantor p
  | 0, x, hx => by simpa using hx
  | m + 1, x, hx => by
    have hx' : x / p ∈ middleAlphaCantor p := by
      rw [middleAlphaCantor_eq_union_images hp]
      exact Or.inl ⟨x, hx, rfl⟩
    have hm := div_pow_mem_middleAlphaCantor hp m hx'
    rwa [div_div, ← pow_succ'] at hm

private lemma middleAlpha_lift_image {p : ℝ} (hp : 2 < p) (i : Fin 2) :
    (fun x ↦ if i.1 = 0 then p * x else p * x + (1 - p)) ''
      (middleAlphaCantor p ∩ (middleAlphaPresentation p hp).markovInterval i) =
      middleAlphaCantor p := by
  have hp0 : 0 < p := by linarith
  have hlt : 1 / p < 1 - 1 / p := by linarith [one_div_lt_one_div_of_lt zero_lt_two hp]
  ext y; simp only [Set.mem_image, Set.mem_inter_iff]
  obtain ⟨v, hv⟩ := i
  interval_cases v
  · have hi0 : (⟨0, hv⟩ : Fin 2) = 0 := rfl
    simp only [hi0, Fin.val_zero, ↓reduceIte, RegularCantorPresentation.markovInterval_apply,
      middleAlphaPresentation_leftEnd, middleAlphaPresentation_rightEnd, Set.mem_Icc]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, ⟨hx, _, hxR⟩, rfl⟩
      rw [middleAlphaCantor_eq_union_images hp] at hx
      rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · rwa [mul_div_cancel₀ _ hp0.ne']
      · exfalso
        have hz0 := (middleAlphaCantor_subset_Icc hp hz).1
        have hz_nn : 0 ≤ z / p := div_nonneg hz0 hp0.le
        linarith
    · have hy01 := middleAlphaCantor_subset_Icc hp hy
      refine ⟨y / p, ⟨?_, div_nonneg hy01.1 hp0.le, div_le_div_of_nonneg_right hy01.2 hp0.le⟩,
        mul_div_cancel₀ _ hp0.ne'⟩
      rw [middleAlphaCantor_eq_union_images hp]
      exact Or.inl ⟨y, hy, rfl⟩
  · have hi1 : (⟨1, hv⟩ : Fin 2) = 1 := rfl
    simp only [hi1, Fin.val_one, one_ne_zero, ↓reduceIte,
      RegularCantorPresentation.markovInterval_apply, middleAlphaPresentation_leftEnd,
      middleAlphaPresentation_rightEnd, Set.mem_Icc]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, ⟨hx, hxL, _⟩, rfl⟩
      rw [middleAlphaCantor_eq_union_images hp] at hx
      rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exfalso
        have hz1 := (middleAlphaCantor_subset_Icc hp hz).2
        have hz_le : z / p ≤ 1 / p := div_le_div_of_nonneg_right hz1 hp0.le
        linarith
      · convert hz using 1; field_simp [hp0.ne']; ring
    · have hy01 := middleAlphaCantor_subset_Icc hp hy
      refine ⟨y / p + (1 - 1 / p), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [middleAlphaCantor_eq_union_images hp]
        exact Or.inr ⟨y, hy, rfl⟩
      · linarith [div_nonneg hy01.1 hp0.le]
      · linarith [div_le_div_of_nonneg_right hy01.2 hp0.le]
      · field_simp [hp0.ne']; ring

private lemma affineLimitCantor_lift_eq
    {p : ℝ} (hp : 2 < p)
    (θ : LeftShiftSpace (presentationTransitions (middleAlphaPresentation p hp)))
    (A : ℝ ≃ᵃ[ℝ] ℝ)
    (hA : ∀ x, A x = if (thetaZero θ).1 = 0 then p * x else p * x + (1 - p)) :
    affineLimitCantor (middleAlphaPresentation p hp).toTypeSigmaExpandingMap (θ, A) =
      middleAlphaCantor p := by
  let P := middleAlphaPresentation p hp
  have hP_aff : P.IsAffine := isAffine_middleAlphaPresentation hp
  rw [affineLimitCantor_def]
  have hlim : P.toTypeSigmaExpandingMap.limitGeom θ ''
      {x : ℝ | (x, thetaZero θ) ∈ P.toTypeSigmaExpandingMap.cantorSet} =
      {x : ℝ | (x, thetaZero θ) ∈ P.toTypeSigmaExpandingMap.cantorSet} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, fun hy ↦ ⟨y, hy, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have hx_base : x ∈ P.toTypeSigmaExpandingMap.baseInterval (thetaZero θ) := by
        rw [RegularCantorPresentation.toTypeSigmaExpandingMap_baseInterval]
        exact (P.mem_toTypeSigmaExpandingMap_cantorSet_iff.mp hx).2
      rw [P.toTypeSigmaExpandingMap.limitGeom_eq_id_of_isAffine
        (P.isAffine_toTypeSigmaExpandingMap hP_aff) θ hx_base]
      exact hx
    · have hy_base : y ∈ P.toTypeSigmaExpandingMap.baseInterval (thetaZero θ) := by
        rw [RegularCantorPresentation.toTypeSigmaExpandingMap_baseInterval]
        exact (P.mem_toTypeSigmaExpandingMap_cantorSet_iff.mp hy).2
      exact P.toTypeSigmaExpandingMap.limitGeom_eq_id_of_isAffine
        (P.isAffine_toTypeSigmaExpandingMap hP_aff) θ hy_base
  rw [hlim]
  have hslice : {x : ℝ | (x, thetaZero θ) ∈ P.toTypeSigmaExpandingMap.cantorSet} =
      middleAlphaCantor p ∩ P.markovInterval (thetaZero θ) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
      P.mem_toTypeSigmaExpandingMap_cantorSet_iff]
    rw [cantorSet_middleAlphaPresentation hp]
  rw [hslice]
  have hA_eq : (A : ℝ → ℝ) = fun x ↦ if (thetaZero θ).1 = 0 then p * x else p * x + (1 - p) :=
    funext hA
  rw [hA_eq]
  exact middleAlpha_lift_image hp (thetaZero θ)

private lemma hasIntersectingLimitGeoms_lift_iff
    (θ : LeftShiftSpace (presentationTransitions presP))
    (θ' : LeftShiftSpace (presentationTransitions presQ))
    (s : {s : ℝ // s ≠ 0}) (t : ℝ) :
    hasIntersectingLimitGeoms presP.toTypeSigmaExpandingMap presQ.toTypeSigmaExpandingMap
      (liftHomeomorph (θ, θ', s, t)) ↔
      t ∈ middleAlphaCantor pParam - (fun y ↦ s.1 * y) '' middleAlphaCantor qParam := by
  rw [liftHomeomorph_apply, hasIntersectingLimitGeoms_mk]
  have hL_im : affineLimitCantor presP.toTypeSigmaExpandingMap (θ, leftLift (thetaZero θ)) =
      middleAlphaCantor pParam :=
    affineLimitCantor_lift_eq two_lt_pParam θ (leftLift (thetaZero θ))
      (fun x ↦ leftLift_apply (thetaZero θ) x)
  have hR_base : affineLimitCantor presQ.toTypeSigmaExpandingMap (θ', rightLift (thetaZero θ')) =
      middleAlphaCantor qParam :=
    affineLimitCantor_lift_eq two_lt_qParam θ' (rightLift (thetaZero θ'))
      (fun x ↦ rightLift_apply (thetaZero θ') x)
  have hR_im : affineLimitCantor presQ.toTypeSigmaExpandingMap
      (θ', mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ')) =
      (fun y ↦ s.1 * y + t) '' middleAlphaCantor qParam := by
    rw [affineLimitCantor_def]
    change (⇑(mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ'))) ''
      (presQ.toTypeSigmaExpandingMap.limitGeom θ' ''
        {x : ℝ | (x, thetaZero θ') ∈ presQ.toTypeSigmaExpandingMap.cantorSet}) =
      (fun y ↦ s.1 * y + t) '' middleAlphaCantor qParam
    have hmul : (⇑(mkAffineEquiv s.1 s.2 t * rightLift (thetaZero θ'))) =
        (fun y ↦ s.1 * y + t) ∘ ⇑(rightLift (thetaZero θ')) := by
      ext x; simp [AffineEquiv.coe_mul, mkAffineEquiv_apply]
    rw [hmul, Set.image_comp]
    congr 1
  rw [hL_im, hR_im, Set.mem_sub]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx, s.1 * y, ⟨y, hy, rfl⟩, by dsimp at hxy; linarith⟩
  · rintro ⟨x, hx, z, ⟨y, hy, rfl⟩, hxy⟩
    exact ⟨x, hx, y, hy, by dsimp; linarith⟩

private lemma proposition3_pos {lam : ℝ} (hlam : 0 < lam) :
    ∃ a b : ℝ, a < b ∧
      Set.Ioo a b ⊆ middleAlphaCantor pParam - (fun y ↦ lam * y) '' middleAlphaCantor qParam := by
  let aw : ℝ := gammaParam⁻¹ * s2Param
  let bw : ℝ := gammaParam * s1Param
  have haw_pos : 0 < aw := mul_pos (inv_pos.mpr gammaParam_pos) s2Param_pos
  have hbw_pos : 0 < bw := mul_pos gammaParam_pos s1Param_pos
  have h_wing : gammaParam < bw / aw := gammaParam_lt_wing_ratio
  let r_val : ℝ := Real.log (aw / lam) / Real.log gammaParam
  let k : ℤ := ⌊r_val⌋ + 1
  have hlg_pos : 0 < Real.log gammaParam := Real.log_pos one_lt_gammaParam
  have hk_gt : r_val < (k : ℝ) := by
    dsimp [k]; push_cast; exact Int.lt_floor_add_one r_val
  have hk_le : (k : ℝ) ≤ r_val + 1 := by
    dsimp [k]; push_cast
    linarith [Int.floor_le r_val]
  have hpow_gt : aw / lam < gammaParam ^ k := by
    rw [← Real.rpow_intCast gammaParam k, Real.rpow_def_of_pos gammaParam_pos,
      ← Real.exp_log (div_pos haw_pos hlam), Real.exp_lt_exp]
    exact (div_lt_iff₀ hlg_pos).mp hk_gt |>.trans_eq (mul_comm _ _)
  have hpow_le : gammaParam ^ k ≤ gammaParam * (aw / lam) := by
    rw [← Real.rpow_intCast gammaParam k, Real.rpow_def_of_pos gammaParam_pos,
      ← Real.exp_log (mul_pos gammaParam_pos (div_pos haw_pos hlam)), Real.exp_le_exp,
      Real.log_mul gammaParam_ne_zero (div_pos haw_pos hlam).ne']
    have hk_le' : (k : ℝ) - 1 ≤ Real.log (aw / lam) / Real.log gammaParam := by
      dsimp [r_val] at hk_le; linarith
    have h1 := (le_div_iff₀ hlg_pos).mp hk_le'
    linarith
  have hpow_lt : gammaParam ^ k < bw / lam := by
    refine hpow_le.trans_lt ?_
    have h1 : gammaParam * aw < bw := by
      have h' : gammaParam < bw / aw := h_wing
      rw [lt_div_iff₀ haw_pos] at h'
      linarith
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hlam).mpr h1
  let s₀ : ℝ := gammaParam ^ k * lam
  have hs₀_lo : aw < s₀ := (div_lt_iff₀ hlam).mp hpow_gt
  have hs₀_hi : s₀ < bw := (lt_div_iff₀ hlam).mp hpow_lt
  have hs₀_pos : 0 < s₀ := haw_pos.trans hs₀_lo
  have h_ex_t₀ : ∃ t₀ : ℝ, (s₀, t₀) ∈ interior recurrentSetL := by
    by_cases hs_mid : s₀ ∈ Set.Icc s1Param s2Param
    · have hlen := (slice_lengths_and_gaps_bounds hs_mid).1
      let t₀ : ℝ := (sliceA1 s₀ + sliceB1 s₀) / 2
      have ht₀ : t₀ ∈ openSliceTarget s₀ := by
        rw [openSliceTarget_def]
        exact Or.inl (Or.inl ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩)
      exact ⟨t₀, (mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget hs_mid ht₀).1⟩
    · have hs_wing : s₀ ∈ Set.Ioo aw s1Param ∪ Set.Ioo s2Param bw := by
        by_contra hnot
        have h1 : ¬ s₀ < s1Param := fun h ↦ hnot (Or.inl ⟨hs₀_lo, h⟩)
        have h2 : ¬ s2Param < s₀ := fun h ↦ hnot (Or.inr ⟨h, hs₀_hi⟩)
        exact hs_mid ⟨not_lt.mp h1, not_lt.mp h2⟩
      have hAB := sliceA1_lt_sliceB3 ⟨hs₀_lo.le, hs₀_hi.le⟩
      let t₀ : ℝ := (sliceA1 s₀ + sliceB3 s₀) / 2
      exact ⟨t₀, mem_interior_recurrentSetL_of_mem_wings hs_wing
        ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩⟩
  obtain ⟨t₀, ht₀⟩ := h_ex_t₀
  have hopen_t : IsOpen {t : ℝ | (s₀, t) ∈ interior recurrentSetL} :=
    isOpen_interior.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen_t t₀ ht₀
  let t_nat : ℕ := 10 * k.natAbs + 1
  have hk_abs : -(k.natAbs : ℤ) ≤ k := by omega
  have hm_nn : 0 ≤ 7 * k + 31 * (t_nat : ℤ) := by dsimp [t_nat]; omega
  have hn_nn : 0 ≤ 9 * k + 40 * (t_nat : ℤ) := by dsimp [t_nat]; omega
  let m : ℕ := (7 * k + 31 * (t_nat : ℤ)).toNat
  let n : ℕ := (9 * k + 40 * (t_nat : ℤ)).toNat
  have hm_cast : (m : ℤ) = 7 * k + 31 * (t_nat : ℤ) := Int.toNat_of_nonneg hm_nn
  have hn_cast : (n : ℤ) = 9 * k + 40 * (t_nat : ℤ) := Int.toNat_of_nonneg hn_nn
  have h_exp : 40 * (m : ℤ) - 31 * (n : ℤ) = k := by omega
  have h_ratio : pParam ^ m / qParam ^ n = gammaParam ^ k := by
    calc pParam ^ m / qParam ^ n
        = (gammaParam ^ (40 : ℕ)) ^ (m : ℤ) / (gammaParam ^ (31 : ℕ)) ^ (n : ℤ) := by
          rw [pParam_def, qParam_def, zpow_natCast, zpow_natCast]
      _ = gammaParam ^ (40 * (m : ℤ)) / gammaParam ^ (31 * (n : ℤ)) := by
          rw [← zpow_natCast gammaParam 40, ← zpow_mul, ← zpow_natCast gammaParam 31, ← zpow_mul]
          norm_num
      _ = gammaParam ^ (40 * (m : ℤ) - 31 * (n : ℤ)) :=
          (zpow_sub₀ gammaParam_ne_zero _ _).symm
      _ = gammaParam ^ k := by rw [h_exp]
  have hpm_pos : 0 < pParam ^ m := pow_pos pParam_pos m
  have hqn_pos : 0 < qParam ^ n := pow_pos qParam_pos n
  refine ⟨(t₀ - ε) / pParam ^ m, (t₀ + ε) / pParam ^ m,
    div_lt_div_of_pos_right (by linarith) hpm_pos, fun u hu ↦ ?_⟩
  let t : ℝ := u * pParam ^ m
  have ht_mem : t ∈ {t : ℝ | (s₀, t) ∈ interior recurrentSetL} := by
    apply hε_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 := (div_lt_iff₀ hpm_pos).mp hu.1
    have h2 := (lt_div_iff₀ hpm_pos).mp hu.2
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  let θ₀ := constZeroShift (presentationTransitions presP) mem_transitions_presP_00
  let θ'₀ := constZeroShift (presentationTransitions presQ) mem_transitions_presQ_00
  let s₀_sub : {s : ℝ // s ≠ 0} := ⟨s₀, hs₀_pos.ne'⟩
  have hL_mem : liftHomeomorph (θ₀, θ'₀, s₀_sub, t) ∈ L_quot :=
    mem_L_quot_of_mem_recurrentSetL θ₀ θ'₀ (interior_subset ht_mem)
  have hinter : hasIntersectingLimitGeoms presP.toTypeSigmaExpandingMap
      presQ.toTypeSigmaExpandingMap (liftHomeomorph (θ₀, θ'₀, s₀_sub, t)) :=
    hasIntersectingLimitGeoms_of_isRecurrentCompact presP.toTypeSigmaExpandingMap
      presQ.toTypeSigmaExpandingMap presP.everyLetterOccurs_presentationTransitions
      presQ.everyLetterOccurs_presentationTransitions isRecurrentCompact_L_quot hL_mem
  rw [hasIntersectingLimitGeoms_lift_iff] at hinter
  rw [Set.mem_sub] at hinter ⊢
  obtain ⟨x, hx, z, ⟨y, hy, rfl⟩, hxy⟩ := hinter
  have hx' : x / pParam ^ m ∈ middleAlphaCantor pParam :=
    div_pow_mem_middleAlphaCantor two_lt_pParam m hx
  have hy' : y / qParam ^ n ∈ middleAlphaCantor qParam :=
    div_pow_mem_middleAlphaCantor two_lt_qParam n hy
  refine ⟨x / pParam ^ m, hx', lam * (y / qParam ^ n), ⟨y / qParam ^ n, hy', rfl⟩, ?_⟩
  have hs₀_eq : s₀ = pParam ^ m / qParam ^ n * lam := by dsimp [s₀]; rw [h_ratio]
  have hsub_eq : x / pParam ^ m - lam * (y / qParam ^ n) = (x - s₀ * y) / pParam ^ m := by
    rw [hs₀_eq]
    field_simp [hpm_pos.ne', hqn_pos.ne']
  change x / pParam ^ m - lam * (y / qParam ^ n) = u
  have hxy' : x - s₀ * y = t := hxy
  rw [hsub_eq, hxy']
  dsimp [t]
  exact mul_div_cancel_right₀ u hpm_pos.ne'

/-- **Proposition 3** (`H.tex`, lines 731–733): for every nonzero real $\lambda \in \mathbb{R}^*$,
the arithmetic difference $C_\alpha - \lambda C_\beta$ contains a nonempty open interval. -/
theorem proposition3_difference_contains_interval (lam : ℝ) (hlam : lam ≠ 0) :
    ∃ a b : ℝ, a < b ∧
      Set.Ioo a b ⊆ middleAlphaCantor pParam - (fun y ↦ lam * y) '' middleAlphaCantor qParam := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · obtain ⟨a, b, hab, hsub⟩ := proposition3_pos (neg_pos.mpr hneg)
    refine ⟨a - lam, b - lam, by linarith, fun t ht ↦ ?_⟩
    have ht' : t + lam ∈ Set.Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub' := hsub ht'
    rw [Set.mem_sub] at hsub' ⊢
    obtain ⟨x, hx, z, ⟨y, hy, rfl⟩, hxy⟩ := hsub'
    have hy' : 1 - y ∈ middleAlphaCantor qParam :=
      (one_sub_mem_middleAlphaCantor_iff two_lt_qParam).mpr hy
    refine ⟨x, hx, lam * (1 - y), ⟨1 - y, hy', rfl⟩, ?_⟩
    have hxy' : x - -lam * y = t + lam := hxy
    change x - lam * (1 - y) = t
    linarith
  · exact absurd rfl hlam
  · exact proposition3_pos hpos

/-- The parameter region $\Omega = \{(p, q) \mid p, q > 2,\; HD(C_\alpha) + HD(C_\beta) > 1,\;
\tau(C_\alpha) \cdot \tau(C_\beta) < 1\}$ from Open Problem 1 (`H.tex`, lines 736–740). -/
noncomputable def omegaRegion : Set (ℝ × ℝ) :=
  {pq | 2 < pq.1 ∧ 2 < pq.2 ∧
    1 < dimH (middleAlphaCantor pq.1) + dimH (middleAlphaCantor pq.2) ∧
    newhouseThickness (middleAlphaCantor pq.1) * newhouseThickness (middleAlphaCantor pq.2) < 1}

theorem omegaRegion_def :
    omegaRegion = {pq | 2 < pq.1 ∧ 2 < pq.2 ∧
      1 < dimH (middleAlphaCantor pq.1) + dimH (middleAlphaCantor pq.2) ∧
      newhouseThickness (middleAlphaCantor pq.1) *
        newhouseThickness (middleAlphaCantor pq.2) < 1} := rfl

/-- The pair `(pParam, qParam)` lies in `omegaRegion` (`H.tex`, lines 736–740). -/
theorem mem_omegaRegion_pParam_qParam : (pParam, qParam) ∈ omegaRegion := by
  refine ⟨two_lt_pParam, two_lt_qParam, ?_, ?_⟩
  · rw [one_lt_dimH_middleAlphaCantor_add_iff two_lt_pParam two_lt_qParam]
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlp_pos : 0 < Real.log pParam := Real.log_pos (by linarith [two_lt_pParam])
    have hlq_pos : 0 < Real.log qParam := Real.log_pos (by linarith [two_lt_qParam])
    have hlp_lt : Real.log pParam < 2 * Real.log 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [← h4]; exact Real.log_lt_log pParam_pos pParam_lt_four
    have hlq_lt : Real.log qParam < 2 * Real.log 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [← h4]; exact Real.log_lt_log qParam_pos qParam_lt_four
    have h1 : (1 : ℝ) / 2 < Real.log 2 / Real.log pParam := by
      rw [div_lt_div_iff₀ two_pos hlp_pos]; linarith
    have h2 : (1 : ℝ) / 2 < Real.log 2 / Real.log qParam := by
      rw [div_lt_div_iff₀ two_pos hlq_pos]; linarith
    linarith
  · rw [newhouseThickness_middleAlphaCantor_mul_lt_one_iff two_lt_pParam two_lt_qParam]
    exact thickness_denom_bounds.1

/-- **Open Problem 1** (`H.tex`, lines 736–740): does there exist an open and dense subset of
$\Omega$ whose pairs `(C_α, C_β)` have stable intersection? -/
def OpenProblem1Statement : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ omegaRegion ⊆ closure (U ∩ omegaRegion) ∧
    ∀ pq : {xy : ℝ × ℝ // 2 < xy.1 ∧ 2 < xy.2}, pq.1 ∈ U ∩ omegaRegion →
      HasStableIntersection (middleAlphaPresentation pq.1.1 pq.2.1)
        (middleAlphaPresentation pq.1.2 pq.2.2)

end Papers.arxiv_1306_5879
