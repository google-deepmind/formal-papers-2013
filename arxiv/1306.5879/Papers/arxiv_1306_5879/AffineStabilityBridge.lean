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

public import Papers.arxiv_1306_5879.StabilityBridge

import Mathlib.Tactic

/-!
# Cantor-Set Intersection Bridge for Affine Presentations

This module completes the Moreira–Yoccoz Proposition 1 bridge (`H.tex`, lines 262–265) for affine
regular Cantor presentations under arbitrary $C^{1+\varepsilon}$ (possibly nonlinear) perturbations,
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.hasStableAffineIntersection_of_isRecurrentCompact_of_isAffine`:
  if `P` and `P'` are affine, `L` is recurrent compact, and `((θ₀, 1), (θ'₀, A₀))` renormalizes
  into `interior L`, then for all sufficiently close `(Q, Q')`, there exist `x ∈ Q.cantorSet` and
  `y ∈ Q'.cantorSet` with `x = A₀ y`.
* `Papers.arxiv_1306_5879.hasStableIntersection_of_isRecurrentCompact_of_isAffine`:
  specialization at `A₀ = 1` yielding `HasStableIntersection P P'`.

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 262–265, Proposition 1): extraction of persistent Cantor-set
  intersections from a recurrent compact set of relative configurations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

section AffineBridgeHelpers

private noncomputable def baseAbsBound {r : ℕ} (P : RegularCantorPresentation r) : ℝ :=
  if h : (Finset.univ : Finset (Fin r)).Nonempty then
    Finset.univ.sup' h (fun i ↦ max |P.leftEnd i| |P.rightEnd i|) + 1
  else 1

private lemma baseAbsBound_pos {r : ℕ} (P : RegularCantorPresentation r) :
    0 < baseAbsBound P := by
  unfold baseAbsBound
  split_ifs with h
  · have ⟨i, hi⟩ := h
    have hm : 0 ≤ Finset.univ.sup' h (fun j ↦ max |P.leftEnd j| |P.rightEnd j|) :=
      le_trans (le_trans (abs_nonneg _) (le_max_left _ _))
        (Finset.le_sup' (fun j ↦ max |P.leftEnd j| |P.rightEnd j|) hi)
    linarith
  · exact zero_lt_one

private lemma one_le_baseAbsBound {r : ℕ} (P : RegularCantorPresentation r) :
    1 ≤ baseAbsBound P := by
  unfold baseAbsBound
  split_ifs with h
  · have ⟨i, hi⟩ := h
    have hm : 0 ≤ Finset.univ.sup' h (fun j ↦ max |P.leftEnd j| |P.rightEnd j|) :=
      le_trans (le_trans (abs_nonneg _) (le_max_left _ _))
        (Finset.le_sup' (fun j ↦ max |P.leftEnd j| |P.rightEnd j|) hi)
    linarith
  · exact le_rfl

private lemma abs_endpoints_le_baseAbsBound {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    |P.leftEnd i| ≤ baseAbsBound P ∧ |P.rightEnd i| ≤ baseAbsBound P := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i, Finset.mem_univ i⟩
  have hsup := Finset.le_sup' (fun j : Fin r ↦ max |P.leftEnd j| |P.rightEnd j|)
    (Finset.mem_univ i)
  unfold baseAbsBound
  simp only [hne, ↓reduceDIte]
  exact ⟨(le_max_left _ _).trans (hsup.trans (by linarith)),
    (le_max_right _ _).trans (hsup.trans (by linarith))⟩

private lemma wordInterval_subset_init_aux {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) {n : ℕ}
    (u : AdmissibleWord B (n + 1)) :
    g.wordInterval u ⊆ g.wordInterval u.init := by
  rw [TypeSigmaExpandingMap.wordInterval_def, TypeSigmaExpandingMap.wordInterval_def,
    g.wordInvBranch_init_comp u, Set.image_comp]
  apply Set.image_mono
  have hsub := (g.mapsTo_invBranch ⟨(u (Fin.last n).castSucc, u (Fin.last n).succ),
    u.step_mem (Fin.last n)⟩).image_subset
  exact hsub.trans (by
    change g.subInterval ⟨(u (Fin.last n).castSucc, u (Fin.last n).succ), _⟩ ⊆
      g.baseInterval u.init.last
    exact g.sub_subset_base _)

private lemma invBranch_cantorSet_mem' {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) (e : B) {x : ℝ}
    (hx : (x, e.1.2) ∈ g.cantorSet) : (g.invBranch e x, e.1.1) ∈ g.cantorSet := by
  intro n
  rcases (g.mem_cantorSet_iff _).mp hx n with ⟨wn, hwn, hxwn⟩
  let u : AdmissibleWord B (n + 1) :=
    { toFun := Fin.cases e.1.1 wn
      step_mem := fun j ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · have heq : wn 0 = e.1.2 := hwn
          change (e.1.1, wn 0) ∈ B
          rw [heq]; exact e.2
        · exact wn.step_mem i }
  have hutail : u.tail = wn := by ext i; rfl
  have huhead : u.head = e.1.1 := rfl
  have hu1 : u 1 = wn 0 := by
    have h1 : (1 : Fin (n + 2)) = Fin.succ 0 := Fin.ext (by simp)
    change Fin.cases e.1.1 wn 1 = wn 0
    rw [h1, Fin.cases_succ]
  have he01 : (⟨(u 0, u 1), u.step_mem 0⟩ : B) = e := by
    have heq : wn 0 = e.1.2 := hwn
    ext <;> [rfl; exact hu1.trans heq]
  have hu_mem : g.invBranch e x ∈ g.wordInterval u := by
    rw [g.wordInterval_succ_eq_image u, hutail, he01]
    exact Set.mem_image_of_mem _ hxwn
  exact ⟨u.init, by simpa using huhead, wordInterval_subset_init_aux g u hu_mem⟩

private lemma wordInvBranch_cantorSet_mem' {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) :
    ∀ {m : ℕ} (w : AdmissibleWord B m) {x : ℝ},
      (x, w.last) ∈ g.cantorSet → (g.wordInvBranch w x, w.head) ∈ g.cantorSet
  | 0, w, x, hx => by
      have h0 : w.head = w.last := rfl
      simpa [h0] using hx
  | _ + 1, w, x, hx => by
      have htail := wordInvBranch_cantorSet_mem' g w.tail (by simpa using hx)
      rw [g.wordInvBranch_succ_apply]
      exact invBranch_cantorSet_mem' g ⟨(w 0, w 1), w.step_mem 0⟩ (by simpa using htail)

private lemma approxWordGeom_mem_baseInterval {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B n) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    g.approxWordGeom w x ∈ g.baseInterval w.last := by
  rw [g.baseInterval_def] at hx ⊢
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr hle
  have hR : g.baseRight w.last ∈ g.baseInterval w.last := right_mem_Icc.mpr hle
  have hlen_pos : 0 < g.baseLength w.last := g.baseLength_pos w.last
  rw [TypeSigmaExpandingMap.approxWordGeom_def, TypeSigmaExpandingMap.rescalingAffine_apply,
    TypeSigmaExpandingMap.rescalingSlope_def]
  set fL := g.wordInvBranch w (g.baseLeft w.last)
  set fR := g.wordInvBranch w (g.baseRight w.last)
  set fx := g.wordInvBranch w x
  have hfrac : 0 ≤ (fx - fL) / (fR - fL) ∧ (fx - fL) / (fR - fL) ≤ 1 := by
    rcases g.strictMonoOn_or_strictAntiOn_wordInvBranch w with hm | ha
    · have h1 := hm.monotoneOn hL (g.baseInterval_def w.last ▸ hx) hx.1
      have h2 := hm.monotoneOn (g.baseInterval_def w.last ▸ hx) hR hx.2
      have hden : 0 < fR - fL := sub_pos.mpr (hm hL hR (g.lt_base w.last))
      exact ⟨div_nonneg (sub_nonneg.mpr h1) hden.le, (div_le_one hden).mpr (by linarith)⟩
    · have h1 := ha.antitoneOn hL (g.baseInterval_def w.last ▸ hx) hx.1
      have h2 := ha.antitoneOn (g.baseInterval_def w.last ▸ hx) hR hx.2
      have hden : fR - fL < 0 := sub_neg.mpr (ha hL hR (g.lt_base w.last))
      have hpos : 0 < fL - fR := by linarith
      rw [show (fx - fL) / (fR - fL) = (fL - fx) / (fL - fR) by
        field_simp [hden.ne, hpos.ne']; ring]
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  have heq : g.baseLength w.last / (fR - fL) * (fx - fL) + g.baseLeft w.last =
      g.baseLeft w.last + g.baseLength w.last * ((fx - fL) / (fR - fL)) := by ring
  rw [heq]
  have hb1 : 0 ≤ g.baseLength w.last * ((fx - fL) / (fR - fL)) :=
    mul_nonneg hlen_pos.le hfrac.1
  have hb2 : g.baseLength w.last * ((fx - fL) / (fR - fL)) ≤ g.baseLength w.last :=
    mul_le_of_le_one_right hlen_pos.le hfrac.2
  rw [TypeSigmaExpandingMap.baseLength_def] at hb1 hb2 ⊢
  exact ⟨by linarith, by linarith⟩

private lemma affineEquiv_slope_offset_diff_le {A₁ A₂ : ℝ ≃ᵃ[ℝ] ℝ} {a b d_min L_max η : ℝ}
    (hd : 0 < d_min) (hd_le : d_min ≤ b - a) (hL_le : |a| ≤ L_max) (hη : 0 ≤ η)
    (ha : |A₁ a - A₂ a| ≤ η) (hb : |A₁ b - A₂ b| ≤ η) :
    |affineSlope A₁ - affineSlope A₂| ≤ 2 * η / d_min ∧
    |affineOffset A₁ - affineOffset A₂| ≤ (1 + 2 * L_max / d_min) * η := by
  have hba_pos : 0 < b - a := hd.trans_le hd_le
  have h_eq : affineSlope A₁ - affineSlope A₂ =
      ((A₁ b - A₂ b) - (A₁ a - A₂ a)) / (b - a) := by
    have h1 := affineEquiv_apply_eq A₁ b
    have h2 := affineEquiv_apply_eq A₁ a
    have h3 := affineEquiv_apply_eq A₂ b
    have h4 := affineEquiv_apply_eq A₂ a
    field_simp [hba_pos.ne']
    linarith
  have hsl : |affineSlope A₁ - affineSlope A₂| ≤ 2 * η / d_min := by
    rw [h_eq, abs_div, abs_of_pos hba_pos]
    have hnum : |(A₁ b - A₂ b) - (A₁ a - A₂ a)| ≤ 2 * η :=
      (abs_sub _ _).trans (by linarith)
    exact (div_le_div_of_nonneg_right hnum hba_pos.le).trans
      (div_le_div_of_nonneg_left (by linarith) hd hd_le)
  have hoff : |affineOffset A₁ - affineOffset A₂| ≤ (1 + 2 * L_max / d_min) * η := by
    have h_off_eq : affineOffset A₁ - affineOffset A₂ =
        (A₁ a - A₂ a) - (affineSlope A₁ - affineSlope A₂) * a := by
      have h1 := affineEquiv_apply_eq A₁ a
      have h2 := affineEquiv_apply_eq A₂ a
      linarith
    rw [h_off_eq]
    have htri := abs_sub (A₁ a - A₂ a) ((affineSlope A₁ - affineSlope A₂) * a)
    rw [abs_mul] at htri
    have hmul : |affineSlope A₁ - affineSlope A₂| * |a| ≤ (2 * η / d_min) * L_max :=
      mul_le_mul hsl hL_le (abs_nonneg _) (div_nonneg (by linarith) hd.le)
    calc
      |A₁ a - A₂ a - (affineSlope A₁ - affineSlope A₂) * a|
        ≤ η + (2 * η / d_min) * L_max := by linarith
      _ = (1 + 2 * L_max / d_min) * η := by ring
  exact ⟨hsl, hoff⟩

private lemma exists_rescaling_concat_step_close {r : ℕ} (P : RegularCantorPresentation r)
    (hP_aff : P.IsAffine) (hB_occ : EveryLetterOccurs (presentationTransitions P))
    (U : UniformPerturbBounds) (δ₀ : ℝ) (hδ₀_pos : 0 < δ₀)
    (hClose : ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ₀ →
      ∃ hB : presentationTransitions Q = presentationTransitions P,
        U.SatisfiedBy (toTypeSigmaExpandingMapOn Q hB))
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) :
    ∃ δ > 0, ∀ (Q : RegularCantorPresentation r), IsCloseRegularCantor P Q δ →
      ∃ hB : presentationTransitions Q = presentationTransitions P,
        ∀ {m n : ℕ} (W : AdmissibleWord (presentationTransitions P) m)
          (w : AdmissibleWord (presentationTransitions P) n)
          (hc : W.last = w.head) (θ : LeftShiftSpace (presentationTransitions P))
          (hw : w.head = thetaZero θ),
          let gQ := toTypeSigmaExpandingMapOn Q hB
          let C := gQ.rescalingAffineEquiv W * (gQ.rescalingAffineEquiv (W.concat w hc))⁻¹
          let D := (P.toTypeSigmaExpandingMap.renormWord (θ, 1) w hw).2
          |affineSlope C - affineSlope D| < ε₁ ∧
          |affineOffset C - affineOffset D| < ε₁ := by
  classical
  let gP := P.toTypeSigmaExpandingMap
  have hgP_aff : gP.IsAffine := P.isAffine_toTypeSigmaExpandingMap hP_aff
  let L_max := baseAbsBound P
  have hL_pos := baseAbsBound_pos P
  let K_aff : ℝ := max (2 / U.minL) (1 + 2 * L_max / U.minL)
  have hK_aff_pos : 0 < K_aff := by
    have := U.minL_pos
    exact lt_max_of_lt_left (div_pos two_pos U.minL_pos)
  let η : ℝ := ε₁ / (2 * K_aff)
  have hη_pos : 0 < η := div_pos hε₁_pos (by positivity)
  have h_tend : Tendsto (fun k : ℕ ↦ U.tailErrConst * U.rhoMax ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one U.rhoMax_pos.le U.rhoMax_lt_one)
  obtain ⟨N_tail, hN_tail⟩ :=
    (h_tend.eventually (gt_mem_nhds (show 0 < η / 6 by positivity))).exists
  obtain ⟨N_lim, δ_lim, hδ_lim_pos, hlim⟩ :=
    exists_isClose_limitGeom_uniform P (show 0 < η / 6 by positivity)
  let M_fin := max N_tail 1
  have h_app_each : ∀ j : Fin M_fin, ∃ δ_j > 0,
      ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ_j →
        ∃ hB : presentationTransitions Q = presentationTransitions P,
          ∀ (u : AdmissibleWord (presentationTransitions P) j.1) {x y : ℝ},
            x ∈ (toTypeSigmaExpandingMapOn Q hB).baseInterval u.last →
            y ∈ gP.baseInterval u.last →
            |x - y| < δ_j →
              |(toTypeSigmaExpandingMapOn Q hB).approxWordGeom u x - gP.approxWordGeom u y| <
                η / 6 := fun j ↦
    exists_isClose_approxWordGeom_uniform P j.1 (show 0 < η / 6 by positivity)
  choose δ_app hδ_app_pos hδ_app_spec using h_app_each
  have hne_fin : (Finset.univ : Finset (Fin M_fin)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ_app_min : ℝ := (Finset.univ : Finset (Fin M_fin)).inf' hne_fin δ_app
  have hδ_app_min_pos : 0 < δ_app_min := by
    dsimp [δ_app_min]; rw [Finset.lt_inf'_iff]; intro j _; exact hδ_app_pos j
  let A_C : ℝ := U.maxL / U.minL + 1
  have hA_C_pos : 0 < A_C := by
    have := U.minL_pos; have := U.one_le_maxL; dsimp [A_C]; positivity
  let η_word : ℝ := min (η / 6) (min (δ_lim / 2) (δ_app_min / 2))
  have hη_word_pos : 0 < η_word := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨δ_res2, hδ_res2_pos, hres2⟩ :=
    exists_isClose_rescalingAffineEquiv_inv_uniform P (show 0 < η_word / (4 * (L_max + 1)) by
      positivity)
  let δ : ℝ := min δ₀ (min δ_lim (min δ_res2 (min δ_app_min
    (min (η_word / (2 * A_C)) (η / (4 * A_C))))))
  have hδ_pos : 0 < δ :=
    lt_min hδ₀_pos (lt_min hδ_lim_pos (lt_min hδ_res2_pos (lt_min hδ_app_min_pos
      (lt_min (by positivity) (by positivity)))))
  refine ⟨δ, hδ_pos, fun Q hQ ↦ ?_⟩
  have hQ0 : IsCloseRegularCantor P Q δ₀ := isCloseRegularCantor_mono' hQ (min_le_left _ _)
  obtain ⟨hB, hQ_U⟩ := hClose Q hQ0
  obtain ⟨hB_lim, hlim_Q⟩ := hlim Q (isCloseRegularCantor_mono' hQ
    ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hB_res, hres_Q⟩ := hres2 Q (isCloseRegularCantor_mono' hQ
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  refine ⟨hB, fun {m n} W w hc θ hw ↦ ?_⟩
  let gQ := toTypeSigmaExpandingMapOn Q hB
  let C := gQ.rescalingAffineEquiv W * (gQ.rescalingAffineEquiv (W.concat w hc))⁻¹
  let D := (gP.renormWord (θ, 1) w hw).2
  have hD_eq : D = (gP.rescalingAffineEquiv w)⁻¹ :=
    renormWord_one_eq_rescalingAffineEquiv_symm_of_isAffine gP hgP_aff θ w hw
  have hC_eval : ∀ x : ℝ, (x = gQ.baseLeft w.last ∨ x = gQ.baseRight w.last) →
      C x = gQ.approxWordGeom W (gQ.wordInvBranch w x) := by
    intro x hx
    have hlast_c : (W.concat w hc).last = w.last := AdmissibleWord.concat_last W w hc
    have h_res_c : (gQ.rescalingAffineEquiv (W.concat w hc))⁻¹ x =
        gQ.wordInvBranch (W.concat w hc) x := by
      rcases hx with rfl | rfl
      · rw [← hlast_c]; exact rescalingAffineEquiv_symm_baseLeft gQ (W.concat w hc)
      · rw [← hlast_c]; exact rescalingAffineEquiv_symm_baseRight gQ (W.concat w hc)
    have h_conc : gQ.wordInvBranch (W.concat w hc) x = gQ.wordInvBranch W (gQ.wordInvBranch w x) :=
      gQ.wordInvBranch_concat W w hc x
    change gQ.rescalingAffineEquiv W ((gQ.rescalingAffineEquiv (W.concat w hc))⁻¹ x) = _
    rw [h_res_c, h_conc, TypeSigmaExpandingMap.rescalingAffineEquiv_apply,
      TypeSigmaExpandingMap.approxWordGeom_def]
  have hslope_C : |affineSlope C| ≤ A_C := by
    have hL_in : gQ.baseLeft w.last ∈ gQ.baseInterval w.last :=
      left_mem_Icc.mpr (gQ.lt_base w.last).le
    have hR_in : gQ.baseRight w.last ∈ gQ.baseInterval w.last :=
      right_mem_Icc.mpr (gQ.lt_base w.last).le
    have hyL : gQ.wordInvBranch w (gQ.baseLeft w.last) ∈ gQ.baseInterval W.last := by
      rw [hc]; exact gQ.mapsTo_wordInvBranch w hL_in
    have hyR : gQ.wordInvBranch w (gQ.baseRight w.last) ∈ gQ.baseInterval W.last := by
      rw [hc]; exact gQ.mapsTo_wordInvBranch w hR_in
    have hmL := approxWordGeom_mem_baseInterval gQ W hyL
    have hmR := approxWordGeom_mem_baseInterval gQ W hyR
    rw [gQ.baseInterval_def] at hmL hmR
    have hCL : C (gQ.baseLeft w.last) ∈ Icc (gQ.baseLeft W.last) (gQ.baseRight W.last) := by
      rw [hC_eval _ (.inl rfl)]; exact hmL
    have hCR : C (gQ.baseRight w.last) ∈ Icc (gQ.baseLeft W.last) (gQ.baseRight W.last) := by
      rw [hC_eval _ (.inr rfl)]; exact hmR
    have hdiff : |C (gQ.baseRight w.last) - C (gQ.baseLeft w.last)| ≤ gQ.baseLength W.last := by
      rw [TypeSigmaExpandingMap.baseLength_def]
      exact abs_le.mpr ⟨by linarith [hCR.1, hCL.2], by linarith [hCR.2, hCL.1]⟩
    have hden_pos : 0 < gQ.baseRight w.last - gQ.baseLeft w.last := gQ.baseLength_pos w.last
    have heq_sl : affineSlope C =
        (C (gQ.baseRight w.last) - C (gQ.baseLeft w.last)) /
          (gQ.baseRight w.last - gQ.baseLeft w.last) := by
      have h1 := affineEquiv_apply_eq C (gQ.baseRight w.last)
      have h2 := affineEquiv_apply_eq C (gQ.baseLeft w.last)
      field_simp [hden_pos.ne']
      linarith
    rw [heq_sl, abs_div, abs_of_pos hden_pos]
    have hden_ge : U.minL ≤ gQ.baseRight w.last - gQ.baseLeft w.last := by
      rw [← TypeSigmaExpandingMap.baseLength_def]; exact (hQ_U.1 w.last).1
    have h1 := div_le_div₀ (by linarith [U.one_le_maxL]) (hdiff.trans (hQ_U.1 W.last).2)
      U.minL_pos hden_ge
    exact h1.trans (by dsimp [A_C]; linarith)
  have hpt : ∀ (x_P x_Q : ℝ),
      ((x_P = gP.baseLeft w.last ∧ x_Q = gQ.baseLeft w.last) ∨
       (x_P = gP.baseRight w.last ∧ x_Q = gQ.baseRight w.last)) →
      |C x_P - D x_P| ≤ η := by
    intro x_P x_Q hpair
    have hx_sub : |x_P - x_Q| < δ := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [P.toTypeSigmaExpandingMap_baseLeft, toTypeSigmaExpandingMapOn_baseLeft, abs_sub_comm]
        exact (hQ.1 w.last).1
      · rw [P.toTypeSigmaExpandingMap_baseRight, toTypeSigmaExpandingMapOn_baseRight, abs_sub_comm]
        exact (hQ.1 w.last).2
    have hxP_bd : |x_P| ≤ L_max := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (abs_endpoints_le_baseAbsBound P w.last).1
      · exact (abs_endpoints_le_baseAbsBound P w.last).2
    have hxQ_mem : x_Q ∈ gQ.baseInterval w.last := by
      rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact left_mem_Icc.mpr (gQ.lt_base _).le
      · exact right_mem_Icc.mpr (gQ.lt_base _).le
    have hxP_mem : x_P ∈ gP.baseInterval w.last := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact left_mem_Icc.mpr (gP.lt_base _).le
      · exact right_mem_Icc.mpr (gP.lt_base _).le
    let y_Q := gQ.wordInvBranch w x_Q
    let y_P := gP.wordInvBranch w x_P
    have hyQ_mem : y_Q ∈ gQ.baseInterval W.last := hc ▸ gQ.mapsTo_wordInvBranch w hxQ_mem
    have hyP_mem : y_P ∈ gP.baseInterval W.last := hc ▸ gP.mapsTo_wordInvBranch w hxP_mem
    have hyQ_eq : y_Q = (gQ.rescalingAffineEquiv w)⁻¹ x_Q := by
      rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (rescalingAffineEquiv_symm_baseLeft gQ w).symm
      · exact (rescalingAffineEquiv_symm_baseRight gQ w).symm
    have hyP_eq : y_P = (gP.rescalingAffineEquiv w)⁻¹ x_P := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (rescalingAffineEquiv_symm_baseLeft gP w).symm
      · exact (rescalingAffineEquiv_symm_baseRight gP w).symm
    have hD_eq_yP : D x_P = y_P := by rw [hD_eq, ← hyP_eq]
    have hCQ_eq : C x_Q = gQ.approxWordGeom W y_Q := by
      rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hC_eval _ (.inl rfl)
      · exact hC_eval _ (.inr rfl)
    have h_sl_BQ : |affineSlope (gQ.rescalingAffineEquiv w)⁻¹| ≤ U.maxL / U.minL := by
      rw [TypeSigmaExpandingMap.affineSlope_rescalingAffineEquiv_symm, abs_inv,
        gQ.abs_rescalingSlope, inv_div]
      have hwl : gQ.wordLength w ≤ U.maxL := by
        have hle := hQ_U.wordLength_le w
        have hpow : U.cMin⁻¹ ^ n ≤ 1 :=
          pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)).le
          (inv_lt_one_of_one_lt₀ U.one_lt_cMin).le
        exact hle.trans (mul_le_of_le_one_left (by linarith [U.one_le_maxL]) hpow)
      exact div_le_div₀ (by linarith [U.one_le_maxL]) hwl U.minL_pos (hQ_U.1 w.last).1
    have h_sl_BQ_le : |affineSlope (gQ.rescalingAffineEquiv w)⁻¹| ≤ A_C :=
      h_sl_BQ.trans (by dsimp [A_C]; linarith)
    obtain ⟨hsl_w, hoff_w⟩ := hres_Q w
    let ε_r := η_word / (4 * (L_max + 1))
    have hε_r_pos : 0 < ε_r := by positivity
    have hy_diff : |y_Q - y_P| < η_word := by
      rw [hyQ_eq, hyP_eq]
      have hsplit : (gQ.rescalingAffineEquiv w)⁻¹ x_Q - (gP.rescalingAffineEquiv w)⁻¹ x_P =
          affineSlope (gQ.rescalingAffineEquiv w)⁻¹ * (x_Q - x_P) +
          ((affineSlope (gQ.rescalingAffineEquiv w)⁻¹ -
              affineSlope (gP.rescalingAffineEquiv w)⁻¹) * x_P +
            (affineOffset (gQ.rescalingAffineEquiv w)⁻¹ -
              affineOffset (gP.rescalingAffineEquiv w)⁻¹)) := by
        rw [affineEquiv_apply_eq, affineEquiv_apply_eq]; ring
      rw [hsplit]
      have ht1 : |affineSlope (gQ.rescalingAffineEquiv w)⁻¹ * (x_Q - x_P)| ≤ A_C * δ := by
        rw [abs_mul, abs_sub_comm x_Q x_P]
        exact mul_le_mul h_sl_BQ_le hx_sub.le (abs_nonneg _) hA_C_pos.le
      have hA_C_bd : A_C * δ ≤ η_word / 2 := by
        have hδ_le : δ ≤ η_word / (2 * A_C) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
        calc A_C * δ ≤ A_C * (η_word / (2 * A_C)) := mul_le_mul_of_nonneg_left hδ_le hA_C_pos.le
          _ = η_word / 2 := by field_simp [hA_C_pos.ne']
      have ht2 : |(affineSlope (gQ.rescalingAffineEquiv w)⁻¹ -
            affineSlope (gP.rescalingAffineEquiv w)⁻¹) * x_P +
          (affineOffset (gQ.rescalingAffineEquiv w)⁻¹ -
            affineOffset (gP.rescalingAffineEquiv w)⁻¹)| < ε_r * (L_max + 1) := by
        calc
          |_ + _| ≤ |affineSlope _ - affineSlope _| * |x_P| +
            |affineOffset _ - affineOffset _| := by
            refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) le_rfl)
          _ < ε_r * |x_P| + ε_r := by
            have hmul : |affineSlope (gQ.rescalingAffineEquiv w)⁻¹ -
                  affineSlope (gP.rescalingAffineEquiv w)⁻¹| * |x_P| ≤ ε_r * |x_P| :=
              mul_le_mul_of_nonneg_right hsl_w.le (abs_nonneg _)
            linarith
          _ = ε_r * (|x_P| + 1) := by ring
          _ ≤ ε_r * (L_max + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_r_pos.le
      have hε_r_bd : ε_r * (L_max + 1) = η_word / 4 := by
        dsimp [ε_r]; field_simp [show L_max + 1 ≠ 0 by linarith]
      have h_add := (abs_add_le _ _).trans (add_le_add ht1 ht2.le)
      linarith
    have h_approx_diff : |gQ.approxWordGeom W y_Q - y_P| ≤ η / 2 := by
      by_cases hm : m < N_tail
      · have hm_lt : m < M_fin := lt_of_lt_of_le hm (le_max_left _ _)
        let j : Fin M_fin := ⟨m, hm_lt⟩
        have hδ_le : δ ≤ δ_app j :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_left _ _).trans (Finset.inf'_le δ_app (Finset.mem_univ j)))))
        obtain ⟨hBj, happ⟩ := hδ_app_spec j Q (isCloseRegularCantor_mono' hQ hδ_le)
        have h_app_le : η_word ≤ δ_app j :=
          (min_le_right _ _).trans ((min_le_right _ _).trans
            (by linarith [Finset.inf'_le δ_app (Finset.mem_univ j), hδ_app_min_pos]))
        have hy_app : |y_Q - y_P| < δ_app j := hy_diff.trans_le h_app_le
        have h_est := happ W hyQ_mem hyP_mem hy_app
        rw [approxWordGeom_eq_id_of_isAffine gP hgP_aff W hyP_mem] at h_est
        exact h_est.le.trans (by linarith)
      · have hm_ge : N_tail ≤ m := not_lt.mp hm
        have h_pow : U.rhoMax ^ m ≤ U.rhoMax ^ N_tail :=
          pow_le_pow_of_le_one U.rhoMax_pos.le U.rhoMax_lt_one.le hm_ge
        have h_tail_bd : U.tailErrConst * U.rhoMax ^ m < η / 6 :=
          (mul_le_mul_of_nonneg_left h_pow U.tailErrConst_pos.le).trans_lt hN_tail
        obtain ⟨ω, hω, n₀, hn₀⟩ := hB_occ W.head
        let θ_base : LeftShiftSpace (presentationTransitions P) :=
          ⟨fun z ↦ ω (n₀ + z.1), fun i _ ↦ by
            simpa only [add_assoc] using hω (n₀ + i)⟩
        have h_base0 : W.head = thetaZero θ_base := by
          change W.head = ω (n₀ + (0 : ℤ))
          simpa using hn₀.symm
        let θ_W := appendWord θ_base W h_base0
        have hthW0 : thetaZero θ_W = W.last := thetaZero_appendWord θ_base W h_base0
        have h_suf : thetaSuffix θ_W m = W := thetaSuffix_appendWord θ_base W h_base0
        have h_tail_eq : gQ.approxLimitGeom θ_W m y_Q = gQ.approxWordGeom W y_Q := by
          rw [TypeSigmaExpandingMap.approxLimitGeom_def, h_suf]
        have h_approx_lim :=
          U.abs_approxLimitGeom_sub_limitGeom_le hQ_U θ_W m (hthW0.symm ▸ hyQ_mem)
        have h_lim_le : η_word ≤ δ_lim :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [hδ_lim_pos]))
        have hy_lim : |y_Q - y_P| < δ_lim := hy_diff.trans_le h_lim_le
        have h_lim_diff := hlim_Q θ_W θ_W rfl (hthW0.symm ▸ hyQ_mem)
          (hthW0.symm ▸ hyP_mem) hy_lim
        rw [gP.limitGeom_eq_id_of_isAffine hgP_aff θ_W (hthW0.symm ▸ hyP_mem)] at h_lim_diff
        rw [h_tail_eq] at h_approx_lim
        have htri := (abs_sub_le (gQ.approxWordGeom W y_Q) (gQ.limitGeom θ_W y_Q) y_P).trans
          (add_le_add h_approx_lim h_lim_diff.le)
        linarith
    have hCx_sub : |C x_P - C x_Q| ≤ η / 4 := by
      have heq : C x_P - C x_Q = affineSlope C * (x_P - x_Q) := by
        rw [affineEquiv_apply_eq, affineEquiv_apply_eq]; ring
      rw [heq, abs_mul]
      have hδ_le : δ ≤ η / (4 * A_C) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      calc |affineSlope C| * |x_P - x_Q| ≤ A_C * δ :=
            mul_le_mul hslope_C hx_sub.le (abs_nonneg _) hA_C_pos.le
        _ ≤ A_C * (η / (4 * A_C)) := mul_le_mul_of_nonneg_left hδ_le hA_C_pos.le
        _ = η / 4 := by field_simp [hA_C_pos.ne']
    rw [← hCQ_eq] at h_approx_diff
    rw [hD_eq_yP]
    have htri := (abs_add_le (C x_P - C x_Q) (C x_Q - y_P)).trans (add_le_add hCx_sub h_approx_diff)
    rw [show (C x_P - C x_Q) + (C x_Q - y_P) = C x_P - y_P by ring] at htri
    linarith
  have hL_pt := hpt (gP.baseLeft w.last) (gQ.baseLeft w.last) (.inl ⟨rfl, rfl⟩)
  have hR_pt := hpt (gP.baseRight w.last) (gQ.baseRight w.last) (.inr ⟨rfl, rfl⟩)
  have hP_U : U.SatisfiedBy gP := (hClose P (IsCloseRegularCantor.refl P hδ₀_pos)).2
  have hd_le : U.minL ≤ gP.baseRight w.last - gP.baseLeft w.last := by
    rw [← TypeSigmaExpandingMap.baseLength_def]; exact (hP_U.1 w.last).1
  have hL_bd : |gP.baseLeft w.last| ≤ L_max := by
    dsimp [L_max]; rw [P.toTypeSigmaExpandingMap_baseLeft]
    exact (abs_endpoints_le_baseAbsBound P w.last).1
  obtain ⟨hsl, hoff⟩ :=
    affineEquiv_slope_offset_diff_le U.minL_pos hd_le hL_bd hη_pos.le hL_pt hR_pt
  have hsl_lt : |affineSlope C - affineSlope D| < ε₁ := by
    have h1 : 2 / U.minL ≤ K_aff := le_max_left _ _
    have h2 : 2 * η / U.minL = (2 / U.minL) * η := by ring
    have h3 : (2 / U.minL) * η ≤ K_aff * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
    have h4 : K_aff * η = ε₁ / 2 := by dsimp [η]; field_simp [hK_aff_pos.ne']
    linarith
  have hoff_lt : |affineOffset C - affineOffset D| < ε₁ := by
    have h1 : 1 + 2 * L_max / U.minL ≤ K_aff := le_max_right _ _
    have h2 : (1 + 2 * L_max / U.minL) * η ≤ K_aff * η := mul_le_mul_of_nonneg_right h1 hη_pos.le
    have h3 : K_aff * η = ε₁ / 2 := by dsimp [η]; field_simp [hK_aff_pos.ne']
    linarith
  exact ⟨hsl_lt, hoff_lt⟩

end AffineBridgeHelpers

/-! ### 3. Cantor-set intersection bridge for affine presentations -/

section AffineIntersectionBridge

private structure AffineStepState {r r' : ℕ}
    {P : RegularCantorPresentation r} {P' : RegularCantorPresentation r'}
    {Q : RegularCantorPresentation r} {Q' : RegularCantorPresentation r'}
    (hB : presentationTransitions Q = presentationTransitions P)
    (hB' : presentationTransitions Q' = presentationTransitions P')
    (θ₀ : LeftShiftSpace (presentationTransitions P))
    (θ'₀ : LeftShiftSpace (presentationTransitions P'))
    (A₀ : ℝ ≃ᵃ[ℝ] ℝ)
    (L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P')))
    (k : ℕ) where
  len₁ : ℕ
  len₂ : ℕ
  len_ge : k ≤ len₁ + len₂
  w₁ : AdmissibleWord (presentationTransitions P) len₁
  w₂ : AdmissibleWord (presentationTransitions P') len₂
  hw₁ : w₁.head = thetaZero θ₀
  hw₂ : w₂.head = thetaZero θ'₀
  mem_L :
    let gQ := toTypeSigmaExpandingMapOn Q hB
    let gQ' := toTypeSigmaExpandingMapOn Q' hB'
    affinePairMk _ _
      ((appendWord θ₀ w₁ hw₁, (gQ.rescalingAffineEquiv w₁)⁻¹),
       (appendWord θ'₀ w₂ hw₂, A₀ * (gQ'.rescalingAffineEquiv w₂)⁻¹)) ∈ L

private lemma rescalingAffineEquiv_symm_offset_le {r : ℕ}
    (P : RegularCantorPresentation r) (U : UniformPerturbBounds)
    (hP_U : U.SatisfiedBy P.toTypeSigmaExpandingMap)
    {m : ℕ} (w : AdmissibleWord (presentationTransitions P) m) :
    |affineOffset (P.toTypeSigmaExpandingMap.rescalingAffineEquiv w)⁻¹| ≤
      U.maxL / U.minL * baseAbsBound P + baseAbsBound P := by
  let gP := P.toTypeSigmaExpandingMap
  let f := (gP.rescalingAffineEquiv w)⁻¹
  have hL := rescalingAffineEquiv_symm_baseLeft gP w
  have hmem := gP.mapsTo_wordInvBranch w (left_mem_Icc.mpr (gP.lt_base _).le)
  rw [gP.baseInterval_def] at hmem
  have h_in : |f (gP.baseLeft w.last)| ≤ baseAbsBound P := by
    change |(gP.rescalingAffineEquiv w)⁻¹ (gP.baseLeft w.last)| ≤ _
    rw [hL]
    have hbd := abs_endpoints_le_baseAbsBound P w.head
    have h1 : -(baseAbsBound P) ≤ P.leftEnd w.head := (abs_le.mp hbd.1).1
    have h2 : P.rightEnd w.head ≤ baseAbsBound P := (abs_le.mp hbd.2).2
    rw [← P.toTypeSigmaExpandingMap_baseLeft] at h1
    rw [← P.toTypeSigmaExpandingMap_baseRight] at h2
    exact abs_le.mpr ⟨h1.trans hmem.1, hmem.2.trans h2⟩
  have h_sl : |affineSlope f| ≤ U.maxL / U.minL := by
    dsimp [f]; rw [gP.abs_affineSlope_rescalingAffineEquiv_symm w]
    have hwl : gP.wordLength w ≤ U.maxL :=
      (hP_U.wordLength_le w).trans (mul_le_of_le_one_left (by linarith [U.one_le_maxL])
        (pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)).le
          (inv_lt_one_of_one_lt₀ U.one_lt_cMin).le))
    exact div_le_div₀ (by linarith [U.one_le_maxL]) hwl U.minL_pos (hP_U.1 w.last).1
  have heq := affineEquiv_apply_eq f (gP.baseLeft w.last)
  have hbase_bd : |gP.baseLeft w.last| ≤ baseAbsBound P := by
    rw [P.toTypeSigmaExpandingMap_baseLeft]; exact (abs_endpoints_le_baseAbsBound P w.last).1
  have hA_nn : 0 ≤ U.maxL / U.minL := div_nonneg (by linarith [U.one_le_maxL]) U.minL_pos.le
  have hmul : |affineSlope f * gP.baseLeft w.last| ≤ (U.maxL / U.minL) * baseAbsBound P := by
    rw [abs_mul]; exact mul_le_mul h_sl hbase_bd (abs_nonneg _) hA_nn
  have hsub : affineOffset f = f (gP.baseLeft w.last) - affineSlope f * gP.baseLeft w.last := by
    linarith
  have hsum : |f (gP.baseLeft w.last)| + |affineSlope f * gP.baseLeft w.last| ≤
      U.maxL / U.minL * baseAbsBound P + baseAbsBound P :=
    add_le_add h_in hmul |>.trans_eq (by ring)
  rw [hsub]; exact (abs_sub _ _).trans hsum

private lemma affineStability_step_exists {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (hP_aff : P.IsAffine) (hP'_aff : P'.IsAffine)
    (hB_occ : EveryLetterOccurs (presentationTransitions P))
    (hB'_occ : EveryLetterOccurs (presentationTransitions P'))
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    {s0 s1 t1 ε_cov : ℝ} {M : ℕ}
    (hs0_pos : 0 < s0) (hs01 : s0 ≤ s1) (hε_cov_pos : 0 < ε_cov)
    (h_bounds : ∀ u ∈ L,
      s0 ≤ |(relativeHomeomorph (presentationTransitions P)
        (presentationTransitions P') u).2.2.1.1| ∧
      |(relativeHomeomorph (presentationTransitions P) (presentationTransitions P') u).2.2.1.1| ≤
        s1 ∧
      |(relativeHomeomorph (presentationTransitions P) (presentationTransitions P') u).2.2.2| ≤ t1)
    (h_step_cov : ∀ u ∈ L, ∃ (m n : ℕ) (w : AdmissibleWord (presentationTransitions P) m)
      (w' : AdmissibleWord (presentationTransitions P') n)
      (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u)),
      0 < m + n ∧ m ≤ M ∧ n ≤ M ∧
      ∀ s' t' : ℝ,
        let yP := relativeHomeomorph _ _
          (quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap u w w' hw hw')
        |s' - yP.2.2.1.1| < ε_cov → |t' - yP.2.2.2| < ε_cov →
        ∃ hs' : s' ≠ 0,
          (relativeHomeomorph _ _).symm (yP.1, yP.2.1, ⟨s', hs'⟩, t') ∈ interior L)
    (U : UniformPerturbBounds) (U' : UniformPerturbBounds)
    (δ₀ δ'₀ : ℝ) (hδ₀_pos : 0 < δ₀) (hδ'₀_pos : 0 < δ'₀)
    (hClose_U : ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ₀ →
      ∃ hB : presentationTransitions Q = presentationTransitions P,
        U.SatisfiedBy (toTypeSigmaExpandingMapOn Q hB))
    (hClose'_U : ∀ Q' : RegularCantorPresentation r', IsCloseRegularCantor P' Q' δ'₀ →
      ∃ hB' : presentationTransitions Q' = presentationTransitions P',
        U'.SatisfiedBy (toTypeSigmaExpandingMapOn Q' hB')) :
    ∃ δ_s > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r')
      (hB : presentationTransitions Q = presentationTransitions P)
      (hB' : presentationTransitions Q' = presentationTransitions P'),
      IsCloseRegularCantor P Q δ_s → IsCloseRegularCantor P' Q' δ_s →
      ∀ (θ₀ : LeftShiftSpace (presentationTransitions P))
        (θ'₀ : LeftShiftSpace (presentationTransitions P')) (A₀ : ℝ ≃ᵃ[ℝ] ℝ) (k : ℕ),
        AffineStepState hB hB' θ₀ θ'₀ A₀ L k →
        Nonempty (AffineStepState hB hB' θ₀ θ'₀ A₀ L (k + 1)) := by
  classical
  let B := presentationTransitions P
  let B' := presentationTransitions P'
  let gP := P.toTypeSigmaExpandingMap
  let gP' := P'.toTypeSigmaExpandingMap
  have hgP_aff : gP.IsAffine := P.isAffine_toTypeSigmaExpandingMap hP_aff
  have hgP'_aff : gP'.IsAffine := P'.isAffine_toTypeSigmaExpandingMap hP'_aff
  have hP_U : U.SatisfiedBy gP := (hClose_U P (IsCloseRegularCantor.refl P hδ₀_pos)).2
  have hP'_U : U'.SatisfiedBy gP' := (hClose'_U P' (IsCloseRegularCantor.refl P' hδ'₀_pos)).2
  let Φ := relativeHomeomorph B B'
  have hs1_pos : 0 < s1 := hs0_pos.trans_le hs01
  let L_max := baseAbsBound P
  let L'_max := baseAbsBound P'
  let a₀ : ℝ := (U.MMax⁻¹ ^ M * U.minL) / U.maxL
  have ha₀_pos : 0 < a₀ := by
    have := U.minL_pos; have := U.one_le_maxL; have := U.two_le_MMax; dsimp [a₀]; positivity
  let A_max : ℝ := U.maxL / U.minL
  let A'_max : ℝ := U'.maxL / U'.minL
  let B_max : ℝ := A_max * L_max + L_max
  let B'_max : ℝ := A'_max * L'_max + L'_max
  let M_num : ℝ := max (s1 * A'_max + 1) (s1 * B'_max + t1 + B_max + 1)
  have hA'_max_nn : 0 ≤ A'_max := by
    have := U'.minL_pos; have := U'.one_le_maxL; dsimp [A'_max]; positivity
  have hM_num_pos : 0 < M_num := lt_max_of_lt_left (by nlinarith [hs1_pos, hA'_max_nn])
  let K_tot : ℝ := (A_max + M_num * 1) / ((a₀ / 2) * a₀)
  have hK_tot_pos : 0 < K_tot := by
    have := U.minL_pos; have := U.one_le_maxL; dsimp [K_tot, A_max]; positivity
  let ε₁ : ℝ := min (a₀ / 2) (ε_cov / (4 * K_tot * (s1 + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos ha₀_pos) (by positivity)
  obtain ⟨δ_step_1, hδ_step1_pos, hstep_Q⟩ :=
    exists_rescaling_concat_step_close P hP_aff hB_occ U δ₀ hδ₀_pos hClose_U hε₁_pos
  obtain ⟨δ_step_2, hδ_step2_pos, hstep_Q'⟩ :=
    exists_rescaling_concat_step_close P' hP'_aff hB'_occ U' δ'₀ hδ'₀_pos hClose'_U hε₁_pos
  refine ⟨min δ_step_1 δ_step_2, lt_min hδ_step1_pos hδ_step2_pos,
    fun Q Q' hB hB' hQ hQ' θ₀ θ'₀ A₀ k st ↦ ?_⟩
  obtain ⟨hB_s, hstep_i⟩ := hstep_Q Q (isCloseRegularCantor_mono' hQ (min_le_left _ _))
  obtain ⟨hB'_s, hstep'_i⟩ := hstep_Q' Q' (isCloseRegularCantor_mono' hQ' (min_le_right _ _))
  have hhB : hB_s = hB := Subsingleton.elim _ _
  have hhB' : hB'_s = hB' := Subsingleton.elim _ _
  subst hhB hhB'
  let gQ := toTypeSigmaExpandingMapOn Q hB_s
  let gQ' := toTypeSigmaExpandingMapOn Q' hB'_s
  let θ_k := appendWord θ₀ st.w₁ st.hw₁
  let θ'_k := appendWord θ'₀ st.w₂ st.hw₂
  let B₁ := (gQ.rescalingAffineEquiv st.w₁)⁻¹
  let B₂ := A₀ * (gQ'.rescalingAffineEquiv st.w₂)⁻¹
  let v := affinePairMk B B' ((θ_k, B₁), (θ'_k, B₂))
  let hex := h_step_cov v st.mem_L
  let m := Classical.choose hex
  let hm_ex := Classical.choose_spec hex
  let n := Classical.choose hm_ex
  let hn_ex := Classical.choose_spec hm_ex
  let w := Classical.choose hn_ex
  let hw_ex := Classical.choose_spec hn_ex
  let w' := Classical.choose hw_ex
  let hrest := Classical.choose_spec hw_ex
  have hw : w.head = thetaZero (leftShiftProj v) := by obtain ⟨hw, _⟩ := hrest; exact hw
  have hw' : w'.head = thetaZero (rightShiftProj v) := by obtain ⟨_, hw', _⟩ := hrest; exact hw'
  have hw1 : w.head = thetaZero θ_k := by simpa [v, leftShiftProj_mk] using hw
  have hw2 : w'.head = thetaZero θ'_k := by simpa [v, rightShiftProj_mk] using hw'
  have hc1 : st.w₁.last = w.head := (thetaZero_appendWord θ₀ st.w₁ st.hw₁).symm.trans hw1.symm
  have hc2 : st.w₂.last = w'.head := (thetaZero_appendWord θ'₀ st.w₂ st.hw₂).symm.trans hw2.symm
  let W₁ := st.w₁.concat w hc1
  let W₂ := st.w₂.concat w' hc2
  have hW1 : W₁.head = thetaZero θ₀ := by rw [AdmissibleWord.concat_head]; exact st.hw₁
  have hW2 : W₂.head = thetaZero θ'₀ := by rw [AdmissibleWord.concat_head]; exact st.hw₂
  refine ⟨⟨st.len₁ + m, st.len₂ + n, ?_, W₁, W₂, hW1, hW2, ?_⟩⟩
  · obtain ⟨_, _, hlen_pos, _⟩ := hrest; have := st.len_ge; omega
  · obtain ⟨_, _, hlen_pos, hm_le, hn_le, hball⟩ := hrest
    have h_app1 : appendWord θ₀ W₁ hW1 = appendWord θ_k w hw1 :=
      appendWord_concat θ₀ st.w₁ w hc1 st.hw₁ hW1 hw1
    have h_app2 : appendWord θ'₀ W₂ hW2 = appendWord θ'_k w' hw2 :=
      appendWord_concat θ'₀ st.w₂ w' hc2 st.hw₂ hW2 hw2
    let M_k := B₁⁻¹ * B₂
    let s_k := (Φ v).2.2.1.1
    let t_k := (Φ v).2.2.2
    have hs_eq : affineSlope M_k = s_k := by
      dsimp [M_k, s_k, v]; rw [relativeHomeomorph_mk, affineSlope_mul, affineSlope_inv]; ring
    have ht_eq : affineOffset M_k = t_k := by
      dsimp [M_k, t_k, v]
      rw [relativeHomeomorph_mk, affineOffset_mul, affineSlope_inv, affineOffset_inv]; ring
    have h_Mk_val : M_k = mkAffineEquiv (Φ v).2.2.1.1 (Φ v).2.2.1.2 (Φ v).2.2.2 :=
      affineEquiv_ext_slope_offset
        (by dsimp [s_k] at hs_eq; rw [hs_eq, affineSlope_mkAffineEquiv])
        (by dsimp [t_k] at ht_eq; rw [ht_eq, affineOffset_mkAffineEquiv])
    obtain ⟨hs0_k, hs1_k, ht1_k⟩ := h_bounds v st.mem_L
    let C₁ := gQ.rescalingAffineEquiv st.w₁ * (gQ.rescalingAffineEquiv W₁)⁻¹
    let C₂ := gQ'.rescalingAffineEquiv st.w₂ * (gQ'.rescalingAffineEquiv W₂)⁻¹
    let D₁ := (gP.renormWord (θ_k, 1) w hw1).2
    let D₂ := (gP'.renormWord (θ'_k, 1) w' hw2).2
    obtain ⟨hc1_sl, hc1_off⟩ := hstep_i st.w₁ w hc1 θ_k hw1
    obtain ⟨hc2_sl, hc2_off⟩ := hstep'_i st.w₂ w' hc2 θ'_k hw2
    have hD1_eq : D₁ = (gP.rescalingAffineEquiv w)⁻¹ :=
      renormWord_one_eq_rescalingAffineEquiv_symm_of_isAffine gP hgP_aff θ_k w hw1
    have hD2_eq : D₂ = (gP'.rescalingAffineEquiv w')⁻¹ :=
      renormWord_one_eq_rescalingAffineEquiv_symm_of_isAffine gP' hgP'_aff θ'_k w' hw2
    have ha1_P : a₀ ≤ |affineSlope D₁| := by
      rw [hD1_eq, gP.abs_affineSlope_rescalingAffineEquiv_symm w]
      have hge := hP_U.wordLength_ge w
      have hpow : U.MMax⁻¹ ^ M ≤ U.MMax⁻¹ ^ m :=
        pow_le_pow_of_le_one (inv_pos.mpr (by linarith [U.two_le_MMax])).le
          (inv_lt_one_of_one_lt₀ (by linarith [U.two_le_MMax])).le hm_le
      have hnum : U.MMax⁻¹ ^ M * U.minL ≤ gP.wordLength w :=
        (mul_le_mul_of_nonneg_right hpow U.minL_pos.le).trans hge
      dsimp [a₀]
      exact div_le_div₀ (gP.wordLength_pos w).le hnum
        (gP.baseLength_pos w.last) (hP_U.1 w.last).2
    have ha1_P_le_f1 : |affineSlope (gP.rescalingAffineEquiv w)⁻¹| ≤ A_max := by
      rw [gP.abs_affineSlope_rescalingAffineEquiv_symm w]
      have hwl : gP.wordLength w ≤ U.maxL :=
        (hP_U.wordLength_le w).trans (mul_le_of_le_one_left (by linarith [U.one_le_maxL])
          (pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)).le
            (inv_lt_one_of_one_lt₀ U.one_lt_cMin).le))
      exact div_le_div₀ (by linarith [U.one_le_maxL]) hwl U.minL_pos (hP_U.1 w.last).1
    have ha1_P_le : |affineSlope D₁| ≤ A_max := by rw [hD1_eq]; exact ha1_P_le_f1
    have ha1_C : a₀ / 2 ≤ |affineSlope C₁| := by
      have htri := abs_sub_abs_le_abs_sub (affineSlope D₁) (affineSlope C₁)
      rw [abs_sub_comm] at htri
      have heps : ε₁ ≤ a₀ / 2 := min_le_left _ _
      linarith
    have ha2_P_le_f2 : |affineSlope (gP'.rescalingAffineEquiv w')⁻¹| ≤ A'_max := by
      rw [gP'.abs_affineSlope_rescalingAffineEquiv_symm w']
      have hwl : gP'.wordLength w' ≤ U'.maxL :=
        (hP'_U.wordLength_le w').trans (mul_le_of_le_one_left (by linarith [U'.one_le_maxL])
          (pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans U'.one_lt_cMin)).le
            (inv_lt_one_of_one_lt₀ U'.one_lt_cMin).le))
      exact div_le_div₀ (by linarith [U'.one_le_maxL]) hwl U'.minL_pos (hP'_U.1 w'.last).1
    have ha2_P_le : |affineSlope D₂| ≤ A'_max := by rw [hD2_eq]; exact ha2_P_le_f2
    have hb1_P_le : |affineOffset D₁| ≤ B_max := by
      rw [hD1_eq]; exact rescalingAffineEquiv_symm_offset_le P U hP_U w
    have hb2_P_le : |affineOffset D₂| ≤ B'_max := by
      rw [hD2_eq]; exact rescalingAffineEquiv_symm_offset_le P' U' hP'_U w'
    let v_next := affinePairMk B B'
      ((appendWord θ₀ W₁ hW1, (gQ.rescalingAffineEquiv W₁)⁻¹),
       (appendWord θ'₀ W₂ hW2, A₀ * (gQ'.rescalingAffineEquiv W₂)⁻¹))
    have hv_next_eq : v_next = affinePairMk B B'
        ((appendWord θ_k w hw1, C₁), (appendWord θ'_k w' hw2, M_k * C₂)) := by
      rw [affinePairMk_eq_iff]
      refine ⟨h_app1, h_app2, gQ.rescalingAffineEquiv st.w₁, rfl, ?_⟩
      have hB1_inv : B₁⁻¹ = gQ.rescalingAffineEquiv st.w₁ := inv_inv _
      have hB2_eq : B₂ * C₂ = A₀ * (gQ'.rescalingAffineEquiv W₂)⁻¹ := by
        calc B₂ * C₂ = (A₀ * (gQ'.rescalingAffineEquiv st.w₂)⁻¹) *
              (gQ'.rescalingAffineEquiv st.w₂ * (gQ'.rescalingAffineEquiv W₂)⁻¹) := rfl
          _ = A₀ * ((gQ'.rescalingAffineEquiv st.w₂)⁻¹ *
              (gQ'.rescalingAffineEquiv st.w₂ * (gQ'.rescalingAffineEquiv W₂)⁻¹)) := mul_assoc _ _ _
          _ = A₀ * (gQ'.rescalingAffineEquiv W₂)⁻¹ := by rw [inv_mul_cancel_left]
      calc M_k * C₂ = (B₁⁻¹ * B₂) * C₂ := rfl
        _ = B₁⁻¹ * (B₂ * C₂) := mul_assoc _ _ _
        _ = gQ.rescalingAffineEquiv st.w₁ * (A₀ * (gQ'.rescalingAffineEquiv W₂)⁻¹) := by
            rw [hB1_inv, hB2_eq]
    have hv_renP : quotientRenormWord gP gP' v w w' hw hw' =
        affinePairMk B B' ((appendWord θ_k w hw1, D₁), (appendWord θ'_k w' hw2, M_k * D₂)) := by
      dsimp only [v]
      rw [quotientRenormWord_mk, affinePairMk_eq_iff]
      have hsm1 := gP.renormWord_smul B₁ (θ_k, 1) w hw1
      have hsm2 := gP'.renormWord_smul B₂ (θ'_k, 1) w' hw2
      rw [mul_one] at hsm1 hsm2
      refine ⟨?_, ?_, B₁⁻¹, ?_, ?_⟩
      · rw [TypeSigmaExpandingMap.renormWord_fst]
      · rw [TypeSigmaExpandingMap.renormWord_fst]
      · change D₁ = B₁⁻¹ * (gP.renormWord (θ_k, B₁) w hw1).2
        rw [hsm1, inv_mul_cancel_left]
      · change M_k * D₂ = B₁⁻¹ * (gP'.renormWord (θ'_k, B₂) w' hw2).2
        rw [hsm2, ← mul_assoc]
    have hs_diff_num : |s_k * affineSlope C₂ - s_k * affineSlope D₂| ≤ (s1 + 1) * ε₁ := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (by linarith) hc2_sl.le (abs_nonneg _) (by positivity)
    have hs_num_le : |s_k * affineSlope D₂| ≤ M_num := by
      rw [abs_mul]; have h1 := mul_le_mul hs1_k ha2_P_le (abs_nonneg _) (by linarith)
      dsimp [M_num]; linarith [le_max_left (s1 * A'_max + 1) (s1 * B'_max + t1 + B_max + 1)]
    have hden_diff : |affineSlope C₁ - affineSlope D₁| ≤ 1 * ((s1 + 1) * ε₁) := by
      rw [one_mul]; exact hc1_sl.le.trans (le_mul_of_one_le_left hε₁_pos.le (by linarith))
    have hs_res := abs_div_sub_div_abs_le (bmax := 1) ha1_C ha1_P (half_pos ha₀_pos) ha₀_pos
      ha1_P_le hs_num_le hs_diff_num hden_diff (by positivity)
    have ht_diff_num : |(s_k * affineOffset C₂ + t_k - affineOffset C₁) -
        (s_k * affineOffset D₂ + t_k - affineOffset D₁)| ≤ (s1 + 1) * ε₁ := by
      have heq : (s_k * affineOffset C₂ + t_k - affineOffset C₁) -
          (s_k * affineOffset D₂ + t_k - affineOffset D₁) =
          s_k * (affineOffset C₂ - affineOffset D₂) - (affineOffset C₁ - affineOffset D₁) := by ring
      rw [heq]
      have h1 : |s_k * (affineOffset C₂ - affineOffset D₂)| ≤ s1 * ε₁ := by
        rw [abs_mul]; exact mul_le_mul hs1_k hc2_off.le (abs_nonneg _) (by linarith)
      exact (abs_sub _ _).trans (by linarith)
    have ht_num_le : |s_k * affineOffset D₂ + t_k - affineOffset D₁| ≤ M_num := by
      have h1 : |s_k * affineOffset D₂| ≤ s1 * B'_max := by
        rw [abs_mul]; exact mul_le_mul hs1_k hb2_P_le (abs_nonneg _) (by linarith)
      have htri : |s_k * affineOffset D₂ + t_k - affineOffset D₁| ≤
          |s_k * affineOffset D₂| + |t_k| + |affineOffset D₁| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      dsimp [M_num]; linarith [le_max_right (s1 * A'_max + 1) (s1 * B'_max + t1 + B_max + 1)]
    have ht_res := abs_div_sub_div_abs_le (bmax := 1) ha1_C ha1_P (half_pos ha₀_pos) ha₀_pos
      ha1_P_le ht_num_le ht_diff_num hden_diff (by positivity)
    have hK_bd : K_tot * ((s1 + 1) * ε₁) ≤ ε_cov / 4 := by
      have h1 : ε₁ ≤ ε_cov / (4 * K_tot * (s1 + 1)) := min_le_right _ _
      calc K_tot * ((s1 + 1) * ε₁)
          ≤ K_tot * ((s1 + 1) * (ε_cov / (4 * K_tot * (s1 + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) hK_tot_pos.le
        _ = ε_cov / 4 := by field_simp [hK_tot_pos.ne', show s1 + 1 ≠ 0 by linarith]
    have hq_lt : ε_cov / 4 < ε_cov := by linarith [hε_cov_pos]
    have hs_coord_lt : |(Φ v_next).2.2.1.1 -
        (Φ (quotientRenormWord gP gP' v w w' hw hw')).2.2.1.1| < ε_cov := by
      rw [hv_next_eq, hv_renP, relativeHomeomorph_mk, relativeHomeomorph_mk]
      change |(affineSlope (M_k * C₂)) / affineSlope C₁ -
          (affineSlope (M_k * D₂)) / affineSlope D₁| < ε_cov
      rw [affineSlope_mul M_k C₂, affineSlope_mul M_k D₂, hs_eq]
      exact hs_res.trans_lt (hK_bd.trans_lt hq_lt)
    have ht_coord_lt : |(Φ v_next).2.2.2 -
        (Φ (quotientRenormWord gP gP' v w w' hw hw')).2.2.2| < ε_cov := by
      rw [hv_next_eq, hv_renP, relativeHomeomorph_mk, relativeHomeomorph_mk]
      change |(affineOffset (M_k * C₂) - affineOffset C₁) / affineSlope C₁ -
          (affineOffset (M_k * D₂) - affineOffset D₁) / affineSlope D₁| < ε_cov
      rw [affineOffset_mul M_k C₂, affineOffset_mul M_k D₂, hs_eq, ht_eq]
      exact ht_res.trans_lt (hK_bd.trans_lt hq_lt)
    obtain ⟨hs_nz, hmem_int⟩ := hball (Φ v_next).2.2.1.1 (Φ v_next).2.2.2 hs_coord_lt ht_coord_lt
    have hΦ_eq : Φ v_next = ((Φ (quotientRenormWord gP gP' v w w' hw hw')).1,
        (Φ (quotientRenormWord gP gP' v w w' hw hw')).2.1,
        ⟨(Φ v_next).2.2.1.1, hs_nz⟩, (Φ v_next).2.2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Subtype.ext rfl) rfl))
      · dsimp only; rw [hv_next_eq, hv_renP, relativeHomeomorph_mk, relativeHomeomorph_mk]
      · dsimp only; rw [hv_next_eq, hv_renP, relativeHomeomorph_mk, relativeHomeomorph_mk]
    have hsymm : Φ.symm (Φ v_next) = v_next := Φ.symm_apply_apply _
    change v_next ∈ L
    rw [← hsymm, hΦ_eq]
    exact interior_subset hmem_int

/-- **Cantor-set intersection bridge** (`H.tex`, lines 262–265, Proposition 1): if `P` and `P'`
are affine regular Cantor presentations, `L` is a recurrent compact set for `(P, P')`, and
`((θ₀, 1), (θ'₀, A₀))` maps by `(w₀, w'₀)` into `interior L`, then for every pair `(Q, Q')`
sufficiently $C^{1+\varepsilon}$-close to `(P, P')`, there exist `x ∈ Q.cantorSet` and
`y ∈ Q'.cantorSet` with `x = A₀ y`. -/
theorem hasStableAffineIntersection_of_isRecurrentCompact_of_isAffine {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (hP_aff : P.IsAffine) (hP'_aff : P'.IsAffine)
    (hB_occ : EveryLetterOccurs (presentationTransitions P))
    (hB'_occ : EveryLetterOccurs (presentationTransitions P'))
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    (hL : IsRecurrentCompact P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap L)
    (θ₀ : LeftShiftSpace (presentationTransitions P))
    (θ'₀ : LeftShiftSpace (presentationTransitions P'))
    (A₀ : ℝ ≃ᵃ[ℝ] ℝ) {m₀ n₀ : ℕ}
    (w₀ : AdmissibleWord (presentationTransitions P) m₀)
    (w'₀ : AdmissibleWord (presentationTransitions P') n₀)
    (hw₀ : w₀.head = thetaZero θ₀) (hw'₀ : w'₀.head = thetaZero θ'₀)
    (h_init : quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap
      (affinePairMk _ _ ((θ₀, 1), (θ'₀, A₀))) w₀ w'₀
      (by simpa [leftShiftProj_mk] using hw₀)
      (by simpa [rightShiftProj_mk] using hw'₀) ∈ interior L) :
    ∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
      IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
      ∃ x ∈ Q.cantorSet, ∃ y ∈ Q'.cantorSet, x = A₀ y := by
  classical
  let B := presentationTransitions P
  let B' := presentationTransitions P'
  let gP := P.toTypeSigmaExpandingMap
  let gP' := P'.toTypeSigmaExpandingMap
  have hgP_aff : gP.IsAffine := P.isAffine_toTypeSigmaExpandingMap hP_aff
  have hgP'_aff : gP'.IsAffine := P'.isAffine_toTypeSigmaExpandingMap hP'_aff
  let Φ := relativeHomeomorph B B'
  obtain ⟨s0, s1, t1, ε_cov, M, hs0_pos, hs01, ht1_nn, hε_cov_pos, h_bounds, h_step_cov⟩ :=
    exists_uniform_recurrent_step_bounds P P' hL
  obtain ⟨_, U, δ₀, _, hδ₀_pos, _, _, hClose⟩ := exists_thickening_uniform_bounds P
  obtain ⟨_, U', δ'₀, _, hδ'₀_pos, _, _, hClose'⟩ := exists_thickening_uniform_bounds P'
  have hClose_U : ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ₀ →
      ∃ hB : presentationTransitions Q = B, U.SatisfiedBy (toTypeSigmaExpandingMapOn Q hB) :=
    fun Q hQ ↦ let ⟨hB, _, hU⟩ := hClose Q hQ; ⟨hB, hU⟩
  have hClose'_U : ∀ Q' : RegularCantorPresentation r', IsCloseRegularCantor P' Q' δ'₀ →
      ∃ hB' : presentationTransitions Q' = B', U'.SatisfiedBy (toTypeSigmaExpandingMapOn Q' hB') :=
    fun Q' hQ' ↦ let ⟨hB', _, hU'⟩ := hClose' Q' hQ'; ⟨hB', hU'⟩
  have hP_U : U.SatisfiedBy gP := (hClose_U P (IsCloseRegularCantor.refl P hδ₀_pos)).2
  have hP'_U : U'.SatisfiedBy gP' := (hClose'_U P' (IsCloseRegularCantor.refl P' hδ'₀_pos)).2
  -- 1. Open neighborhood around initial configuration in `interior L`
  let v₀ := quotientRenormWord gP gP' (affinePairMk B B' ((θ₀, 1), (θ'₀, A₀))) w₀ w'₀
    (by rw [leftShiftProj_mk]; exact hw₀) (by rw [rightShiftProj_mk]; exact hw'₀)
  let O' : Set (LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ) := Φ '' interior L
  have hO'_open : IsOpen O' := Φ.isOpen_image.mpr isOpen_interior
  let z₀ := Φ v₀
  have hz₀_mem : z₀ ∈ O' := mem_image_of_mem Φ h_init
  let Ψ : (LeftShiftSpace B × LeftShiftSpace B') × ({s : ℝ // s ≠ 0} × ℝ) →
      LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ :=
    fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2)
  have hΨ_cont : Continuous Ψ :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨U_sym0, U_num0, _, hU_num0_open, hz_sym0, hz_num0, hprod0⟩ :=
    isOpen_prod_iff.mp (hO'_open.preimage hΨ_cont) (z₀.1, z₀.2.1) (z₀.2.2.1, z₀.2.2.2) hz₀_mem
  obtain ⟨U_s0, U_t0, hU_s0_open, hU_t0_open, hzs0, hzt0, hprod_num0⟩ :=
    isOpen_prod_iff.mp hU_num0_open z₀.2.2.1 z₀.2.2.2 hz_num0
  obtain ⟨rs0, hrs0_pos, hrs0_sub⟩ := Metric.isOpen_iff.mp hU_s0_open z₀.2.2.1 hzs0
  obtain ⟨rt0, hrt0_pos, hrt0_sub⟩ := Metric.isOpen_iff.mp hU_t0_open z₀.2.2.2 hzt0
  let ε₀ : ℝ := min (min rs0 rt0) (|z₀.2.2.1.1| / 2)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min hrs0_pos hrt0_pos) (div_pos (abs_pos.mpr z₀.2.2.1.2) two_pos)
  -- Uniform bounds for initial step `w₀, w'₀`
  let a₀_init : ℝ := (U.MMax⁻¹ ^ m₀ * U.minL) / U.maxL
  have ha₀_init_pos : 0 < a₀_init := by
    have := U.minL_pos; have := U.one_le_maxL; have := U.two_le_MMax; dsimp [a₀_init]; positivity
  let A_init : ℝ := U.maxL / U.minL
  let A'_init : ℝ := |affineSlope A₀| * (U'.maxL / U'.minL)
  let L_max := baseAbsBound P
  let L'_max := baseAbsBound P'
  let B_init : ℝ := A_init * L_max + L_max
  let B'_init : ℝ := |affineSlope A₀| * (U'.maxL / U'.minL * L'_max + L'_max) + |affineOffset A₀|
  let M_init : ℝ := max (A'_init + 1) (B'_init + B_init + 1)
  have hA'_init_nn : 0 ≤ A'_init := by
    have := U'.minL_pos; have := U'.one_le_maxL; dsimp [A'_init]; positivity
  have hM_init_pos : 0 < M_init := lt_max_of_lt_left (by linarith)
  let K_init : ℝ := (A_init + M_init * 1) / ((a₀_init / 2) * a₀_init)
  have hK_init_pos : 0 < K_init := by
    have := U.minL_pos; have := U.one_le_maxL; dsimp [K_init, A_init]; positivity
  let ε_init : ℝ := min (a₀_init / 2) (ε₀ / (4 * K_init * max 1 (max |affineSlope A₀| 1)))
  have hε_init_pos : 0 < ε_init := lt_min (half_pos ha₀_init_pos) (by positivity)
  obtain ⟨δ_init_1, hδ_init1_pos, hres_init⟩ :=
    exists_isClose_rescalingAffineEquiv_inv_uniform P hε_init_pos
  obtain ⟨δ_init_2, hδ_init2_pos, hres'_init⟩ :=
    exists_isClose_rescalingAffineEquiv_inv_uniform P' hε_init_pos
  obtain ⟨δ_step, hδ_step_pos, hstep_all⟩ := affineStability_step_exists P P' hP_aff hP'_aff
    hB_occ hB'_occ hs0_pos hs01 hε_cov_pos h_bounds h_step_cov U U' δ₀ δ'₀ hδ₀_pos
    hδ'₀_pos hClose_U hClose'_U
  have hs1_pos : 0 < s1 := hs0_pos.trans_le hs01
  let δ : ℝ := min 1 (min (min δ₀ δ'₀) (min (min δ_init_1 δ_init_2) δ_step))
  have hδ_pos : 0 < δ :=
    lt_min one_pos (lt_min (lt_min hδ₀_pos hδ'₀_pos) (lt_min (lt_min hδ_init1_pos hδ_init2_pos)
      hδ_step_pos))
  refine ⟨δ, hδ_pos, fun Q Q' hQ hQ' ↦ ?_⟩
  have hQ_le1 : δ ≤ 1 := min_le_left _ _
  have hQ_rest : IsCloseRegularCantor P Q
      (min (min δ₀ δ'₀) (min (min δ_init_1 δ_init_2) δ_step)) :=
    isCloseRegularCantor_mono' hQ (min_le_right _ _)
  have hQ'_rest : IsCloseRegularCantor P' Q'
      (min (min δ₀ δ'₀) (min (min δ_init_1 δ_init_2) δ_step)) :=
    isCloseRegularCantor_mono' hQ' (min_le_right _ _)
  obtain ⟨hB, hQ_U⟩ :=
    hClose_U Q (isCloseRegularCantor_mono' hQ_rest ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hB', hQ'_U⟩ :=
    hClose'_U Q' (isCloseRegularCantor_mono' hQ'_rest ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hB_i, hres_i⟩ := hres_init Q (isCloseRegularCantor_mono' hQ_rest ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨hB'_i, hres'_i⟩ :=
    hres'_init Q' (isCloseRegularCantor_mono' hQ'_rest ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have hQ_s : IsCloseRegularCantor P Q δ_step :=
    isCloseRegularCantor_mono' hQ_rest ((min_le_right _ _).trans (min_le_right _ _))
  have hQ'_s : IsCloseRegularCantor P' Q' δ_step :=
    isCloseRegularCantor_mono' hQ'_rest ((min_le_right _ _).trans (min_le_right _ _))
  let gQ := toTypeSigmaExpandingMapOn Q hB
  let gQ' := toTypeSigmaExpandingMapOn Q' hB'
  -- Base case `k = 0`: `(w₀, w'₀)` maps into `interior L ⊆ L`
  have h_base_mem : affinePairMk B B'
      ((appendWord θ₀ w₀ hw₀, (gQ.rescalingAffineEquiv w₀)⁻¹),
       (appendWord θ'₀ w'₀ hw'₀, A₀ * (gQ'.rescalingAffineEquiv w'₀)⁻¹)) ∈ L := by
    let B₁Q := (gQ.rescalingAffineEquiv w₀)⁻¹
    let B₁P := (gP.rescalingAffineEquiv w₀)⁻¹
    let B₂Q := A₀ * (gQ'.rescalingAffineEquiv w'₀)⁻¹
    let B₂P := A₀ * (gP'.rescalingAffineEquiv w'₀)⁻¹
    have hD1 : (gP.renormWord (θ₀, 1) w₀ hw₀).2 = B₁P :=
      renormWord_one_eq_rescalingAffineEquiv_symm_of_isAffine gP hgP_aff θ₀ w₀ hw₀
    have hD2 : (gP'.renormWord (θ'₀, A₀) w'₀ hw'₀).2 = B₂P := by
      have hsm := gP'.renormWord_smul A₀ (θ'₀, 1) w'₀ hw'₀
      rw [mul_one] at hsm
      rw [hsm]
      exact congrArg (A₀ * ·)
        (renormWord_one_eq_rescalingAffineEquiv_symm_of_isAffine gP' hgP'_aff θ'₀ w'₀ hw'₀)
    have hv₀_eq : Φ v₀ = (appendWord θ₀ w₀ hw₀, appendWord θ'₀ w'₀ hw'₀,
        ⟨affineSlope B₂P / affineSlope B₁P,
          div_ne_zero (affineSlope_ne_zero B₂P) (affineSlope_ne_zero B₁P)⟩,
        (affineOffset B₂P - affineOffset B₁P) / affineSlope B₁P) := by
      dsimp [v₀]
      rw [quotientRenormWord_mk, relativeHomeomorph_mk, TypeSigmaExpandingMap.renormWord_fst,
        TypeSigmaExpandingMap.renormWord_fst]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
      · dsimp; rw [hD1, hD2]
      · dsimp; rw [hD1, hD2]
    obtain ⟨hsl_Q, hoff_Q⟩ := hres_i w₀
    obtain ⟨hsl_Q', hoff_Q'⟩ := hres'_i w'₀
    have ha1_P : a₀_init ≤ |affineSlope B₁P| := by
      dsimp [B₁P, a₀_init]
      rw [gP.abs_affineSlope_rescalingAffineEquiv_symm w₀]
      exact div_le_div₀ (gP.wordLength_pos w₀).le (hP_U.wordLength_ge w₀)
        (gP.baseLength_pos w₀.last) (hP_U.1 w₀.last).2
    have ha1_P_le : |affineSlope B₁P| ≤ A_init := by
      dsimp [B₁P, A_init]
      rw [gP.abs_affineSlope_rescalingAffineEquiv_symm w₀]
      have hwl : gP.wordLength w₀ ≤ U.maxL :=
        (hP_U.wordLength_le w₀).trans (mul_le_of_le_one_left (by linarith [U.one_le_maxL])
          (pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)).le
            (inv_lt_one_of_one_lt₀ U.one_lt_cMin).le))
      exact div_le_div₀ (by linarith [U.one_le_maxL]) hwl U.minL_pos (hP_U.1 w₀.last).1
    have ha1_Q : a₀_init / 2 ≤ |affineSlope B₁Q| := by
      have htri := abs_sub_abs_le_abs_sub (affineSlope B₁P) (affineSlope B₁Q)
      rw [abs_sub_comm] at htri
      have heps : ε_init ≤ a₀_init / 2 := min_le_left _ _
      linarith
    have ha2_P_le : |affineSlope B₂P| ≤ A'_init := by
      dsimp [B₂P, A'_init]
      rw [affineSlope_mul, abs_mul, gP'.abs_affineSlope_rescalingAffineEquiv_symm w'₀]
      have hwl : gP'.wordLength w'₀ ≤ U'.maxL :=
        (hP'_U.wordLength_le w'₀).trans (mul_le_of_le_one_left (by linarith [U'.one_le_maxL])
          (pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans U'.one_lt_cMin)).le
            (inv_lt_one_of_one_lt₀ U'.one_lt_cMin).le))
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ (by linarith [U'.one_le_maxL]) hwl U'.minL_pos (hP'_U.1 w'₀.last).1)
        (abs_nonneg _)
    have hb1_P_le : |affineOffset B₁P| ≤ B_init :=
      rescalingAffineEquiv_symm_offset_le P U hP_U w₀
    have hb2_P_le : |affineOffset B₂P| ≤ B'_init := by
      dsimp [B₂P]; rw [affineOffset_mul]
      have h_off' := rescalingAffineEquiv_symm_offset_le P' U' hP'_U w'₀
      have hmul_off : |affineSlope A₀ * affineOffset (gP'.rescalingAffineEquiv w'₀)⁻¹| ≤
          |affineSlope A₀| * (U'.maxL / U'.minL * L'_max + L'_max) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h_off' (abs_nonneg _)
      dsimp [B'_init]
      exact (abs_add_le _ _).trans (add_le_add hmul_off le_rfl)
    have hs2_diff : |affineSlope B₂Q - affineSlope B₂P| ≤
        max 1 (max |affineSlope A₀| 1) * ε_init := by
      dsimp [B₂Q, B₂P]
      rw [affineSlope_mul, affineSlope_mul, ← mul_sub, abs_mul]
      exact mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hsl_Q'.le
        (abs_nonneg _) (by positivity)
    have ho2_diff : |affineOffset B₂Q - affineOffset B₂P| ≤
        max 1 (max |affineSlope A₀| 1) * ε_init := by
      dsimp [B₂Q, B₂P]
      rw [affineOffset_mul, affineOffset_mul]
      have heq : (affineSlope A₀ * affineOffset (gQ'.rescalingAffineEquiv w'₀)⁻¹ +
            affineOffset A₀) -
          (affineSlope A₀ * affineOffset (gP'.rescalingAffineEquiv w'₀)⁻¹ +
            affineOffset A₀) =
          affineSlope A₀ * (affineOffset (gQ'.rescalingAffineEquiv w'₀)⁻¹ -
            affineOffset (gP'.rescalingAffineEquiv w'₀)⁻¹) := by ring
      rw [heq, abs_mul]
      exact mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hoff_Q'.le
        (abs_nonneg _) (by positivity)
    have hden_diff : |affineSlope B₁Q - affineSlope B₁P| ≤
        1 * (max 1 (max |affineSlope A₀| 1) * ε_init) := by
      rw [one_mul]
      exact hsl_Q.le.trans (le_mul_of_one_le_left hε_init_pos.le (le_max_left _ _))
    have hs_num_le : |affineSlope B₂P| ≤ M_init := by
      dsimp [M_init]; linarith [le_max_left (A'_init + 1) (B'_init + B_init + 1)]
    have ht_num_le : |affineOffset B₂P - affineOffset B₁P| ≤ M_init := by
      have htri := abs_sub (affineOffset B₂P) (affineOffset B₁P)
      dsimp [M_init]; linarith [le_max_right (A'_init + 1) (B'_init + B_init + 1)]
    have hs_res := abs_div_sub_div_abs_le (bmax := 1) ha1_Q ha1_P (half_pos ha₀_init_pos)
      ha₀_init_pos ha1_P_le hs_num_le hs2_diff hden_diff (by positivity)
    have ht_diff_num : |(affineOffset B₂Q - affineOffset B₁Q) -
        (affineOffset B₂P - affineOffset B₁P)| ≤
        2 * (max 1 (max |affineSlope A₀| 1) * ε_init) := by
      have heq : (affineOffset B₂Q - affineOffset B₁Q) - (affineOffset B₂P - affineOffset B₁P) =
          (affineOffset B₂Q - affineOffset B₂P) - (affineOffset B₁Q - affineOffset B₁P) := by ring
      rw [heq]
      have h1 : |affineOffset B₁Q - affineOffset B₁P| ≤
          max 1 (max |affineSlope A₀| 1) * ε_init :=
        hoff_Q.le.trans (le_mul_of_one_le_left hε_init_pos.le (le_max_left _ _))
      exact (abs_sub _ _).trans (by linarith)
    have hmax_eps_nn : 0 ≤ max 1 (max |affineSlope A₀| 1) * ε_init :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hε_init_pos.le
    have hden_diff2 : |affineSlope B₁Q - affineSlope B₁P| ≤
        1 * (2 * (max 1 (max |affineSlope A₀| 1) * ε_init)) := by
      refine hden_diff.trans ?_
      rw [one_mul, one_mul]
      linarith [hmax_eps_nn]
    have ht_res := abs_div_sub_div_abs_le (bmax := 1) ha1_Q ha1_P (half_pos ha₀_init_pos)
      ha₀_init_pos ha1_P_le ht_num_le ht_diff_num hden_diff2 (by positivity)
    have hK_bd : K_init * (max 1 (max |affineSlope A₀| 1) * ε_init) ≤ ε₀ / 4 := by
      have h1 : ε_init ≤ ε₀ / (4 * K_init * max 1 (max |affineSlope A₀| 1)) := min_le_right _ _
      calc K_init * (max 1 (max |affineSlope A₀| 1) * ε_init)
          ≤ K_init * (max 1 (max |affineSlope A₀| 1) *
              (ε₀ / (4 * K_init * max 1 (max |affineSlope A₀| 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
              hK_init_pos.le
        _ = ε₀ / 4 := by
            have hm1 : max 1 (max |affineSlope A₀| 1) ≠ 0 := by positivity
            field_simp [hK_init_pos.ne', hm1]
    have hs_lt : |affineSlope B₂Q / affineSlope B₁Q - affineSlope B₂P / affineSlope B₁P| < rs0 := by
      have hle1 : K_init * (max 1 (max |affineSlope A₀| 1) * ε_init) ≤ ε₀ / 4 := hK_bd
      have hle2 : ε₀ ≤ rs0 := (min_le_left _ _).trans (min_le_left _ _)
      dsimp [K_init] at hle1
      linarith [hε₀_pos]
    have ht_lt : |(affineOffset B₂Q - affineOffset B₁Q) / affineSlope B₁Q -
        (affineOffset B₂P - affineOffset B₁P) / affineSlope B₁P| < rt0 := by
      have hle1 : K_init * (max 1 (max |affineSlope A₀| 1) * ε_init) ≤ ε₀ / 4 := hK_bd
      have hle2 : ε₀ ≤ rt0 := (min_le_left _ _).trans (min_le_right _ _)
      have h_mul : K_init * (2 * (max 1 (max |affineSlope A₀| 1) * ε_init)) ≤ ε₀ / 2 := by
        linarith
      dsimp [K_init] at h_mul
      linarith [hε₀_pos]
    let uQ₀ := affinePairMk B B'
      ((appendWord θ₀ w₀ hw₀, B₁Q), (appendWord θ'₀ w'₀ hw'₀, B₂Q))
    have hs_mem : (Φ uQ₀).2.2.1 ∈ U_s0 := by
      apply hrs0_sub
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, relativeHomeomorph_mk]
      change |affineSlope B₂Q / affineSlope B₁Q - z₀.2.2.1.1| < rs0
      have hz_s : z₀.2.2.1.1 = affineSlope B₂P / affineSlope B₁P := by
        dsimp [z₀]; rw [hv₀_eq]
      rwa [hz_s]
    have ht_mem : (Φ uQ₀).2.2.2 ∈ U_t0 := by
      apply hrt0_sub
      rw [Metric.mem_ball, Real.dist_eq, relativeHomeomorph_mk]
      change |(affineOffset B₂Q - affineOffset B₁Q) / affineSlope B₁Q - z₀.2.2.2| < rt0
      have hz_t : z₀.2.2.2 = (affineOffset B₂P - affineOffset B₁P) / affineSlope B₁P := by
        dsimp [z₀]; rw [hv₀_eq]
      rwa [hz_t]
    have hsym_mem : ((Φ uQ₀).1, (Φ uQ₀).2.1) ∈ U_sym0 := by
      have hz_sym' : (z₀.1, z₀.2.1) = (appendWord θ₀ w₀ hw₀, appendWord θ'₀ w'₀ hw'₀) := by
        dsimp [z₀]; rw [hv₀_eq]
      rw [relativeHomeomorph_mk]
      simpa [hz_sym'] using hz_sym0
    have hmem_O' : Φ uQ₀ ∈ O' :=
      hprod0 (Set.mk_mem_prod hsym_mem (hprod_num0 (Set.mk_mem_prod hs_mem ht_mem)))
    rcases hmem_O' with ⟨w_in, hw_in, hΦ⟩
    have hw_eq : uQ₀ = w_in := Φ.injective hΦ.symm
    change uQ₀ ∈ L
    rw [hw_eq]
    exact interior_subset hw_in
  have seq : ∀ k : ℕ, AffineStepState hB hB' θ₀ θ'₀ A₀ L k :=
    Nat.rec
      { len₁ := m₀
        len₂ := n₀
        len_ge := Nat.zero_le _
        w₁ := w₀
        w₂ := w'₀
        hw₁ := hw₀
        hw₂ := hw'₀
        mem_L := h_base_mem }
      (fun k st ↦ Classical.choice (hstep_all Q Q' hB hB' hQ_s hQ'_s θ₀ θ'₀ A₀ k st))
  -- Extract Cantor-set points `(x_k, y_k)` and show `|x_k - A₀ y_k| → 0`
  let x_seq : ℕ → ℝ := fun k ↦
    let u_k := Classical.choose
      (gQ.nonempty_cantorSetSlice_of_everyLetterOccurs hB_occ (seq k).w₁.last)
    gQ.wordInvBranch (seq k).w₁ u_k
  let y_seq : ℕ → ℝ := fun k ↦
    let v_k := Classical.choose
      (gQ'.nonempty_cantorSetSlice_of_everyLetterOccurs hB'_occ (seq k).w₂.last)
    gQ'.wordInvBranch (seq k).w₂ v_k
  have hx_mem : ∀ k : ℕ, x_seq k ∈ Q.cantorSet := fun k ↦ by
    let u_k := Classical.choose
      (gQ.nonempty_cantorSetSlice_of_everyLetterOccurs hB_occ (seq k).w₁.last)
    have hu_k : u_k ∈ gQ.cantorSetSlice (seq k).w₁.last :=
      Classical.choose_spec (gQ.nonempty_cantorSetSlice_of_everyLetterOccurs hB_occ (seq k).w₁.last)
    have hinv : (gQ.wordInvBranch (seq k).w₁ u_k, (seq k).w₁.head) ∈ gQ.cantorSet :=
      wordInvBranch_cantorSet_mem' gQ (seq k).w₁ ((gQ.mem_cantorSetSlice_iff _ _).mp hu_k)
    rw [← fst_image_toTypeSigmaExpandingMapOn_cantorSet Q hB]
    exact ⟨(x_seq k, (seq k).w₁.head), hinv, rfl⟩
  have hy_mem : ∀ k : ℕ, y_seq k ∈ Q'.cantorSet := fun k ↦ by
    let v_k := Classical.choose
      (gQ'.nonempty_cantorSetSlice_of_everyLetterOccurs hB'_occ (seq k).w₂.last)
    have hv_k : v_k ∈ gQ'.cantorSetSlice (seq k).w₂.last :=
      Classical.choose_spec
        (gQ'.nonempty_cantorSetSlice_of_everyLetterOccurs hB'_occ (seq k).w₂.last)
    have hinv : (gQ'.wordInvBranch (seq k).w₂ v_k, (seq k).w₂.head) ∈ gQ'.cantorSet :=
      wordInvBranch_cantorSet_mem' gQ' (seq k).w₂ ((gQ'.mem_cantorSetSlice_iff _ _).mp hv_k)
    rw [← fst_image_toTypeSigmaExpandingMapOn_cantorSet Q' hB']
    exact ⟨(y_seq k, (seq k).w₂.head), hinv, rfl⟩
  let ρ : ℝ := max U.cMin⁻¹ U'.cMin⁻¹
  have hρ_nn : 0 ≤ ρ :=
    le_trans (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)).le (le_max_left _ _)
  have hρ_lt : ρ < 1 := max_lt (inv_lt_one_of_one_lt₀ U.one_lt_cMin)
    (inv_lt_one_of_one_lt₀ U'.one_lt_cMin)
  let C₁ : ℝ := U.maxL / U.minL
  let C₂ : ℝ := |affineSlope A₀| * (U'.maxL / U'.minL)
  let C_sl : ℝ := max C₁ (C₂ / s0)
  have hC_sl_nn : 0 ≤ C_sl := by
    have := U.minL_pos; have := U.one_le_maxL
    exact le_trans (div_nonneg (by linarith) U.minL_pos.le) (le_max_left _ _)
  have hslope_bd : ∀ k : ℕ,
      |affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| ≤ C_sl * ρ ^ (k / 2) ∧
      |affineSlope (A₀ * (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹)| ≤
        (s1 + 1) * (C_sl * ρ ^ (k / 2)) := by
    intro k
    have hsl1_le : |affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| ≤
        C₁ * ρ ^ (seq k).len₁ := by
      rw [TypeSigmaExpandingMap.affineSlope_rescalingAffineEquiv_symm, abs_inv,
        gQ.abs_rescalingSlope, inv_div]
      have hlen : gQ.wordLength (seq k).w₁ ≤ ρ ^ (seq k).len₁ * U.maxL :=
        (hQ_U.wordLength_le (seq k).w₁).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)).le (le_max_left _ _) _)
            (by linarith [U.one_le_maxL]))
      have hd := div_le_div₀ (mul_nonneg (pow_nonneg hρ_nn _) (by linarith [U.one_le_maxL]))
        hlen U.minL_pos (hQ_U.1 (seq k).w₁.last).1
      calc gQ.wordLength (seq k).w₁ / gQ.baseLength (seq k).w₁.last
          ≤ (ρ ^ (seq k).len₁ * U.maxL) / U.minL := hd
        _ = C₁ * ρ ^ (seq k).len₁ := by dsimp [C₁]; ring
    have hsl2_le : |affineSlope (A₀ * (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹)| ≤
        C₂ * ρ ^ (seq k).len₂ := by
      rw [affineSlope_mul, abs_mul,
        TypeSigmaExpandingMap.affineSlope_rescalingAffineEquiv_symm, abs_inv,
        gQ'.abs_rescalingSlope, inv_div]
      have hlen : gQ'.wordLength (seq k).w₂ ≤ ρ ^ (seq k).len₂ * U'.maxL :=
        (hQ'_U.wordLength_le (seq k).w₂).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (inv_pos.mpr (zero_lt_one.trans U'.one_lt_cMin)).le (le_max_right _ _) _)
            (by linarith [U'.one_le_maxL]))
      have hd := div_le_div₀ (mul_nonneg (pow_nonneg hρ_nn _) (by linarith [U'.one_le_maxL]))
        hlen U'.minL_pos (hQ'_U.1 (seq k).w₂.last).1
      have hmul := mul_le_mul_of_nonneg_left hd (abs_nonneg (affineSlope A₀))
      calc |affineSlope A₀| * (gQ'.wordLength (seq k).w₂ / gQ'.baseLength (seq k).w₂.last)
          ≤ |affineSlope A₀| * (ρ ^ (seq k).len₂ * U'.maxL / U'.minL) := hmul
        _ = C₂ * ρ ^ (seq k).len₂ := by dsimp [C₂]; ring
    obtain ⟨hs_lo, hs_hi, _⟩ := h_bounds _ (seq k).mem_L
    rw [relativeHomeomorph_mk] at hs_lo hs_hi
    change s0 ≤ |affineSlope (A₀ * (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹) /
        affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| at hs_lo
    change |affineSlope (A₀ * (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹) /
        affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| ≤ s1 at hs_hi
    have h1_pos : 0 < |affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| :=
      abs_pos.mpr (affineSlope_ne_zero _)
    have h2_from_1 : |affineSlope (A₀ * (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹)| ≤
        s1 * |affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| := by
      rwa [abs_div, div_le_iff₀ h1_pos] at hs_hi
    have h1_from_2 : |affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| ≤
        |affineSlope (A₀ * (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹)| / s0 := by
      rw [abs_div, le_div_iff₀ h1_pos] at hs_lo
      exact (le_div_iff₀ hs0_pos).mpr (by linarith)
    have h_half : k / 2 ≤ (seq k).len₁ ∨ k / 2 ≤ (seq k).len₂ := by
      have hk := (seq k).len_ge; omega
    have hb1 : |affineSlope (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹| ≤ C_sl * ρ ^ (k / 2) := by
      rcases h_half with h1 | h2
      · have hp : ρ ^ (seq k).len₁ ≤ ρ ^ (k / 2) := pow_le_pow_of_le_one hρ_nn hρ_lt.le h1
        exact hsl1_le.trans (mul_le_mul (le_max_left _ _) hp (pow_nonneg hρ_nn _) hC_sl_nn)
      · have hp : ρ ^ (seq k).len₂ ≤ ρ ^ (k / 2) := pow_le_pow_of_le_one hρ_nn hρ_lt.le h2
        have h2b := hsl2_le.trans (mul_le_mul_of_nonneg_left hp (by dsimp [C₂]; positivity))
        exact h1_from_2.trans ((div_le_div_of_nonneg_right h2b hs0_pos.le).trans_eq
          (by ring) |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg hρ_nn _)))
    exact ⟨hb1, h2_from_1.trans (mul_le_mul (by linarith) hb1 (abs_nonneg _) (by positivity))⟩
  let C_tot : ℝ := U.maxL + U'.maxL + L_max + s1 * L'_max + t1
  have hC_tot_nn : 0 ≤ C_tot := by
    have := U.one_le_maxL; have := U'.one_le_maxL; have := baseAbsBound_pos P
    have := baseAbsBound_pos P'; dsimp [C_tot]; positivity
  have hdiff_bd : ∀ k : ℕ, |x_seq k - A₀ (y_seq k)| ≤
    (C_tot * (s1 + 2)) * (C_sl * ρ ^ (k / 2)) := by
    intro k
    let B₁ := (gQ.rescalingAffineEquiv (seq k).w₁)⁻¹
    let B₂ := A₀ * (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹
    let a₁ := gQ.baseLeft (seq k).w₁.last
    let a₂ := gQ'.baseLeft (seq k).w₂.last
    have hx_dist : |x_seq k - B₁ a₁| ≤ gQ.wordLength (seq k).w₁ := by
      rw [rescalingAffineEquiv_symm_baseLeft gQ (seq k).w₁]
      let u_k := Classical.choose (gQ.nonempty_cantorSetSlice_of_everyLetterOccurs hB_occ
        (seq k).w₁.last)
      have hu_k : u_k ∈ gQ.cantorSetSlice (seq k).w₁.last :=
        Classical.choose_spec (gQ.nonempty_cantorSetSlice_of_everyLetterOccurs hB_occ
          (seq k).w₁.last)
      have h1 : x_seq k ∈ gQ.wordInterval (seq k).w₁ :=
        ⟨u_k, gQ.cantorSetSlice_subset_baseInterval _ hu_k, rfl⟩
      have h2 : gQ.wordInvBranch (seq k).w₁ a₁ ∈ gQ.wordInterval (seq k).w₁ :=
        ⟨a₁, left_mem_Icc.mpr (gQ.lt_base _).le, rfl⟩
      rw [gQ.wordInterval_eq_Icc] at h1 h2
      rw [TypeSigmaExpandingMap.wordLength_def]
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hy_dist : |A₀ (y_seq k) - B₂ a₂| ≤ |affineSlope A₀| * gQ'.wordLength (seq k).w₂ := by
      have hsub : A₀ (y_seq k) - B₂ a₂ =
          affineSlope A₀ * (y_seq k - (gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹ a₂) := by
        change A₀ (y_seq k) - A₀ ((gQ'.rescalingAffineEquiv (seq k).w₂)⁻¹ a₂) = _
        rw [affineEquiv_apply_eq A₀, affineEquiv_apply_eq A₀]; ring
      rw [hsub, abs_mul, rescalingAffineEquiv_symm_baseLeft gQ' (seq k).w₂]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      let v_k := Classical.choose (gQ'.nonempty_cantorSetSlice_of_everyLetterOccurs hB'_occ
        (seq k).w₂.last)
      have hv_k : v_k ∈ gQ'.cantorSetSlice (seq k).w₂.last :=
        Classical.choose_spec (gQ'.nonempty_cantorSetSlice_of_everyLetterOccurs hB'_occ
          (seq k).w₂.last)
      have h1 : y_seq k ∈ gQ'.wordInterval (seq k).w₂ :=
        ⟨v_k, gQ'.cantorSetSlice_subset_baseInterval _ hv_k, rfl⟩
      have h2 : gQ'.wordInvBranch (seq k).w₂ a₂ ∈ gQ'.wordInterval (seq k).w₂ :=
        ⟨a₂, left_mem_Icc.mpr (gQ'.lt_base _).le, rfl⟩
      rw [gQ'.wordInterval_eq_Icc] at h1 h2
      rw [TypeSigmaExpandingMap.wordLength_def]
      exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have hx_len : gQ.wordLength (seq k).w₁ ≤ |affineSlope B₁| * U.maxL := by
      have h_sl : |affineSlope B₁| = gQ.wordLength (seq k).w₁ / gQ.baseLength (seq k).w₁.last := by
        dsimp [B₁]
        exact gQ.abs_affineSlope_rescalingAffineEquiv_symm (seq k).w₁
      rw [h_sl, div_mul_comm]
      exact le_mul_of_one_le_left (gQ.wordLength_pos (seq k).w₁).le
        ((one_le_div (gQ.baseLength_pos (seq k).w₁.last)).mpr (hQ_U.1 (seq k).w₁.last).2)
    have hy_len : |affineSlope A₀| * gQ'.wordLength (seq k).w₂ ≤ |affineSlope B₂| * U'.maxL := by
      have h_sl : |affineSlope B₂| = |affineSlope A₀| *
          (gQ'.wordLength (seq k).w₂ / gQ'.baseLength (seq k).w₂.last) := by
        dsimp [B₂]
        rw [affineSlope_mul, abs_mul, gQ'.abs_affineSlope_rescalingAffineEquiv_symm (seq k).w₂]
        rfl
      rw [h_sl, mul_assoc, div_mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact le_mul_of_one_le_left (gQ'.wordLength_pos (seq k).w₂).le
        ((one_le_div (gQ'.baseLength_pos (seq k).w₂.last)).mpr (hQ'_U.1 (seq k).w₂.last).2)
    have hb_bd := hslope_bd k
    have h_mid2 : |B₁ a₁ - B₂ a₂| ≤ |affineSlope B₁| * (L_max + 1 + s1 * (L'_max + 1) + t1) := by
      have heq : B₁ a₁ - B₂ a₂ = affineSlope B₁ *
          (a₁ - (affineSlope B₂ / affineSlope B₁ * a₂ +
            (affineOffset B₂ - affineOffset B₁) / affineSlope B₁)) := by
        rw [affineEquiv_apply_eq B₁ a₁, affineEquiv_apply_eq B₂ a₂]
        field_simp [affineSlope_ne_zero B₁]; ring
      rw [heq, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      obtain ⟨_, hs1_k, ht1_k⟩ := h_bounds _ (seq k).mem_L
      rw [relativeHomeomorph_mk] at hs1_k ht1_k
      change |affineSlope B₂ / affineSlope B₁| ≤ s1 at hs1_k
      change |(affineOffset B₂ - affineOffset B₁) / affineSlope B₁| ≤ t1 at ht1_k
      have ha1_bd : |a₁| ≤ L_max + 1 := by
        have hP_bd := (abs_endpoints_le_baseAbsBound P (seq k).w₁.last).1
        have hQ_sub : |a₁ - P.leftEnd (seq k).w₁.last| < δ := by
          dsimp [a₁]; rw [toTypeSigmaExpandingMapOn_baseLeft]; exact (hQ.1 (seq k).w₁.last).1
        have htr := abs_sub_le a₁ (P.leftEnd (seq k).w₁.last) 0
        rw [sub_zero, sub_zero] at htr; linarith
      have ha2_bd : |a₂| ≤ L'_max + 1 := by
        have hP'_bd := (abs_endpoints_le_baseAbsBound P' (seq k).w₂.last).1
        have hQ'_sub : |a₂ - P'.leftEnd (seq k).w₂.last| < δ := by
          dsimp [a₂]; rw [toTypeSigmaExpandingMapOn_baseLeft]; exact (hQ'.1 (seq k).w₂.last).1
        have htr := abs_sub_le a₂ (P'.leftEnd (seq k).w₂.last) 0
        rw [sub_zero, sub_zero] at htr; linarith
      have h1 : |affineSlope B₂ / affineSlope B₁ * a₂| ≤ s1 * (L'_max + 1) := by
        rw [abs_mul]; exact mul_le_mul hs1_k ha2_bd (abs_nonneg _) (by linarith)
      exact (abs_sub _ _).trans
        ((add_le_add ha1_bd ((abs_add_le _ _).trans (add_le_add h1 ht1_k))).trans_eq (by ring))
    have htri : |x_seq k - A₀ (y_seq k)| ≤
        |x_seq k - B₁ a₁| + (|B₁ a₁ - B₂ a₂| + |A₀ (y_seq k) - B₂ a₂|) :=
      (abs_sub_le (x_seq k) (B₁ a₁) (A₀ (y_seq k))).trans
        (add_le_add le_rfl ((abs_sub_le (B₁ a₁) (B₂ a₂) (A₀ (y_seq k))).trans
          (add_le_add le_rfl (by rw [abs_sub_comm]))))
    have h_mid_nn : 0 ≤ L_max + 1 + s1 * (L'_max + 1) + t1 := by
      have := baseAbsBound_pos P; have := baseAbsBound_pos P'; dsimp [L_max, L'_max]
      positivity
    have hsum_bd : |x_seq k - A₀ (y_seq k)| ≤
        (U.maxL + (L_max + 1 + s1 * (L'_max + 1) + t1)) * (C_sl * ρ ^ (k / 2)) +
        U'.maxL * ((s1 + 1) * (C_sl * ρ ^ (k / 2))) := by
      have h1 := hx_dist.trans (hx_len.trans (mul_le_mul_of_nonneg_right hb_bd.1
        (by linarith [U.one_le_maxL])))
      have h2 := hy_dist.trans (hy_len.trans (mul_le_mul_of_nonneg_right hb_bd.2
        (by linarith [U'.one_le_maxL])))
      have h3 := h_mid2.trans (mul_le_mul_of_nonneg_right hb_bd.1 h_mid_nn)
      linarith
    have hC_rhs : (U.maxL + (L_max + 1 + s1 * (L'_max + 1) + t1)) * (C_sl * ρ ^ (k / 2)) +
        U'.maxL * ((s1 + 1) * (C_sl * ρ ^ (k / 2))) ≤
        (C_tot * (s1 + 2)) * (C_sl * ρ ^ (k / 2)) := by
      have hrnn : 0 ≤ C_sl * ρ ^ (k / 2) := mul_nonneg hC_sl_nn (pow_nonneg hρ_nn _)
      have heq1 : (U.maxL + (L_max + 1 + s1 * (L'_max + 1) + t1)) * (C_sl * ρ ^ (k / 2)) +
          U'.maxL * ((s1 + 1) * (C_sl * ρ ^ (k / 2))) =
          (U.maxL + L_max + 1 + s1 * L'_max + s1 + t1 + U'.maxL * (s1 + 1)) *
            (C_sl * ρ ^ (k / 2)) := by ring
      rw [heq1]
      refine mul_le_mul_of_nonneg_right ?_ hrnn
      dsimp [C_tot]
      have hL1 : 1 ≤ L_max := one_le_baseAbsBound P
      have hL'0 : 0 ≤ L'_max := (baseAbsBound_pos P').le
      have hu1 : U.maxL ≤ U.maxL * (s1 + 2) :=
        le_mul_of_one_le_right (by linarith [U.one_le_maxL]) (by linarith [hs1_pos])
      have hu2 : U'.maxL * (s1 + 1) ≤ U'.maxL * (s1 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [U'.one_le_maxL])
      have hl : L_max + s1 + 1 ≤ L_max * (s1 + 2) := by
        have h_mul : 1 * s1 ≤ L_max * s1 := mul_le_mul_of_nonneg_right hL1 hs1_pos.le
        linarith
      have hprod : s1 * L'_max ≤ (s1 * L'_max) * (s1 + 2) :=
        le_mul_of_one_le_right (mul_nonneg hs1_pos.le hL'0) (by linarith [hs1_pos])
      have ht : t1 ≤ t1 * (s1 + 2) :=
        le_mul_of_one_le_right ht1_nn (by linarith [hs1_pos])
      linarith
    exact hsum_bd.trans hC_rhs
  have hcomp_prod : IsCompact (Q.cantorSet ×ˢ Q'.cantorSet) :=
    Q.isCantorSet.isCompact.prod Q'.isCantorSet.isCompact
  obtain ⟨z, hz_mem, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_prod.tendsto_subseq (fun k ↦ Set.mk_mem_prod (hx_mem k) (hy_mem k))
  have hzero : Tendsto (fun k : ℕ ↦ x_seq (φ k) - A₀ (y_seq (φ k))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (C_tot * (s1 + 2)) * (C_sl * ρ ^ (φ k / 2))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun k : ℕ ↦ φ k / 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun m ↦ ⟨2 * m, fun k hk ↦
          (Nat.le_div_iff_mul_le (by norm_num)).mpr
            ((mul_comm m 2).le.trans (hk.trans (hφ_mono.id_le k)))⟩
      simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).comp hdiv).const_mul
        C_sl).const_mul (C_tot * (s1 + 2))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa [Real.norm_eq_abs] using hdiff_bd (φ k)) hpow)
  have hz_diff : Tendsto (fun k : ℕ ↦ x_seq (φ k) - A₀ (y_seq (φ k))) atTop (𝓝 (z.1 - A₀ z.2)) :=
    (continuous_fst.tendsto z |>.comp hφ_lim).sub
      ((A₀.continuous_of_finiteDimensional.tendsto z.2).comp
        (continuous_snd.tendsto z |>.comp hφ_lim))
  have hz_eq : z.1 = A₀ z.2 := sub_eq_zero.mp (tendsto_nhds_unique hz_diff hzero)
  exact ⟨z.1, hz_mem.1, z.2, hz_mem.2, hz_eq⟩

/-- **Stable intersection bridge** (`H.tex`, lines 262–265, Proposition 1): if `P` and `P'` are
affine regular Cantor presentations, `L` is a recurrent compact set for `(P, P')`, and
`((θ₀, 1), (θ'₀, 1))` maps by `(w₀, w'₀)` into `interior L`, then `HasStableIntersection P P'`. -/
theorem hasStableIntersection_of_isRecurrentCompact_of_isAffine {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (hP_aff : P.IsAffine) (hP'_aff : P'.IsAffine)
    (hB_occ : EveryLetterOccurs (presentationTransitions P))
    (hB'_occ : EveryLetterOccurs (presentationTransitions P'))
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    (hL : IsRecurrentCompact P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap L)
    (θ₀ : LeftShiftSpace (presentationTransitions P))
    (θ'₀ : LeftShiftSpace (presentationTransitions P')) {m₀ n₀ : ℕ}
    (w₀ : AdmissibleWord (presentationTransitions P) m₀)
    (w'₀ : AdmissibleWord (presentationTransitions P') n₀)
    (hw₀ : w₀.head = thetaZero θ₀) (hw'₀ : w'₀.head = thetaZero θ'₀)
    (h_init : quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap
      (affinePairMk _ _ ((θ₀, 1), (θ'₀, 1))) w₀ w'₀
      (by simpa [leftShiftProj_mk] using hw₀)
      (by simpa [rightShiftProj_mk] using hw'₀) ∈ interior L) :
    HasStableIntersection P P' := by
  obtain ⟨δ, hδ, hint⟩ :=
    hasStableAffineIntersection_of_isRecurrentCompact_of_isAffine P P' hP_aff hP'_aff hB_occ hB'_occ
      hL θ₀ θ'₀ 1 w₀ w'₀ hw₀ hw'₀ h_init
  refine ⟨δ, hδ, fun Q Q' hQ hQ' ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hint Q Q' hQ hQ'
  rw [AffineEquiv.coe_one, id_eq] at hxy
  exact ⟨x, hx, hxy ▸ hy⟩

end AffineIntersectionBridge

end Papers.arxiv_1306_5879
