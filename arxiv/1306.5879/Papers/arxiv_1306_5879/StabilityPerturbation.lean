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

public import Papers.arxiv_1306_5879.TransitionInvariance

import Mathlib.Tactic

/-!
# Uniform Perturbation Estimates for Limit Geometries and Renormalization

This module proves uniform $C^{1+\varepsilon}$ perturbation convergence for word inverse branches,
approximate word geometries, limit geometries $k^{\underline{\theta}}$, inverse affine rescalings
$B(\underline{w})^{-1}$, unit-base word renormalizations $T_{\underline{w}}(\underline{\theta},
\mathrm{id})$, and relative quotient renormalization steps `quotientRenormWord`.

## Main declarations

* `Papers.arxiv_1306_5879.exists_isClose_approxWordGeom_uniform`,
  `Papers.arxiv_1306_5879.exists_isClose_limitGeom_uniform`: uniform perturbation convergence
  of `approxWordGeom` and `limitGeom` across all words of a given length and cylinder suffixes.
* `Papers.arxiv_1306_5879.exists_isClose_rescalingAffineEquiv_inv_uniform`: uniform slope and
  offset closeness of `(gQ.rescalingAffineEquiv w)⁻¹` across all words of all lengths.
* `Papers.arxiv_1306_5879.UniformPerturbBounds.SatisfiedBy.abs_affineSlope_renormWord_ge`,
  `Papers.arxiv_1306_5879.UniformPerturbBounds.SatisfiedBy.abs_affineSlope_renormWord_le`,
  `Papers.arxiv_1306_5879.exists_isClose_renormWord_one_uniform`: uniform slope bounds and
  perturbation closeness for `(g.renormWord (θ, 1) w hw).2`.
* `Papers.arxiv_1306_5879.exists_isClose_quotientRenormWord_uniform`: uniform convergence of
  `quotientRenormWord` on bounded `(s, t)` regions of `AffinePairQuotient`.

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 262–265, Proposition 1): continuous dependence of limit
  geometries and induced renormalization maps on $C^{1+\varepsilon}$ regular Cantor presentations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

section WordAndLimitConvergence

private lemma isCloseRegularCantor_mono {r : ℕ} {P Q : RegularCantorPresentation r} {δ δ₀ : ℝ}
    (hQ : IsCloseRegularCantor P Q δ) (hδ : δ ≤ δ₀) :
    IsCloseRegularCantor P Q δ₀ :=
  ⟨fun i ↦ ⟨(hQ.1 i).1.trans_le hδ, (hQ.1 i).2.trans_le hδ⟩,
    hQ.2.1.trans_le hδ, hQ.2.2.1.trans_le hδ,
    fun i ↦ ⟨(hQ.2.2.2 i).1, fun x hx ↦
      ⟨((hQ.2.2.2 i).2 x hx).1.trans_le hδ, ((hQ.2.2.2 i).2 x hx).2.trans_le hδ⟩⟩⟩

private lemma abs_wordInvBranch_sub_le {r : ℕ} {P Q : RegularCantorPresentation r}
    {η₀ cMin MMax δ : ℝ} (hcMin : 1 < cMin) (hδ : 0 ≤ δ)
    (hW_mvt : ∀ i : Fin r, ∀ u ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
      ∀ v ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
        cMin * |u - v| ≤ |P.expandingMap u - P.expandingMap v| ∧
        |P.expandingMap u - P.expandingMap v| ≤ MMax * |u - v|)
    (hQ : IsCloseRegularCantor P Q δ)
    (hQ_subW : ∀ i : Fin r, Q.markovInterval i ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀))
    (hP_subW : ∀ i : Fin r, P.markovInterval i ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀))
    (hB : presentationTransitions Q = presentationTransitions P) :
    ∀ {n : ℕ} (w : AdmissibleWord (presentationTransitions P) n) {x y : ℝ},
      x ∈ (toTypeSigmaExpandingMapOn Q hB).baseInterval w.last →
      y ∈ P.toTypeSigmaExpandingMap.baseInterval w.last →
      |(toTypeSigmaExpandingMapOn Q hB).wordInvBranch w x -
          P.toTypeSigmaExpandingMap.wordInvBranch w y| ≤
        (cMin⁻¹ / (1 - cMin⁻¹)) * δ + (cMin⁻¹) ^ n * |x - y| := by
  let gQ := toTypeSigmaExpandingMapOn Q hB
  let gP := P.toTypeSigmaExpandingMap
  have hc_pos : 0 < cMin := zero_lt_one.trans hcMin
  have hlam_pos : 0 < cMin⁻¹ := inv_pos.mpr hc_pos
  have hlam_lt : cMin⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcMin
  have hone_step : ∀ (e : presentationTransitions P) {u v : ℝ},
      u ∈ gQ.baseInterval e.1.2 → v ∈ gP.baseInterval e.1.2 →
      |gQ.invBranch e u - gP.invBranch e v| ≤ cMin⁻¹ * (δ + |u - v|) := fun e u v hu hv ↦ by
    have hu' : u ∈ Q.markovInterval e.1.2 := by
      rwa [← toTypeSigmaExpandingMapOn_baseInterval Q hB]
    have hv' : v ∈ P.markovInterval e.1.2 := by
      rwa [← P.toTypeSigmaExpandingMap_baseInterval]
    obtain ⟨hQu, htQ⟩ := invBranch_toTypeSigmaExpandingMapOn_spec hB e hu'
    obtain ⟨hPv, htP⟩ := invBranch_toTypeSigmaExpandingMapOn_spec rfl e hv'
    rw [toTypeSigmaExpandingMapOn_rfl] at hPv htP
    have hdiff_QP : |Q.expandingMap (gQ.invBranch e u) - P.expandingMap (gQ.invBranch e u)| < δ :=
      ((hQ.2.2.2 e.1.1).2 _ htQ).1
    have hmvt := (hW_mvt e.1.1 _ (hQ_subW e.1.1 htQ) _ (hP_subW e.1.1 htP)).1
    have hbd : |P.expandingMap (gQ.invBranch e u) - P.expandingMap (gP.invBranch e v)| ≤
        δ + |u - v| := by
      rw [hPv]
      have heq : P.expandingMap (gQ.invBranch e u) - v =
          (P.expandingMap (gQ.invBranch e u) - Q.expandingMap (gQ.invBranch e u)) + (u - v) := by
        rw [hQu]; ring
      rw [heq]
      have hdiff' : |P.expandingMap (gQ.invBranch e u) - Q.expandingMap (gQ.invBranch e u)| <
          δ := by
        rw [abs_sub_comm]; exact hdiff_QP
      exact (abs_add_le _ _).trans (by linarith)
    exact (le_inv_mul_iff₀ hc_pos).mpr (hmvt.trans hbd)
  intro n
  induction n with
  | zero =>
    intro w x y _ _
    simp only [TypeSigmaExpandingMap.wordInvBranch_zero_apply, pow_zero, one_mul]
    have hCnn : 0 ≤ cMin⁻¹ / (1 - cMin⁻¹) * δ :=
      mul_nonneg (div_nonneg hlam_pos.le (sub_pos.mpr hlam_lt).le) hδ
    linarith
  | succ k ih =>
    intro w x y hx hy
    rw [TypeSigmaExpandingMap.wordInvBranch_succ_apply,
      TypeSigmaExpandingMap.wordInvBranch_succ_apply]
    let e : presentationTransitions P := ⟨(w 0, w 1), w.step_mem 0⟩
    have hxt : gQ.wordInvBranch w.tail x ∈ gQ.baseInterval e.1.2 := by
      simpa only [e, AdmissibleWord.tail_head] using
        gQ.mapsTo_wordInvBranch w.tail (by simpa only [AdmissibleWord.tail_last] using hx)
    have hyt : gP.wordInvBranch w.tail y ∈ gP.baseInterval e.1.2 := by
      simpa only [e, AdmissibleWord.tail_head] using
        gP.mapsTo_wordInvBranch w.tail (by simpa only [AdmissibleWord.tail_last] using hy)
    have h1 := hone_step e hxt hyt
    have h2 := ih w.tail (by simpa only [AdmissibleWord.tail_last] using hx)
      (by simpa only [AdmissibleWord.tail_last] using hy)
    have hsum : cMin⁻¹ * (1 + cMin⁻¹ / (1 - cMin⁻¹)) = cMin⁻¹ / (1 - cMin⁻¹) := by
      have hne : 1 - cMin⁻¹ ≠ 0 := (sub_pos.mpr hlam_lt).ne'
      field_simp [hne]; ring
    calc
      |gQ.invBranch e (gQ.wordInvBranch w.tail x) - gP.invBranch e (gP.wordInvBranch w.tail y)|
        ≤ cMin⁻¹ * (δ + |gQ.wordInvBranch w.tail x - gP.wordInvBranch w.tail y|) := h1
      _ ≤ cMin⁻¹ * (δ + (cMin⁻¹ / (1 - cMin⁻¹) * δ + (cMin⁻¹) ^ k * |x - y|)) :=
          mul_le_mul_of_nonneg_left (by gcongr) hlam_pos.le
      _ = (cMin⁻¹ / (1 - cMin⁻¹)) * δ + (cMin⁻¹) ^ (k + 1) * |x - y| := by
          rw [pow_succ']; nlinarith [hsum]

private lemma approxWordGeom_eq_div {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}
    (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) (x : ℝ) :
    g.approxWordGeom w x = g.baseLeft w.last + g.baseLength w.last *
      ((g.wordInvBranch w x - g.wordInvBranch w (g.baseLeft w.last)) /
        (g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last))) := by
  rw [TypeSigmaExpandingMap.approxWordGeom_def, TypeSigmaExpandingMap.rescalingAffine_apply,
    TypeSigmaExpandingMap.rescalingSlope_def]
  ring

private lemma abs_wordInvBranch_diff_div_le_one {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n)
    {y : ℝ} (hy : y ∈ g.baseInterval w.last) :
    |(g.wordInvBranch w y - g.wordInvBranch w (g.baseLeft w.last)) /
        (g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last))| ≤ 1 := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base _).le
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr hle
  have hR : g.baseRight w.last ∈ g.baseInterval w.last := right_mem_Icc.mpr hle
  have hden_ne : g.wordInvBranch w (g.baseRight w.last) -
      g.wordInvBranch w (g.baseLeft w.last) ≠ 0 := by
    intro h0
    exact (g.lt_base w.last).ne
      (g.injOn_wordInvBranch w hR hL (sub_eq_zero.mp h0)).symm
  have hnum_le : |g.wordInvBranch w y - g.wordInvBranch w (g.baseLeft w.last)| ≤
      |g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last)| := by
    rcases g.strictMonoOn_or_strictAntiOn_wordInvBranch w with hm | ha
    · have h1 := hm.monotoneOn hL hy hy.1
      have h2 := hm.monotoneOn hy hR hy.2
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
      linarith
    · have h1 := ha.antitoneOn hL hy hy.1
      have h2 := ha.antitoneOn hy hR hy.2
      rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h2.trans h1))]
      linarith
  rw [abs_div]
  exact div_le_one_of_le₀ hnum_le (abs_nonneg _)

private lemma markovInterval_subset_thickening {r : ℕ} (P : RegularCantorPresentation r)
    {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (i : Fin r) :
    P.markovInterval i ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀) := fun _ hx ↦ by
  rw [RegularCantorPresentation.markovInterval_apply] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma inv_sub_one_pos_of_one_lt {c : ℝ} (hc : 1 < c) :
    0 < c⁻¹ / (1 - c⁻¹) + 1 := by
  have h1 : 0 < c⁻¹ := inv_pos.mpr (zero_lt_one.trans hc)
  have h2 : 0 < 1 - c⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
  positivity

private lemma wordInvBranch_endpoints_sub_le {r : ℕ} {P Q : RegularCantorPresentation r}
    {η₀ cMin MMax δ : ℝ} (hcMin : 1 < cMin) (hδ : 0 ≤ δ)
    (hW_mvt : ∀ i : Fin r, ∀ u ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
      ∀ v ∈ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀),
        cMin * |u - v| ≤ |P.expandingMap u - P.expandingMap v| ∧
        |P.expandingMap u - P.expandingMap v| ≤ MMax * |u - v|)
    (hQ : IsCloseRegularCantor P Q δ)
    (hQ_subW : ∀ i : Fin r, Q.markovInterval i ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀))
    (hP_subW : ∀ i : Fin r, P.markovInterval i ⊆ Set.Icc (P.leftEnd i - η₀) (P.rightEnd i + η₀))
    (hB : presentationTransitions Q = presentationTransitions P)
    {n : ℕ} (w : AdmissibleWord (presentationTransitions P) n) :
    let gQ := toTypeSigmaExpandingMapOn Q hB
    let gP := P.toTypeSigmaExpandingMap
    let C_inv := cMin⁻¹ / (1 - cMin⁻¹) + 1
    |gQ.wordInvBranch w (gQ.baseLeft w.last) -
        gP.wordInvBranch w (gP.baseLeft w.last)| ≤ C_inv * δ ∧
      |gQ.wordInvBranch w (gQ.baseRight w.last) -
        gP.wordInvBranch w (gP.baseRight w.last)| ≤ C_inv * δ := by
  let gQ := toTypeSigmaExpandingMapOn Q hB
  let gP := P.toTypeSigmaExpandingMap
  let C_inv := cMin⁻¹ / (1 - cMin⁻¹) + 1
  have hlam_pow_le : (cMin⁻¹) ^ n ≤ 1 :=
    pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans hcMin)).le (inv_lt_one_of_one_lt₀ hcMin).le
  constructor
  · have hL_Q : gQ.baseLeft w.last ∈ gQ.baseInterval w.last := left_mem_Icc.mpr (gQ.lt_base _).le
    have hL_P : gP.baseLeft w.last ∈ gP.baseInterval w.last := left_mem_Icc.mpr (gP.lt_base _).le
    have hLL : |gQ.baseLeft w.last - gP.baseLeft w.last| < δ := by
      rw [toTypeSigmaExpandingMapOn_baseLeft Q hB, P.toTypeSigmaExpandingMap_baseLeft]
      exact (hQ.1 w.last).1
    refine (abs_wordInvBranch_sub_le hcMin hδ hW_mvt hQ hQ_subW hP_subW hB w hL_Q hL_P).trans ?_
    have h1 : (cMin⁻¹) ^ n * |gQ.baseLeft w.last - gP.baseLeft w.last| ≤ δ :=
      (mul_le_mul hlam_pow_le hLL.le (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl h1
  · have hR_Q : gQ.baseRight w.last ∈ gQ.baseInterval w.last := right_mem_Icc.mpr (gQ.lt_base _).le
    have hR_P : gP.baseRight w.last ∈ gP.baseInterval w.last := right_mem_Icc.mpr (gP.lt_base _).le
    have hRR : |gQ.baseRight w.last - gP.baseRight w.last| < δ := by
      rw [toTypeSigmaExpandingMapOn_baseRight Q hB, P.toTypeSigmaExpandingMap_baseRight]
      exact (hQ.1 w.last).2
    refine (abs_wordInvBranch_sub_le hcMin hδ hW_mvt hQ hQ_subW hP_subW hB w hR_Q hR_P).trans ?_
    have h1 : (cMin⁻¹) ^ n * |gQ.baseRight w.last - gP.baseRight w.last| ≤ δ :=
      (mul_le_mul hlam_pow_le hRR.le (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
    rw [add_mul, one_mul]
    exact add_le_add le_rfl h1

/-- Uniform convergence of `approxWordGeom` across all words of a fixed length `n`. -/
theorem exists_isClose_approxWordGeom_uniform {r : ℕ} (P : RegularCantorPresentation r)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ →
      ∃ hB : presentationTransitions Q = presentationTransitions P,
        ∀ (w : AdmissibleWord (presentationTransitions P) n) {x y : ℝ},
          x ∈ (toTypeSigmaExpandingMapOn Q hB).baseInterval w.last →
          y ∈ P.toTypeSigmaExpandingMap.baseInterval w.last →
          |x - y| < δ →
            |(toTypeSigmaExpandingMapOn Q hB).approxWordGeom w x -
                P.toTypeSigmaExpandingMap.approxWordGeom w y| < ε := by
  obtain ⟨η₀, U, δ₀, hη₀_pos, hδ₀_pos, _, hW_mvt, hClose⟩ :=
    exists_thickening_uniform_bounds P
  let gP := P.toTypeSigmaExpandingMap
  let C_inv : ℝ := U.cMin⁻¹ / (1 - U.cMin⁻¹) + 1
  have hC_inv_pos : 0 < C_inv := inv_sub_one_pos_of_one_lt U.one_lt_cMin
  let d_min : ℝ := gP.minContractionRate ^ n * gP.minBaseLength
  have hd_min_pos : 0 < d_min :=
    mul_pos (pow_pos gP.minContractionRate_pos n) gP.minBaseLength_pos
  let C_quo : ℝ := (2 * U.maxL) / (d_min / 2 * d_min) * (2 * C_inv)
  have hC_quo_pos : 0 < C_quo := by
    have := U.one_le_maxL; dsimp [C_quo]; positivity
  let E_scale : ℝ := 3 + U.maxL * C_quo
  have hE_scale_pos : 0 < E_scale := by
    have := U.one_le_maxL; dsimp [E_scale]; positivity
  let δ := min δ₀ (min (d_min / (4 * C_inv)) (ε / (2 * E_scale)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun Q hQ ↦ ?_⟩
  obtain ⟨hB, hQ_subW, _⟩ := hClose Q (isCloseRegularCantor_mono hQ (min_le_left _ _))
  refine ⟨hB, fun w x y hx hy hxy ↦ ?_⟩
  let gQ := toTypeSigmaExpandingMapOn Q hB
  have hP_subW := fun i ↦ markovInterval_subset_thickening P hη₀_pos.le i
  have hP_U : U.SatisfiedBy gP := (hClose P (IsCloseRegularCantor.refl P hδ₀_pos)).2.2
  have hlam_pow_le : (U.cMin⁻¹) ^ n ≤ 1 :=
    pow_le_one₀ (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)).le
      (inv_lt_one_of_one_lt₀ U.one_lt_cMin).le
  have hxy_inv : |gQ.wordInvBranch w x - gP.wordInvBranch w y| ≤ C_inv * δ := by
    refine (abs_wordInvBranch_sub_le U.one_lt_cMin hδ_pos.le hW_mvt hQ
      hQ_subW hP_subW hB w hx hy).trans ?_
    have h1 : (U.cMin⁻¹) ^ n * |x - y| ≤ 1 * δ :=
      mul_le_mul hlam_pow_le hxy.le (abs_nonneg _) zero_le_one
    dsimp [C_inv]; linarith
  obtain ⟨hL_inv, hR_inv⟩ := wordInvBranch_endpoints_sub_le U.one_lt_cMin hδ_pos.le hW_mvt hQ
    hQ_subW hP_subW hB w
  let numQ := gQ.wordInvBranch w x - gQ.wordInvBranch w (gQ.baseLeft w.last)
  let denQ := gQ.wordInvBranch w (gQ.baseRight w.last) - gQ.wordInvBranch w (gQ.baseLeft w.last)
  let numP := gP.wordInvBranch w y - gP.wordInvBranch w (gP.baseLeft w.last)
  let denP := gP.wordInvBranch w (gP.baseRight w.last) - gP.wordInvBranch w (gP.baseLeft w.last)
  have hnum_diff : |numQ - numP| ≤ 2 * (C_inv * δ) := by
    have heq : numQ - numP = (gQ.wordInvBranch w x - gP.wordInvBranch w y) -
        (gQ.wordInvBranch w (gQ.baseLeft w.last) - gP.wordInvBranch w (gP.baseLeft w.last)) := by
      dsimp [numQ, numP]; ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  have hden_diff : |denQ - denP| ≤ 2 * (C_inv * δ) := by
    have heq : denQ - denP = (gQ.wordInvBranch w (gQ.baseRight w.last) -
          gP.wordInvBranch w (gP.baseRight w.last)) -
        (gQ.wordInvBranch w (gQ.baseLeft w.last) - gP.wordInvBranch w (gP.baseLeft w.last)) := by
      dsimp [denQ, denP]; ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  have hdenP_ge : d_min ≤ |denP| := by
    rw [← gP.wordLength_eq_abs_sub w]; exact gP.wordLength_pos_lower_bound w
  have hdenP_le : |denP| ≤ U.maxL := by
    rw [← gP.wordLength_eq_abs_sub w]
    have hpow : gP.contractionRate ^ n ≤ 1 :=
      pow_le_one₀ gP.contractionRate_pos.le gP.contractionRate_lt_one.le
    exact (gP.wordLength_le_geometric w).trans
      ((mul_le_of_le_one_left gP.maxBaseLength_pos.le hpow).trans hP_U.maxBaseLength_le)
  have hnumP_le : |numP| ≤ U.maxL := by
    have hyw : gP.wordInvBranch w y ∈ gP.wordInterval w := Set.mem_image_of_mem _ hy
    have hLw : gP.wordInvBranch w (gP.baseLeft w.last) ∈ gP.wordInterval w :=
      Set.mem_image_of_mem _ (left_mem_Icc.mpr (gP.lt_base _).le)
    rw [gP.wordInterval_eq_Icc w] at hyw hLw
    have hlen_bd : gP.wordRight w - gP.wordLeft w ≤ U.maxL := by
      rw [← TypeSigmaExpandingMap.wordLength_def]
      simpa [denP, gP.wordLength_eq_abs_sub w] using hdenP_le
    exact (abs_le.mpr ⟨by linarith [hyw.1, hLw.2], by linarith [hyw.2, hLw.1]⟩).trans hlen_bd
  have h2Cδ : 2 * (C_inv * δ) ≤ d_min / 2 := by
    have hδ_le : δ ≤ d_min / (4 * C_inv) := (min_le_right _ _).trans (min_le_left _ _)
    calc 2 * (C_inv * δ) ≤ 2 * (C_inv * (d_min / (4 * C_inv))) := by
          have := mul_le_mul_of_nonneg_left hδ_le hC_inv_pos.le; linarith
      _ = d_min / 2 := by field_simp [hC_inv_pos.ne']; norm_num
  have hdenQ_ge : d_min / 2 ≤ |denQ| := by
    have h := abs_sub_abs_le_abs_sub denP denQ
    rw [abs_sub_comm denP denQ] at h; linarith
  have hquo_raw := abs_div_sub_div_abs_le (bmax := 1) hdenQ_ge hdenP_ge (half_pos hd_min_pos)
    hd_min_pos hdenP_le hnumP_le hnum_diff (by simpa using hden_diff) (by positivity)
  have hquo : |numQ / denQ - numP / denP| ≤ C_quo * δ := by
    refine hquo_raw.trans_eq ?_
    dsimp [C_quo]; ring
  have hL_lt : |gQ.baseLeft w.last - gP.baseLeft w.last| < δ := by
    rw [toTypeSigmaExpandingMapOn_baseLeft Q hB, P.toTypeSigmaExpandingMap_baseLeft]
    exact (hQ.1 w.last).1
  have hlen_lt : |gQ.baseLength w.last - gP.baseLength w.last| < 2 * δ := by
    rw [toTypeSigmaExpandingMapOn_baseLength Q hB, TypeSigmaExpandingMap.baseLength_def,
      P.toTypeSigmaExpandingMap_baseLeft, P.toTypeSigmaExpandingMap_baseRight]
    have heq : Q.rightEnd w.last - Q.leftEnd w.last - (P.rightEnd w.last - P.leftEnd w.last) =
        (Q.rightEnd w.last - P.rightEnd w.last) - (Q.leftEnd w.last - P.leftEnd w.last) := by ring
    rw [heq]
    exact (abs_sub _ _).trans_lt (by linarith [(hQ.1 w.last).1, (hQ.1 w.last).2])
  have hratio_le : |numP / denP| ≤ 1 := abs_wordInvBranch_diff_div_le_one gP w hy
  have hlenQ_le : |gQ.baseLength w.last| ≤ U.maxL := by
    rw [abs_of_pos (gQ.baseLength_pos _)]
    exact ((hClose Q (isCloseRegularCantor_mono hQ (min_le_left _ _))).2.2.1 _).2
  have hdiff_eq : gQ.approxWordGeom w x - gP.approxWordGeom w y =
      (gQ.baseLeft w.last - gP.baseLeft w.last) +
        gQ.baseLength w.last * (numQ / denQ - numP / denP) +
        (gQ.baseLength w.last - gP.baseLength w.last) * (numP / denP) := by
    rw [approxWordGeom_eq_div gQ w x, approxWordGeom_eq_div gP w y]
    dsimp [numQ, denQ, numP, denP]; ring
  have hδ_ε : δ ≤ ε / (2 * E_scale) := (min_le_right _ _).trans (min_le_right _ _)
  have hEδ : E_scale * δ ≤ ε / 2 := by
    calc E_scale * δ ≤ E_scale * (ε / (2 * E_scale)) :=
          mul_le_mul_of_nonneg_left hδ_ε hE_scale_pos.le
      _ = ε / 2 := by field_simp [hE_scale_pos.ne']
  have htri : |(gQ.baseLeft w.last - gP.baseLeft w.last) +
      gQ.baseLength w.last * (numQ / denQ - numP / denP) +
      (gQ.baseLength w.last - gP.baseLength w.last) * (numP / denP)| ≤
      |gQ.baseLeft w.last - gP.baseLeft w.last| +
        |gQ.baseLength w.last * (numQ / denQ - numP / denP)| +
        |(gQ.baseLength w.last - gP.baseLength w.last) * (numP / denP)| :=
    (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  have ht2 : |gQ.baseLength w.last * (numQ / denQ - numP / denP)| ≤ U.maxL * (C_quo * δ) := by
    rw [abs_mul]; exact mul_le_mul hlenQ_le hquo (abs_nonneg _) (by linarith [U.one_le_maxL])
  have ht3 : |(gQ.baseLength w.last - gP.baseLength w.last) * (numP / denP)| ≤ 2 * δ * 1 := by
    rw [abs_mul]; exact mul_le_mul hlen_lt.le hratio_le (abs_nonneg _) (by linarith [hδ_pos])
  calc
    |gQ.approxWordGeom w x - gP.approxWordGeom w y|
      ≤ δ + U.maxL * (C_quo * δ) + 2 * δ * 1 := by
        rw [hdiff_eq]; linarith
    _ = E_scale * δ := by dsimp [E_scale]; ring
    _ ≤ ε / 2 := hEδ
    _ < ε := half_lt_self hε

/-- Uniform perturbation convergence of `limitGeom` across matching finite cylinder suffixes. -/
theorem exists_isClose_limitGeom_uniform {r : ℕ} (P : RegularCantorPresentation r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ →
        ∃ hB : presentationTransitions Q = presentationTransitions P,
          ∀ (θ₁ θ₂ : LeftShiftSpace (presentationTransitions P)),
            thetaSuffix θ₁ N = thetaSuffix θ₂ N →
            ∀ {x y : ℝ},
              x ∈ (toTypeSigmaExpandingMapOn Q hB).baseInterval (thetaZero θ₁) →
              y ∈ P.toTypeSigmaExpandingMap.baseInterval (thetaZero θ₂) →
              |x - y| < δ →
                |(toTypeSigmaExpandingMapOn Q hB).limitGeom θ₁ x -
                    P.toTypeSigmaExpandingMap.limitGeom θ₂ y| < ε := by
  obtain ⟨_, U, δ₀, _, hδ₀_pos, _, _, hClose⟩ := exists_thickening_uniform_bounds P
  have hP_U : U.SatisfiedBy P.toTypeSigmaExpandingMap :=
    (hClose P (IsCloseRegularCantor.refl P hδ₀_pos)).2.2
  have h_tend : Tendsto (fun n : ℕ ↦ U.tailErrConst * U.rhoMax ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one U.rhoMax_pos.le U.rhoMax_lt_one)
  obtain ⟨N, hN⟩ := (h_tend.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
  obtain ⟨δ₁, hδ₁_pos, happrox⟩ :=
    exists_isClose_approxWordGeom_uniform P N (show 0 < ε / 4 by positivity)
  let δ := min δ₀ δ₁
  refine ⟨N, δ, lt_min hδ₀_pos hδ₁_pos, fun Q hQ ↦ ?_⟩
  obtain ⟨hB, _, hQ_U⟩ := hClose Q (isCloseRegularCantor_mono hQ (min_le_left _ _))
  obtain ⟨hB', happrox_Q⟩ := happrox Q (isCloseRegularCantor_mono hQ (min_le_right _ _))
  have hBB' : hB = hB' := rfl
  subst hBB'
  refine ⟨hB, fun θ₁ θ₂ hsuf x y hx hy hxy ↦ ?_⟩
  let gQ := toTypeSigmaExpandingMapOn Q hB
  let gP := P.toTypeSigmaExpandingMap
  have hzero : thetaZero θ₁ = thetaZero θ₂ := by
    rw [← thetaSuffix_last θ₁ N, ← thetaSuffix_last θ₂ N, hsuf]
  have hx' : x ∈ gQ.baseInterval (thetaSuffix θ₁ N).last := by rwa [thetaSuffix_last]
  have hy' : y ∈ gP.baseInterval (thetaSuffix θ₁ N).last := by
    rw [thetaSuffix_last, hzero]; exact hy
  have hQ_tail := U.abs_approxLimitGeom_sub_limitGeom_le hQ_U θ₁ N hx
  have hP_tail := U.abs_approxLimitGeom_sub_limitGeom_le hP_U θ₂ N hy
  have h_app := happrox_Q (thetaSuffix θ₁ N) hx' hy' (hxy.trans_le (min_le_right _ _))
  have h_app' : |gQ.approxLimitGeom θ₁ N x - gP.approxLimitGeom θ₂ N y| < ε / 4 := by
    simpa [TypeSigmaExpandingMap.approxLimitGeom_def, hsuf] using h_app
  have h1 : |gQ.limitGeom θ₁ x - gQ.approxLimitGeom θ₁ N x| < ε / 4 := by
    rw [abs_sub_comm]; exact hQ_tail.trans_lt hN
  have h3 : |gP.approxLimitGeom θ₂ N y - gP.limitGeom θ₂ y| < ε / 4 := hP_tail.trans_lt hN
  calc
    |gQ.limitGeom θ₁ x - gP.limitGeom θ₂ y|
      ≤ |gQ.limitGeom θ₁ x - gQ.approxLimitGeom θ₁ N x| +
          |gQ.approxLimitGeom θ₁ N x - gP.limitGeom θ₂ y| := abs_sub_le _ _ _
    _ ≤ |gQ.limitGeom θ₁ x - gQ.approxLimitGeom θ₁ N x| +
          (|gQ.approxLimitGeom θ₁ N x - gP.approxLimitGeom θ₂ N y| +
            |gP.approxLimitGeom θ₂ N y - gP.limitGeom θ₂ y|) := by
        gcongr; exact abs_sub_le _ _ _
    _ < ε / 4 + (ε / 4 + ε / 4) := by linarith
    _ < ε := by linarith

end WordAndLimitConvergence

section AffineRescalingAndRenormConvergence

private lemma rescalingAffineEquiv_inv_slope_offset {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    affineSlope (g.rescalingAffineEquiv w)⁻¹ =
      (g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last)) /
        g.baseLength w.last ∧
    affineOffset (g.rescalingAffineEquiv w)⁻¹ =
      g.wordInvBranch w (g.baseLeft w.last) -
        affineSlope (g.rescalingAffineEquiv w)⁻¹ * g.baseLeft w.last := by
  have hs : affineSlope (g.rescalingAffineEquiv w)⁻¹ =
      (g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last)) /
        g.baseLength w.last := by
    rw [TypeSigmaExpandingMap.affineSlope_rescalingAffineEquiv_symm,
      TypeSigmaExpandingMap.rescalingSlope_def, inv_div]
  refine ⟨hs, ?_⟩
  have h_off : affineOffset (g.rescalingAffineEquiv w) =
      g.baseLeft w.last - g.rescalingSlope w * g.wordInvBranch w (g.baseLeft w.last) := by
    rw [affineOffset_def, TypeSigmaExpandingMap.rescalingAffineEquiv_apply,
      TypeSigmaExpandingMap.rescalingAffine_apply]
    ring
  rw [affineOffset_inv, TypeSigmaExpandingMap.affineSlope_rescalingAffineEquiv, h_off, hs,
    TypeSigmaExpandingMap.rescalingSlope_def]
  have hlen : g.baseLength w.last ≠ 0 := (g.baseLength_pos _).ne'
  have hwd : g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ (g.lt_base w.last).ne'
      (g.injOn_wordInvBranch w (right_mem_Icc.mpr (g.lt_base _).le)
        (left_mem_Icc.mpr (g.lt_base _).le) h)
  field_simp [hlen, hwd]; ring

private noncomputable def maxAbsLeftEnd {r : ℕ} (P : RegularCantorPresentation r) : ℝ :=
  if h : r = 0 then 0 else
    (Finset.univ : Finset (Fin r)).sup'
      ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩ fun i ↦ |P.leftEnd i|

private lemma zero_le_maxAbsLeftEnd {r : ℕ} (P : RegularCantorPresentation r) :
    0 ≤ maxAbsLeftEnd P := by
  by_cases hr : r = 0
  · simp [maxAbsLeftEnd, hr]
  · simp only [maxAbsLeftEnd, hr, ↓reduceDIte]
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |P.leftEnd i|) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hr⟩))

private lemma abs_leftEnd_le_maxAbsLeftEnd {r : ℕ} (P : RegularCantorPresentation r) (i : Fin r) :
    |P.leftEnd i| ≤ maxAbsLeftEnd P := by
  have hr : r ≠ 0 := fun hr0 ↦ by subst hr0; exact i.elim0
  simp only [maxAbsLeftEnd, hr, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |P.leftEnd j|) (Finset.mem_univ i)

/-- Uniform convergence of inverse affine rescalings `(gQ.rescalingAffineEquiv w)⁻¹` in slope and
offset across words of arbitrary length. -/
theorem exists_isClose_rescalingAffineEquiv_inv_uniform {r : ℕ}
    (P : RegularCantorPresentation r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ →
      ∃ hB : presentationTransitions Q = presentationTransitions P,
        ∀ {n : ℕ} (w : AdmissibleWord (presentationTransitions P) n),
          |affineSlope ((toTypeSigmaExpandingMapOn Q hB).rescalingAffineEquiv w)⁻¹ -
              affineSlope (P.toTypeSigmaExpandingMap.rescalingAffineEquiv w)⁻¹| < ε ∧
          |affineOffset ((toTypeSigmaExpandingMapOn Q hB).rescalingAffineEquiv w)⁻¹ -
              affineOffset (P.toTypeSigmaExpandingMap.rescalingAffineEquiv w)⁻¹| < ε := by
  obtain ⟨η₀, U, δ₀, hη₀_pos, hδ₀_pos, _, hW_mvt, hClose⟩ :=
    exists_thickening_uniform_bounds P
  let gP := P.toTypeSigmaExpandingMap
  let C_inv : ℝ := U.cMin⁻¹ / (1 - U.cMin⁻¹) + 1
  have hC_inv_pos : 0 < C_inv := inv_sub_one_pos_of_one_lt U.one_lt_cMin
  let M_base : ℝ := maxAbsLeftEnd P + 2
  have hM_base_pos : 0 < M_base := by linarith [zero_le_maxAbsLeftEnd P]
  let C_sl : ℝ := (U.maxL + U.maxL * 1) / (U.minL * U.minL) * (2 * C_inv)
  have hC_sl_pos : 0 < C_sl := by
    have := U.minL_pos; have := U.one_le_maxL; dsimp [C_sl]; positivity
  let C_off : ℝ := C_inv + C_sl * M_base + U.maxL / U.minL
  have hC_off_pos : 0 < C_off := by
    have := U.minL_pos; have := U.one_le_maxL; dsimp [C_off]; positivity
  let δ := min δ₀ (min 1 (min (ε / (2 * C_sl)) (ε / (2 * C_off))))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min one_pos (lt_min (by positivity) (by positivity)))
  refine ⟨δ, hδ_pos, fun Q hQ ↦ ?_⟩
  obtain ⟨hB, hQ_subW, hQ_U⟩ := hClose Q (isCloseRegularCantor_mono hQ (min_le_left _ _))
  refine ⟨hB, fun {n} w ↦ ?_⟩
  let gQ := toTypeSigmaExpandingMapOn Q hB
  have hP_subW := fun i ↦ markovInterval_subset_thickening P hη₀_pos.le i
  have hP_U : U.SatisfiedBy gP := (hClose P (IsCloseRegularCantor.refl P hδ₀_pos)).2.2
  have hc_lt : U.cMin⁻¹ < 1 := inv_lt_one_of_one_lt₀ U.one_lt_cMin
  obtain ⟨hL_inv, hR_inv⟩ := wordInvBranch_endpoints_sub_le U.one_lt_cMin hδ_pos.le hW_mvt hQ
    hQ_subW hP_subW hB w
  have hQ_eq := rescalingAffineEquiv_inv_slope_offset gQ w
  have hP_eq := rescalingAffineEquiv_inv_slope_offset gP w
  have hnum_diff : |(gQ.wordInvBranch w (gQ.baseRight w.last) -
        gQ.wordInvBranch w (gQ.baseLeft w.last)) -
      (gP.wordInvBranch w (gP.baseRight w.last) -
        gP.wordInvBranch w (gP.baseLeft w.last))| ≤ 2 * (C_inv * δ) := by
    have heq : (gQ.wordInvBranch w (gQ.baseRight w.last) -
          gQ.wordInvBranch w (gQ.baseLeft w.last)) -
        (gP.wordInvBranch w (gP.baseRight w.last) -
          gP.wordInvBranch w (gP.baseLeft w.last)) =
        (gQ.wordInvBranch w (gQ.baseRight w.last) -
          gP.wordInvBranch w (gP.baseRight w.last)) -
        (gQ.wordInvBranch w (gQ.baseLeft w.last) -
          gP.wordInvBranch w (gP.baseLeft w.last)) := by ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  have hden_diff : |gQ.baseLength w.last - gP.baseLength w.last| ≤ 1 * (2 * (C_inv * δ)) := by
    rw [toTypeSigmaExpandingMapOn_baseLength Q hB, TypeSigmaExpandingMap.baseLength_def,
      P.toTypeSigmaExpandingMap_baseLeft, P.toTypeSigmaExpandingMap_baseRight]
    have heq : Q.rightEnd w.last - Q.leftEnd w.last - (P.rightEnd w.last - P.leftEnd w.last) =
        (Q.rightEnd w.last - P.rightEnd w.last) - (Q.leftEnd w.last - P.leftEnd w.last) := by ring
    rw [heq, one_mul]
    have hδ_le : δ ≤ C_inv * δ := by
      have hpos : 0 < U.cMin⁻¹ / (1 - U.cMin⁻¹) :=
        div_pos (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)) (sub_pos.mpr hc_lt)
      have : 1 ≤ C_inv := by dsimp [C_inv]; linarith
      exact le_mul_of_one_le_left hδ_pos.le this
    exact (abs_sub _ _).trans (by linarith [(hQ.1 w.last).1, (hQ.1 w.last).2])
  have hdenQ_ge : U.minL ≤ |gQ.baseLength w.last| := by
    rw [abs_of_pos (gQ.baseLength_pos _)]; exact (hQ_U.1 _).1
  have hdenP_ge : U.minL ≤ |gP.baseLength w.last| := by
    rw [abs_of_pos (gP.baseLength_pos _)]; exact (hP_U.1 _).1
  have hdenP_le : |gP.baseLength w.last| ≤ U.maxL := by
    rw [abs_of_pos (gP.baseLength_pos _)]; exact (hP_U.1 _).2
  have hnumP_le : |gP.wordInvBranch w (gP.baseRight w.last) -
      gP.wordInvBranch w (gP.baseLeft w.last)| ≤ U.maxL := by
    rw [← gP.wordLength_eq_abs_sub w]
    have hpow : gP.contractionRate ^ n ≤ 1 :=
      pow_le_one₀ gP.contractionRate_pos.le gP.contractionRate_lt_one.le
    exact (gP.wordLength_le_geometric w).trans
      ((mul_le_of_le_one_left gP.maxBaseLength_pos.le hpow).trans hP_U.maxBaseLength_le)
  have hsl_raw := abs_div_sub_div_abs_le (bmax := 1) hdenQ_ge hdenP_ge U.minL_pos U.minL_pos
    hdenP_le hnumP_le hnum_diff hden_diff (by positivity)
  have hsl_bd : |affineSlope (gQ.rescalingAffineEquiv w)⁻¹ -
      affineSlope (gP.rescalingAffineEquiv w)⁻¹| ≤ C_sl * δ := by
    rw [hQ_eq.1, hP_eq.1]
    refine hsl_raw.trans_eq ?_
    dsimp [C_sl]; ring
  have hδ_sl : δ ≤ ε / (2 * C_sl) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsl_lt : |affineSlope (gQ.rescalingAffineEquiv w)⁻¹ -
      affineSlope (gP.rescalingAffineEquiv w)⁻¹| < ε := by
    calc |affineSlope (gQ.rescalingAffineEquiv w)⁻¹ -
          affineSlope (gP.rescalingAffineEquiv w)⁻¹|
      ≤ C_sl * δ := hsl_bd
    _ ≤ C_sl * (ε / (2 * C_sl)) := mul_le_mul_of_nonneg_left hδ_sl hC_sl_pos.le
    _ = ε / 2 := by field_simp [hC_sl_pos.ne']
    _ < ε := half_lt_self hε
  refine ⟨hsl_lt, ?_⟩
  have hLP_le : |gP.baseLeft w.last| ≤ M_base - 2 := by
    rw [P.toTypeSigmaExpandingMap_baseLeft]
    exact (abs_leftEnd_le_maxAbsLeftEnd P w.last).trans (by dsimp [M_base]; linarith)
  have hLL : |gQ.baseLeft w.last - gP.baseLeft w.last| < δ := by
    rw [toTypeSigmaExpandingMapOn_baseLeft Q hB, P.toTypeSigmaExpandingMap_baseLeft]
    exact (hQ.1 w.last).1
  have hδ_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hLQ_le : |gQ.baseLeft w.last| ≤ M_base := by
    have htri := abs_sub_le (gQ.baseLeft w.last) (gP.baseLeft w.last) 0
    simp only [sub_zero] at htri
    linarith
  have hsP_le : |affineSlope (gP.rescalingAffineEquiv w)⁻¹| ≤ U.maxL / U.minL := by
    rw [hP_eq.1, abs_div]
    exact div_le_div₀ (by linarith [U.one_le_maxL]) hnumP_le U.minL_pos hdenP_ge
  have hoff_eq : affineOffset (gQ.rescalingAffineEquiv w)⁻¹ -
      affineOffset (gP.rescalingAffineEquiv w)⁻¹ =
      (gQ.wordInvBranch w (gQ.baseLeft w.last) - gP.wordInvBranch w (gP.baseLeft w.last)) -
      (affineSlope (gQ.rescalingAffineEquiv w)⁻¹ - affineSlope (gP.rescalingAffineEquiv w)⁻¹) *
        gQ.baseLeft w.last -
      affineSlope (gP.rescalingAffineEquiv w)⁻¹ * (gQ.baseLeft w.last - gP.baseLeft w.last) := by
    rw [hQ_eq.2, hP_eq.2]; ring
  rw [hoff_eq]
  have htri1 : |gQ.wordInvBranch w (gQ.baseLeft w.last) - gP.wordInvBranch w (gP.baseLeft w.last) -
      (affineSlope (gQ.rescalingAffineEquiv w)⁻¹ - affineSlope (gP.rescalingAffineEquiv w)⁻¹) *
        gQ.baseLeft w.last -
      affineSlope (gP.rescalingAffineEquiv w)⁻¹ * (gQ.baseLeft w.last - gP.baseLeft w.last)| ≤
      |gQ.wordInvBranch w (gQ.baseLeft w.last) - gP.wordInvBranch w (gP.baseLeft w.last)| +
        |(affineSlope (gQ.rescalingAffineEquiv w)⁻¹ - affineSlope (gP.rescalingAffineEquiv w)⁻¹) *
          gQ.baseLeft w.last| +
        |affineSlope (gP.rescalingAffineEquiv w)⁻¹ * (gQ.baseLeft w.last - gP.baseLeft w.last)| :=
    (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  have ht2 : |(affineSlope (gQ.rescalingAffineEquiv w)⁻¹ -
        affineSlope (gP.rescalingAffineEquiv w)⁻¹) * gQ.baseLeft w.last| ≤
      (C_sl * δ) * M_base := by
    rw [abs_mul]; exact mul_le_mul hsl_bd hLQ_le (abs_nonneg _) (mul_nonneg hC_sl_pos.le hδ_pos.le)
  have ht3 : |affineSlope (gP.rescalingAffineEquiv w)⁻¹ * (gQ.baseLeft w.last - gP.baseLeft w.last)|
      ≤ (U.maxL / U.minL) * δ := by
    rw [abs_mul]
    exact mul_le_mul hsP_le hLL.le (abs_nonneg _)
      (div_nonneg (by linarith [U.one_le_maxL]) U.minL_pos.le)
  have hδ_off : δ ≤ ε / (2 * C_off) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  calc
    |gQ.wordInvBranch w (gQ.baseLeft w.last) - gP.wordInvBranch w (gP.baseLeft w.last) -
        (affineSlope (gQ.rescalingAffineEquiv w)⁻¹ - affineSlope (gP.rescalingAffineEquiv w)⁻¹) *
          gQ.baseLeft w.last -
        affineSlope (gP.rescalingAffineEquiv w)⁻¹ * (gQ.baseLeft w.last - gP.baseLeft w.last)|
      ≤ C_inv * δ + C_sl * δ * M_base + U.maxL / U.minL * δ := by linarith
    _ = C_off * δ := by dsimp [C_off]; ring
    _ ≤ C_off * (ε / (2 * C_off)) := mul_le_mul_of_nonneg_left hδ_off hC_off_pos.le
    _ = ε / 2 := by field_simp [hC_off_pos.ne']
    _ < ε := half_lt_self hε

private lemma renormWord_one_slope_offset {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) {m : ℕ}
    (w : AdmissibleWord B m) (hw : w.head = thetaZero θ) :
    let Aw := (g.renormWord (θ, 1) w hw).2
    let fL := g.limitGeom θ (g.wordInvBranch w (g.baseLeft w.last))
    let fR := g.limitGeom θ (g.wordInvBranch w (g.baseRight w.last))
    affineSlope Aw = (fR - fL) / g.baseLength w.last ∧
      affineOffset Aw = fL - affineSlope Aw * g.baseLeft w.last := by
  intro Aw fL fR
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base _).le
  have hL_eq : Aw (g.baseLeft w.last) = fL := by
    have hconj := g.renormWord_limitGeom_eq (θ, 1) w hw (left_mem_Icc.mpr hle)
    change g.limitGeom θ (g.wordInvBranch w (g.baseLeft w.last)) =
      Aw (g.limitGeom (g.renormWord (θ, 1) w hw).1 (g.baseLeft w.last)) at hconj
    have hz : thetaZero (g.renormWord (θ, 1) w hw).1 = w.last := g.thetaZero_renormWord _ _ _
    have hlimL : g.limitGeom (g.renormWord (θ, 1) w hw).1 (g.baseLeft w.last) =
        g.baseLeft w.last := by
      conv_lhs => rw [← hz]
      rw [g.limitGeom_baseLeft, hz]
    rw [hlimL] at hconj; exact hconj.symm
  have hR_eq : Aw (g.baseRight w.last) = fR := by
    have hconj := g.renormWord_limitGeom_eq (θ, 1) w hw (right_mem_Icc.mpr hle)
    change g.limitGeom θ (g.wordInvBranch w (g.baseRight w.last)) =
      Aw (g.limitGeom (g.renormWord (θ, 1) w hw).1 (g.baseRight w.last)) at hconj
    have hz : thetaZero (g.renormWord (θ, 1) w hw).1 = w.last := g.thetaZero_renormWord _ _ _
    have hlimR : g.limitGeom (g.renormWord (θ, 1) w hw).1 (g.baseRight w.last) =
        g.baseRight w.last := by
      conv_lhs => rw [← hz]
      rw [g.limitGeom_baseRight, hz]
    rw [hlimR] at hconj; exact hconj.symm
  have hs : affineSlope Aw = (fR - fL) / g.baseLength w.last := by
    rw [← hL_eq, ← hR_eq, affineEquiv_apply_eq Aw (g.baseRight w.last),
      affineEquiv_apply_eq Aw (g.baseLeft w.last), TypeSigmaExpandingMap.baseLength_def]
    have hlen_ne : g.baseRight w.last - g.baseLeft w.last ≠ 0 := (g.baseLength_pos _).ne'
    field_simp [hlen_ne]; ring
  refine ⟨hs, ?_⟩
  rw [← hL_eq, affineEquiv_apply_eq Aw (g.baseLeft w.last)]; ring

/-- Uniform positive lower bound on `|affineSlope (g.renormWord (θ, 1) w hw).2|`. -/
lemma UniformPerturbBounds.SatisfiedBy.abs_affineSlope_renormWord_ge {A : Type*} [Fintype A]
    [DecidableEq A] {B : Finset (A × A)} {U : UniformPerturbBounds}
    {g : TypeSigmaExpandingMap B} (h : U.SatisfiedBy g) (θ : LeftShiftSpace B) {m : ℕ}
    (w : AdmissibleWord B m) (hw : w.head = thetaZero θ) :
    (U.lipConst⁻¹ * (U.MMax⁻¹ ^ m * U.minL)) / U.maxL ≤
      |affineSlope (g.renormWord (θ, 1) w hw).2| := by
  have heq := renormWord_one_slope_offset g θ w hw
  rw [heq.1, abs_div, abs_of_pos (g.baseLength_pos _)]
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base _).le
  have hL_in : g.wordInvBranch w (g.baseLeft w.last) ∈ g.baseInterval (thetaZero θ) := by
    rw [← hw]; exact g.mapsTo_wordInvBranch w (left_mem_Icc.mpr hle)
  have hR_in : g.wordInvBranch w (g.baseRight w.last) ∈ g.baseInterval (thetaZero θ) := by
    rw [← hw]; exact g.mapsTo_wordInvBranch w (right_mem_Icc.mpr hle)
  have hlip := h.inv_lipConst_mul_le_limitGeom θ hR_in hL_in
  rw [← g.wordLength_eq_abs_sub w] at hlip
  have hnum_ge : U.lipConst⁻¹ * (U.MMax⁻¹ ^ m * U.minL) ≤
      |g.limitGeom θ (g.wordInvBranch w (g.baseRight w.last)) -
        g.limitGeom θ (g.wordInvBranch w (g.baseLeft w.last))| :=
    (mul_le_mul_of_nonneg_left (h.wordLength_ge w) (inv_pos.mpr U.lipConst_pos).le).trans hlip
  exact div_le_div₀ (abs_nonneg _) hnum_ge (g.baseLength_pos _) (h.1 _).2

/-- Uniform upper bound on `|affineSlope (g.renormWord (θ, 1) w hw).2|`. -/
lemma UniformPerturbBounds.SatisfiedBy.abs_affineSlope_renormWord_le {A : Type*} [Fintype A]
    [DecidableEq A] {B : Finset (A × A)} {U : UniformPerturbBounds}
    {g : TypeSigmaExpandingMap B} (h : U.SatisfiedBy g) (θ : LeftShiftSpace B) {m : ℕ}
    (w : AdmissibleWord B m) (hw : w.head = thetaZero θ) :
    |affineSlope (g.renormWord (θ, 1) w hw).2| ≤
      (U.lipConst * (U.cMin⁻¹ ^ m * U.maxL)) / U.minL := by
  have heq := renormWord_one_slope_offset g θ w hw
  rw [heq.1, abs_div, abs_of_pos (g.baseLength_pos _)]
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base _).le
  have hL_in : g.wordInvBranch w (g.baseLeft w.last) ∈ g.baseInterval (thetaZero θ) := by
    rw [← hw]; exact g.mapsTo_wordInvBranch w (left_mem_Icc.mpr hle)
  have hR_in : g.wordInvBranch w (g.baseRight w.last) ∈ g.baseInterval (thetaZero θ) := by
    rw [← hw]; exact g.mapsTo_wordInvBranch w (right_mem_Icc.mpr hle)
  have hlip := h.lipschitz_limitGeom θ hR_in hL_in
  rw [← g.wordLength_eq_abs_sub w] at hlip
  have hnum_le : |g.limitGeom θ (g.wordInvBranch w (g.baseRight w.last)) -
      g.limitGeom θ (g.wordInvBranch w (g.baseLeft w.last))| ≤
      U.lipConst * (U.cMin⁻¹ ^ m * U.maxL) :=
    hlip.trans (mul_le_mul_of_nonneg_left (h.wordLength_le w) U.lipConst_pos.le)
  have hnn : 0 ≤ U.lipConst * (U.cMin⁻¹ ^ m * U.maxL) := by
    have := U.lipConst_pos; have := U.one_le_maxL; have := U.one_lt_cMin; positivity
  exact div_le_div₀ hnn hnum_le U.minL_pos (h.1 _).1

/-- Uniform perturbation convergence of slope and offset of `(gQ.renormWord (θ, 1) w hw).2` across
all words `w` of a fixed length `m` and all shift sequences `θ`. -/
theorem exists_isClose_renormWord_one_uniform {r : ℕ} (P : RegularCantorPresentation r)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Q : RegularCantorPresentation r, IsCloseRegularCantor P Q δ →
      ∃ hB : presentationTransitions Q = presentationTransitions P,
        ∀ (θ : LeftShiftSpace (presentationTransitions P))
          (w : AdmissibleWord (presentationTransitions P) m) (hw : w.head = thetaZero θ),
          |affineSlope ((toTypeSigmaExpandingMapOn Q hB).renormWord (θ, 1) w hw).2 -
              affineSlope (P.toTypeSigmaExpandingMap.renormWord (θ, 1) w hw).2| < ε ∧
          |affineOffset ((toTypeSigmaExpandingMapOn Q hB).renormWord (θ, 1) w hw).2 -
              affineOffset (P.toTypeSigmaExpandingMap.renormWord (θ, 1) w hw).2| < ε := by
  obtain ⟨η₀, U, δ₀, hη₀_pos, hδ₀_pos, _, hW_mvt, hClose⟩ := exists_thickening_uniform_bounds P
  let gP := P.toTypeSigmaExpandingMap
  let C_inv : ℝ := U.cMin⁻¹ / (1 - U.cMin⁻¹) + 1
  have hC_inv_pos : 0 < C_inv := inv_sub_one_pos_of_one_lt U.one_lt_cMin
  let M_base : ℝ := maxAbsLeftEnd P + 2
  have hM_base_pos : 0 < M_base := by linarith [zero_le_maxAbsLeftEnd P]
  let S_max : ℝ := U.lipConst * (U.cMin⁻¹ ^ m * U.maxL) / U.minL
  have hS_max_pos : 0 < S_max := by
    have := U.lipConst_pos; have := U.minL_pos; have := U.one_le_maxL
    have := U.one_lt_cMin; dsimp [S_max]; positivity
  let K_sl : ℝ := (U.maxL + U.maxL * 1) / (U.minL * U.minL)
  have hK_sl_pos : 0 < K_sl := by
    have := U.minL_pos; have := U.one_le_maxL; dsimp [K_sl]; positivity
  let ε_pt : ℝ := min (ε / (4 * K_sl)) (ε / (4 * (1 + K_sl * M_base)))
  have hε_pt_pos : 0 < ε_pt := lt_min (by positivity) (by positivity)
  obtain ⟨_, δ₁, hδ₁_pos, hlim⟩ := exists_isClose_limitGeom_uniform P hε_pt_pos
  let δ := min δ₀ (min 1 (min (δ₁ / (2 * C_inv)) (min (ε_pt / 2) (ε / (4 * S_max)))))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos
    (lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨δ, hδ_pos, fun Q hQ ↦ ?_⟩
  obtain ⟨hB, hQ_subW, hQ_U⟩ := hClose Q (isCloseRegularCantor_mono hQ (min_le_left _ _))
  have hc_lt : U.cMin⁻¹ < 1 := inv_lt_one_of_one_lt₀ U.one_lt_cMin
  obtain ⟨hB', hlim_Q⟩ := hlim Q (isCloseRegularCantor_mono hQ
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by
      have h1 : 1 ≤ 2 * C_inv := by
        have hpos : 0 < U.cMin⁻¹ / (1 - U.cMin⁻¹) :=
          div_pos (inv_pos.mpr (zero_lt_one.trans U.one_lt_cMin)) (sub_pos.mpr hc_lt)
        have : 1 ≤ C_inv := by dsimp [C_inv]; linarith
        linarith
      exact div_le_self hδ₁_pos.le h1)))))
  have hBB' : hB = hB' := rfl
  subst hBB'
  refine ⟨hB, fun θ w hw ↦ ?_⟩
  let gQ := toTypeSigmaExpandingMapOn Q hB
  have hP_subW := fun i ↦ markovInterval_subset_thickening P hη₀_pos.le i
  have hP_U : U.SatisfiedBy gP := (hClose P (IsCloseRegularCantor.refl P hδ₀_pos)).2.2
  have hCδ_lt : C_inv * δ < δ₁ := by
    have hδ_le : δ ≤ δ₁ / (2 * C_inv) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_inv * δ ≤ C_inv * (δ₁ / (2 * C_inv)) := mul_le_mul_of_nonneg_left hδ_le hC_inv_pos.le
      _ = δ₁ / 2 := by field_simp [hC_inv_pos.ne']
      _ < δ₁ := half_lt_self hδ₁_pos
  have hL_in_Q : gQ.wordInvBranch w (gQ.baseLeft w.last) ∈ gQ.baseInterval (thetaZero θ) := by
    rw [← hw]; exact gQ.mapsTo_wordInvBranch w (left_mem_Icc.mpr (gQ.lt_base _).le)
  have hL_in_P : gP.wordInvBranch w (gP.baseLeft w.last) ∈ gP.baseInterval (thetaZero θ) := by
    rw [← hw]; exact gP.mapsTo_wordInvBranch w (left_mem_Icc.mpr (gP.lt_base _).le)
  have hR_in_Q : gQ.wordInvBranch w (gQ.baseRight w.last) ∈ gQ.baseInterval (thetaZero θ) := by
    rw [← hw]; exact gQ.mapsTo_wordInvBranch w (right_mem_Icc.mpr (gQ.lt_base _).le)
  have hR_in_P : gP.wordInvBranch w (gP.baseRight w.last) ∈ gP.baseInterval (thetaZero θ) := by
    rw [← hw]; exact gP.mapsTo_wordInvBranch w (right_mem_Icc.mpr (gP.lt_base _).le)
  obtain ⟨hL_le, hR_le⟩ := wordInvBranch_endpoints_sub_le U.one_lt_cMin hδ_pos.le hW_mvt hQ
    hQ_subW hP_subW hB w
  have hL_inv : |gQ.wordInvBranch w (gQ.baseLeft w.last) -
      gP.wordInvBranch w (gP.baseLeft w.last)| < δ₁ := hL_le.trans_lt hCδ_lt
  have hR_inv : |gQ.wordInvBranch w (gQ.baseRight w.last) -
      gP.wordInvBranch w (gP.baseRight w.last)| < δ₁ := hR_le.trans_lt hCδ_lt
  have hfL_lt : |gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseLeft w.last)) -
      gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last))| < ε_pt :=
    hlim_Q θ θ rfl hL_in_Q hL_in_P hL_inv
  have hfR_lt : |gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseRight w.last)) -
      gP.limitGeom θ (gP.wordInvBranch w (gP.baseRight w.last))| < ε_pt :=
    hlim_Q θ θ rfl hR_in_Q hR_in_P hR_inv
  have hQ_eq := renormWord_one_slope_offset gQ θ w hw
  have hP_eq := renormWord_one_slope_offset gP θ w hw
  have hnum_diff : |(gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseRight w.last)) -
        gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseLeft w.last))) -
      (gP.limitGeom θ (gP.wordInvBranch w (gP.baseRight w.last)) -
        gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last)))| ≤ 2 * ε_pt := by
    have heq : (gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseRight w.last)) -
          gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseLeft w.last))) -
        (gP.limitGeom θ (gP.wordInvBranch w (gP.baseRight w.last)) -
          gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last))) =
        (gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseRight w.last)) -
          gP.limitGeom θ (gP.wordInvBranch w (gP.baseRight w.last))) -
        (gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseLeft w.last)) -
          gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last))) := by ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)
  have hδ_εpt : δ ≤ ε_pt / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hden_diff : |gQ.baseLength w.last - gP.baseLength w.last| ≤ 1 * (2 * ε_pt) := by
    rw [toTypeSigmaExpandingMapOn_baseLength Q hB, TypeSigmaExpandingMap.baseLength_def,
      P.toTypeSigmaExpandingMap_baseLeft, P.toTypeSigmaExpandingMap_baseRight]
    have heq : Q.rightEnd w.last - Q.leftEnd w.last - (P.rightEnd w.last - P.leftEnd w.last) =
        (Q.rightEnd w.last - P.rightEnd w.last) - (Q.leftEnd w.last - P.leftEnd w.last) := by ring
    rw [heq, one_mul]
    exact (abs_sub _ _).trans (by linarith [(hQ.1 w.last).1, (hQ.1 w.last).2])
  have hdenQ_ge : U.minL ≤ |gQ.baseLength w.last| := by
    rw [abs_of_pos (gQ.baseLength_pos _)]; exact (hQ_U.1 _).1
  have hdenP_ge : U.minL ≤ |gP.baseLength w.last| := by
    rw [abs_of_pos (gP.baseLength_pos _)]; exact (hP_U.1 _).1
  have hdenP_le : |gP.baseLength w.last| ≤ U.maxL := by
    rw [abs_of_pos (gP.baseLength_pos _)]; exact (hP_U.1 _).2
  have hnumP_le : |gP.limitGeom θ (gP.wordInvBranch w (gP.baseRight w.last)) -
      gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last))| ≤ U.maxL := by
    have h1 := gP.limitGeom_mem_baseInterval θ hL_in_P
    have h2 := gP.limitGeom_mem_baseInterval θ hR_in_P
    rw [← hw, gP.baseInterval_def] at h1 h2
    have hlen : gP.baseRight w.head - gP.baseLeft w.head ≤ U.maxL := by
      rw [← TypeSigmaExpandingMap.baseLength_def]; exact (hP_U.1 _).2
    exact (abs_le.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩).trans hlen
  have hsl_raw := abs_div_sub_div_abs_le (bmax := 1) hdenQ_ge hdenP_ge U.minL_pos U.minL_pos
    hdenP_le hnumP_le hnum_diff hden_diff (by positivity)
  have hsl_bd : |affineSlope (gQ.renormWord (θ, 1) w hw).2 -
      affineSlope (gP.renormWord (θ, 1) w hw).2| ≤ K_sl * (2 * ε_pt) := by
    rw [hQ_eq.1, hP_eq.1]
    exact hsl_raw.trans_eq (by dsimp [K_sl])
  have hεpt_sl : ε_pt ≤ ε / (4 * K_sl) := min_le_left _ _
  have hsl_lt : |affineSlope (gQ.renormWord (θ, 1) w hw).2 -
      affineSlope (gP.renormWord (θ, 1) w hw).2| < ε := by
    calc |affineSlope (gQ.renormWord (θ, 1) w hw).2 -
          affineSlope (gP.renormWord (θ, 1) w hw).2|
      ≤ K_sl * (2 * ε_pt) := hsl_bd
    _ ≤ K_sl * (2 * (ε / (4 * K_sl))) := by
        have := mul_le_mul_of_nonneg_left hεpt_sl hK_sl_pos.le; linarith
    _ = ε / 2 := by field_simp [hK_sl_pos.ne']; norm_num
    _ < ε := half_lt_self hε
  refine ⟨hsl_lt, ?_⟩
  have hLP_le : |gP.baseLeft w.last| ≤ M_base - 2 := by
    rw [P.toTypeSigmaExpandingMap_baseLeft]
    exact (abs_leftEnd_le_maxAbsLeftEnd P w.last).trans (by dsimp [M_base]; linarith)
  have hLL : |gQ.baseLeft w.last - gP.baseLeft w.last| < δ := by
    rw [toTypeSigmaExpandingMapOn_baseLeft Q hB, P.toTypeSigmaExpandingMap_baseLeft]
    exact (hQ.1 w.last).1
  have hδ_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hLQ_le : |gQ.baseLeft w.last| ≤ M_base := by
    have htri := abs_sub_le (gQ.baseLeft w.last) (gP.baseLeft w.last) 0
    simp only [sub_zero] at htri
    linarith
  have hsP_le : |affineSlope (gP.renormWord (θ, 1) w hw).2| ≤ S_max :=
    hP_U.abs_affineSlope_renormWord_le θ w hw
  have hoff_eq : affineOffset (gQ.renormWord (θ, 1) w hw).2 -
      affineOffset (gP.renormWord (θ, 1) w hw).2 =
      (gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseLeft w.last)) -
        gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last))) -
      (affineSlope (gQ.renormWord (θ, 1) w hw).2 -
        affineSlope (gP.renormWord (θ, 1) w hw).2) * gQ.baseLeft w.last -
      affineSlope (gP.renormWord (θ, 1) w hw).2 * (gQ.baseLeft w.last - gP.baseLeft w.last) := by
    rw [hQ_eq.2, hP_eq.2]; ring
  rw [hoff_eq]
  have htri : |gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseLeft w.last)) -
      gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last)) -
      (affineSlope (gQ.renormWord (θ, 1) w hw).2 -
        affineSlope (gP.renormWord (θ, 1) w hw).2) * gQ.baseLeft w.last -
      affineSlope (gP.renormWord (θ, 1) w hw).2 * (gQ.baseLeft w.last - gP.baseLeft w.last)| ≤
      |gQ.limitGeom θ (gQ.wordInvBranch w (gQ.baseLeft w.last)) -
        gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last))| +
      |(affineSlope (gQ.renormWord (θ, 1) w hw).2 -
        affineSlope (gP.renormWord (θ, 1) w hw).2) * gQ.baseLeft w.last| +
      |affineSlope (gP.renormWord (θ, 1) w hw).2 * (gQ.baseLeft w.last - gP.baseLeft w.last)| :=
    (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  have ht2 : |(affineSlope (gQ.renormWord (θ, 1) w hw).2 -
        affineSlope (gP.renormWord (θ, 1) w hw).2) * gQ.baseLeft w.last| ≤
      K_sl * (2 * ε_pt) * M_base := by
    rw [abs_mul]
    exact mul_le_mul hsl_bd hLQ_le (abs_nonneg _) (mul_nonneg hK_sl_pos.le (by positivity))
  have ht3 : |affineSlope (gP.renormWord (θ, 1) w hw).2 *
        (gQ.baseLeft w.last - gP.baseLeft w.last)| ≤ S_max * δ := by
    rw [abs_mul]; exact mul_le_mul hsP_le hLL.le (abs_nonneg _) hS_max_pos.le
  have hεpt_off : ε_pt ≤ ε / (4 * (1 + K_sl * M_base)) := min_le_right _ _
  have hδ_off : δ ≤ ε / (4 * S_max) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hB1 : ε_pt + K_sl * (2 * ε_pt) * M_base ≤ (1 + K_sl * M_base) * (2 * ε_pt) := by
    nlinarith [hε_pt_pos]
  have hB2 : (1 + K_sl * M_base) * (2 * ε_pt) ≤ ε / 2 := by
    calc (1 + K_sl * M_base) * (2 * ε_pt)
      ≤ (1 + K_sl * M_base) * (2 * (ε / (4 * (1 + K_sl * M_base)))) := by
          have : 0 ≤ 1 + K_sl * M_base := by positivity
          have := mul_le_mul_of_nonneg_left hεpt_off this; linarith
    _ = ε / 2 := by
        have hpos : 0 < 1 + K_sl * M_base := by positivity
        field_simp [hpos.ne']; norm_num
  have hB3 : S_max * δ ≤ ε / 4 := by
    calc S_max * δ ≤ S_max * (ε / (4 * S_max)) := mul_le_mul_of_nonneg_left hδ_off hS_max_pos.le
      _ = ε / 4 := by field_simp [hS_max_pos.ne']
  linarith

private lemma abs_affineOffset_renormWord_le {r : ℕ} (P : RegularCantorPresentation r)
    {U : UniformPerturbBounds} (hU : U.SatisfiedBy P.toTypeSigmaExpandingMap)
    (θ : LeftShiftSpace (presentationTransitions P)) {m : ℕ}
    (w : AdmissibleWord (presentationTransitions P) m) (hw : w.head = thetaZero θ) :
    let gP := P.toTypeSigmaExpandingMap
    let A_max := U.lipConst * (U.cMin⁻¹ ^ m * U.maxL) / U.minL
    |affineOffset (gP.renormWord (θ, 1) w hw).2| ≤
      U.maxL + maxAbsLeftEnd P + A_max * (maxAbsLeftEnd P + 1) + 2 := by
  intro gP A_max
  have hA_max_nn : 0 ≤ A_max := by
    have := U.lipConst_pos; have := U.minL_pos; have := U.one_le_maxL; have := U.one_lt_cMin
    dsimp [A_max]; positivity
  have hdenP_le : |affineSlope (gP.renormWord (θ, 1) w hw).2| ≤ A_max :=
    hU.abs_affineSlope_renormWord_le θ w hw
  have heq := renormWord_one_slope_offset gP θ w hw
  rw [heq.2]
  have hL_in : gP.wordInvBranch w (gP.baseLeft w.last) ∈ gP.baseInterval (thetaZero θ) := by
    rw [← hw]; exact gP.mapsTo_wordInvBranch w (left_mem_Icc.mpr (gP.lt_base _).le)
  have hmem := gP.limitGeom_mem_baseInterval θ hL_in
  rw [← hw, gP.baseInterval_def, P.toTypeSigmaExpandingMap_baseLeft,
    P.toTypeSigmaExpandingMap_baseRight] at hmem
  have hlen_head : P.rightEnd w.head - P.leftEnd w.head ≤ U.maxL := (hU.1 w.head).2
  have hfL_le : |gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last))| ≤
      U.maxL + |P.leftEnd w.head| := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, neg_abs_le (P.leftEnd w.head),
      le_abs_self (P.leftEnd w.head)]
  have hmul_le : |affineSlope (gP.renormWord (θ, 1) w hw).2 * gP.baseLeft w.last| ≤
      A_max * (|P.leftEnd w.last| + 1) := by
    rw [abs_mul, P.toTypeSigmaExpandingMap_baseLeft]
    exact mul_le_mul hdenP_le (by linarith [le_abs_self (P.leftEnd w.last)])
      (abs_nonneg _) hA_max_nn
  have htri := abs_sub (gP.limitGeom θ (gP.wordInvBranch w (gP.baseLeft w.last)))
    (affineSlope (gP.renormWord (θ, 1) w hw).2 * gP.baseLeft w.last)
  have hsup_head := abs_leftEnd_le_maxAbsLeftEnd P w.head
  have hsup_last := abs_leftEnd_le_maxAbsLeftEnd P w.last
  linarith [mul_le_mul_of_nonneg_left hsup_last hA_max_nn]

private lemma quotientRenormWord_congr_left {A A' : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] {B : Finset (A × A)} {B' : Finset (A' × A')}
    (G : TypeSigmaExpandingMap B) (G' : TypeSigmaExpandingMap B')
    {u v : AffinePairQuotient B B'} (huv : u = v) {m n : ℕ}
    (w : AdmissibleWord B m) (w' : AdmissibleWord B' n)
    (hw : w.head = thetaZero (leftShiftProj u)) (hw' : w'.head = thetaZero (rightShiftProj u)) :
    quotientRenormWord G G' u w w' hw hw' =
      quotientRenormWord G G' v w w' (huv ▸ hw) (huv ▸ hw') := by
  subst huv; rfl

/-- Uniform perturbation convergence of `quotientRenormWord` on bounded `(s, t)` regions of the
relative configuration quotient `AffinePairQuotient`. -/
theorem exists_isClose_quotientRenormWord_uniform {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (m n : ℕ) {s0 s1 t1 ε : ℝ} (hs0 : 0 < s0) (hs01 : s0 ≤ s1) (ht1 : 0 ≤ t1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
      IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
      ∃ (hB : presentationTransitions Q = presentationTransitions P)
        (hB' : presentationTransitions Q' = presentationTransitions P'),
        ∀ (u : AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))
          (w : AdmissibleWord (presentationTransitions P) m)
          (w' : AdmissibleWord (presentationTransitions P') n)
          (hw : w.head = thetaZero (leftShiftProj u))
          (hw' : w'.head = thetaZero (rightShiftProj u)),
          let x := relativeHomeomorph (presentationTransitions P) (presentationTransitions P') u
          s0 ≤ |x.2.2.1.1| → |x.2.2.1.1| ≤ s1 → |x.2.2.2| ≤ t1 →
            let yQ := relativeHomeomorph (presentationTransitions P) (presentationTransitions P')
              (quotientRenormWord (toTypeSigmaExpandingMapOn Q hB)
                (toTypeSigmaExpandingMapOn Q' hB') u w w' hw hw')
            let yP := relativeHomeomorph (presentationTransitions P) (presentationTransitions P')
              (quotientRenormWord P.toTypeSigmaExpandingMap
                P'.toTypeSigmaExpandingMap u w w' hw hw')
            yQ.1 = yP.1 ∧ yQ.2.1 = yP.2.1 ∧
              |yQ.2.2.1.1 - yP.2.2.1.1| < ε ∧ |yQ.2.2.2 - yP.2.2.2| < ε := by
  obtain ⟨_, U, δ₀, _, hδ₀_pos, _, _, hClose⟩ := exists_thickening_uniform_bounds P
  obtain ⟨_, U', δ'₀, _, hδ'₀_pos, _, _, hClose'⟩ := exists_thickening_uniform_bounds P'
  have hP_U : U.SatisfiedBy P.toTypeSigmaExpandingMap :=
    (hClose P (IsCloseRegularCantor.refl P hδ₀_pos)).2.2
  have hP'_U : U'.SatisfiedBy P'.toTypeSigmaExpandingMap :=
    (hClose' P' (IsCloseRegularCantor.refl P' hδ'₀_pos)).2.2
  let a₀ : ℝ := (U.lipConst⁻¹ * (U.MMax⁻¹ ^ m * U.minL)) / U.maxL
  have ha₀_pos : 0 < a₀ := by
    have := U.lipConst_pos; have := U.minL_pos; have := U.one_le_maxL; have := U.two_le_MMax
    dsimp [a₀]; positivity
  let A_max : ℝ := U.lipConst * (U.cMin⁻¹ ^ m * U.maxL) / U.minL
  let A'_max : ℝ := U'.lipConst * (U'.cMin⁻¹ ^ n * U'.maxL) / U'.minL
  have hA_max_pos : 0 < A_max := by
    have := U.lipConst_pos; have := U.minL_pos; have := U.one_le_maxL; have := U.one_lt_cMin
    dsimp [A_max]; positivity
  have hA'_max_pos : 0 < A'_max := by
    have := U'.lipConst_pos; have := U'.minL_pos; have := U'.one_le_maxL; have := U'.one_lt_cMin
    dsimp [A'_max]; positivity
  let B_max : ℝ := U.maxL + maxAbsLeftEnd P + A_max * (maxAbsLeftEnd P + 1) + 2
  let B'_max : ℝ := U'.maxL + maxAbsLeftEnd P' + A'_max * (maxAbsLeftEnd P' + 1) + 2
  have hB_max_pos : 0 < B_max := by
    have := zero_le_maxAbsLeftEnd P; have := U.one_le_maxL; dsimp [B_max]; positivity
  have hB'_max_pos : 0 < B'_max := by
    have := zero_le_maxAbsLeftEnd P'; have := U'.one_le_maxL; dsimp [B'_max]; positivity
  let M_num : ℝ := s1 * A'_max + s1 * B'_max + t1 + B_max + 1
  have hM_num_pos : 0 < M_num := by
    have hs1_pos : 0 < s1 := hs0.trans_le hs01
    dsimp [M_num]; positivity
  let K_tot : ℝ := (A_max + M_num * 1) / (a₀ * a₀) * (s1 + 1)
  have hK_tot_pos : 0 < K_tot := by
    have hs1_pos : 0 < s1 := hs0.trans_le hs01
    dsimp [K_tot]; positivity
  let ε₁ : ℝ := ε / (2 * K_tot)
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hren⟩ := exists_isClose_renormWord_one_uniform P m hε₁_pos
  obtain ⟨δ'₁, hδ'₁_pos, hren'⟩ := exists_isClose_renormWord_one_uniform P' n hε₁_pos
  let δ := min (min δ₀ δ'₀) (min 1 (min δ₁ δ'₁))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₀_pos hδ'₀_pos) (lt_min one_pos (lt_min hδ₁_pos hδ'₁_pos))
  refine ⟨δ, hδ_pos, fun Q Q' hQ hQ' ↦ ?_⟩
  obtain ⟨hB, _, hQ_U⟩ := hClose Q
    (isCloseRegularCantor_mono hQ ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hB', _, hQ'_U⟩ := hClose' Q'
    (isCloseRegularCantor_mono hQ' ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hB_r, hren_Q⟩ := hren Q (isCloseRegularCantor_mono hQ
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨hB'_r, hren'_Q'⟩ := hren' Q' (isCloseRegularCantor_mono hQ'
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hBB : hB = hB_r := rfl
  have hBB' : hB' = hB'_r := rfl
  subst hBB; subst hBB'
  refine ⟨hB, hB', fun u w w' hw hw' _ hs1_le ht1_le ↦ ?_⟩
  dsimp only
  let x := relativeHomeomorph (presentationTransitions P) (presentationTransitions P') u
  let yQ := relativeHomeomorph (presentationTransitions P) (presentationTransitions P')
    (quotientRenormWord (toTypeSigmaExpandingMapOn Q hB)
      (toTypeSigmaExpandingMapOn Q' hB') u w w' hw hw')
  let yP := relativeHomeomorph (presentationTransitions P) (presentationTransitions P')
    (quotientRenormWord P.toTypeSigmaExpandingMap
      P'.toTypeSigmaExpandingMap u w w' hw hw')
  change yQ.1 = yP.1 ∧ yQ.2.1 = yP.2.1 ∧
    |yQ.2.2.1.1 - yP.2.2.1.1| < ε ∧ |yQ.2.2.2 - yP.2.2.2| < ε
  have hy_fst : yQ.1 = yP.1 := by
    dsimp only [yQ, yP]
    rw [relativeHomeomorph_fst, relativeHomeomorph_fst, leftShiftProj_quotientRenormWord,
      leftShiftProj_quotientRenormWord]
  have hy_snd_fst : yQ.2.1 = yP.2.1 := by
    dsimp only [yQ, yP]
    rw [relativeHomeomorph_snd_fst, relativeHomeomorph_snd_fst, rightShiftProj_quotientRenormWord,
      rightShiftProj_quotientRenormWord]
  refine ⟨hy_fst, hy_snd_fst, ?_⟩
  let gQ := toTypeSigmaExpandingMapOn Q hB
  let gQ' := toTypeSigmaExpandingMapOn Q' hB'
  let gP := P.toTypeSigmaExpandingMap
  let gP' := P'.toTypeSigmaExpandingMap
  have hu_eq : u = affinePairMk (presentationTransitions P) (presentationTransitions P')
      ((x.1, 1), (x.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2)) :=
    ((relativeHomeomorph _ _).left_inv u).symm
  have h_coords : ∀ (G : TypeSigmaExpandingMap (presentationTransitions P))
      (G' : TypeSigmaExpandingMap (presentationTransitions P')),
      let y := relativeHomeomorph (presentationTransitions P) (presentationTransitions P')
        (quotientRenormWord G G' u w w' hw hw')
      let A1 := (G.renormWord (x.1, 1) w ((relativeHomeomorph_fst u).symm ▸ hw)).2
      let A1' := (G'.renormWord (x.2.1, 1) w' ((relativeHomeomorph_snd_fst u).symm ▸ hw')).2
      y.2.2.1.1 = (x.2.2.1.1 * affineSlope A1') / affineSlope A1 ∧
      y.2.2.2 = (x.2.2.1.1 * affineOffset A1' + x.2.2.2 - affineOffset A1) / affineSlope A1 := by
    intro G G' y A1 A1'
    dsimp only [y]
    rw [quotientRenormWord_congr_left G G' hu_eq w w' hw hw', quotientRenormWord_mk,
      relativeHomeomorph_mk]
    have hw'1 : w'.head = thetaZero x.2.1 := (relativeHomeomorph_snd_fst u).symm ▸ hw'
    have hsm : G'.renormWord (x.2.1, mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2) w' hw'1 =
        ((G'.renormWord (x.2.1, 1) w' hw'1).1,
          mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2 *
            (G'.renormWord (x.2.1, 1) w' hw'1).2) :=
      G'.renormWord_smul (mkAffineEquiv x.2.2.1.1 x.2.2.1.2 x.2.2.2) (x.2.1, 1) w' hw'1
    dsimp only [A1, A1']
    rw [hsm, affineSlope_mul, affineSlope_mkAffineEquiv, affineOffset_mul,
      affineSlope_mkAffineEquiv, affineOffset_mkAffineEquiv]
    exact ⟨rfl, rfl⟩
  have hcQ := h_coords gQ gQ'
  have hcP := h_coords gP gP'
  dsimp only [yQ, yP]
  rw [hcQ.1, hcP.1, hcQ.2, hcP.2]
  set A_Q := (gQ.renormWord (x.1, 1) w ((relativeHomeomorph_fst u).symm ▸ hw)).2
  set A_P := (gP.renormWord (x.1, 1) w ((relativeHomeomorph_fst u).symm ▸ hw)).2
  set A'_Q := (gQ'.renormWord (x.2.1, 1) w' ((relativeHomeomorph_snd_fst u).symm ▸ hw')).2
  set A'_P := (gP'.renormWord (x.2.1, 1) w' ((relativeHomeomorph_snd_fst u).symm ▸ hw')).2
  obtain ⟨hsl_lt, hoff_lt⟩ := hren_Q x.1 w ((relativeHomeomorph_fst u).symm ▸ hw)
  obtain ⟨hsl'_lt, hoff'_lt⟩ := hren'_Q' x.2.1 w' ((relativeHomeomorph_snd_fst u).symm ▸ hw')
  have hs1_pos : 0 < s1 := hs0.trans_le hs01
  have hdenQ_ge : a₀ ≤ |affineSlope A_Q| :=
    hQ_U.abs_affineSlope_renormWord_ge x.1 w ((relativeHomeomorph_fst u).symm ▸ hw)
  have hdenP_ge : a₀ ≤ |affineSlope A_P| :=
    hP_U.abs_affineSlope_renormWord_ge x.1 w ((relativeHomeomorph_fst u).symm ▸ hw)
  have hdenP_le : |affineSlope A_P| ≤ A_max :=
    hP_U.abs_affineSlope_renormWord_le x.1 w ((relativeHomeomorph_fst u).symm ▸ hw)
  have hA'P_le : |affineSlope A'_P| ≤ A'_max :=
    hP'_U.abs_affineSlope_renormWord_le x.2.1 w' ((relativeHomeomorph_snd_fst u).symm ▸ hw')
  have h_off_bd_P : |affineOffset A_P| ≤ B_max :=
    abs_affineOffset_renormWord_le P hP_U x.1 w ((relativeHomeomorph_fst u).symm ▸ hw)
  have h_off'_bd_P : |affineOffset A'_P| ≤ B'_max :=
    abs_affineOffset_renormWord_le P' hP'_U x.2.1 w' ((relativeHomeomorph_snd_fst u).symm ▸ hw')
  have hs_diff_num : |x.2.2.1.1 * affineSlope A'_Q - x.2.2.1.1 * affineSlope A'_P| ≤
      (s1 + 1) * ε₁ := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (by linarith) hsl'_lt.le (abs_nonneg _) (by positivity)
  have hs_num_le : |x.2.2.1.1 * affineSlope A'_P| ≤ M_num := by
    rw [abs_mul]
    have h1 := mul_le_mul hs1_le hA'P_le (abs_nonneg _) hs1_pos.le
    dsimp [M_num]
    linarith [mul_nonneg hs1_pos.le hB'_max_pos.le, hB_max_pos]
  have hsl_den_diff : |affineSlope A_Q - affineSlope A_P| ≤ 1 * ((s1 + 1) * ε₁) := by
    rw [one_mul]; exact hsl_lt.le.trans (le_mul_of_one_le_left hε₁_pos.le (by linarith [hs1_pos]))
  have hs_res := abs_div_sub_div_abs_le (bmax := 1) hdenQ_ge hdenP_ge ha₀_pos ha₀_pos
    hdenP_le hs_num_le hs_diff_num hsl_den_diff (by positivity)
  have hs_lt : |(x.2.2.1.1 * affineSlope A'_Q) / affineSlope A_Q -
      (x.2.2.1.1 * affineSlope A'_P) / affineSlope A_P| < ε := by
    calc |(x.2.2.1.1 * affineSlope A'_Q) / affineSlope A_Q -
          (x.2.2.1.1 * affineSlope A'_P) / affineSlope A_P|
      ≤ (A_max + M_num * 1) / (a₀ * a₀) * ((s1 + 1) * ε₁) := hs_res
    _ = K_tot * ε₁ := by dsimp [K_tot]; ring
    _ = ε / 2 := by dsimp [ε₁]; field_simp [hK_tot_pos.ne']
    _ < ε := half_lt_self hε
  have ht_diff_num : |(x.2.2.1.1 * affineOffset A'_Q + x.2.2.2 - affineOffset A_Q) -
      (x.2.2.1.1 * affineOffset A'_P + x.2.2.2 - affineOffset A_P)| ≤ (s1 + 1) * ε₁ := by
    have heq : (x.2.2.1.1 * affineOffset A'_Q + x.2.2.2 - affineOffset A_Q) -
        (x.2.2.1.1 * affineOffset A'_P + x.2.2.2 - affineOffset A_P) =
        x.2.2.1.1 * (affineOffset A'_Q - affineOffset A'_P) -
          (affineOffset A_Q - affineOffset A_P) := by ring
    rw [heq]
    have h1 : |x.2.2.1.1 * (affineOffset A'_Q - affineOffset A'_P)| ≤ s1 * ε₁ := by
      rw [abs_mul]; exact mul_le_mul hs1_le hoff'_lt.le (abs_nonneg _) hs1_pos.le
    have htri := abs_sub (x.2.2.1.1 * (affineOffset A'_Q - affineOffset A'_P))
      (affineOffset A_Q - affineOffset A_P)
    linarith
  have ht_num_le : |x.2.2.1.1 * affineOffset A'_P + x.2.2.2 - affineOffset A_P| ≤ M_num := by
    have h1 : |x.2.2.1.1 * affineOffset A'_P| ≤ s1 * B'_max := by
      rw [abs_mul]; exact mul_le_mul hs1_le h_off'_bd_P (abs_nonneg _) hs1_pos.le
    have htri : |x.2.2.1.1 * affineOffset A'_P + x.2.2.2 - affineOffset A_P| ≤
        |x.2.2.1.1 * affineOffset A'_P| + |x.2.2.2| + |affineOffset A_P| :=
      (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    dsimp [M_num]
    linarith [mul_nonneg hs1_pos.le hA'_max_pos.le]
  have ht_res := abs_div_sub_div_abs_le (bmax := 1) hdenQ_ge hdenP_ge ha₀_pos ha₀_pos
    hdenP_le ht_num_le ht_diff_num hsl_den_diff (by positivity)
  have ht_lt : |(x.2.2.1.1 * affineOffset A'_Q + x.2.2.2 - affineOffset A_Q) / affineSlope A_Q -
      (x.2.2.1.1 * affineOffset A'_P + x.2.2.2 - affineOffset A_P) / affineSlope A_P| < ε := by
    calc |(x.2.2.1.1 * affineOffset A'_Q + x.2.2.2 - affineOffset A_Q) / affineSlope A_Q -
          (x.2.2.1.1 * affineOffset A'_P + x.2.2.2 - affineOffset A_P) / affineSlope A_P|
      ≤ (A_max + M_num * 1) / (a₀ * a₀) * ((s1 + 1) * ε₁) := ht_res
    _ = K_tot * ε₁ := by dsimp [K_tot]; ring
    _ = ε / 2 := by dsimp [ε₁]; field_simp [hK_tot_pos.ne']
    _ < ε := half_lt_self hε
  exact ⟨hs_lt, ht_lt⟩

end AffineRescalingAndRenormConvergence

end Papers.arxiv_1306_5879
