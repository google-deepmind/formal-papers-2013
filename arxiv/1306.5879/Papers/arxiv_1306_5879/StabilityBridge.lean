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

public import Papers.arxiv_1306_5879.StabilityPerturbation

import Mathlib.Tactic

/-!
# Perturbation Stability of Recurrent Compact Sets (Proposition 1, Part 2)

This module establishes the perturbation persistence half of Proposition 1 (`H.tex`, lines 262–265)
for general $C^{1+\varepsilon}$ regular Cantor presentations in Lean with standard axioms, together
with uniform finite-cover bounds and affine rescaling identities used by the Cantor-set
intersection bridge in `AffineStabilityBridge.lean`.

## Main declarations

* `Papers.arxiv_1306_5879.isRecurrentCompact_of_isCloseRegularCantor`: $C^{1+\varepsilon}$
  perturbation persistence of `IsRecurrentCompact`.
* `Papers.arxiv_1306_5879.hasIntersectingLimitGeoms_of_isClose_isRecurrentCompact`,
  `Papers.arxiv_1306_5879.exists_isOpen_hasIntersectingLimitGeoms_of_isClose_isRecurrentCompact`:
  Proposition 1 (Part 2): $C^{1+\varepsilon}$ perturbation stability of limit-geometry intersections
  and open neighborhoods of configurations in `L`.
* `Papers.arxiv_1306_5879.exists_uniform_recurrent_step_bounds`: uniform coordinate bounds,
  word-length cap, and interior margin for a recurrent compact set.

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 262–265, Proposition 1): persistence of recurrent compact sets
  under small $C^{1+\varepsilon}$ perturbations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Affine

/-! ### 1. Symbolic concatenation, word rescaling, and affine bridge identities -/

section BridgeWordHelpers

lemma appendWord_concat {A : Type*} {B : Finset (A × A)}
    (θ : LeftShiftSpace B) {m n : ℕ}
    (w₁ : AdmissibleWord B m) (w₂ : AdmissibleWord B n) (hc : w₁.last = w₂.head)
    (hw₁ : w₁.head = thetaZero θ)
    (hwc : (w₁.concat w₂ hc).head = thetaZero θ)
    (hw₂ : w₂.head = thetaZero (appendWord θ w₁ hw₁)) :
    appendWord θ (w₁.concat w₂ hc) hwc = appendWord (appendWord θ w₁ hw₁) w₂ hw₂ := by
  ext z
  rw [appendWord_def, appendWord_def]
  by_cases hn : -(n : ℤ) < z.1
  · have hmn : -((m + n : ℕ) : ℤ) < z.1 := by omega
    rw [dite_eq_left hmn, dite_eq_left hn]
    have hgt : ¬ (z.1 + ((m + n : ℕ) : ℤ)).toNat ≤ m := by omega
    have heq : (w₁.concat w₂ hc) ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat, by omega⟩ =
        w₂ ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat - m, by omega⟩ := by
      change (if hi : (z.1 + ((m + n : ℕ) : ℤ)).toNat ≤ m then
        w₁ ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat, by omega⟩
        else w₂ ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat - m, by omega⟩) = _
      rw [dite_eq_right hgt]
    rw [heq]
    congr 1; ext; dsimp; omega
  · rw [dite_eq_right hn, appendWord_def]
    by_cases hm : -((m + n : ℕ) : ℤ) < z.1
    · rw [dite_eq_left hm]
      have hle : (z.1 + ((m + n : ℕ) : ℤ)).toNat ≤ m := by omega
      have heq : (w₁.concat w₂ hc) ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat, by omega⟩ =
          w₁ ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat, by omega⟩ := by
        change (if hi : (z.1 + ((m + n : ℕ) : ℤ)).toNat ≤ m then
          w₁ ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat, by omega⟩
          else w₂ ⟨(z.1 + ((m + n : ℕ) : ℤ)).toNat - m, by omega⟩) = _
        rw [dite_eq_left hle]
      rw [heq]
      have hm' : -(m : ℤ) < z.1 + (n : ℤ) := by push_cast at hm; linarith
      rw [dite_eq_left hm']
      congr 1; ext; dsimp; omega
    · have hm' : ¬ -(m : ℤ) < z.1 + (n : ℤ) := by omega
      rw [dite_eq_right hm, dite_eq_right hm']
      exact congrArg _ (Subtype.ext (by dsimp; omega))

lemma thetaSuffix_appendWord {A : Type*} {B : Finset (A × A)}
    (θ : LeftShiftSpace B) {m : ℕ} (w : AdmissibleWord B m) (hw : w.head = thetaZero θ) :
    thetaSuffix (appendWord θ w hw) m = w := by
  ext i
  rw [thetaSuffix_apply, appendWord_def]
  by_cases hi : i.val = 0
  · have hnot : ¬ -(m : ℤ) < (i.val : ℤ) - (m : ℤ) := by omega
    rw [dite_eq_right hnot]
    have h0 : (⟨(i.val : ℤ) - (m : ℤ) + (m : ℤ), by simp [hi]⟩ : {z : ℤ // z ≤ 0}) =
        ⟨0, le_rfl⟩ := Subtype.ext (by dsimp; simp [hi])
    rw [h0, ← thetaZero_def, ← hw, AdmissibleWord.head_def]
    congr 1; ext; exact hi.symm
  · have hlt : -(m : ℤ) < (i.val : ℤ) - (m : ℤ) := by omega
    rw [dite_eq_left hlt]
    congr 1; ext; dsimp; omega

lemma rescalingAffineEquiv_symm_baseLeft {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    (g.rescalingAffineEquiv w)⁻¹ (g.baseLeft w.last) = g.wordInvBranch w (g.baseLeft w.last) := by
  apply (g.rescalingAffineEquiv w).injective
  change (g.rescalingAffineEquiv w) ((g.rescalingAffineEquiv w).symm (g.baseLeft w.last)) = _
  rw [AffineEquiv.apply_symm_apply, TypeSigmaExpandingMap.rescalingAffineEquiv_apply,
    g.rescalingAffine_baseLeft]

lemma rescalingAffineEquiv_symm_baseRight {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    (g.rescalingAffineEquiv w)⁻¹ (g.baseRight w.last) =
      g.wordInvBranch w (g.baseRight w.last) := by
  apply (g.rescalingAffineEquiv w).injective
  change (g.rescalingAffineEquiv w) ((g.rescalingAffineEquiv w).symm (g.baseRight w.last)) = _
  rw [AffineEquiv.apply_symm_apply, TypeSigmaExpandingMap.rescalingAffineEquiv_apply,
    g.rescalingAffine_baseRight]

lemma affineEquiv_ext_two_points {A₁ A₂ : ℝ ≃ᵃ[ℝ] ℝ} {a b : ℝ} (hab : a ≠ b)
    (ha : A₁ a = A₂ a) (hb : A₁ b = A₂ b) : A₁ = A₂ := by
  have hsl : affineSlope A₁ = affineSlope A₂ := by
    have h1 := affineEquiv_apply_eq A₁ b
    have h2 := affineEquiv_apply_eq A₁ a
    have h3 := affineEquiv_apply_eq A₂ b
    have h4 := affineEquiv_apply_eq A₂ a
    have hsub : (affineSlope A₁ - affineSlope A₂) * (b - a) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hab.symm))
  apply affineEquiv_ext_slope_offset hsl
  have h1 := affineEquiv_apply_eq A₁ a
  have h2 := affineEquiv_apply_eq A₂ a
  rw [hsl] at h1
  linarith

lemma renormWord_one_eq_rescalingAffineEquiv_symm_of_isAffine
    {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}
    (g : TypeSigmaExpandingMap B) (hg : g.IsAffine) (θ : LeftShiftSpace B) {n : ℕ}
    (w : AdmissibleWord B n) (hw : w.head = thetaZero θ) :
    (g.renormWord (θ, 1) w hw).2 = (g.rescalingAffineEquiv w)⁻¹ := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr hle
  have hR : g.baseRight w.last ∈ g.baseInterval w.last := right_mem_Icc.mpr hle
  have eval_eq : ∀ {x : ℝ}, x ∈ g.baseInterval w.last →
      (g.renormWord (θ, 1) w hw).2 x = g.wordInvBranch w x := by
    intro x hx
    have hconj := g.renormWord_limitGeom_eq (θ, 1) w hw hx
    have hfx : g.wordInvBranch w x ∈ g.baseInterval (thetaZero θ) :=
      hw ▸ g.mapsTo_wordInvBranch w hx
    have hz : thetaZero (g.renormWord (θ, 1) w hw).1 = w.last := g.thetaZero_renormWord _ _ _
    have hx' : x ∈ g.baseInterval (thetaZero (g.renormWord (θ, 1) w hw).1) := hz.symm ▸ hx
    rw [g.limitGeom_eq_id_of_isAffine hg θ hfx,
      g.limitGeom_eq_id_of_isAffine hg _ hx'] at hconj
    exact hconj.symm
  refine affineEquiv_ext_two_points (g.lt_base w.last).ne ?_ ?_
  · rw [eval_eq hL, rescalingAffineEquiv_symm_baseLeft]
  · rw [eval_eq hR, rescalingAffineEquiv_symm_baseRight]

/-- If `P : RegularCantorPresentation r` is affine, then `P.toTypeSigmaExpandingMap` is affine. -/
theorem RegularCantorPresentation.isAffine_toTypeSigmaExpandingMap {r : ℕ}
    (P : RegularCantorPresentation r) (hP : P.IsAffine) :
    P.toTypeSigmaExpandingMap.IsAffine := by
  intro e
  rcases hP e.1.1 with ⟨c, hc⟩
  refine ⟨c, P.expandingMap (P.leftEnd e.1.1) - c * P.leftEnd e.1.1, fun x hx ↦ ?_⟩
  have hx_sub : x ∈ P.markovInterval e.1.1 := by
    rw [P.toTypeSigmaExpandingMap_subInterval e] at hx; exact hx.1
  have hL_mem : P.leftEnd e.1.1 ∈ P.markovInterval e.1.1 := by
    rw [P.markovInterval_apply]; exact left_mem_Icc.mpr (P.lt_end e.1.1).le
  have hdiff : ∀ t ∈ P.markovInterval e.1.1,
      HasDerivAt P.expandingMap c t := fun t ht ↦ by
    have hd : DifferentiableAt ℝ P.expandingMap t :=
      (P.contDiffOn_nbhd.differentiableOn one_ne_zero).differentiableAt
        (P.isOpen_domainNbhd.mem_nhds (P.markovInterval_subset_domainNbhd e.1.1 ht))
    rw [← hc t ht]
    exact hd.hasDerivAt
  have hconst : P.expandingMap x - c * x =
      P.expandingMap (P.leftEnd e.1.1) - c * P.leftEnd e.1.1 := by
    rw [P.markovInterval_apply] at hL_mem hx_sub
    exact convex_Icc (P.leftEnd e.1.1) (P.rightEnd e.1.1) |>.is_const_of_fderivWithin_eq_zero
      (f := fun t ↦ P.expandingMap t - c * t)
      (fun t ht ↦ ((hdiff t (P.markovInterval_apply _ ▸ ht)).sub
        ((hasDerivAt_id t).const_mul c)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have hda : HasDerivAt (fun u ↦ P.expandingMap u - c * u) (c - c * 1) t :=
          (hdiff t (P.markovInterval_apply _ ▸ ht)).sub ((hasDerivAt_id t).const_mul c)
        rw [mul_one, sub_self] at hda
        ext; simp [hda.hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc (P.lt_end e.1.1) t ht)])
      hx_sub hL_mem
  rw [P.toTypeSigmaExpandingMap_branch]
  linarith

lemma approxWordGeom_eq_id_of_isAffine {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (g : TypeSigmaExpandingMap B) (hg : g.IsAffine) {n : ℕ}
    (w : AdmissibleWord B n) {x : ℝ} (hx : x ∈ g.baseInterval w.last) :
    g.approxWordGeom w x = x := by
  have himg : ∀ (m : ℕ) (u : AdmissibleWord B m), ∃ a b : ℝ, a ≠ 0 ∧
      ∀ y ∈ g.baseInterval u.last, g.wordInvBranch u y = a * y + b := by
    intro m
    induction m with
    | zero =>
      intro u
      refine ⟨1, 0, one_ne_zero, fun y _ ↦ ?_⟩
      rw [TypeSigmaExpandingMap.wordInvBranch_zero_apply]; ring
    | succ k ih =>
      intro u
      obtain ⟨a, b, ha, ih_eq⟩ := ih u.tail
      let e : B := ⟨(u 0, u 1), u.step_mem 0⟩
      rcases hg e with ⟨p, q, hpq⟩
      have hp_ne : p ≠ 0 := by
        intro hp0; subst hp0
        have hL := g.branch_invBranch e (left_mem_Icc.mpr (g.lt_base e.1.2).le)
        have hR := g.branch_invBranch e (right_mem_Icc.mpr (g.lt_base e.1.2).le)
        rw [hpq _ (g.mapsTo_invBranch e (left_mem_Icc.mpr (g.lt_base e.1.2).le)),
          zero_mul, zero_add] at hL
        rw [hpq _ (g.mapsTo_invBranch e (right_mem_Icc.mpr (g.lt_base e.1.2).le)),
          zero_mul, zero_add] at hR
        exact (g.lt_base e.1.2).ne (hL.symm.trans hR)
      refine ⟨a / p, (b - q) / p, div_ne_zero ha hp_ne, fun y hy ↦ ?_⟩
      have hlast : u.tail.last = u.last := rfl
      have htail_mem : g.wordInvBranch u.tail y ∈ g.baseInterval e.1.2 := by
        have hhead : u.tail.head = e.1.2 := rfl
        exact hhead ▸ g.mapsTo_wordInvBranch u.tail (hlast.symm ▸ hy)
      have hbr := g.branch_invBranch e htail_mem
      rw [hpq _ (g.mapsTo_invBranch e htail_mem)] at hbr
      rw [g.wordInvBranch_succ_apply]
      have hy_tail := ih_eq y (hlast.symm ▸ hy)
      have hinv : g.invBranch e (g.wordInvBranch u.tail y) =
          (g.wordInvBranch u.tail y - q) / p := eq_div_of_mul_eq hp_ne (by linarith)
      rw [hinv, hy_tail]; ring
  rcases himg n w with ⟨a, b, ha, haff⟩
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL_val := haff _ (left_mem_Icc.mpr hle)
  have hR_val := haff _ (right_mem_Icc.mpr hle)
  have hx_val := haff x hx
  have hlen_ne : g.baseRight w.last - g.baseLeft w.last ≠ 0 := (g.baseLength_pos w.last).ne'
  rw [TypeSigmaExpandingMap.approxWordGeom_def, TypeSigmaExpandingMap.rescalingAffine_apply,
    TypeSigmaExpandingMap.rescalingSlope_def, TypeSigmaExpandingMap.baseLength_def,
    hL_val, hR_val, hx_val]
  have hden : (a * g.baseRight w.last + b) - (a * g.baseLeft w.last + b) =
      a * (g.baseRight w.last - g.baseLeft w.last) := by ring
  rw [hden]
  field_simp [ha, hlen_ne]; ring

end BridgeWordHelpers

/-! ### 2. Finite cover and $C^{1+\varepsilon}$ persistence of `IsRecurrentCompact` -/

section RecurrentCompactPersistence

lemma isCloseRegularCantor_mono' {r : ℕ} {P Q : RegularCantorPresentation r} {δ δ₀ : ℝ}
    (hQ : IsCloseRegularCantor P Q δ) (hδ : δ ≤ δ₀) :
    IsCloseRegularCantor P Q δ₀ :=
  ⟨fun i ↦ ⟨(hQ.1 i).1.trans_le hδ, (hQ.1 i).2.trans_le hδ⟩,
    hQ.2.1.trans_le hδ, hQ.2.2.1.trans_le hδ,
    fun i ↦ ⟨(hQ.2.2.2 i).1, fun x hx ↦
      ⟨((hQ.2.2.2 i).2 x hx).1.trans_le hδ, ((hQ.2.2.2 i).2 x hx).2.trans_le hδ⟩⟩⟩

private structure LocalCoverPiece {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))) where
  m : ℕ
  n : ℕ
  len_pos : 0 < m + n
  w : AdmissibleWord (presentationTransitions P) m
  w' : AdmissibleWord (presentationTransitions P') n
  V : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))
  isOpen_V : IsOpen V
  head_eq : ∀ v ∈ V, w.head = thetaZero (leftShiftProj v) ∧
    w'.head = thetaZero (rightShiftProj v)
  U_sym : Set (LeftShiftSpace (presentationTransitions P) ×
    LeftShiftSpace (presentationTransitions P'))
  isOpen_U_sym : IsOpen U_sym
  c_s : ℝ
  c_t : ℝ
  r_u : ℝ
  r_pos : 0 < r_u
  map_mem : ∀ (v : AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))
    (hv : v ∈ V),
    let yP := relativeHomeomorph _ _
      (quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap v w w'
        (head_eq v hv).1 (head_eq v hv).2)
    (yP.1, yP.2.1) ∈ U_sym ∧ |yP.2.2.1.1 - c_s| < r_u ∧ |yP.2.2.2 - c_t| < r_u
  ball_subset : ∀ (θ : LeftShiftSpace (presentationTransitions P))
    (θ' : LeftShiftSpace (presentationTransitions P'))
    (s' t' : ℝ),
    (θ, θ') ∈ U_sym → |s' - c_s| < 2 * r_u → |t' - c_t| < 2 * r_u →
      ∃ hs' : s' ≠ 0,
        (relativeHomeomorph _ _).symm (θ, θ', ⟨s', hs'⟩, t') ∈ interior L

private structure CoverChart {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P')))
    (ε_cov : ℝ) where
  m : ℕ
  n : ℕ
  len_pos : 0 < m + n
  w : AdmissibleWord (presentationTransitions P) m
  w' : AdmissibleWord (presentationTransitions P') n
  V : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))
  isOpen_V : IsOpen V
  head_eq : ∀ v ∈ V, w.head = thetaZero (leftShiftProj v) ∧
    w'.head = thetaZero (rightShiftProj v)
  ball_subset : ∀ (v : AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))
    (hv : v ∈ V),
    let yP := relativeHomeomorph _ _
      (quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap v w w'
        (head_eq v hv).1 (head_eq v hv).2)
    ∀ (s' t' : ℝ),
      |s' - yP.2.2.1.1| < ε_cov → |t' - yP.2.2.2| < ε_cov →
      ∃ hs' : s' ≠ 0,
        (relativeHomeomorph _ _).symm (yP.1, yP.2.1, ⟨s', hs'⟩, t') ∈ interior L

private lemma exists_finite_cover_isRecurrentCompact {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    (hL : IsRecurrentCompact P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap L) :
    ∃ (s0 s1 t1 ε_cov : ℝ), 0 < s0 ∧ s0 ≤ s1 ∧ 0 ≤ t1 ∧ 0 < ε_cov ∧
      (∀ u ∈ L,
        s0 ≤ |(relativeHomeomorph _ _ u).2.2.1.1| ∧
        |(relativeHomeomorph _ _ u).2.2.1.1| ≤ s1 ∧
        |(relativeHomeomorph _ _ u).2.2.2| ≤ t1) ∧
      ∃ (k : ℕ) (_ : 0 < k) (chart : Fin k → CoverChart P P' L ε_cov),
        L ⊆ ⋃ i : Fin k, (chart i).V := by
  classical
  let B := presentationTransitions P
  let B' := presentationTransitions P'
  let Φ := relativeHomeomorph B B'
  have hS_comp : IsCompact (Φ '' L) := hL.2.1.image Φ.continuous
  have hS_ne : (Φ '' L).Nonempty := hL.1.image Φ
  have h_s_cont : Continuous (fun x : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ ↦
      |x.2.2.1.1|) :=
    continuous_abs.comp (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
      continuous_snd)))
  have h_t_cont : Continuous (fun x : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ ↦
      |x.2.2.2|) :=
    continuous_abs.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  obtain ⟨xmin, _, hxmin_min⟩ := hS_comp.exists_isMinOn hS_ne h_s_cont.continuousOn
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := hS_comp.exists_isMaxOn hS_ne h_s_cont.continuousOn
  obtain ⟨ytmax, _, hytmax_max⟩ := hS_comp.exists_isMaxOn hS_ne h_t_cont.continuousOn
  let s0 := |xmin.2.2.1.1|
  let s1 := |xmax.2.2.1.1|
  let t1 := |ytmax.2.2.2|
  have hs0_pos : 0 < s0 := abs_pos.mpr xmin.2.2.1.2
  have hs01 : s0 ≤ s1 := hxmin_min hxmax_mem
  have ht1_nn : 0 ≤ t1 := abs_nonneg _
  have h_bounds : ∀ u ∈ L, s0 ≤ |(Φ u).2.2.1.1| ∧ |(Φ u).2.2.1.1| ≤ s1 ∧ |(Φ u).2.2.2| ≤ t1 :=
    fun u hu ↦ ⟨hxmin_min (mem_image_of_mem Φ hu), hxmax_max (mem_image_of_mem Φ hu),
      hytmax_max (mem_image_of_mem Φ hu)⟩
  let O' : Set (LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ) :=
    Φ '' interior L
  have hO'_open : IsOpen O' := Φ.isOpen_image.mpr isOpen_interior
  have h_piece : ∀ u ∈ L, ∃ piece : LocalCoverPiece P P' L, u ∈ piece.V := by
    intro u hu
    obtain ⟨m, n, w, w', hw, hw', hlen, hint⟩ := hL.2.2 u hu
    let z0 := Φ (quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap
      u w w' hw hw')
    have hz0 : z0 ∈ O' := mem_image_of_mem Φ hint
    let Ψ : (LeftShiftSpace B × LeftShiftSpace B') × ({s : ℝ // s ≠ 0} × ℝ) →
        LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ :=
      fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2)
    have hΨ_cont : Continuous Ψ :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
    have hO'_pre : IsOpen (Ψ ⁻¹' O') := hO'_open.preimage hΨ_cont
    have hz0_pre : ((z0.1, z0.2.1), (z0.2.2.1, z0.2.2.2)) ∈ Ψ ⁻¹' O' := hz0
    obtain ⟨U_sym, U_num, hU_sym_open, hU_num_open, hz_sym, hz_num, hprod⟩ :=
      isOpen_prod_iff.mp hO'_pre (z0.1, z0.2.1) (z0.2.2.1, z0.2.2.2) hz0_pre
    obtain ⟨U_s, U_t, hU_s_open, hU_t_open, hzs, hzt, hprod_num⟩ :=
      isOpen_prod_iff.mp hU_num_open z0.2.2.1 z0.2.2.2 hz_num
    obtain ⟨rs, hrs_pos, hrs_sub⟩ := Metric.isOpen_iff.mp hU_s_open z0.2.2.1 hzs
    obtain ⟨rt, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp hU_t_open z0.2.2.2 hzt
    let r_u : ℝ := min (min (rs / 2) (rt / 2)) (|z0.2.2.1.1| / 4)
    have hr_u_pos : 0 < r_u :=
      lt_min (lt_min (half_pos hrs_pos) (half_pos hrt_pos))
        (by positivity [abs_pos.mpr z0.2.2.1.2])
    have hrs_bound : 2 * r_u ≤ rs := by
      linarith [min_le_left (min (rs / 2) (rt / 2)) (|z0.2.2.1.1| / 4),
        min_le_left (rs / 2) (rt / 2)]
    have hrt_bound : 2 * r_u ≤ rt := by
      linarith [min_le_left (min (rs / 2) (rt / 2)) (|z0.2.2.1.1| / 4),
        min_le_right (rs / 2) (rt / 2)]
    have hs_nz_bound : 2 * r_u < |z0.2.2.1.1| := by
      have h1 := min_le_right (min (rs / 2) (rt / 2)) (|z0.2.2.1.1| / 4)
      have hpos : 0 < |z0.2.2.1.1| := abs_pos.mpr z0.2.2.1.2
      linarith
    let _ : TopologicalSpace (Fin r) := ⊥; have _ : DiscreteTopology (Fin r) := ⟨rfl⟩
    let _ : TopologicalSpace (Fin r') := ⊥; have _ : DiscreteTopology (Fin r') := ⟨rfl⟩
    let dom : Set (AffinePairQuotient B B') :=
      {v | thetaZero (leftShiftProj v) = w.head ∧ thetaZero (rightShiftProj v) = w'.head}
    have hcont_th1 : Continuous (fun θ : LeftShiftSpace B ↦ thetaZero θ) :=
      continuous_eval_leftShift ⟨0, le_rfl⟩
    have hcont_th2 : Continuous (fun θ' : LeftShiftSpace B' ↦ thetaZero θ') :=
      continuous_eval_leftShift ⟨0, le_rfl⟩
    have hdom_open : IsOpen dom :=
      ((isOpen_discrete ({w.head} : Set (Fin r))).preimage
          (hcont_th1.comp continuous_leftShiftProj)).inter
        ((isOpen_discrete ({w'.head} : Set (Fin r'))).preimage
          (hcont_th2.comp continuous_rightShiftProj))
    let f : dom → LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ :=
      fun v ↦ Φ (quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap
        v.1 w w' v.2.1.symm v.2.2.symm)
    have hf_cont : Continuous f :=
      Φ.continuous.comp (continuous_quotientRenormWord P.toTypeSigmaExpandingMap
        P'.toTypeSigmaExpandingMap w w')
    let W_target : Set (LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ) :=
      {y | (y.1, y.2.1) ∈ U_sym ∧ |y.2.2.1.1 - z0.2.2.1.1| < r_u ∧ |y.2.2.2 - z0.2.2.2| < r_u}
    have hW_open : IsOpen W_target := by
      have h1 : IsOpen {y : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ |
          (y.1, y.2.1) ∈ U_sym} :=
        hU_sym_open.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have h2 : IsOpen {y : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ |
          |y.2.2.1.1 - z0.2.2.1.1| < r_u} :=
        isOpen_lt ((continuous_abs.comp ((continuous_subtype_val.comp (continuous_fst.comp
          (continuous_snd.comp continuous_snd))).sub continuous_const))) continuous_const
      have h3 : IsOpen {y : LeftShiftSpace B × LeftShiftSpace B' × {s : ℝ // s ≠ 0} × ℝ |
          |y.2.2.2 - z0.2.2.2| < r_u} :=
        isOpen_lt ((continuous_abs.comp ((continuous_snd.comp (continuous_snd.comp
          continuous_snd)).sub continuous_const))) continuous_const
      exact h1.inter (h2.inter h3)
    let V : Set (AffinePairQuotient B B') := Subtype.val '' (f ⁻¹' W_target)
    have hV_open : IsOpen V :=
      hdom_open.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mp (hW_open.preimage hf_cont)
    have hu_dom : u ∈ dom := ⟨hw.symm, hw'.symm⟩
    have hu_V : u ∈ V := ⟨⟨u, hu_dom⟩, ⟨hz_sym, by simp [f, z0, hr_u_pos],
      by simp [f, z0, hr_u_pos]⟩, rfl⟩
    let pc : LocalCoverPiece P P' L :=
      { m := m
        n := n
        len_pos := hlen
        w := w
        w' := w'
        V := V
        isOpen_V := hV_open
        head_eq := by rintro v ⟨⟨v', hv'⟩, _, rfl⟩; exact ⟨hv'.1.symm, hv'.2.symm⟩
        U_sym := U_sym
        isOpen_U_sym := hU_sym_open
        c_s := z0.2.2.1.1
        c_t := z0.2.2.2
        r_u := r_u
        r_pos := hr_u_pos
        map_mem := by rintro v ⟨⟨v', hv'⟩, hft, rfl⟩; exact hft
        ball_subset := by
          intro θ θ' s' t' hθ hs' ht'
          have hs'_nz : s' ≠ 0 := by
            intro h0; subst h0; simp only [zero_sub, abs_neg] at hs'; linarith
          refine ⟨hs'_nz, ?_⟩
          have hs'_mem : (⟨s', hs'_nz⟩ : {s : ℝ // s ≠ 0}) ∈ U_s := by
            apply hrs_sub
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
            exact hs'.trans_le hrs_bound
          have ht'_mem : t' ∈ U_t := by
            apply hrt_sub
            rw [Metric.mem_ball, Real.dist_eq]
            exact ht'.trans_le hrt_bound
          have hmem_O' : (θ, θ', ⟨s', hs'_nz⟩, t') ∈ O' :=
            hprod (Set.mk_mem_prod hθ (hprod_num (Set.mk_mem_prod hs'_mem ht'_mem)))
          rcases hmem_O' with ⟨w_in, hw_in, hΦ⟩
          rw [← hΦ, Φ.symm_apply_apply]
          exact hw_in }
    exact ⟨pc, hu_V⟩
  choose piece hpiece_V using fun u : L ↦ h_piece u.1 u.2
  have hcover : L ⊆ ⋃ u : L, (piece u).V := fun u hu ↦
    mem_iUnion.mpr ⟨⟨u, hu⟩, hpiece_V ⟨u, hu⟩⟩
  obtain ⟨ι_sub, hι_cov⟩ := hL.2.1.elim_finite_subcover (fun u : L ↦ (piece u).V)
    (fun u ↦ (piece u).isOpen_V) hcover
  have hι_ne : ι_sub.Nonempty := by
    obtain ⟨u0, hu0⟩ := hL.1
    have hu0_cov := hι_cov hu0
    simp only [mem_iUnion, exists_prop] at hu0_cov
    rcases hu0_cov with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  let ε_cov : ℝ := ι_sub.inf' hι_ne fun a ↦ (piece a).r_u
  have hε_cov_pos : 0 < ε_cov := by
    rw [Finset.lt_inf'_iff]; intro a _; exact (piece a).r_pos
  let list_ι := ι_sub.toList
  have hk_pos : 0 < list_ι.length := by
    obtain ⟨a, ha⟩ := hι_ne
    exact List.length_pos_of_ne_nil (List.ne_nil_of_mem (Finset.mem_toList.mpr ha))
  let chart : Fin list_ι.length → CoverChart P P' L ε_cov := fun i ↦
    let a := list_ι[i]
    let p := piece a
    { m := p.m
      n := p.n
      len_pos := p.len_pos
      w := p.w
      w' := p.w'
      V := p.V
      isOpen_V := p.isOpen_V
      head_eq := p.head_eq
      ball_subset := fun v hv s' t' hs' ht' ↦ by
        have hmem := p.map_mem v hv
        have ha_mem : a ∈ ι_sub := Finset.mem_toList.mp (List.getElem_mem _)
        have hε_le : ε_cov ≤ p.r_u := Finset.inf'_le (fun b ↦ (piece b).r_u) ha_mem
        have hs'_dist : |s' - p.c_s| < 2 * p.r_u := by
          have htri := abs_sub_le s' (Φ (quotientRenormWord P.toTypeSigmaExpandingMap
            P'.toTypeSigmaExpandingMap v p.w p.w' (p.head_eq v hv).1 (p.head_eq v hv).2)).2.2.1.1
            p.c_s
          linarith [hmem.2.1]
        have ht'_dist : |t' - p.c_t| < 2 * p.r_u := by
          have htri := abs_sub_le t' (Φ (quotientRenormWord P.toTypeSigmaExpandingMap
            P'.toTypeSigmaExpandingMap v p.w p.w' (p.head_eq v hv).1 (p.head_eq v hv).2)).2.2.2
            p.c_t
          linarith [hmem.2.2]
        exact p.ball_subset _ _ s' t' hmem.1 hs'_dist ht'_dist }
  refine ⟨s0, s1, t1, ε_cov, hs0_pos, hs01, ht1_nn, hε_cov_pos, h_bounds,
    list_ι.length, hk_pos, chart, fun u hu ↦ ?_⟩
  have hcov := hι_cov hu
  simp only [mem_iUnion, exists_prop] at hcov
  rcases hcov with ⟨a, ha, huV⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  refine mem_iUnion.mpr ⟨⟨i, hi_lt⟩, ?_⟩
  change u ∈ (piece list_ι[i]).V
  rw [hi_eq]; exact huV

/-- $C^{1+\varepsilon}$ perturbation persistence of `IsRecurrentCompact`: if `L` is a recurrent
compact set for `(P, P')`, then for all sufficiently close `(Q, Q')` (with matching Markov
transitions `hB, hB'`), `L` remains a recurrent compact set for `(Q, Q')`. -/
theorem isRecurrentCompact_of_isCloseRegularCantor {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    (hL : IsRecurrentCompact P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap L) :
    ∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
      IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
      ∃ (hB : presentationTransitions Q = presentationTransitions P)
        (hB' : presentationTransitions Q' = presentationTransitions P'),
        IsRecurrentCompact (toTypeSigmaExpandingMapOn Q hB)
          (toTypeSigmaExpandingMapOn Q' hB') L := by
  classical
  obtain ⟨s0, s1, t1, ε_cov, hs0_pos, hs01, ht1_nn, hε_cov_pos, h_bounds,
    k, hk_pos, chart, hcov⟩ := exists_finite_cover_isRecurrentCompact P P' hL
  have h_each : ∀ i : Fin k, ∃ δ_i > 0,
      ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
        IsCloseRegularCantor P Q δ_i → IsCloseRegularCantor P' Q' δ_i →
        ∃ (hB : presentationTransitions Q = presentationTransitions P)
          (hB' : presentationTransitions Q' = presentationTransitions P'),
          ∀ (u : AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))
            (hu : u ∈ (chart i).V ∩ L),
            quotientRenormWord (toTypeSigmaExpandingMapOn Q hB) (toTypeSigmaExpandingMapOn Q' hB')
              u (chart i).w (chart i).w'
              ((chart i).head_eq u (Set.inter_subset_left hu)).1
              ((chart i).head_eq u (Set.inter_subset_left hu)).2 ∈ interior L := by
    intro i
    obtain ⟨δ_i, hδ_i_pos, hclose⟩ := exists_isClose_quotientRenormWord_uniform P P'
      (chart i).m (chart i).n hs0_pos hs01 ht1_nn hε_cov_pos
    refine ⟨δ_i, hδ_i_pos, fun Q Q' hQ hQ' ↦ ?_⟩
    obtain ⟨hB, hB', hunif⟩ := hclose Q Q' hQ hQ'
    refine ⟨hB, hB', fun u ⟨huV, huL⟩ ↦ ?_⟩
    have hw := ((chart i).head_eq u huV).1
    have hw' := ((chart i).head_eq u huV).2
    obtain ⟨hs0_u, hs1_u, ht1_u⟩ := h_bounds u huL
    obtain ⟨h1, h2, h3, h4⟩ := hunif u (chart i).w (chart i).w' hw hw' hs0_u hs1_u ht1_u
    obtain ⟨hs_nz, hmem_int⟩ := (chart i).ball_subset u huV
      (relativeHomeomorph _ _ (quotientRenormWord (toTypeSigmaExpandingMapOn Q hB)
        (toTypeSigmaExpandingMapOn Q' hB') u (chart i).w (chart i).w' hw hw')).2.2.1.1
      (relativeHomeomorph _ _ (quotientRenormWord (toTypeSigmaExpandingMapOn Q hB)
        (toTypeSigmaExpandingMapOn Q' hB') u (chart i).w (chart i).w' hw hw')).2.2.2
      h3 h4
    let Φ := relativeHomeomorph (presentationTransitions P) (presentationTransitions P')
    let yQ := Φ (quotientRenormWord (toTypeSigmaExpandingMapOn Q hB)
      (toTypeSigmaExpandingMapOn Q' hB') u (chart i).w (chart i).w' hw hw')
    have heq_coord : yQ = ((Φ (quotientRenormWord P.toTypeSigmaExpandingMap
        P'.toTypeSigmaExpandingMap u (chart i).w (chart i).w' hw hw')).1,
        (Φ (quotientRenormWord P.toTypeSigmaExpandingMap
          P'.toTypeSigmaExpandingMap u (chart i).w (chart i).w' hw hw')).2.1,
        ⟨yQ.2.2.1.1, hs_nz⟩, yQ.2.2.2) :=
      Prod.ext h1 (Prod.ext h2 (Prod.ext (Subtype.ext rfl) rfl))
    have hsymm : Φ.symm yQ = quotientRenormWord (toTypeSigmaExpandingMapOn Q hB)
        (toTypeSigmaExpandingMapOn Q' hB') u (chart i).w (chart i).w' hw hw' :=
      Φ.symm_apply_apply _
    rw [← hsymm, heq_coord]
    exact hmem_int
  choose δ_fn hδ_pos hδ_spec using h_each
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let δ := (Finset.univ : Finset (Fin k)).inf' hne_fin δ_fn
  have hδ_pos' : 0 < δ := by
    dsimp [δ]; rw [Finset.lt_inf'_iff]; intro i _; exact hδ_pos i
  refine ⟨δ, hδ_pos', fun Q Q' hQ hQ' ↦ ?_⟩
  have hQ0 := hQ
  have hle0 : δ ≤ δ_fn ⟨0, hk_pos⟩ := Finset.inf'_le δ_fn (Finset.mem_univ ⟨0, hk_pos⟩)
  obtain ⟨hB0, hB'0, _⟩ := hδ_spec ⟨0, hk_pos⟩ Q Q'
    (isCloseRegularCantor_mono' hQ hle0) (isCloseRegularCantor_mono' hQ' hle0)
  refine ⟨hB0, hB'0, hL.1, hL.2.1, fun u huL ↦ ?_⟩
  have hucov := hcov huL
  simp only [mem_iUnion] at hucov
  obtain ⟨i, huV⟩ := hucov
  have hlei : δ ≤ δ_fn i := Finset.inf'_le δ_fn (Finset.mem_univ i)
  obtain ⟨hBi, hB'i, hmem_i⟩ := hδ_spec i Q Q'
    (isCloseRegularCantor_mono' hQ hlei) (isCloseRegularCantor_mono' hQ' hlei)
  have hBi_eq : hBi = hB0 := rfl
  have hB'i_eq : hB'i = hB'0 := rfl
  subst hBi_eq; subst hB'i_eq
  exact ⟨(chart i).m, (chart i).n, (chart i).w, (chart i).w',
    ((chart i).head_eq u huV).1, ((chart i).head_eq u huV).2,
    (chart i).len_pos, hmem_i u ⟨huV, huL⟩⟩

/-- **Proposition 1 (Part 2)**: for every `(Q, Q')` sufficiently $C^{1+\varepsilon}$-close to
`(P, P')`, every relative configuration `u ∈ L` has intersecting limit geometries. -/
theorem hasIntersectingLimitGeoms_of_isClose_isRecurrentCompact {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (hB_occ : EveryLetterOccurs (presentationTransitions P))
    (hB'_occ : EveryLetterOccurs (presentationTransitions P'))
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    (hL : IsRecurrentCompact P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap L) :
    ∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
      IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
      ∃ (hB : presentationTransitions Q = presentationTransitions P)
        (hB' : presentationTransitions Q' = presentationTransitions P'),
        ∀ u ∈ L, hasIntersectingLimitGeoms (toTypeSigmaExpandingMapOn Q hB)
          (toTypeSigmaExpandingMapOn Q' hB') u := by
  obtain ⟨δ, hδ, hrec⟩ := isRecurrentCompact_of_isCloseRegularCantor P P' hL
  refine ⟨δ, hδ, fun Q Q' hQ hQ' ↦ ?_⟩
  obtain ⟨hB, hB', hLQ⟩ := hrec Q Q' hQ hQ'
  exact ⟨hB, hB', fun u hu ↦ hasIntersectingLimitGeoms_of_isRecurrentCompact
    (toTypeSigmaExpandingMapOn Q hB) (toTypeSigmaExpandingMapOn Q' hB') hB_occ hB'_occ hLQ hu⟩

/-- Open-neighborhood perturbation stability for Proposition 1 (`H.tex`, lines 262–265). -/
theorem exists_isOpen_hasIntersectingLimitGeoms_of_isClose_isRecurrentCompact {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    (hB_occ : EveryLetterOccurs (presentationTransitions P))
    (hB'_occ : EveryLetterOccurs (presentationTransitions P'))
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    (hL : IsRecurrentCompact P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap L) :
    ∃ δ > 0, ∀ (Q : RegularCantorPresentation r) (Q' : RegularCantorPresentation r'),
      IsCloseRegularCantor P Q δ → IsCloseRegularCantor P' Q' δ →
      ∃ (hB : presentationTransitions Q = presentationTransitions P)
        (hB' : presentationTransitions Q' = presentationTransitions P'),
        ∀ u ∈ L, ∃ U : Set (AffinePairQuotient (presentationTransitions P)
            (presentationTransitions P')),
          IsOpen U ∧ u ∈ U ∧ ∀ v ∈ U, hasIntersectingLimitGeoms
            (toTypeSigmaExpandingMapOn Q hB) (toTypeSigmaExpandingMapOn Q' hB') v := by
  obtain ⟨δ, hδ, hrec⟩ := isRecurrentCompact_of_isCloseRegularCantor P P' hL
  refine ⟨δ, hδ, fun Q Q' hQ hQ' ↦ ?_⟩
  obtain ⟨hB, hB', hLQ⟩ := hrec Q Q' hQ hQ'
  exact ⟨hB, hB', fun u hu ↦ exists_isOpen_hasIntersectingLimitGeoms_of_isRecurrentCompact
    (toTypeSigmaExpandingMapOn Q hB) (toTypeSigmaExpandingMapOn Q' hB') hB_occ hB'_occ hLQ hu⟩

/-- Uniform coordinate bounds, word-length cap, and interior margin extracted from a finite
cover of a recurrent compact set `L`. -/
theorem exists_uniform_recurrent_step_bounds {r r' : ℕ}
    (P : RegularCantorPresentation r) (P' : RegularCantorPresentation r')
    {L : Set (AffinePairQuotient (presentationTransitions P) (presentationTransitions P'))}
    (hL : IsRecurrentCompact P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap L) :
    ∃ (s0 s1 t1 ε_cov : ℝ) (M : ℕ), 0 < s0 ∧ s0 ≤ s1 ∧ 0 ≤ t1 ∧ 0 < ε_cov ∧
      (∀ u ∈ L, s0 ≤ |(relativeHomeomorph _ _ u).2.2.1.1| ∧
        |(relativeHomeomorph _ _ u).2.2.1.1| ≤ s1 ∧
        |(relativeHomeomorph _ _ u).2.2.2| ≤ t1) ∧
      ∀ u ∈ L, ∃ (m n : ℕ) (w : AdmissibleWord (presentationTransitions P) m)
        (w' : AdmissibleWord (presentationTransitions P') n)
        (hw : w.head = thetaZero (leftShiftProj u))
        (hw' : w'.head = thetaZero (rightShiftProj u)),
        0 < m + n ∧ m ≤ M ∧ n ≤ M ∧
        ∀ (s' t' : ℝ),
          let yP := relativeHomeomorph _ _
            (quotientRenormWord P.toTypeSigmaExpandingMap P'.toTypeSigmaExpandingMap u w w' hw hw')
          |s' - yP.2.2.1.1| < ε_cov → |t' - yP.2.2.2| < ε_cov →
          ∃ hs' : s' ≠ 0,
            (relativeHomeomorph _ _).symm (yP.1, yP.2.1, ⟨s', hs'⟩, t') ∈ interior L := by
  classical
  obtain ⟨s0, s1, t1, ε_cov, hs0_pos, hs01, ht1_nn, hε_cov_pos, h_bounds,
    k, hk_pos, chart, hcov⟩ := exists_finite_cover_isRecurrentCompact P P' hL
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let M : ℕ := max
    ((Finset.univ : Finset (Fin k)).sup' hne_fin fun i ↦ (chart i).m)
    ((Finset.univ : Finset (Fin k)).sup' hne_fin fun i ↦ (chart i).n)
  refine ⟨s0, s1, t1, ε_cov, M, hs0_pos, hs01, ht1_nn, hε_cov_pos, h_bounds, fun u hu ↦ ?_⟩
  have hucov := hcov hu
  simp only [mem_iUnion] at hucov
  obtain ⟨i, huV⟩ := hucov
  refine ⟨(chart i).m, (chart i).n, (chart i).w, (chart i).w',
    ((chart i).head_eq u huV).1, ((chart i).head_eq u huV).2, (chart i).len_pos, ?_, ?_, ?_⟩
  · exact (Finset.le_sup' (fun j ↦ (chart j).m) (Finset.mem_univ i)).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun j ↦ (chart j).n) (Finset.mem_univ i)).trans (le_max_right _ _)
  · exact fun s' t' hs' ht' ↦ (chart i).ball_subset u huV s' t' hs' ht'

end RecurrentCompactPersistence

end Papers.arxiv_1306_5879
