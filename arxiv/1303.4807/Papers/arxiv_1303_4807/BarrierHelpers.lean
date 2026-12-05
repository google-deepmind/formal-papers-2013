/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmadjan Muhammadhaji, Zhidong Teng,
   Mehbuba Rehim, "Global attractivity of almost periodic solutions for competitive
   Lotka-Volterra diffusion system", arXiv:1303.4807v1, https://arxiv.org/abs/1303.4807v1. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1303_4807.System

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Barrier Comparison Helpers for Coordinate ODE Bounds

Internal single-coordinate upper/lower barrier invariance and finite-time entry lemmas, plus
coordinatewise continuity/derivative projections for forward solutions of `patchField`.
Used by `RepairedMainAndExample51.lean` and `Counterexamples.lean` for Section 5 non-vacuity
and counterexample box bounds.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1303_4807

section BarrierHelpers

private lemma antitone_add_const_of_deriv_le {u u' : ℝ → ℝ} {a b M c : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_dec : ∀ t ∈ Set.Ioo a b, M ≤ u t → u' t ≤ -c)
    (habove : ∀ t ∈ Set.Ioc a b, M < u t) :
    AntitoneOn (fun t ↦ u t + c * (t - a)) (Set.Icc a b) := by
  let g : ℝ → ℝ := fun t ↦ u t + c * (t - a)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hu_cont.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ u' t + c) (convex_Icc a b) hg_cont
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    have hd : HasDerivAt (fun s ↦ u s + c * (s - a)) (u' t + c * 1) t :=
      (hu_deriv t ht).add (((hasDerivAt_id t).sub_const a).const_mul c)
    rw [mul_one] at hd
    exact hd.hasDerivWithinAt
  · rw [interior_Icc] at ht
    have h1 := hu_dec t ht (habove t ⟨ht.1, ht.2.le⟩).le
    linarith

/-- Upper-barrier forward invariance helper on `[a, b]` when `u' ≤ -c` on `u ≥ M`. -/
theorem upper_coord_invariant_Icc {u u' : ℝ → ℝ} {a b M c : ℝ}
    (hc : 0 < c) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_dec : ∀ t ∈ Set.Ioo a b, M ≤ u t → u' t ≤ -c)
    (hua : u a ≤ M) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) :
    u t₁ ≤ M := by
  by_contra hnot; push Not at hnot
  have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁.1 (by rintro rfl; linarith)
  let E : Set ℝ := {t ∈ Set.Icc a t₁ | u t ≤ M}
  have hE_bdd : BddAbove E := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  have hE_closed : IsClosed E := ContinuousOn.preimage_isClosed_of_isClosed
    (hu_cont.mono (Set.Icc_subset_Icc_right ht₁.2)) isClosed_Icc isClosed_Iic
  let tStar : ℝ := sSup E
  have htStar_mem : tStar ∈ E := hE_closed.csSup_mem ⟨a, ⟨le_rfl, ha_lt_t₁.le⟩, hua⟩ hE_bdd
  have htStar_lt : tStar < t₁ := lt_of_le_of_ne htStar_mem.1.2
    (by rintro heq; rw [heq] at htStar_mem; linarith [htStar_mem.2])
  have habove : ∀ t ∈ Set.Ioc tStar t₁, M < u t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hE_bdd ⟨⟨htStar_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩) ht.1
  have hsub : Set.Icc tStar t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc htStar_mem.1.1 ht₁.2
  have hanti := antitone_add_const_of_deriv_le (hu_cont.mono hsub)
    (fun t ht ↦ hu_deriv t ⟨htStar_mem.1.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩)
    (fun t ht ↦ hu_dec t ⟨htStar_mem.1.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩) habove
  have hle := hanti ⟨le_rfl, htStar_lt.le⟩ ⟨htStar_lt.le, le_rfl⟩ htStar_lt.le
  simp only [sub_self, mul_zero, add_zero] at hle
  have := mul_pos hc (sub_pos.mpr htStar_lt)
  linarith [htStar_mem.2]

/-- Upper-barrier finite-time entry helper on `[a, b]` when `u' ≤ -c` on `u ≥ M`. -/
theorem upper_coord_entry_Icc {u u' : ℝ → ℝ} {a b M c : ℝ}
    (hc : 0 < c) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_dec : ∀ t ∈ Set.Ioo a b, M ≤ u t → u' t ≤ -c)
    (hb : a + max (u a - M) 0 / c + 1 ≤ b) :
    u b ≤ M := by
  have ha_lt_b : a < b := by
    have : 0 ≤ max (u a - M) 0 / c := div_nonneg (le_max_right _ _) hc.le
    linarith
  by_cases hreach : ∃ s ∈ Set.Icc a b, u s ≤ M
  · obtain ⟨s, hs, hus⟩ := hreach
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1
    exact upper_coord_invariant_Icc hc (hu_cont.mono hsub)
      (fun t ht ↦ hu_deriv t ⟨hs.1.trans_lt ht.1, ht.2⟩)
      (fun t ht ↦ hu_dec t ⟨hs.1.trans_lt ht.1, ht.2⟩) hus ⟨hs.2, le_rfl⟩
  · push Not at hreach
    have hanti := antitone_add_const_of_deriv_le hu_cont hu_deriv hu_dec
      (fun t ht ↦ hreach t (Set.Ioc_subset_Icc_self ht))
    have hle := hanti ⟨le_rfl, ha_lt_b.le⟩ ⟨ha_lt_b.le, le_rfl⟩ ha_lt_b.le
    simp only [sub_self, mul_zero, add_zero] at hle
    have h1 : (u a - M) / c ≤ max (u a - M) 0 / c :=
      div_le_div_of_nonneg_right (le_max_left _ _) hc.le
    have hmul : u a - M < c * (b - a) := by
      have : (u a - M) / c < b - a := by linarith
      calc u a - M = c * ((u a - M) / c) := (mul_div_cancel₀ _ hc.ne').symm
        _ < c * (b - a) := mul_lt_mul_of_pos_left this hc
    have hMb := hreach b ⟨ha_lt_b.le, le_rfl⟩
    linarith

/-- Lower-barrier forward invariance helper on `[a, b]` when `c ≤ u'` on `u ≤ L`. -/
theorem lower_coord_const_invariant_Icc {u u' : ℝ → ℝ} {a b L c : ℝ}
    (hc : 0 < c) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t ≤ L → c ≤ u' t)
    (hua : L ≤ u a) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) :
    L ≤ u t₁ := by
  have hneg := upper_coord_invariant_Icc (u := fun t ↦ -u t) (u' := fun t ↦ -u' t)
    (M := -L) hc hu_cont.neg (fun t ht ↦ (hu_deriv t ht).neg)
    (fun t ht hle ↦ by linarith [hu_inc t ht (by linarith)]) (by linarith) ht₁
  linarith

/-- Lower-barrier finite-time entry helper on `[a, b]` when `c ≤ u'` on `u ≤ L`. -/
theorem lower_coord_const_entry_Icc {u u' : ℝ → ℝ} {a b L c : ℝ}
    (hc : 0 < c) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t ≤ L → c ≤ u' t)
    (hnonneg : 0 ≤ u a) (hb : a + max L 0 / c + 1 ≤ b) :
    L ≤ u b := by
  have hmax : max (-u a - (-L)) 0 ≤ max L 0 :=
    max_le (by linarith [le_max_left L 0]) (le_max_right _ _)
  have hb' : a + max (-u a - (-L)) 0 / c + 1 ≤ b := by
    have : max (-u a - (-L)) 0 / c ≤ max L 0 / c := div_le_div_of_nonneg_right hmax hc.le
    linarith
  have hneg := upper_coord_entry_Icc (u := fun t ↦ -u t) (u' := fun t ↦ -u' t)
    (M := -L) hc hu_cont.neg (fun t ht ↦ (hu_deriv t ht).neg)
    (fun t ht hle ↦ by linarith [hu_inc t ht (by linarith)]) hb'
  linarith

private lemma monotoneOn_lv_lt {u u' : ℝ → ℝ} {a b γ A L : ℝ}
    (hA : 0 < A) (hAL : A * L < γ) (hu_nn : ∀ t ∈ Set.Icc a b, 0 ≤ u t)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t * (γ - A * u t) ≤ u' t)
    (hu_lt : ∀ t ∈ Set.Ioo a b, u t < L) :
    MonotoneOn u (Set.Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hu_cont
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hu_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ ?_)
  rw [interior_Icc] at ht
  have hfac : A * u t ≤ A * L := mul_le_mul_of_nonneg_left (hu_lt t ht).le hA.le
  exact (mul_nonneg (hu_nn t (Set.Ioo_subset_Icc_self ht)) (by linarith)).trans (hu_inc t ht)

/-- Logistic lower-barrier invariance helper on `[a, b]` when `u (γ - A u) ≤ u'`. -/
theorem lower_coord_lv_invariant_Icc {u u' : ℝ → ℝ} {a b γ A L : ℝ}
    (hA : 0 < A) (hAL : A * L < γ)
    (hu_nn : ∀ t ∈ Set.Icc a b, 0 ≤ u t) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t * (γ - A * u t) ≤ u' t)
    (hua : L ≤ u a) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) :
    L ≤ u t₁ := by
  by_contra hnot; push Not at hnot
  have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁.1 (by rintro rfl; linarith)
  let E : Set ℝ := {t ∈ Set.Icc a t₁ | L ≤ u t}
  have hE_bdd : BddAbove E := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  have hE_closed : IsClosed E := ContinuousOn.preimage_isClosed_of_isClosed
    (hu_cont.mono (Set.Icc_subset_Icc_right ht₁.2)) isClosed_Icc isClosed_Ici
  let tStar : ℝ := sSup E
  have htStar_mem : tStar ∈ E := hE_closed.csSup_mem ⟨a, ⟨le_rfl, ha_lt_t₁.le⟩, hua⟩ hE_bdd
  have htStar_lt : tStar < t₁ := lt_of_le_of_ne htStar_mem.1.2
    (by rintro heq; rw [heq] at htStar_mem; linarith [htStar_mem.2])
  have hbelow : ∀ t ∈ Set.Ioo tStar t₁, u t < L := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_csSup hE_bdd ⟨⟨htStar_mem.1.1.trans ht.1.le, ht.2.le⟩, hge⟩) ht.1
  have hsub : Set.Icc tStar t₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc htStar_mem.1.1 ht₁.2
  have hmono := monotoneOn_lv_lt hA hAL
    (fun t ht ↦ hu_nn t (hsub ht)) (hu_cont.mono hsub)
    (fun t ht ↦ hu_deriv t ⟨htStar_mem.1.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩)
    (fun t ht ↦ hu_inc t ⟨htStar_mem.1.1.trans_lt ht.1, ht.2.trans_le ht₁.2⟩)
    hbelow
  have hle := hmono ⟨le_rfl, htStar_lt.le⟩ ⟨htStar_lt.le, le_rfl⟩ htStar_lt.le
  linarith [htStar_mem.2]

/-- Logistic lower-barrier finite-time entry helper on `[a, b]` when `u (γ - A u) ≤ u'`. -/
theorem lower_coord_lv_entry_Icc {u u' : ℝ → ℝ} {a b γ A L : ℝ}
    (hA : 0 < A) (hL_pos : 0 < L) (hAL : A * L < γ)
    (hu_nn : ∀ t ∈ Set.Icc a b, 0 ≤ u t) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu_inc : ∀ t ∈ Set.Ioo a b, u t * (γ - A * u t) ≤ u' t)
    (hua_pos : 0 < u a) (hb : a + L / ((γ - A * L) * u a) ≤ b) :
    L ≤ u b := by
  have hgap_pos : 0 < γ - A * L := sub_pos.mpr hAL
  have hstep_pos : 0 < L / ((γ - A * L) * u a) := div_pos hL_pos (mul_pos hgap_pos hua_pos)
  have ha_lt_b : a < b := by linarith
  by_cases hreach : ∃ s ∈ Set.Icc a b, L ≤ u s
  · obtain ⟨s, hs, hus⟩ := hreach
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1
    exact lower_coord_lv_invariant_Icc hA hAL
      (fun t ht ↦ hu_nn t (hsub ht)) (hu_cont.mono hsub)
      (fun t ht ↦ hu_deriv t ⟨hs.1.trans_lt ht.1, ht.2⟩)
      (fun t ht ↦ hu_inc t ⟨hs.1.trans_lt ht.1, ht.2⟩) hus ⟨hs.2, le_rfl⟩
  · push Not at hreach
    have hmono_u := monotoneOn_lv_lt hA hAL hu_nn hu_cont hu_deriv hu_inc
      (fun t ht ↦ hreach t (Set.Ioo_subset_Icc_self ht))
    let m : ℝ := (γ - A * L) * u a
    have hm_pos : 0 < m := mul_pos hgap_pos hua_pos
    let g : ℝ → ℝ := fun t ↦ u t - m * (t - a)
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      hu_cont.sub (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hg_mono : MonotoneOn g (Set.Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          convert ((hu_deriv t ht).sub
            (((hasDerivAt_id t).sub_const a).const_mul m)).hasDerivWithinAt using 1
          · ext s; simp [g])
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht; have ht_Icc := Set.Ioo_subset_Icc_self ht
      have hua_le_ut : u a ≤ u t := hmono_u ⟨le_rfl, ha_lt_b.le⟩ ht_Icc ht.1.le
      have hfac : A * u t ≤ A * L := mul_le_mul_of_nonneg_left (hreach t ht_Icc).le hA.le
      have h1 : m ≤ u t * (γ - A * u t) := by
        dsimp [m]
        nlinarith [hu_nn t ht_Icc]
      linarith [hu_inc t ht]
    have hle := hg_mono ⟨le_rfl, ha_lt_b.le⟩ ⟨ha_lt_b.le, le_rfl⟩ ha_lt_b.le
    simp only [g, sub_self, mul_zero, sub_zero] at hle
    have hprod : m * (L / ((γ - A * L) * u a)) = L := by dsimp [m]; field_simp
    have hmul : m * (L / ((γ - A * L) * u a)) ≤ m * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    linarith [hreach b ⟨ha_lt_b.le, le_rfl⟩]

/-- Coordinate continuity of a forward solution on `[a, b]` when `t₀ ≤ a`. -/
theorem sol_coord_cont_Icc {P : CompetitivePatchParams} {t₀ a b : ℝ} {z : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Ici t₀) z) (ha : t₀ ≤ a) (i : Fin 4) :
    ContinuousOn (fun t ↦ z t i) (Set.Icc a b) :=
  (continuous_apply i).comp_continuousOn
    (fun t ht ↦ (hz_sol t (ha.trans ht.1)).continuousWithinAt.mono (fun _ h ↦ ha.trans h.1))

/-- Coordinatewise `HasDerivAt` of a forward solution at any `t > t₀`. -/
theorem sol_coord_hasDerivAt {P : CompetitivePatchParams} {t₀ : ℝ} {z : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Ici t₀) z) {t : ℝ} (ht : t₀ < t) (i : Fin 4) :
    HasDerivAt (fun s ↦ z s i) (patchField P t (z t) i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    ((hz_sol t ht.le).hasDerivAt (Ici_mem_nhds ht))

end BarrierHelpers

end Papers.arxiv_1303_4807
