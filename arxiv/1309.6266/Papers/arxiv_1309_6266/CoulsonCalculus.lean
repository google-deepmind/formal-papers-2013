/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Mushtaq A. Bhat, "Energy of
   signed digraphs", arXiv:1309.6266v1, https://arxiv.org/abs/1309.6266. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6266.CycleEnergies
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic and Algebraic Helpers for Coulson's Integral Formula

This module provides root-sum identities and improper-integral calculus lemmas used to prove
Theorem 3.3, Corollary 3.5, and Theorem 3.8 of S. Pirzada and Mushtaq A. Bhat,
*Energy of signed digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- `monic_splits_roots_card`, `charpoly_map_roots_conj`, `monic_coulson_rational_eq`:
  polynomial logarithmic-derivative and complex-conjugate root-symmetry identities.
- `integral_multiset_sum`, `integral_Ioo_eq_sub_of_tendsto`: multiset integral linearity
  and improper fundamental theorem of calculus on open intervals `(a, b)`.
- `abs_log_one_add_le`, `abs_log_le_two_sqrt`: elementary logarithmic growth estimates.
- `integrable_inv_sq_mul_log_sub_sq`, `integral_inv_sq_mul_log_sub_sq`: integrability and
  vanishing of `∫ (1 / x^2) log |1 - x^2| dx = 0`.
-/

@[expose] public section

open scoped Polynomial Real MeasureTheory

namespace Papers.arxiv_1309_6266

/-! ### 1. Algebraic Root Identities and Symmetry for `φ_S` -/

section RootIdentities

theorem monic_splits_roots_card (p : ℂ[X]) : p.roots.card = p.natDegree :=
  Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)

theorem charpoly_map_roots_conj {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    (S.charpoly.map (algebraMap ℝ ℂ)).roots.map (starRingEnd ℂ) =
      (S.charpoly.map (algebraMap ℝ ℂ)).roots := by
  let pC := S.charpoly.map (algebraMap ℝ ℂ)
  have hpC : pC.Monic := (Matrix.charpoly_monic (S.adjMatrix ℝ)).map _
  have hcards : pC.roots.card = pC.natDegree := monic_splits_roots_card pC
  rw [hpC.roots_map_of_card_eq_natDegree (starRingEnd ℂ) hcards]
  have hcomp : pC.map (starRingEnd ℂ) = pC := by
    dsimp [pC]
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp
  rw [hcomp]

private theorem multiset_card_eq_sum_ones {α : Type*} (s : Multiset α) :
    (s.card : ℂ) = (s.map fun _ ↦ (1 : ℂ)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
      Multiset.sum_cons, ih, add_comm]

private theorem multiset_map_sum_mul (s : Multiset ℂ) (f : ℂ → ℂ) (c : ℂ) :
    (s.map f).sum * c = (s.map fun a ↦ f a * c).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, ih]

private theorem multiset_mul_map_sum (c : ℂ) (s : Multiset ℂ) (f : ℂ → ℂ) :
    c * (s.map f).sum = (s.map fun a ↦ c * f a).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]

theorem monic_eval_derivative_div {p : ℂ[X]} (hp : p.Monic) {w : ℂ} (hw : p.eval w ≠ 0) :
    p.derivative.eval w / p.eval w = (p.roots.map fun z : ℂ ↦ (w - z)⁻¹).sum := by
  have hs : p.Splits := IsAlgClosed.splits p
  rw [hs.eval_derivative, hp.leadingCoeff, one_mul, hs.eval_eq_prod_roots_of_monic hp]
  have hprod_ne : (p.roots.map (w - ·)).prod ≠ 0 := by
    rwa [← hs.eval_eq_prod_roots_of_monic hp]
  rw [div_eq_iff hprod_ne, multiset_map_sum_mul]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ ?_)
  have hne : w - a ≠ 0 := by
    intro h0
    have hwa : w = a := sub_eq_zero.mp h0
    rw [hwa] at hw
    exact hw ((Polynomial.mem_roots hp.ne_zero).mp ha)
  have hprod_eq : (w - a) * ((p.roots.erase a).map (w - ·)).prod =
      (p.roots.map (w - ·)).prod := by
    rw [← Multiset.prod_cons, ← Multiset.map_cons, Multiset.cons_erase ha]
  rw [← hprod_eq, inv_mul_cancel_left₀ hne]

theorem monic_coulson_rational_eq {p : ℂ[X]} (hp : p.Monic) {w : ℂ} (hw : p.eval w ≠ 0) :
    (p.natDegree : ℂ) - w * (p.derivative.eval w / p.eval w) =
      (p.roots.map fun z : ℂ ↦ z / (z - w)).sum := by
  rw [monic_eval_derivative_div hp hw, ← monic_splits_roots_card p,
    multiset_card_eq_sum_ones p.roots, multiset_mul_map_sum]
  have hsub : ∀ s : Multiset ℂ, ∀ f g : ℂ → ℂ,
      (s.map f).sum - (s.map g).sum = (s.map fun z ↦ f z - g z).sum := by
    intro s f g
    induction s using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [← ih]
      ring
  rw [hsub]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz ↦ ?_)
  have hne : w - z ≠ 0 := by
    intro h0
    have hwz : w = z := sub_eq_zero.mp h0
    rw [hwz] at hw
    exact hw ((Polynomial.mem_roots hp.ne_zero).mp hz)
  have hne' : z - w ≠ 0 := fun h ↦ hne (by linear_combination -h)
  field_simp [hne, hne']
  ring

private theorem integrable_multiset_sum {E : Type*} [NormedAddCommGroup E]
    {μ : MeasureTheory.Measure ℝ} (m : Multiset ℂ) (f : ℂ → ℝ → E)
    (hf : ∀ z ∈ m, MeasureTheory.Integrable (f z) μ) :
    MeasureTheory.Integrable (fun x ↦ (m.map fun z ↦ f z x).sum) μ := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons_self a t)).add
      (ih fun z hz ↦ hf z (Multiset.mem_cons_of_mem hz))

theorem integral_multiset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : MeasureTheory.Measure ℝ} {m : Multiset ℂ} {f : ℂ → ℝ → E}
    (hf : ∀ z ∈ m, MeasureTheory.Integrable (f z) μ) :
    ∫ x, (m.map fun z ↦ f z x).sum ∂μ = (m.map fun z ↦ ∫ x, f z x ∂μ).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha := hf a (Multiset.mem_cons_self a t)
    have ht_all : ∀ z ∈ t, MeasureTheory.Integrable (f z) μ :=
      fun z hz ↦ hf z (Multiset.mem_cons_of_mem hz)
    rw [MeasureTheory.integral_add ha (integrable_multiset_sum t f ht_all), ih ht_all]

end RootIdentities

/-! ### 2. Real Calculus Helpers for Principal Values and Improper Integrals -/

section CalculusHelpers

theorem integral_Ioo_eq_sub_of_tendsto (F f' : ℝ → ℝ) {a b la lb : ℝ} (hab : a < b)
    (hf_int : MeasureTheory.IntegrableOn f' (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f' x) x)
    (ha : Filter.Tendsto F (nhdsWithin a (Set.Ioi a)) (nhds la))
    (hb : Filter.Tendsto F (nhdsWithin b (Set.Iio b)) (nhds lb)) :
    ∫ x in Set.Ioo a b, f' x = lb - la := by
  let c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hIcc1 : MeasureTheory.IntegrableOn f' (Set.Icc a c) := by
    have hsub : Set.Ioo a c ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hcb.le
    exact (hf_int.mono_set hsub).congr_set_ae MeasureTheory.Ioo_ae_eq_Icc.symm
  have hIcc2 : MeasureTheory.IntegrableOn f' (Set.Icc c b) := by
    have hsub : Set.Ioo c b ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_left hac.le
    exact (hf_int.mono_set hsub).congr_set_ae MeasureTheory.Ioo_ae_eq_Icc.symm
  have hleft : ∫ x in a..c, f' x = F c - la := by
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ ∫ t in x..c, f' t) (Set.Icc a c) a := by
      have hc := intervalIntegral.continuousOn_primitive_interval_left
        (by rwa [Set.uIcc_of_le hac.le])
      rw [Set.uIcc_of_le hac.le] at hc
      exact hc a (Set.left_mem_Icc.mpr hac.le)
    have ht1 : Filter.Tendsto (fun x : ℝ ↦ ∫ t in x..c, f' t)
        (nhdsWithin a (Set.Ioo a c)) (nhds (∫ t in a..c, f' t)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
    have ht2 : Filter.Tendsto (fun x : ℝ ↦ F c - F x)
        (nhdsWithin a (Set.Ioo a c)) (nhds (F c - la)) :=
      tendsto_const_nhds.sub (ha.mono_left (nhdsWithin_mono a Set.Ioo_subset_Ioi_self))
    have heq : Set.EqOn (fun x : ℝ ↦ ∫ t in x..c, f' t) (fun x : ℝ ↦ F c - F x)
        (Set.Ioo a c) := fun x hx ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le ?_ ?_ ?_
      · exact fun y hy ↦
          (hderiv y ⟨hx.1.trans_le hy.1, hy.2.trans_lt hcb⟩).continuousAt.continuousWithinAt
      · exact fun y hy ↦ hderiv y ⟨hx.1.trans hy.1, hy.2.trans hcb⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le]
        exact hIcc1.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hx.1.le))
    have hnhds : (nhdsWithin a (Set.Ioo a c)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hac.ne ▸ Set.left_mem_Icc.mpr hac.le)
    exact tendsto_nhds_unique (ht1.congr' (eventually_nhdsWithin_of_forall heq)) ht2
  have hright : ∫ x in c..b, f' x = lb - F c := by
    have hcont : ContinuousWithinAt (fun x : ℝ ↦ ∫ t in c..x, f' t) (Set.Icc c b) b := by
      have hc := intervalIntegral.continuousOn_primitive_interval
        (by rwa [Set.uIcc_of_le hcb.le])
      rw [Set.uIcc_of_le hcb.le] at hc
      exact hc b (Set.right_mem_Icc.mpr hcb.le)
    have ht1 : Filter.Tendsto (fun x : ℝ ↦ ∫ t in c..x, f' t)
        (nhdsWithin b (Set.Ioo c b)) (nhds (∫ t in c..b, f' t)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
    have ht2 : Filter.Tendsto (fun x : ℝ ↦ F x - F c)
        (nhdsWithin b (Set.Ioo c b)) (nhds (lb - F c)) :=
      (hb.mono_left (nhdsWithin_mono b Set.Ioo_subset_Iio_self)).sub tendsto_const_nhds
    have heq : Set.EqOn (fun x : ℝ ↦ ∫ t in c..x, f' t) (fun x : ℝ ↦ F x - F c)
        (Set.Ioo c b) := fun x hx ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le ?_ ?_ ?_
      · exact fun y hy ↦
          (hderiv y ⟨lt_of_lt_of_le hac hy.1, lt_of_le_of_lt hy.2 hx.2⟩).continuousAt
            |>.continuousWithinAt
      · exact fun y hy ↦ hderiv y ⟨hac.trans hy.1, hy.2.trans hx.2⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
        exact hIcc2.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hx.2.le))
    have hnhds : (nhdsWithin b (Set.Ioo c b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hcb.ne ▸ Set.right_mem_Icc.mpr hcb.le)
    exact tendsto_nhds_unique (ht1.congr' (eventually_nhdsWithin_of_forall heq)) ht2
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hac.le).mpr
        (hIcc1.mono_set Set.Ioc_subset_Icc_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcb.le).mpr
        (hIcc2.mono_set Set.Ioc_subset_Icc_self)),
    hleft, hright]
  ring

theorem abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu_ge : -1 / 2 ≤ u := by linarith [neg_abs_le u]
  have hu_le : u ≤ 1 / 2 := (le_abs_self u).trans hu
  have hpos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hdn : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : -2 * |u| ≤ 1 - (1 + u)⁻¹ := by
    have hdiv : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [hpos.ne']; ring
    rw [hdiv]
    by_cases h0 : 0 ≤ u
    · have : 0 ≤ u / (1 + u) := div_nonneg h0 hpos.le
      linarith [abs_nonneg u]
    · push Not at h0
      rw [abs_of_neg h0]
      have h1 : 1 / 2 ≤ 1 + u := by linarith
      have h2 : 2 * u ≤ u / (1 + u) := by
        rw [le_div_iff₀ hpos]
        nlinarith
      linarith
  rw [abs_le]
  exact ⟨by linarith, hup.trans (by linarith [le_abs_self u])⟩

theorem abs_log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    |Real.log x| ≤ 2 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq, Real.log_pow]
    ring
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  linarith [Real.log_le_sub_one_of_pos hs_pos]

theorem integrable_inv_sq_mul_log_sub_sq :
    MeasureTheory.Integrable fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2) := by
  have haes : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) MeasureTheory.volume := by fun_prop
  have hIoi : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) (Set.Ioi 0) := by
    have h1 : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) (Set.Ioc 0 (1 / 2)) := by
      refine MeasureTheory.IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
      refine MeasureTheory.Integrable.of_bound haes.restrict 2 ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · have hle : |-(x ^ 2)| ≤ 1 / 2 := by
          rw [abs_neg, abs_of_nonneg (sq_nonneg x)]
          nlinarith [hx.1, hx.2]
        have hlog := abs_log_one_add_le hle
        rw [show 1 + -(x ^ 2) = 1 - x ^ 2 by ring] at hlog
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg x)]
        have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
        rw [inv_mul_le_iff₀ hx2_pos]
        rw [abs_neg, abs_of_nonneg (sq_nonneg x)] at hlog
        linarith
    have h2 : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) (Set.Ioc (1 / 2) 2) := by
      have hlog1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.log (1 - x))
          (Set.Ioc (1 / 2) 2) := by
        have hi : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x))
            MeasureTheory.volume (1 / 2) 2 := by
          have h := (intervalIntegral.intervalIntegrable_log'
            (a := 1 - 2) (b := 1 - 1 / 2)).comp_sub_left 1
          simpa using h.symm
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi
      have hlog2 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.log (1 + x))
          (Set.Ioc (1 / 2) 2) := by
        have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Set.Icc (1 / 2) 2) :=
          Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
            (fun x hx h0 ↦ by
              have h0' : 1 + x = 0 := Set.mem_singleton_iff.mp h0
              have : x ∈ Set.Icc (1 / 2 : ℝ) 2 := hx
              linarith [this.1])
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hbd : MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ (x ^ 2)⁻¹ * (Real.log (1 - x) + Real.log (1 + x)))
          (Set.Ioc (1 / 2) 2) := by
        refine (hlog1.add hlog2).bdd_mul (c := 4) (by fun_prop) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg x)]
        have h4 : 1 / 4 ≤ x ^ 2 := by nlinarith [hx.1]
        exact (inv_anti₀ (by positivity : (0 : ℝ) < 1 / 4) h4).trans (by norm_num)
      refine MeasureTheory.Integrable.congr hbd ?_
      have hae_ne : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (1 / 2 : ℝ) 2)), x ≠ 1 := by
        rw [MeasureTheory.ae_iff]
        have hsub : {a : ℝ | ¬a ≠ 1} ⊆ {1} := fun _ ha ↦ not_not.mp ha
        exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton _)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hae_ne] with x hx hx1
      have hxm1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
      have hxp1 : 1 + x ≠ 0 := by linarith [hx.1]
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.log_mul hxm1 hxp1]
    have h3 : MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) (Set.Ioi 2) := by
      have hdom : MeasureTheory.IntegrableOn (fun x : ℝ ↦ 4 * x ^ (-3 / 2 : ℝ)) (Set.Ioi 2) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 2)).const_mul 4
      refine hdom.mono' haes.restrict ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx2 : (2 : ℝ) < x := hx
      have hxpos : 0 < x := by linarith
      have hxsq1 : 1 ≤ x ^ 2 - 1 := by nlinarith
      have hlog_pos : 0 ≤ Real.log (x ^ 2 - 1) := Real.log_nonneg hxsq1
      have hlog_le : Real.log (x ^ 2 - 1) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_x : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
      have hsqrt_le : |Real.log x| ≤ 2 * Real.sqrt x := abs_log_le_two_sqrt (by linarith)
      have hlog_ub : Real.log (x ^ 2 - 1) ≤ 4 * Real.sqrt x := by
        linarith [le_abs_self (Real.log x)]
      have hpow_eq : x ^ (-3 / 2 : ℝ) = (x ^ 2)⁻¹ * Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, show (-3 / 2 : ℝ) = -2 + 1 / 2 by norm_num,
          Real.rpow_add hxpos, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
          Real.rpow_natCast]
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg x),
        ← Real.log_neg_eq_log (1 - x ^ 2), show -(1 - x ^ 2) = x ^ 2 - 1 by ring,
        abs_of_nonneg hlog_pos, hpow_eq]
      calc (x ^ 2)⁻¹ * Real.log (x ^ 2 - 1)
        _ ≤ (x ^ 2)⁻¹ * (4 * Real.sqrt x) := by gcongr
        _ = 4 * ((x ^ 2)⁻¹ * Real.sqrt x) := by ring
    have h12 : Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2) 2 = Set.Ioc 0 2 :=
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
    have h123 : Set.Ioc (0 : ℝ) 2 ∪ Set.Ioi 2 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← h123, ← h12]
    exact (h1.union h2).union h3
  have hIio : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) (Set.Iio 0) := by
    have hmp := (MeasureTheory.Measure.measurePreserving_neg
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
      ((Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding)
      (f := fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) (s := Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hpre] at hmp
    refine (hmp.mpr hIoi).congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp
  have hIic : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)) (Set.Iic 0) :=
    hIio.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

theorem integral_inv_sq_mul_log_sub_sq :
    ∫ x : ℝ, (x ^ 2)⁻¹ * Real.log (1 - x ^ 2) = 0 := by
  let f : ℝ → ℝ := fun x ↦ (x ^ 2)⁻¹ * Real.log (1 - x ^ 2)
  let G : ℝ → ℝ := fun x ↦ -Real.log (1 - x ^ 2) / x + Real.log (1 - x) - Real.log (1 + x)
  have hf_int := integrable_inv_sq_mul_log_sub_sq
  have hG_deriv : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → x ≠ -1 → HasDerivAt G (f x) x := by
    intro x hx0 hx1 hxm1
    have hxm1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hxp1 : 1 + x ≠ 0 := by intro h; apply hxm1; linarith
    have hsq : 1 - x ^ 2 ≠ 0 := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
      exact mul_ne_zero hxm1' hxp1
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t ^ 2) / t)
        ((-((1 - x ^ 2)⁻¹ * (-2 * x)) * x - (-Real.log (1 - x ^ 2)) * 1) / x ^ 2) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t ^ 2))
          (-((1 - x ^ 2)⁻¹ * (-2 * x))) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
          have := ((hasDerivAt_id x).pow 2).const_sub 1
          simpa using this
        exact ((Real.hasDerivAt_log hsq).comp x hp).neg
      exact hnum.div (hasDerivAt_id x) hx0
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hxm1').comp x (by simpa using (hasDerivAt_id x).const_sub 1)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + x)⁻¹ * 1) x :=
      (Real.hasDerivAt_log hxp1).comp x (by simpa using (hasDerivAt_id x).const_add 1)
    convert (h1.add h2).sub h3 using 1
    dsimp [f]
    field_simp [hx0, hxm1', hxp1, hsq]
    ring
  have hlim0 : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun x : ℝ ↦ -Real.log (1 - x ^ 2) / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 4), lt_min (by norm_num) (by linarith), fun x hx hdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      have hx_pos : 0 < x := hx
      have hx_lt : x < min (1 / 2) (ε / 4) := by rwa [abs_of_pos hx_pos] at hdist
      have hle : |-(x ^ 2)| ≤ 1 / 2 := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg x)]
        nlinarith [hx_lt.trans_le (min_le_left _ _)]
      have hbd := abs_log_one_add_le hle
      rw [show 1 + -(x ^ 2) = 1 - x ^ 2 by ring, abs_neg, abs_of_nonneg (sq_nonneg x)] at hbd
      rw [abs_div, abs_neg, abs_of_pos hx_pos]
      calc |Real.log (1 - x ^ 2)| / x
        _ ≤ 2 * x ^ 2 / x := by gcongr
        _ = 2 * x := by field_simp [hx_pos.ne']
        _ < 2 * (ε / 4) := by linarith [hx_lt.trans_le (min_le_right _ _)]
        _ < ε := by linarith
    have hlog1 : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 - x)) 0 :=
        ContinuousAt.comp (f := fun x : ℝ ↦ 1 - x) (g := Real.log)
          (by simp [Real.continuousAt_log one_ne_zero])
          (continuous_const.sub continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlog2 : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 0 :=
        ContinuousAt.comp (f := fun x : ℝ ↦ 1 + x) (g := Real.log)
          (by simp [Real.continuousAt_log one_ne_zero])
          (continuous_const.add continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hlog_div.add hlog1).sub hlog2
  have hlim1_gen : Filter.Tendsto G (nhdsWithin 1 ({1}ᶜ : Set ℝ)) (nhds (-2 * Real.log 2)) := by
    have hrew : ∀ᶠ x in nhdsWithin (1 : ℝ) ({1}ᶜ : Set ℝ),
        G x = (-x⁻¹) * ((1 - x) * Real.log (1 - x)) - ((x + 1) / x) * Real.log (1 + x) := by
      have hmem0 : Set.Ioo (0 : ℝ) 2 ∈ nhds (1 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
      filter_upwards [eventually_nhdsWithin_of_forall fun _ hx ↦ hx,
        nhdsWithin_le_nhds hmem0] with x hx1 hmem
      have hx0 : x ≠ 0 := by linarith [hmem.1]
      have hxm1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have hxp1 : 1 + x ≠ 0 := by linarith [hmem.1]
      dsimp [G]
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.log_mul hxm1 hxp1]
      field_simp [hx0]
      ring
    have ht1 : Filter.Tendsto (fun x : ℝ ↦ (-x⁻¹) * ((1 - x) * Real.log (1 - x)))
        (nhdsWithin 1 ({1}ᶜ : Set ℝ)) (nhds ((-1) * 0)) := by
      refine Filter.Tendsto.mul ?_ ?_
      · have hcont : ContinuousAt (fun x : ℝ ↦ -x⁻¹) 1 :=
          (continuousAt_id.inv₀ one_ne_zero).neg
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · have hc : Continuous (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) :=
          Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
        have ht := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
        simpa using ht
    have ht2 : Filter.Tendsto (fun x : ℝ ↦ ((x + 1) / x) * Real.log (1 + x))
        (nhdsWithin 1 ({1}ᶜ : Set ℝ)) (nhds (2 * Real.log 2)) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ ((x + 1) / x) * Real.log (1 + x)) 1 :=
        ((continuousAt_id.add continuousAt_const).div continuousAt_id one_ne_zero).mul
          ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id))
      simpa [show ((1 : ℝ) + 1) / 1 = 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hsub := ht1.sub ht2
    rw [mul_zero, zero_sub] at hsub
    refine (hsub.congr' (hrew.mono fun _ hx ↦ hx.symm)).trans ?_
    norm_num
  have hlim_top : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ -Real.log (1 - x ^ 2) / x) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 4 (64 / ε ^ 2), fun x hx ↦ ?_⟩
      have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
      have hxpos : 0 < x := by linarith
      have hxsq1 : 1 ≤ x ^ 2 - 1 := by nlinarith
      have hlog_pos : 0 ≤ Real.log (x ^ 2 - 1) := Real.log_nonneg hxsq1
      have hlog_le : Real.log (x ^ 2 - 1) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_x : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
      have hsqrt_le : |Real.log x| ≤ 2 * Real.sqrt x := abs_log_le_two_sqrt (by linarith)
      have hlog_ub : Real.log (x ^ 2 - 1) ≤ 4 * Real.sqrt x := by
        linarith [le_abs_self (Real.log x)]
      rw [Real.dist_eq, sub_zero, abs_div, abs_neg,
        ← Real.log_neg_eq_log (1 - x ^ 2), show -(1 - x ^ 2) = x ^ 2 - 1 by ring,
        abs_of_nonneg hlog_pos, abs_of_pos hxpos]
      have hsqrt_gt : 8 / ε ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by positivity) hxpos.le]
        have hbd : 64 / ε ^ 2 ≤ x := le_trans (le_max_right _ _) hx
        calc (8 / ε) ^ 2 = 64 / ε ^ 2 := by ring
          _ ≤ x := hbd
      have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      calc Real.log (x ^ 2 - 1) / x
        _ ≤ 4 * Real.sqrt x / x := by gcongr
        _ = 4 / Real.sqrt x := by
            have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
            calc 4 * Real.sqrt x / x = 4 * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by rw [hmul]
              _ = 4 / Real.sqrt x := by field_simp [hsqrt_pos.ne']
        _ ≤ ε / 2 := by
            rw [div_le_div_iff₀ hsqrt_pos zero_lt_two]
            have : 8 ≤ ε * Real.sqrt x := by
              have := mul_le_mul_of_nonneg_left hsqrt_gt hε.le
              field_simp [hε.ne'] at this
              linarith
            linarith
        _ < ε := by linarith
    have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - x) - Real.log (1 + x))
        Filter.atTop (nhds 0) := by
      have hrew : ∀ᶠ x : ℝ in Filter.atTop,
          Real.log (1 - x) - Real.log (1 + x) = Real.log ((x - 1) / (x + 1)) := by
        filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
        have hxm1 : x - 1 ≠ 0 := by linarith
        have hxp1 : x + 1 ≠ 0 := by linarith
        rw [← Real.log_neg_eq_log (1 - x), show -(1 - x) = x - 1 by ring, add_comm 1 x,
          Real.log_div hxm1 hxp1]
      have hrat : Filter.Tendsto (fun x : ℝ ↦ (x - 1) / (x + 1)) Filter.atTop (nhds 1) := by
        have hrew2 : ∀ᶠ x : ℝ in Filter.atTop, (x - 1) / (x + 1) = 1 - 2 / (x + 1) := by
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
          field_simp [show x + 1 ≠ 0 by linarith]
          ring
        have hinv :
            Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) - 2 / (x + 1)) Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id))
        rw [sub_zero] at hinv
        exact hinv.congr' (hrew2.mono fun _ hx ↦ hx.symm)
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
      rw [Function.comp_def, Real.log_one] at hlog
      exact hlog.congr' (hrew.mono fun _ hx ↦ hx.symm)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [G]; ring
  have hIoo01 : ∫ x in Set.Ioo (0 : ℝ) 1, f x = -2 * Real.log 2 := by
    have h := integral_Ioo_eq_sub_of_tendsto G f (by norm_num) hf_int.integrableOn
      (fun x hx ↦ hG_deriv x hx.1.ne' hx.2.ne (by linarith [hx.1]))
      hlim0 (hlim1_gen.mono_left (nhdsWithin_mono 1 fun _ hx ↦ hx.ne))
    linarith
  have hIoo12 : ∫ x in Set.Ioo (1 : ℝ) 2, f x = G 2 - (-2 * Real.log 2) :=
    integral_Ioo_eq_sub_of_tendsto G f (by norm_num) hf_int.integrableOn
      (fun x hx ↦ hG_deriv x (by linarith [hx.1]) hx.1.ne' (by linarith [hx.1]))
      (hlim1_gen.mono_left (nhdsWithin_mono 1 fun _ hx ↦ hx.ne'))
      ((hG_deriv 2 (by norm_num) (by norm_num) (by norm_num)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  have hIoi2 : ∫ x in Set.Ioi (2 : ℝ), f x = 0 - G 2 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx ↦
        hG_deriv x (by linarith [hx.out]) (by linarith [hx.out]) (by linarith [hx.out]))
      hf_int.integrableOn hlim_top
  have hIoi0 : ∫ x in Set.Ioi (0 : ℝ), f x = 0 := by
    have hsplit1 : Set.Ioc (0 : ℝ) 2 = Set.Ioc 0 1 ∪ Set.Ioc 1 2 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hsplit2 : Set.Ioi (0 : ℝ) = Set.Ioc 0 2 ∪ Set.Ioi 2 :=
      (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hi1 : ∫ x in Set.Ioc (0 : ℝ) 1, f x = -2 * Real.log 2 := by
      rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, hIoo01]
    have hi2 : ∫ x in Set.Ioc (1 : ℝ) 2, f x = G 2 - (-2 * Real.log 2) := by
      rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, hIoo12]
    rw [hsplit2, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn,
      hsplit1, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn, hi1, hi2, hIoi2]
    ring
  have hIic0 : ∫ x in Set.Iic (0 : ℝ), f x = 0 := by
    have hneg := integral_comp_neg_Iic (0 : ℝ) f
    have hsame : (fun x : ℝ ↦ f (-x)) = f := by ext x; dsimp [f]; simp
    rw [hsame, neg_zero] at hneg
    rw [hneg, hIoi0]
  rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, hIic0, hIoi0, add_zero]

end CalculusHelpers

end Papers.arxiv_1309_6266
