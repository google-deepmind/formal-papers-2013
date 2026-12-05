/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jamal Rooin and Hossein Dehghan, "Some Monotonicity Properties of Convex Functions with
Applications", arXiv:1310.6698 (v1), https://arxiv.org/abs/1310.6698 (published DOI:
10.1007/s00009-014-0440-z). Original paper copyright (c) 2013 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1310_6698.Interlacing

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Convergence, Hermite--Hadamard Refinements, and Log-Convexity

This module formalizes Corollaries 2.4, 2.5, 2.6, and Remark 2.7 of Rooin and Dehghan
(`arXiv:1310.6698v1`):
- convergence $\lim_{n \to \infty} A_n = \lim_{n \to \infty} B_n = \int_a^b f(t)\,dt$ (`(2.7)`)
  and the refined Hermite--Hadamard inequality `(2.6)` (Corollary 2.4);
- multiplicative inequalities `(2.8)` and `(2.9)` for logarithmically convex functions
  (Corollary 2.5);
- refinements and converses `(2.10)` and `(2.11)` for the right and left Riemann sums $S_n$ and
  $T_n$, with their strict and concave forms, and the resulting monotonicity `(1.1)` when $f$ is
  increasing and convex or concave (Corollary 2.6 and Remark 2.7).

## Main declarations

* `intervalIntegrable_of_convexOn`: every convex function on $[a, b]$ is interval-integrable.
* `tendsto_upperRiemannAvg`, `tendsto_lowerRiemannAvg`: `(2.7)`.
* `lowerRiemannAvg_le_integral_avg`, `integral_avg_le_upperRiemannAvg`,
  `lowerRiemannAvg_lt_integral_avg`, `integral_avg_lt_upperRiemannAvg`: Corollary 2.4 (`(2.6)`).
* `logConvex_geomAvg_ratio_le_one`, `logConvex_one_le_geomAvg_ratio`,
  `logConvex_geomAvg_le_exp_integral`, `logConvex_geomAvg_ratio_lt_one`,
  `logConvex_one_lt_geomAvg_ratio`, `logConvex_geomAvg_lt_exp_integral`: Corollary 2.5
  (`(2.8)`, `(2.9)`).
* `rightRiemannSum_diff_one_eq`, `leftRiemannSum_diff_one_eq`, `rightRiemannSum_diff_bounds`,
  `leftRiemannSum_diff_bounds`, `rightRiemannSum_diff_strict_bounds`,
  `leftRiemannSum_diff_strict_bounds`, `concaveOn_rightRiemannSum_diff_bounds`,
  `concaveOn_leftRiemannSum_diff_bounds`, `rightRiemannSum_antitone_of_mono`,
  `leftRiemannSum_monotone_of_mono`, `concaveOn_rightRiemannSum_antitone_of_mono`,
  `concaveOn_leftRiemannSum_monotone_of_mono`: Corollary 2.6 (`(2.10)`, `(2.11)`) and
  Remark 2.7 (`(1.1)`).

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

* Section 2, Corollary 2.4 (equations `(2.6)`--`(2.7)`, lines 266--282):
  `tendsto_upperRiemannAvg`, `tendsto_lowerRiemannAvg`, `lowerRiemannAvg_le_integral_avg`,
  `integral_avg_le_upperRiemannAvg`, `lowerRiemannAvg_lt_integral_avg`,
  `integral_avg_lt_upperRiemannAvg`.
* Section 2, Corollary 2.5 (equations `(2.8)`--`(2.9)`, lines 291--312):
  `logConvex_geomAvg_ratio_le_one`, `logConvex_one_le_geomAvg_ratio`,
  `logConvex_geomAvg_le_exp_integral`, `logConvex_geomAvg_ratio_lt_one`,
  `logConvex_one_lt_geomAvg_ratio`, `logConvex_geomAvg_lt_exp_integral`.
* Section 2, Corollary 2.6 & Remark 2.7 (equations `(2.10)`--`(2.11)`, refining `(1.1)`,
  lines 314--355): `rightRiemannSum_diff_bounds`, `leftRiemannSum_diff_bounds`,
  `rightRiemannSum_diff_strict_bounds`, `leftRiemannSum_diff_strict_bounds`,
  `concaveOn_rightRiemannSum_diff_bounds`, `concaveOn_leftRiemannSum_diff_bounds`,
  `rightRiemannSum_antitone_of_mono`, `leftRiemannSum_monotone_of_mono`,
  `concaveOn_rightRiemannSum_antitone_of_mono`, `concaveOn_leftRiemannSum_monotone_of_mono`.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_1310_6698

/-! ### 1. Corollary 2.4: Convergence to the Integral and Refined Hermite--Hadamard -/

section ConvergenceAndHH

private lemma convexOn_bounded_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  have hup : ∀ x ∈ Set.Icc a b, f x ≤ max (f a) (f b) := by
    intro x hx
    have hpos : 0 < b - a := sub_pos.mpr hab
    have h1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hpos.le
    have h2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp [hpos.ne']; ring
    have hx_eq : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
      simp only [smul_eq_mul]; field_simp [hpos.ne']; ring
    have hconv := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h1 h2 hsum
    rw [hx_eq] at hconv
    simp only [smul_eq_mul] at hconv
    calc f x ≤ (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := hconv
      _ ≤ (b - x) / (b - a) * max (f a) (f b) + (x - a) / (b - a) * max (f a) (f b) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
      _ = max (f a) (f b) := by rw [← add_mul, hsum, one_mul]
  have hlow : ∀ x ∈ Set.Icc a b, 2 * f ((a + b) / 2) - max (f a) (f b) ≤ f x := by
    intro x hx
    have hsym : a + b - x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (a + b - x) = (a + b) / 2 := by
      simp only [smul_eq_mul]; ring
    have hconv := hf.2 hx hsym (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)
    rw [hmid] at hconv
    simp only [smul_eq_mul] at hconv
    linarith [hup (a + b - x) hsym]
  let M := max (|max (f a) (f b)|) (|2 * f ((a + b) / 2) - max (f a) (f b)|)
  refine ⟨M, le_trans (abs_nonneg _) (le_max_left _ _), fun x hx ↦ ?_⟩
  rw [abs_le]
  constructor
  · have h1 := hlow x hx
    have h2 : -M ≤ -|2 * f ((a + b) / 2) - max (f a) (f b)| := neg_le_neg (le_max_right _ _)
    linarith [neg_abs_le (2 * f ((a + b) / 2) - max (f a) (f b))]
  · have h1 := hup x hx
    have h2 : |max (f a) (f b)| ≤ M := le_max_left _ _
    linarith [le_abs_self (max (f a) (f b))]

/-- A convex function on `[a, b]` (`a < b`) is `IntervalIntegrable` on `[a, b]`. -/
theorem intervalIntegrable_of_convexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) : IntervalIntegrable f volume a b := by
  obtain ⟨M, _, hM⟩ := convexOn_bounded_on_Icc hab hf
  have hcont : ContinuousOn f (Set.Ioo a b) :=
    (hf.subset Set.Ioo_subset_Icc_self (convex_Ioo a b)).continuousOn isOpen_Ioo
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) := by
    have hmeas_Ioo : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    have hEq : volume.restrict (Set.Ioc a b) = volume.restrict (Set.Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hEq]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
  refine IntegrableOn.of_bound (by simp [Real.volume_Ioc]) hmeas M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hM x ⟨hx.1.le, hx.2⟩

private lemma floor_unifNode_eq {a b t : ℝ} {n i : ℕ} (hab : a < b) (hn : 0 < n)
    (ht : t ∈ Set.Ioo (unifNode a b n i) (unifNode a b n (i + 1))) :
    ⌊(n : ℝ) * (t - a) / (b - a)⌋ = (i : ℤ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Int.floor_eq_iff]
  have h1 : (i : ℝ) < (n : ℝ) * (t - a) / (b - a) := by
    rw [lt_div_iff₀ hba]
    have htl := ht.1
    rw [unifNode_def] at htl
    have := mul_lt_mul_of_pos_left htl hn_pos
    field_simp [hn_pos.ne'] at this
    nlinarith
  have h2 : (n : ℝ) * (t - a) / (b - a) < (i : ℝ) + 1 := by
    rw [div_lt_iff₀ hba]
    have htr := ht.2
    rw [unifNode_def] at htr
    push_cast at htr
    have := mul_lt_mul_of_pos_left htr hn_pos
    field_simp [hn_pos.ne'] at this
    nlinarith
  exact ⟨h1.le, by simpa using h2⟩

private noncomputable def interiorStepFun (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then 0
  else
    let k := ⌊(n : ℝ) * (t - a) / (b - a)⌋
    if 1 ≤ k ∧ k ≤ (n : ℤ) - 1 then f (unifNode a b n k.toNat) else 0

private lemma integral_interiorStepFun_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 2 ≤ n) :
    ∫ t in a..b, interiorStepFun f a b n t =
      ((b - a) / (n : ℝ)) * ∑ i ∈ Icc 1 (n - 1), f (unifNode a b n i) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcongr_sub : ∀ i ∈ Icc 0 (n - 1),
      Set.EqOn (interiorStepFun f a b n) (fun _ ↦ if i = 0 then (0 : ℝ) else f (unifNode a b n i))
        (Set.Ioo (unifNode a b n i) (unifNode a b n (i + 1))) := by
    intro i hi t ht
    have hi' := mem_Icc.mp hi
    have hfl := floor_unifNode_eq hab (by omega : 0 < n) ht
    simp only [interiorStepFun, hn_ne, ↓reduceIte, hfl]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp
    · have hcond : (1 : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) ≤ (n : ℤ) - 1 := by omega
      simp [hcond, hipos.ne']
  have hle_sub : ∀ i : ℕ, unifNode a b n i ≤ unifNode a b n (i + 1) := fun i ↦ by
    rw [unifNode_def, unifNode_def]
    have hstep : 0 ≤ (b - a) / (n : ℝ) := div_nonneg hba.le hn_pos.le
    push_cast; linarith
  have hsub_int : ∀ i ∈ Icc 0 (n - 1),
      ∫ t in unifNode a b n i..unifNode a b n (i + 1), interiorStepFun f a b n t =
        if i = 0 then 0 else ((b - a) / (n : ℝ)) * f (unifNode a b n i) := by
    intro i hi
    have hdiff : unifNode a b n (i + 1) - unifNode a b n i = (b - a) / (n : ℝ) := by
      rw [unifNode_def, unifNode_def]; push_cast; ring
    have hint_eq : ∫ t in unifNode a b n i..unifNode a b n (i + 1), interiorStepFun f a b n t =
        ∫ t in unifNode a b n i..unifNode a b n (i + 1),
          (if i = 0 then (0 : ℝ) else f (unifNode a b n i)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ unifNode a b n (i + 1) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le (hle_sub i)] at hmem
      exact hcongr_sub i hi ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, hdiff]
    split_ifs <;> ring
  have hg_int_sub : ∀ i ∈ Icc 0 (n - 1),
      IntervalIntegrable (interiorStepFun f a b n) volume
        (unifNode a b n i) (unifNode a b n (i + 1)) := by
    intro i hi
    refine (intervalIntegrable_const
      (c := if i = 0 then (0 : ℝ) else f (unifNode a b n i))).congr_ae ?_
    change ∀ᵐ t ∂(volume.restrict (Set.uIoc (unifNode a b n i) (unifNode a b n (i + 1)))),
      (if i = 0 then (0 : ℝ) else f (unifNode a b n i)) = interiorStepFun f a b n t
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (hle_sub i)]
    have hne : ∀ᵐ t ∂volume, t ≠ unifNode a b n (i + 1) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem
    exact (hcongr_sub i hi ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩).symm
  have hsum_adj : ∑ i ∈ range n,
      ∫ t in unifNode a b n i..unifNode a b n (i + 1), interiorStepFun f a b n t =
      ∫ t in unifNode a b n 0..unifNode a b n n, interiorStepFun f a b n t :=
    intervalIntegral.sum_integral_adjacent_intervals fun i hi ↦
      hg_int_sub i (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  rw [unifNode_zero, unifNode_self a b hn_ne] at hsum_adj
  rw [← hsum_adj]
  have hrange_eq : range n = Icc 0 (n - 1) := by ext k; simp; omega
  rw [hrange_eq, sum_congr rfl hsub_int]
  have h0 : (0 : ℕ) ∉ Icc 1 (n - 1) := by simp
  have hu : Icc 0 (n - 1) = insert 0 (Icc 1 (n - 1)) := by ext k; simp; omega
  rw [hu, sum_insert h0]
  simp only [↓reduceIte, zero_add]
  have hpos_i : ∀ i ∈ Icc 1 (n - 1),
      (if i = 0 then (0 : ℝ) else ((b - a) / (n : ℝ)) * f (unifNode a b n i)) =
      ((b - a) / (n : ℝ)) * f (unifNode a b n i) := by
    intro i hi; have hi' := mem_Icc.mp hi; split_ifs with h
    · omega
    · rfl
  rw [sum_congr rfl hpos_i, ← mul_sum]

private lemma tendsto_interior_riemannSum_of_convexOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) :
    Tendsto (fun n : ℕ ↦ ((b - a) / (n : ℝ)) * ∑ i ∈ Icc 1 (n - 1), f (unifNode a b n i))
      atTop (𝓝 (∫ t in a..b, f t)) := by
  obtain ⟨M, hM0, hM⟩ := convexOn_bounded_on_Icc hab hf
  have hcont : ContinuousOn f (Set.Ioo a b) :=
    (hf.subset Set.Ioo_subset_Icc_self (convex_Ioo a b)).continuousOn isOpen_Ioo
  have hba : 0 < b - a := sub_pos.mpr hab
  have hg_meas : ∀ n : ℕ,
      AEStronglyMeasurable (interiorStepFun f a b n) (volume.restrict (Set.uIoc a b)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact aestronglyMeasurable_const
    · have hmeas_lin : Measurable (fun t : ℝ ↦ (n : ℝ) * (t - a) / (b - a)) :=
        (measurable_const.mul (measurable_id.sub measurable_const)).div_const (b - a)
      have hmeas_floor : Measurable (fun t : ℝ ↦ ⌊(n : ℝ) * (t - a) / (b - a)⌋) :=
        Int.measurable_floor.comp hmeas_lin
      have hcomp : interiorStepFun f a b n = (fun k : ℤ ↦
          if 1 ≤ k ∧ k ≤ (n : ℤ) - 1 then f (unifNode a b n k.toNat) else 0) ∘
          (fun t : ℝ ↦ ⌊(n : ℝ) * (t - a) / (b - a)⌋) := by
        ext t; simp [interiorStepFun, hn_pos.ne']
      rw [hcomp]
      exact ((measurable_of_countable _).comp hmeas_floor).aestronglyMeasurable
  have hg_bound : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → ‖interiorStepFun f a b n t‖ ≤ M :=
    fun n ↦ Eventually.of_forall fun t _ ↦ by
      simp only [interiorStepFun]
      split_ifs with h0 hcond
      · simpa using hM0
      · have hle : ⌊(n : ℝ) * (t - a) / (b - a)⌋.toNat ≤ n := by omega
        simpa [Real.norm_eq_abs] using hM _ (unifNode_mem_Icc hab.le (Nat.pos_of_ne_zero h0) hle)
      · simpa using hM0
  have hg_lim : ∀ᵐ t ∂volume,
      t ∈ Set.uIoc a b → Tendsto (fun n ↦ interiorStepFun f a b n t) atTop (𝓝 (f t)) := by
    have hneb : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
    filter_upwards [hneb] with t htb hmem
    rw [Set.uIoc_of_le hab.le] at hmem
    have ht_open : t ∈ Set.Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    have hcont_t : ContinuousAt f t := hcont.continuousAt (isOpen_Ioo.mem_nhds ht_open)
    have hfrac_lt1 : (t - a) / (b - a) < 1 := (div_lt_one hba).mpr (sub_lt_sub_right ht_open.2 a)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / (t - a))
    have h1_ge : ∀ n ≥ N₁, (1 : ℝ) ≤ (n : ℝ) * (t - a) / (b - a) := fun n hn ↦ by
      have hn' : (b - a) / (t - a) < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr hn)
      have hmul := (div_lt_iff₀ (sub_pos.mpr ht_open.1)).mp hn'
      rw [le_div_iff₀ hba]; linarith
    have h2_lt : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (t - a) / (b - a) < (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      calc (n : ℝ) * (t - a) / (b - a)
          = (n : ℝ) * ((t - a) / (b - a)) := by ring
        _ < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hfrac_lt1 hn_pos
        _ = (n : ℝ) := mul_one _
    let p : ℕ → ℝ := fun n ↦ unifNode a b n ⌊(n : ℝ) * (t - a) / (b - a)⌋.toNat
    have hp_lim : Tendsto p atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((b - a) / ε)
      refine ⟨max N₁ (max N₃ 1), fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
      have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_nonneg : 0 ≤ ⌊(n : ℝ) * (t - a) / (b - a)⌋ :=
        Int.floor_nonneg.mpr (by linarith [h1_ge n hn1])
      have hcast : ((⌊(n : ℝ) * (t - a) / (b - a)⌋.toNat : ℕ) : ℝ) =
          (⌊(n : ℝ) * (t - a) / (b - a)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_nonneg
      have hfl_le := Int.floor_le ((n : ℝ) * (t - a) / (b - a))
      have hfl_gt := Int.lt_floor_add_one ((n : ℝ) * (t - a) / (b - a))
      rw [Real.dist_eq,
        show p n = a + (⌊(n : ℝ) * (t - a) / (b - a)⌋ : ℝ) * ((b - a) / (n : ℝ)) by
          simp only [p, unifNode_def, hcast]]
      have hstep_pos : 0 < (b - a) / (n : ℝ) := div_pos hba hn_pos
      have hsimp : (n : ℝ) * (t - a) / (b - a) * ((b - a) / (n : ℝ)) = t - a := by
        field_simp [hba.ne', hn_pos.ne']
      have hle_t : a + (⌊(n : ℝ) * (t - a) / (b - a)⌋ : ℝ) * ((b - a) / (n : ℝ)) ≤ t := by
        linarith [mul_le_mul_of_nonneg_right hfl_le hstep_pos.le]
      have hgt_t : t - (b - a) / (n : ℝ) <
          a + (⌊(n : ℝ) * (t - a) / (b - a)⌋ : ℝ) * ((b - a) / (n : ℝ)) := by
        linarith [mul_lt_mul_of_pos_right hfl_gt hstep_pos]
      have hstep_lt : (b - a) / (n : ℝ) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have hn' : (b - a) / ε < (n : ℝ) := hN₃.trans_le (Nat.cast_le.mpr hn3)
        linarith [(div_lt_iff₀ hε).mp hn']
      rw [abs_lt]; constructor <;> linarith
    have hf_lim : Tendsto (fun n ↦ f (p n)) atTop (𝓝 (f t)) := hcont_t.tendsto.comp hp_lim
    refine hf_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (max N₁ 2)] with n hn
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_ne : n ≠ 0 := by omega
    have hk1 : (1 : ℤ) ≤ ⌊(n : ℝ) * (t - a) / (b - a)⌋ :=
      Int.le_floor.mpr (by simpa using h1_ge n hn1)
    have hk2 : ⌊(n : ℝ) * (t - a) / (b - a)⌋ ≤ (n : ℤ) - 1 := by
      have hlt : ⌊(n : ℝ) * (t - a) / (b - a)⌋ < (n : ℤ) :=
        Int.floor_lt.mpr (by simpa using h2_lt n (le_trans (by decide : 1 ≤ 2) hn2))
      omega
    simp only [interiorStepFun, p, hn_ne, ↓reduceIte, hk1, hk2, and_self]
  have hdct := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ M) (Eventually.of_forall hg_meas) (Eventually.of_forall hg_bound)
    intervalIntegrable_const hg_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact integral_interiorStepFun_eq hab hn

/-- If `f` is convex on `[a, b]` with `a < b`, then the lower modified Riemann sums `B_n` converge
to `∫ t in a..b, f t` as `n → ∞`. -/
theorem tendsto_lowerRiemannAvg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) :
    Tendsto (fun n ↦ lowerRiemannAvg f a b n) atTop (𝓝 (∫ t in a..b, f t)) := by
  have hint := tendsto_interior_riemannSum_of_convexOn hab hf
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hden : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - 1 / (n : ℝ))) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div hden (by norm_num)
    rw [sub_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnm1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn0, hnm1]
  have hprod := hratio.mul hint
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [lowerRiemannAvg_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hnm1]

/-- If `f` is convex on `[a, b]` with `a < b`, then the upper modified Riemann sums `A_n` converge
to `∫ t in a..b, f t` as `n → ∞`. -/
theorem tendsto_upperRiemannAvg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) :
    Tendsto (fun n ↦ upperRiemannAvg f a b n) atTop (𝓝 (∫ t in a..b, f t)) := by
  have hint := tendsto_interior_riemannSum_of_convexOn hab hf
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hden : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + 1 / (n : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div hden (by norm_num)
    rw [add_zero, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0, hn1]
  have hend : Tendsto (fun n : ℕ ↦ ((b - a) / ((n : ℝ) + 1)) * (f a + f b)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (hinv.const_mul (b - a)).mul_const (f a + f b)
    simpa [div_eq_mul_inv] using h
  have hcomb := hend.add (hratio.mul hint)
  rw [zero_add, one_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [upperRiemannAvg_def]
  have hsplit : ∑ i ∈ Icc 0 n, f (unifNode a b n i) =
      f a + f b + ∑ i ∈ Icc 1 (n - 1), f (unifNode a b n i) := by
    have h0 : (0 : ℕ) ∉ Icc 1 n := by simp
    have hu1 : Icc 0 n = insert 0 (Icc 1 n) := by ext k; simp; omega
    have ht : n ∉ Icc 1 (n - 1) := by simp; omega
    have hu2 : Icc 1 n = insert n (Icc 1 (n - 1)) := by ext k; simp; omega
    rw [hu1, sum_insert h0, hu2, sum_insert ht, unifNode_zero,
      unifNode_self a b (by omega)]
    ring
  rw [hsplit]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hn1]

/-- For convex `f` on `[a, b]` (`a < b`) and `m ≥ 2`, the interior uniform average
`(m - 1)⁻¹ * ∑_{i=1}^{m-1} f(x_i^{(m)})` is at most `(b - a)⁻¹ * ∫ t in a..b, f t`. -/
theorem lowerRiemannAvg_le_integral_avg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) - 1)⁻¹ * ∑ i ∈ Icc 1 (m - 1), f (unifNode a b m i) ≤
      (b - a)⁻¹ * ∫ t in a..b, f t := by
  have hBm : lowerRiemannAvg f a b m ≤ ∫ t in a..b, f t :=
    ge_of_tendsto (tendsto_lowerRiemannAvg hab hf)
      (by filter_upwards [eventually_ge_atTop m] with k hk
          exact lowerRiemannAvg_monotone hab hf hm hk)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [lowerRiemannAvg_def] at hBm
  have hmul := mul_le_mul_of_nonneg_left hBm (inv_nonneg.mpr hba.le)
  calc ((m : ℝ) - 1)⁻¹ * ∑ i ∈ Icc 1 (m - 1), f (unifNode a b m i)
      = (b - a)⁻¹ * (((b - a) / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), f (unifNode a b m i)) := by
        field_simp [hba.ne']
    _ ≤ (b - a)⁻¹ * ∫ t in a..b, f t := hmul

/-- For convex `f` on `[a, b]` (`a < b`) and `n ≥ 1`, the integral mean
`(b - a)⁻¹ * ∫ t in a..b, f t` is at most `(n + 1)⁻¹ * ∑_{i=0}^n f(x_i^{(n)})`. -/
theorem integral_avg_le_upperRiemannAvg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    (b - a)⁻¹ * ∫ t in a..b, f t ≤
      ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Icc 0 n, f (unifNode a b n i) := by
  have hAn : ∫ t in a..b, f t ≤ upperRiemannAvg f a b n :=
    le_of_tendsto (tendsto_upperRiemannAvg hab hf)
      (by filter_upwards [eventually_ge_atTop n] with k hk
          exact upperRiemannAvg_antitone hab hf hn hk)
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [upperRiemannAvg_def] at hAn
  have hmul := mul_le_mul_of_nonneg_left hAn (inv_nonneg.mpr hba.le)
  calc (b - a)⁻¹ * ∫ t in a..b, f t
      ≤ (b - a)⁻¹ * (((b - a) / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, f (unifNode a b n i)) := hmul
    _ = ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Icc 0 n, f (unifNode a b n i) := by field_simp [hba.ne']

/-- For strictly convex `f` on `[a, b]` (`a < b`) and `m ≥ 2`,
`(m - 1)⁻¹ * ∑_{i=1}^{m-1} f(x_i^{(m)}) < (b - a)⁻¹ * ∫ t in a..b, f t`. -/
theorem lowerRiemannAvg_lt_integral_avg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) - 1)⁻¹ * ∑ i ∈ Icc 1 (m - 1), f (unifNode a b m i) <
      (b - a)⁻¹ * ∫ t in a..b, f t := by
  have h1 : lowerRiemannAvg f a b m < lowerRiemannAvg f a b (m + 1) :=
    lowerRiemannAvg_lt_succ hab hf hm
  have h2 : lowerRiemannAvg f a b (m + 1) ≤ ∫ t in a..b, f t :=
    ge_of_tendsto (tendsto_lowerRiemannAvg hab hf.convexOn)
      (by filter_upwards [eventually_ge_atTop (m + 1)] with k hk
          exact lowerRiemannAvg_monotone hab hf.convexOn (by omega) hk)
  have hlt : lowerRiemannAvg f a b m < ∫ t in a..b, f t := h1.trans_le h2
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [lowerRiemannAvg_def] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hba)
  calc ((m : ℝ) - 1)⁻¹ * ∑ i ∈ Icc 1 (m - 1), f (unifNode a b m i)
      = (b - a)⁻¹ * (((b - a) / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), f (unifNode a b m i)) := by
        field_simp [hba.ne']
    _ < (b - a)⁻¹ * ∫ t in a..b, f t := hmul

/-- For strictly convex `f` on `[a, b]` (`a < b`) and `n ≥ 1`,
`(b - a)⁻¹ * ∫ t in a..b, f t < (n + 1)⁻¹ * ∑_{i=0}^n f(x_i^{(n)})`. -/
theorem integral_avg_lt_upperRiemannAvg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    (b - a)⁻¹ * ∫ t in a..b, f t <
      ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Icc 0 n, f (unifNode a b n i) := by
  have h1 : upperRiemannAvg f a b (n + 1) < upperRiemannAvg f a b n :=
    upperRiemannAvg_succ_lt hab hf hn
  have h2 : ∫ t in a..b, f t ≤ upperRiemannAvg f a b (n + 1) :=
    le_of_tendsto (tendsto_upperRiemannAvg hab hf.convexOn)
      (by filter_upwards [eventually_ge_atTop (n + 1)] with k hk
          exact upperRiemannAvg_antitone hab hf.convexOn (by omega) hk)
  have hlt : ∫ t in a..b, f t < upperRiemannAvg f a b n := h2.trans_lt h1
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [upperRiemannAvg_def] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hba)
  calc (b - a)⁻¹ * ∫ t in a..b, f t
      < (b - a)⁻¹ * (((b - a) / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, f (unifNode a b n i)) := hmul
    _ = ((n : ℝ) + 1)⁻¹ * ∑ i ∈ Icc 0 n, f (unifNode a b n i) := by field_simp [hba.ne']

end ConvergenceAndHH

/-! ### 2. Corollary 2.5: Logarithmically Convex Functions -/

section LogConvex

private lemma prod_rpow_eq_exp_avg_log {s : Finset ℕ} {g : ℕ → ℝ} {c : ℝ}
    (hg : ∀ i ∈ s, 0 < g i) :
    (∏ i ∈ s, g i) ^ c = Real.exp (c * ∑ i ∈ s, Real.log (g i)) := by
  have hprod_pos : 0 < ∏ i ∈ s, g i := prod_pos hg
  rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod (fun i hi ↦ (hg i hi).ne'), mul_comm]

/-- For a positive logarithmically convex function `f` on `[a, b]` (`a < b`) and `m ≥ 2`, the
ratio of the `(m - 1)`-th and `m`-th interior-node geometric averages is at most `1`. -/
theorem logConvex_geomAvg_ratio_le_one {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) (hf : ConvexOn ℝ (Set.Icc a b) (fun x ↦ Real.log (f x)))
    {m : ℕ} (hm : 2 ≤ m) :
    (∏ i ∈ Icc 1 (m - 1), f (unifNode a b m i)) ^ (1 / ((m : ℝ) - 1)) /
      (∏ i ∈ Icc 1 m, f (unifNode a b (m + 1) i)) ^ (1 / (m : ℝ)) ≤ 1 := by
  have hB := lowerRiemannAvg_le_succ hab hf hm
  rw [lowerRiemannAvg_def, lowerRiemannAvg_def, Nat.add_sub_cancel] at hB
  push_cast at hB
  have hba : 0 < b - a := sub_pos.mpr hab
  have havg : (1 / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), Real.log (f (unifNode a b m i)) ≤
      (1 / (m : ℝ)) * ∑ i ∈ Icc 1 m, Real.log (f (unifNode a b (m + 1) i)) := by
    have h1 : ((b - a) / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), Real.log (f (unifNode a b m i)) =
        (b - a) * ((1 / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), Real.log (f (unifNode a b m i))) := by
      ring
    have h2 : ((b - a) / ((m : ℝ) + 1 - 1)) *
          ∑ i ∈ Icc 1 m, Real.log (f (unifNode a b (m + 1) i)) =
        (b - a) * ((1 / (m : ℝ)) * ∑ i ∈ Icc 1 m, Real.log (f (unifNode a b (m + 1) i))) := by
      ring
    rw [h1, h2] at hB
    exact le_of_mul_le_mul_left hB hba
  have hg1 : ∀ i ∈ Icc 1 (m - 1), 0 < f (unifNode a b m i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) (by omega))
  have hg2 : ∀ i ∈ Icc 1 m, 0 < f (unifNode a b (m + 1) i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) (by omega))
  rw [prod_rpow_eq_exp_avg_log hg1, prod_rpow_eq_exp_avg_log hg2, div_le_one (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr havg

/-- For a positive logarithmically convex function `f` on `[a, b]` (`a < b`) and `n ≥ 1`, the
ratio of the `(n + 1)`-th and `(n + 2)`-th full-partition geometric averages is at least `1`. -/
theorem logConvex_one_le_geomAvg_ratio {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) (hf : ConvexOn ℝ (Set.Icc a b) (fun x ↦ Real.log (f x)))
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (∏ i ∈ Icc 0 n, f (unifNode a b n i)) ^ (1 / ((n : ℝ) + 1)) /
      (∏ i ∈ Icc 0 (n + 1), f (unifNode a b (n + 1) i)) ^ (1 / ((n : ℝ) + 2)) := by
  have hA := upperRiemannAvg_succ_le hab hf hn
  rw [upperRiemannAvg_def, upperRiemannAvg_def] at hA
  push_cast at hA
  have hba : 0 < b - a := sub_pos.mpr hab
  have havg : (1 / ((n : ℝ) + 2)) * ∑ i ∈ Icc 0 (n + 1), Real.log (f (unifNode a b (n + 1) i)) ≤
      (1 / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, Real.log (f (unifNode a b n i)) := by
    have h1 : ((b - a) / ((n : ℝ) + 1 + 1)) *
          ∑ i ∈ Icc 0 (n + 1), Real.log (f (unifNode a b (n + 1) i)) =
        (b - a) * ((1 / ((n : ℝ) + 2)) *
          ∑ i ∈ Icc 0 (n + 1), Real.log (f (unifNode a b (n + 1) i))) := by ring
    have h2 : ((b - a) / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, Real.log (f (unifNode a b n i)) =
        (b - a) * ((1 / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, Real.log (f (unifNode a b n i))) := by
      ring
    rw [h1, h2] at hA
    exact le_of_mul_le_mul_left hA hba
  have hg1 : ∀ i ∈ Icc 0 n, 0 < f (unifNode a b n i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) hi'.2)
  have hg2 : ∀ i ∈ Icc 0 (n + 1), 0 < f (unifNode a b (n + 1) i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) hi'.2)
  rw [prod_rpow_eq_exp_avg_log hg1, prod_rpow_eq_exp_avg_log hg2, one_le_div (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr havg

/-- For a positive logarithmically convex function `f` on `[a, b]` (`a < b`), `m ≥ 2`, and `n ≥ 1`,
`exp ((b - a)⁻¹ * ∫ t in a..b, log (f t))` lies between the interior and full-partition geometric
averages. -/
theorem logConvex_geomAvg_le_exp_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x) (hf : ConvexOn ℝ (Set.Icc a b) (fun x ↦ Real.log (f x)))
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∏ i ∈ Icc 1 (m - 1), f (unifNode a b m i)) ^ (1 / ((m : ℝ) - 1)) ≤
        Real.exp ((b - a)⁻¹ * ∫ t in a..b, Real.log (f t)) ∧
      Real.exp ((b - a)⁻¹ * ∫ t in a..b, Real.log (f t)) ≤
        (∏ i ∈ Icc 0 n, f (unifNode a b n i)) ^ (1 / ((n : ℝ) + 1)) := by
  have hg_m : ∀ i ∈ Icc 1 (m - 1), 0 < f (unifNode a b m i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) (by omega))
  have hg_n : ∀ i ∈ Icc 0 n, 0 < f (unifNode a b n i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) hi'.2)
  rw [prod_rpow_eq_exp_avg_log hg_m, prod_rpow_eq_exp_avg_log hg_n]
  constructor
  · exact Real.exp_le_exp.mpr (by simpa [one_div] using lowerRiemannAvg_le_integral_avg hab hf hm)
  · exact Real.exp_le_exp.mpr (by simpa [one_div] using integral_avg_le_upperRiemannAvg hab hf hn)

/-- For a positive strictly logarithmically convex function `f` on `[a, b]` (`a < b`) and `m ≥ 2`,
the ratio of the `(m - 1)`-th and `m`-th interior-node geometric averages is strictly `< 1`. -/
theorem logConvex_geomAvg_ratio_lt_one {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x)
    (hf : StrictConvexOn ℝ (Set.Icc a b) (fun x ↦ Real.log (f x))) {m : ℕ} (hm : 2 ≤ m) :
    (∏ i ∈ Icc 1 (m - 1), f (unifNode a b m i)) ^ (1 / ((m : ℝ) - 1)) /
      (∏ i ∈ Icc 1 m, f (unifNode a b (m + 1) i)) ^ (1 / (m : ℝ)) < 1 := by
  have hB := lowerRiemannAvg_lt_succ hab hf hm
  rw [lowerRiemannAvg_def, lowerRiemannAvg_def, Nat.add_sub_cancel] at hB
  push_cast at hB
  have hba : 0 < b - a := sub_pos.mpr hab
  have havg : (1 / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), Real.log (f (unifNode a b m i)) <
      (1 / (m : ℝ)) * ∑ i ∈ Icc 1 m, Real.log (f (unifNode a b (m + 1) i)) := by
    have h1 : ((b - a) / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), Real.log (f (unifNode a b m i)) =
        (b - a) * ((1 / ((m : ℝ) - 1)) * ∑ i ∈ Icc 1 (m - 1), Real.log (f (unifNode a b m i))) := by
      ring
    have h2 : ((b - a) / ((m : ℝ) + 1 - 1)) *
          ∑ i ∈ Icc 1 m, Real.log (f (unifNode a b (m + 1) i)) =
        (b - a) * ((1 / (m : ℝ)) * ∑ i ∈ Icc 1 m, Real.log (f (unifNode a b (m + 1) i))) := by
      ring
    rw [h1, h2] at hB
    exact lt_of_mul_lt_mul_left hB hba.le
  have hg1 : ∀ i ∈ Icc 1 (m - 1), 0 < f (unifNode a b m i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) (by omega))
  have hg2 : ∀ i ∈ Icc 1 m, 0 < f (unifNode a b (m + 1) i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) (by omega))
  rw [prod_rpow_eq_exp_avg_log hg1, prod_rpow_eq_exp_avg_log hg2, div_lt_one (Real.exp_pos _)]
  exact Real.exp_lt_exp.mpr havg

/-- For a positive strictly logarithmically convex function `f` on `[a, b]` (`a < b`) and `n ≥ 1`,
the ratio of the `(n + 1)`-th and `(n + 2)`-th full-partition geometric averages is `> 1`. -/
theorem logConvex_one_lt_geomAvg_ratio {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x)
    (hf : StrictConvexOn ℝ (Set.Icc a b) (fun x ↦ Real.log (f x))) {n : ℕ} (hn : 1 ≤ n) :
    1 < (∏ i ∈ Icc 0 n, f (unifNode a b n i)) ^ (1 / ((n : ℝ) + 1)) /
      (∏ i ∈ Icc 0 (n + 1), f (unifNode a b (n + 1) i)) ^ (1 / ((n : ℝ) + 2)) := by
  have hA := upperRiemannAvg_succ_lt hab hf hn
  rw [upperRiemannAvg_def, upperRiemannAvg_def] at hA
  push_cast at hA
  have hba : 0 < b - a := sub_pos.mpr hab
  have havg : (1 / ((n : ℝ) + 2)) * ∑ i ∈ Icc 0 (n + 1), Real.log (f (unifNode a b (n + 1) i)) <
      (1 / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, Real.log (f (unifNode a b n i)) := by
    have h1 : ((b - a) / ((n : ℝ) + 1 + 1)) *
          ∑ i ∈ Icc 0 (n + 1), Real.log (f (unifNode a b (n + 1) i)) =
        (b - a) * ((1 / ((n : ℝ) + 2)) *
          ∑ i ∈ Icc 0 (n + 1), Real.log (f (unifNode a b (n + 1) i))) := by ring
    have h2 : ((b - a) / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, Real.log (f (unifNode a b n i)) =
        (b - a) * ((1 / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, Real.log (f (unifNode a b n i))) := by
      ring
    rw [h1, h2] at hA
    exact lt_of_mul_lt_mul_left hA hba.le
  have hg1 : ∀ i ∈ Icc 0 n, 0 < f (unifNode a b n i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) hi'.2)
  have hg2 : ∀ i ∈ Icc 0 (n + 1), 0 < f (unifNode a b (n + 1) i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) hi'.2)
  rw [prod_rpow_eq_exp_avg_log hg1, prod_rpow_eq_exp_avg_log hg2, one_lt_div (Real.exp_pos _)]
  exact Real.exp_lt_exp.mpr havg

/-- For a positive strictly logarithmically convex function `f` on `[a, b]` (`a < b`), `m ≥ 2`,
and `n ≥ 1`, `exp ((b - a)⁻¹ * ∫ t in a..b, log (f t))` lies strictly between the interior and
full-partition geometric averages. -/
theorem logConvex_geomAvg_lt_exp_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_pos : ∀ x ∈ Set.Icc a b, 0 < f x)
    (hf : StrictConvexOn ℝ (Set.Icc a b) (fun x ↦ Real.log (f x)))
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∏ i ∈ Icc 1 (m - 1), f (unifNode a b m i)) ^ (1 / ((m : ℝ) - 1)) <
        Real.exp ((b - a)⁻¹ * ∫ t in a..b, Real.log (f t)) ∧
      Real.exp ((b - a)⁻¹ * ∫ t in a..b, Real.log (f t)) <
        (∏ i ∈ Icc 0 n, f (unifNode a b n i)) ^ (1 / ((n : ℝ) + 1)) := by
  have hg_m : ∀ i ∈ Icc 1 (m - 1), 0 < f (unifNode a b m i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) (by omega))
  have hg_n : ∀ i ∈ Icc 0 n, 0 < f (unifNode a b n i) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    exact hf_pos _ (unifNode_mem_Icc hab.le (by omega) hi'.2)
  rw [prod_rpow_eq_exp_avg_log hg_m, prod_rpow_eq_exp_avg_log hg_n]
  constructor
  · exact Real.exp_lt_exp.mpr (by simpa [one_div] using lowerRiemannAvg_lt_integral_avg hab hf hm)
  · exact Real.exp_lt_exp.mpr (by simpa [one_div] using integral_avg_lt_upperRiemannAvg hab hf hn)

end LogConvex

/-! ### 3. Corollary 2.6 and Remark 2.7: Refinements and Converses for `S_n` and `T_n` -/

section SnTnBounds

/-- Algebraic identity for `n = 1`: `S_1 - S_2 = (1 / 1^2) * ((b - a) * f b - S_2)`. -/
theorem rightRiemannSum_diff_one_eq (f : ℝ → ℝ) (a b : ℝ) :
    rightRiemannSum f a b 1 - rightRiemannSum f a b 2 =
      (1 / ((1 : ℝ) ^ 2)) * ((b - a) * f b - rightRiemannSum f a b 2) := by
  have h1 : rightRiemannSum f a b 1 = (b - a) * f b := by
    rw [rightRiemannSum_def]; simp
  rw [h1]; ring

/-- Algebraic identity for `n = 1`: `T_2 - T_1 = (1 / 1^2) * (T_2 - (b - a) * f a)`. -/
theorem leftRiemannSum_diff_one_eq (f : ℝ → ℝ) (a b : ℝ) :
    leftRiemannSum f a b 2 - leftRiemannSum f a b 1 =
      (1 / ((1 : ℝ) ^ 2)) * (leftRiemannSum f a b 2 - (b - a) * f a) := by
  have h1 : leftRiemannSum f a b 1 = (b - a) * f a := by
    rw [leftRiemannSum_def]; simp
  rw [h1]; ring

private lemma mul_upper_succ_rewrite (n : ℕ) (S_n1 c d : ℝ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) *
      ((((n : ℝ) + 1) / ((n : ℝ) + 1 + 1)) * S_n1 + (c / ((n : ℝ) + 1 + 1)) * d) =
    ((n : ℝ) + 1) ^ 2 * S_n1 + ((n : ℝ) + 1) * (c * d) := by
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [h]; field_simp [h2]

private lemma mul_upper_rewrite (n : ℕ) (S_n c d : ℝ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) *
      (((n : ℝ) / ((n : ℝ) + 1)) * S_n + (c / ((n : ℝ) + 1)) * d) =
    (n : ℝ) * ((n : ℝ) + 2) * S_n + ((n : ℝ) + 2) * (c * d) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1]

private lemma mul_lower_rewrite {n : ℕ} (hn2 : 2 ≤ n) (S_n c d : ℝ) :
    ((n : ℝ) - 1) * (n : ℝ) *
      (((n : ℝ) / ((n : ℝ) - 1)) * S_n - (c / ((n : ℝ) - 1)) * d) =
    (n : ℝ) ^ 2 * S_n - (n : ℝ) * (c * d) := by
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  field_simp [hnm1]

private lemma mul_lower_succ_rewrite {n : ℕ} (hn2 : 2 ≤ n) (S_n1 c d : ℝ) :
    ((n : ℝ) - 1) * (n : ℝ) *
      ((((n : ℝ) + 1) / ((n : ℝ) + 1 - 1)) * S_n1 - (c / ((n : ℝ) + 1 - 1)) * d) =
    ((n : ℝ) - 1) * ((n : ℝ) + 1) * S_n1 - ((n : ℝ) - 1) * (c * d) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  rw [h]; field_simp [hn0]

/-- For convex `f` on `[a, b]` (`a < b`) and `n ≥ 1`,
`(n * (n + 2))⁻¹ * (S_{n+1} - (b - a) f a) ≤ S_n - S_{n+1}` and
`S_n - S_{n+1} ≤ (n ^ 2)⁻¹ * ((b - a) f b - S_{n+1})`. -/
theorem rightRiemannSum_diff_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((n : ℝ) * ((n : ℝ) + 2))) * (rightRiemannSum f a b (n + 1) - (b - a) * f a) ≤
        rightRiemannSum f a b n - rightRiemannSum f a b (n + 1) ∧
      rightRiemannSum f a b n - rightRiemannSum f a b (n + 1) ≤
        (1 / ((n : ℝ) ^ 2)) * ((b - a) * f b - rightRiemannSum f a b (n + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  constructor
  · have hA := upperRiemannAvg_succ_le hab hf hn
    rw [upperRiemannAvg_eq_rightRiemannSum f a b hn,
      upperRiemannAvg_eq_rightRiemannSum f a b (by omega : 1 ≤ n + 1)] at hA
    push_cast at hA
    have hmul := mul_le_mul_of_nonneg_left hA (mul_pos hn1_pos hn2_pos).le
    rw [mul_upper_succ_rewrite, mul_upper_rewrite] at hmul
    rw [one_div, inv_mul_le_iff₀ (mul_pos hn_pos hn2_pos)]
    nlinarith
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · simpa using (rightRiemannSum_diff_one_eq f a b).le
    · have hn2 : 2 ≤ n := hgt
      have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hB := lowerRiemannAvg_le_succ hab hf hn2
      rw [lowerRiemannAvg_eq_rightRiemannSum f a b hn2,
        lowerRiemannAvg_eq_rightRiemannSum f a b (by omega : 2 ≤ n + 1)] at hB
      push_cast at hB
      have hmul := mul_le_mul_of_nonneg_left hB (mul_pos hnm1_pos hn_pos).le
      rw [mul_lower_rewrite hn2, mul_lower_succ_rewrite hn2] at hmul
      rw [one_div, le_inv_mul_iff₀ (sq_pos_of_pos hn_pos)]
      nlinarith

/-- For convex `f` on `[a, b]` (`a < b`) and `n ≥ 1`,
`(n ^ 2)⁻¹ * (T_{n+1} - (b - a) f a) ≤ T_{n+1} - T_n` and
`T_{n+1} - T_n ≤ (n * (n + 2))⁻¹ * ((b - a) f b - T_{n+1})`. -/
theorem leftRiemannSum_diff_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((n : ℝ) ^ 2)) * (leftRiemannSum f a b (n + 1) - (b - a) * f a) ≤
        leftRiemannSum f a b (n + 1) - leftRiemannSum f a b n ∧
      leftRiemannSum f a b (n + 1) - leftRiemannSum f a b n ≤
        (1 / ((n : ℝ) * ((n : ℝ) + 2))) * ((b - a) * f b - leftRiemannSum f a b (n + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  constructor
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · simpa using (leftRiemannSum_diff_one_eq f a b).ge
    · have hn2 : 2 ≤ n := hgt
      have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have hB := lowerRiemannAvg_le_succ hab hf hn2
      rw [lowerRiemannAvg_eq_leftRiemannSum f a b hn2,
        lowerRiemannAvg_eq_leftRiemannSum f a b (by omega : 2 ≤ n + 1)] at hB
      push_cast at hB
      have hmul := mul_le_mul_of_nonneg_left hB (mul_pos hnm1_pos hn_pos).le
      rw [mul_lower_rewrite hn2, mul_lower_succ_rewrite hn2] at hmul
      rw [one_div, inv_mul_le_iff₀ (sq_pos_of_pos hn_pos)]
      nlinarith
  · have hA := upperRiemannAvg_succ_le hab hf hn
    rw [upperRiemannAvg_eq_leftRiemannSum f a b hn,
      upperRiemannAvg_eq_leftRiemannSum f a b (by omega : 1 ≤ n + 1)] at hA
    push_cast at hA
    have hmul := mul_le_mul_of_nonneg_left hA (mul_pos hn1_pos hn2_pos).le
    rw [mul_upper_succ_rewrite, mul_upper_rewrite] at hmul
    rw [one_div, le_inv_mul_iff₀ (mul_pos hn_pos hn2_pos)]
    nlinarith

/-- For strictly convex `f` on `[a, b]` (`a < b`), the lower bound on `S_n - S_{n+1}` is strict
for all `n ≥ 1` and the upper bound is strict for all `n ≥ 2`. -/
theorem rightRiemannSum_diff_strict_bounds {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : StrictConvexOn ℝ (Set.Icc a b) f) :
    (∀ n : ℕ, 1 ≤ n →
      (1 / ((n : ℝ) * ((n : ℝ) + 2))) * (rightRiemannSum f a b (n + 1) - (b - a) * f a) <
        rightRiemannSum f a b n - rightRiemannSum f a b (n + 1)) ∧
    (∀ n : ℕ, 2 ≤ n →
      rightRiemannSum f a b n - rightRiemannSum f a b (n + 1) <
        (1 / ((n : ℝ) ^ 2)) * ((b - a) * f b - rightRiemannSum f a b (n + 1))) := by
  constructor
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hA := upperRiemannAvg_succ_lt hab hf hn
    rw [upperRiemannAvg_eq_rightRiemannSum f a b hn,
      upperRiemannAvg_eq_rightRiemannSum f a b (by omega : 1 ≤ n + 1)] at hA
    push_cast at hA
    have hmul := mul_lt_mul_of_pos_left hA (mul_pos hn1_pos hn2_pos)
    rw [mul_upper_succ_rewrite, mul_upper_rewrite] at hmul
    rw [one_div, inv_mul_lt_iff₀ (mul_pos hn_pos hn2_pos)]
    nlinarith
  · intro n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hB := lowerRiemannAvg_lt_succ hab hf hn2
    rw [lowerRiemannAvg_eq_rightRiemannSum f a b hn2,
      lowerRiemannAvg_eq_rightRiemannSum f a b (by omega : 2 ≤ n + 1)] at hB
    push_cast at hB
    have hmul := mul_lt_mul_of_pos_left hB (mul_pos hnm1_pos hn_pos)
    rw [mul_lower_rewrite hn2, mul_lower_succ_rewrite hn2] at hmul
    rw [one_div, lt_inv_mul_iff₀ (sq_pos_of_pos hn_pos)]
    nlinarith

/-- For strictly convex `f` on `[a, b]` (`a < b`), the lower bound on `T_{n+1} - T_n` is strict
for all `n ≥ 2` and the upper bound is strict for all `n ≥ 1`. -/
theorem leftRiemannSum_diff_strict_bounds {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : StrictConvexOn ℝ (Set.Icc a b) f) :
    (∀ n : ℕ, 2 ≤ n →
      (1 / ((n : ℝ) ^ 2)) * (leftRiemannSum f a b (n + 1) - (b - a) * f a) <
        leftRiemannSum f a b (n + 1) - leftRiemannSum f a b n) ∧
    (∀ n : ℕ, 1 ≤ n →
      leftRiemannSum f a b (n + 1) - leftRiemannSum f a b n <
        (1 / ((n : ℝ) * ((n : ℝ) + 2))) * ((b - a) * f b - leftRiemannSum f a b (n + 1))) := by
  constructor
  · intro n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hB := lowerRiemannAvg_lt_succ hab hf hn2
    rw [lowerRiemannAvg_eq_leftRiemannSum f a b hn2,
      lowerRiemannAvg_eq_leftRiemannSum f a b (by omega : 2 ≤ n + 1)] at hB
    push_cast at hB
    have hmul := mul_lt_mul_of_pos_left hB (mul_pos hnm1_pos hn_pos)
    rw [mul_lower_rewrite hn2, mul_lower_succ_rewrite hn2] at hmul
    rw [one_div, inv_mul_lt_iff₀ (sq_pos_of_pos hn_pos)]
    nlinarith
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hA := upperRiemannAvg_succ_lt hab hf hn
    rw [upperRiemannAvg_eq_leftRiemannSum f a b hn,
      upperRiemannAvg_eq_leftRiemannSum f a b (by omega : 1 ≤ n + 1)] at hA
    push_cast at hA
    have hmul := mul_lt_mul_of_pos_left hA (mul_pos hn1_pos hn2_pos)
    rw [mul_upper_succ_rewrite, mul_upper_rewrite] at hmul
    rw [one_div, lt_inv_mul_iff₀ (mul_pos hn_pos hn2_pos)]
    nlinarith

/-- For concave `f` on `[a, b]` (`a < b`) and `n ≥ 1`,
`(n ^ 2)⁻¹ * ((b - a) f b - S_{n+1}) ≤ S_n - S_{n+1}` and
`S_n - S_{n+1} ≤ (n * (n + 2))⁻¹ * (S_{n+1} - (b - a) f a)`. -/
theorem concaveOn_rightRiemannSum_diff_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((n : ℝ) ^ 2)) * ((b - a) * f b - rightRiemannSum f a b (n + 1)) ≤
        rightRiemannSum f a b n - rightRiemannSum f a b (n + 1) ∧
      rightRiemannSum f a b n - rightRiemannSum f a b (n + 1) ≤
        (1 / ((n : ℝ) * ((n : ℝ) + 2))) * (rightRiemannSum f a b (n + 1) - (b - a) * f a) := by
  have h := rightRiemannSum_diff_bounds hab hf.neg hn
  simp only [Pi.neg_apply] at h
  have h1 := h.1
  have h2 := h.2
  rw [show rightRiemannSum (-f) a b (n + 1) = -rightRiemannSum f a b (n + 1) from
      rightRiemannSum_neg f a b (n + 1),
    show rightRiemannSum (-f) a b n = -rightRiemannSum f a b n from
      rightRiemannSum_neg f a b n] at h1 h2
  constructor <;> linarith

/-- For concave `f` on `[a, b]` (`a < b`) and `n ≥ 1`,
`(n * (n + 2))⁻¹ * ((b - a) f b - T_{n+1}) ≤ T_{n+1} - T_n` and
`T_{n+1} - T_n ≤ (n ^ 2)⁻¹ * (T_{n+1} - (b - a) f a)`. -/
theorem concaveOn_leftRiemannSum_diff_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((n : ℝ) * ((n : ℝ) + 2))) * ((b - a) * f b - leftRiemannSum f a b (n + 1)) ≤
        leftRiemannSum f a b (n + 1) - leftRiemannSum f a b n ∧
      leftRiemannSum f a b (n + 1) - leftRiemannSum f a b n ≤
        (1 / ((n : ℝ) ^ 2)) * (leftRiemannSum f a b (n + 1) - (b - a) * f a) := by
  have h := leftRiemannSum_diff_bounds hab hf.neg hn
  simp only [Pi.neg_apply] at h
  have h1 := h.1
  have h2 := h.2
  rw [show leftRiemannSum (-f) a b (n + 1) = -leftRiemannSum f a b (n + 1) from
      leftRiemannSum_neg f a b (n + 1),
    show leftRiemannSum (-f) a b n = -leftRiemannSum f a b n from
      leftRiemannSum_neg f a b n] at h1 h2
  constructor <;> linarith

private lemma rightRiemannSum_bounds_of_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : MonotoneOn f (Set.Icc a b)) {k : ℕ} (hk : 1 ≤ k) :
    (b - a) * f a ≤ rightRiemannSum f a b k ∧ rightRiemannSum f a b k ≤ (b - a) * f b := by
  rw [rightRiemannSum_def]
  have hcard : (Icc 1 k).card = k := by simp
  have hstep : 0 ≤ (b - a) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · have hsum : (k : ℝ) * f a ≤ ∑ i ∈ Icc 1 k, f (unifNode a b k i) := by
      calc (k : ℝ) * f a = ∑ _i ∈ Icc 1 k, f a := by rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Icc 1 k, f (unifNode a b k i) := sum_le_sum fun i hi ↦ by
          have hi' := mem_Icc.mp hi
          have hmem := unifNode_mem_Icc hab.le (by omega) hi'.2
          exact hmono ⟨le_rfl, hab.le⟩ hmem hmem.1
    calc (b - a) * f a = ((b - a) / (k : ℝ)) * ((k : ℝ) * f a) := by field_simp [hk0]
      _ ≤ ((b - a) / (k : ℝ)) * ∑ i ∈ Icc 1 k, f (unifNode a b k i) :=
        mul_le_mul_of_nonneg_left hsum hstep
  · have hsum : ∑ i ∈ Icc 1 k, f (unifNode a b k i) ≤ (k : ℝ) * f b := by
      calc ∑ i ∈ Icc 1 k, f (unifNode a b k i) ≤ ∑ _i ∈ Icc 1 k, f b := sum_le_sum fun i hi ↦ by
            have hi' := mem_Icc.mp hi
            have hmem := unifNode_mem_Icc hab.le (by omega) hi'.2
            exact hmono hmem ⟨hab.le, le_rfl⟩ hmem.2
        _ = (k : ℝ) * f b := by rw [sum_const, hcard, nsmul_eq_mul]
    calc ((b - a) / (k : ℝ)) * ∑ i ∈ Icc 1 k, f (unifNode a b k i)
        ≤ ((b - a) / (k : ℝ)) * ((k : ℝ) * f b) := mul_le_mul_of_nonneg_left hsum hstep
      _ = (b - a) * f b := by field_simp [hk0]

private lemma leftRiemannSum_bounds_of_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : MonotoneOn f (Set.Icc a b)) {k : ℕ} (hk : 1 ≤ k) :
    (b - a) * f a ≤ leftRiemannSum f a b k ∧ leftRiemannSum f a b k ≤ (b - a) * f b := by
  rw [leftRiemannSum_def]
  have hcard : (Icc 0 (k - 1)).card = k := by simp; omega
  have hstep : 0 ≤ (b - a) / (k : ℝ) := div_nonneg (sub_nonneg.mpr hab.le) (by positivity)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · have hsum : (k : ℝ) * f a ≤ ∑ i ∈ Icc 0 (k - 1), f (unifNode a b k i) := by
      calc (k : ℝ) * f a = ∑ _i ∈ Icc 0 (k - 1), f a := by rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Icc 0 (k - 1), f (unifNode a b k i) := sum_le_sum fun i hi ↦ by
          have hi' := mem_Icc.mp hi
          have hik : i ≤ k := le_trans hi'.2 (Nat.sub_le k 1)
          have hmem := unifNode_mem_Icc hab.le (by omega) hik
          exact hmono ⟨le_rfl, hab.le⟩ hmem hmem.1
    calc (b - a) * f a = ((b - a) / (k : ℝ)) * ((k : ℝ) * f a) := by field_simp [hk0]
      _ ≤ ((b - a) / (k : ℝ)) * ∑ i ∈ Icc 0 (k - 1), f (unifNode a b k i) :=
        mul_le_mul_of_nonneg_left hsum hstep
  · have hsum : ∑ i ∈ Icc 0 (k - 1), f (unifNode a b k i) ≤ (k : ℝ) * f b := by
      calc ∑ i ∈ Icc 0 (k - 1), f (unifNode a b k i) ≤ ∑ _i ∈ Icc 0 (k - 1), f b :=
            sum_le_sum fun i hi ↦ by
              have hi' := mem_Icc.mp hi
              have hik : i ≤ k := le_trans hi'.2 (Nat.sub_le k 1)
              have hmem := unifNode_mem_Icc hab.le (by omega) hik
              exact hmono hmem ⟨hab.le, le_rfl⟩ hmem.2
        _ = (k : ℝ) * f b := by rw [sum_const, hcard, nsmul_eq_mul]
    calc ((b - a) / (k : ℝ)) * ∑ i ∈ Icc 0 (k - 1), f (unifNode a b k i)
        ≤ ((b - a) / (k : ℝ)) * ((k : ℝ) * f b) := mul_le_mul_of_nonneg_left hsum hstep
      _ = (b - a) * f b := by field_simp [hk0]

/-- If `f` is monotone and convex on `[a, b]` (`a < b`), then for all `n ≥ 1`,
`0 ≤ (n * (n + 2))⁻¹ * (S_{n+1} - (b - a) f a)` and `S_{n+1} ≤ S_n`. -/
theorem rightRiemannSum_antitone_of_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hmono : MonotoneOn f (Set.Icc a b)) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (1 / ((n : ℝ) * ((n : ℝ) + 2))) * (rightRiemannSum f a b (n + 1) - (b - a) * f a) ∧
      rightRiemannSum f a b (n + 1) ≤ rightRiemannSum f a b n := by
  have hbounds := rightRiemannSum_diff_bounds hab hf hn
  have hS := rightRiemannSum_bounds_of_mono hab hmono (by omega : 1 ≤ n + 1)
  have hnonneg : 0 ≤ (1 / ((n : ℝ) * ((n : ℝ) + 2))) *
      (rightRiemannSum f a b (n + 1) - (b - a) * f a) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hS.1)
  exact ⟨hnonneg, by linarith [hbounds.1]⟩

/-- If `f` is monotone and convex on `[a, b]` (`a < b`), then for all `n ≥ 1`,
`0 ≤ (n ^ 2)⁻¹ * (T_{n+1} - (b - a) f a)` and `T_n ≤ T_{n+1}`. -/
theorem leftRiemannSum_monotone_of_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hmono : MonotoneOn f (Set.Icc a b)) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (1 / ((n : ℝ) ^ 2)) * (leftRiemannSum f a b (n + 1) - (b - a) * f a) ∧
      leftRiemannSum f a b n ≤ leftRiemannSum f a b (n + 1) := by
  have hbounds := leftRiemannSum_diff_bounds hab hf hn
  have hT := leftRiemannSum_bounds_of_mono hab hmono (by omega : 1 ≤ n + 1)
  have hnonneg : 0 ≤ (1 / ((n : ℝ) ^ 2)) * (leftRiemannSum f a b (n + 1) - (b - a) * f a) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hT.1)
  exact ⟨hnonneg, by linarith [hbounds.1]⟩

/-- If `f` is monotone and concave on `[a, b]` (`a < b`), then for all `n ≥ 1`,
`0 ≤ (n ^ 2)⁻¹ * ((b - a) f b - S_{n+1})` and `S_{n+1} ≤ S_n`. -/
theorem concaveOn_rightRiemannSum_antitone_of_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hmono : MonotoneOn f (Set.Icc a b)) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (1 / ((n : ℝ) ^ 2)) * ((b - a) * f b - rightRiemannSum f a b (n + 1)) ∧
      rightRiemannSum f a b (n + 1) ≤ rightRiemannSum f a b n := by
  have hbounds := concaveOn_rightRiemannSum_diff_bounds hab hf hn
  have hS := rightRiemannSum_bounds_of_mono hab hmono (by omega : 1 ≤ n + 1)
  have hnonneg : 0 ≤ (1 / ((n : ℝ) ^ 2)) * ((b - a) * f b - rightRiemannSum f a b (n + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hS.2)
  exact ⟨hnonneg, by linarith [hbounds.1]⟩

/-- If `f` is monotone and concave on `[a, b]` (`a < b`), then for all `n ≥ 1`,
`0 ≤ (n * (n + 2))⁻¹ * ((b - a) f b - T_{n+1})` and `T_n ≤ T_{n+1}`. -/
theorem concaveOn_leftRiemannSum_monotone_of_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hmono : MonotoneOn f (Set.Icc a b)) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (1 / ((n : ℝ) * ((n : ℝ) + 2))) * ((b - a) * f b - leftRiemannSum f a b (n + 1)) ∧
      leftRiemannSum f a b n ≤ leftRiemannSum f a b (n + 1) := by
  have hbounds := concaveOn_leftRiemannSum_diff_bounds hab hf hn
  have hT := leftRiemannSum_bounds_of_mono hab hmono (by omega : 1 ≤ n + 1)
  have hnonneg : 0 ≤ (1 / ((n : ℝ) * ((n : ℝ) + 2))) *
      ((b - a) * f b - leftRiemannSum f a b (n + 1)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hT.2)
  exact ⟨hnonneg, by linarith [hbounds.1]⟩

end SnTnBounds

end Papers.arxiv_1310_6698
