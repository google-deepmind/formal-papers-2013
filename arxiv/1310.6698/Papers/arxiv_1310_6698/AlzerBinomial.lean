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

public import Papers.arxiv_1310_6698.PowerMeans

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Alzer--Bennett Refinements, Ky Fan Means, and Central Binomial Asymptotics

This module formalizes Section 3.2, Remark 3.4 (i)--(vi) and Theorem 3.5, of Rooin and Dehghan
(`arXiv:1310.6698v1`):
- Remark 3.4 (i)--(vi): refinements and converses `(3.6)`--`(3.7)` and the unnumbered
  negative-exponent display of Alzer's `(1.5)` and Bennett's `(1.4)` inequalities, power-sum
  bounds `(3.8)` and the unnumbered $-1 < r < 0$ display, the unnumbered Stirling-type lower bound
  $(n!)^{1/n} \ge (n + 1)/e$, the $r \to 0$ limit recovering the geometric-mean expressions of
  `(3.4)` and `(3.5)`, and the unnumbered Alzer refinement of the Minc--Sathre inequality `(1.2)`;
- Theorem 3.5: Ky Fan--type identric mean inequalities `(3.9)`--`(3.10)`, monotonicity `(3.11)`
  and limit $\lim_{m \to \infty} \binom{2m+1}{m}^{1/m} = 4$, and the Rooin--Hassani inequality
  `(3.12)`.

## Main declarations

* `alzer_bennett_refinement_gt_one`, `alzer_bennett_refinement_lt_one`,
  `factorial_root_ge_div_exp`, `bennett_neg_rpow`, `sum_rpow_bounds_gt_one`,
  `sum_rpow_bounds_lt_one`, `sum_rpow_le_of_neg`, `tendsto_powerSum_zero_recovers_prod_root`,
  `minc_sathre_alzer_refinement`: Remark 3.4 (i)--(vi).
* `kyFan_prod_ratio_lt_one`, `kyFan_one_lt_prod_ratio`, `kyFan_identricMean_bounds`,
  `centralBinom_root_mono`, `tendsto_centralBinom_root`, `rooin_hassani_identricMean_bounds`:
  Theorem 3.5, `(3.9)`--`(3.12)`.

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

* Section 3.2, Remark 3.4 (i)--(vi) (equations `(3.6)`--`(3.8)` and unnumbered displays,
  lines 482--544): `alzer_bennett_refinement_gt_one`, `alzer_bennett_refinement_lt_one`,
  `factorial_root_ge_div_exp`, `bennett_neg_rpow`, `sum_rpow_bounds_gt_one`,
  `sum_rpow_bounds_lt_one`, `sum_rpow_le_of_neg`, `tendsto_powerSum_zero_recovers_prod_root`,
  `minc_sathre_alzer_refinement`.
* Section 3.2, Theorem 3.5 (equations `(3.9)`--`(3.12)`, lines 546--588):
  `kyFan_prod_ratio_lt_one`, `kyFan_one_lt_prod_ratio`, `kyFan_identricMean_bounds`,
  `centralBinom_root_mono`, `tendsto_centralBinom_root`, `rooin_hassani_identricMean_bounds`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_1310_6698

private lemma prod_Icc_cast_eq_factorial (k : ℕ) :
    (∏ i ∈ Icc 1 k, (i : ℝ)) = (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have ht : m + 1 ∉ Icc 1 m := by simp
    have hu : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext j; simp; omega
    rw [hu, prod_insert ht, ih, Nat.factorial_succ, Nat.cast_mul]

private lemma continuous_finset_prod_real {s : Finset ℕ} {g : ℕ → ℝ → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_prod_real {s : Finset ℕ} {g : ℕ → ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) : ContinuousAt (fun x ↦ ∏ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum_real {s : Finset ℕ} {g : ℕ → ℝ → ℝ} {x₀ : ℝ}
    (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) : ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- `f(t) = (1 - t) / t` is strictly logarithmically convex on `(0, 1/2]`, i.e.
`t ↦ log ((1 - t) / t)` is strictly convex on `(0, 1/2]`. -/
private lemma strictConvexOn_log_one_sub_div_Ioc :
    StrictConvexOn ℝ (Set.Ioc 0 (1 / 2 : ℝ)) (fun t : ℝ ↦ log ((1 - t) / t)) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioc 0 (1 / 2)) ?_ ?_
  · refine ContinuousOn.log ?_ fun x hx ↦ (div_pos (by linarith [hx.2]) hx.1).ne'
    exact (continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx ↦ hx.1.ne'
  · intro x hx
    rw [interior_Ioc] at hx
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hderiv1 : ∀ᶠ y in 𝓝 x, deriv (fun t : ℝ ↦ log ((1 - t) / t)) y = -(1 - y)⁻¹ - y⁻¹ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hy0 : y ≠ 0 := hy.1.ne'
      have h1y : 1 - y ≠ 0 := by linarith [hy.2]
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) y :=
        (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
      have hdiv := hsub.fun_div (hasDerivAt_id' y) hy0
      have hlog := hdiv.log (div_ne_zero h1y hy0)
      rw [hlog.deriv]
      field_simp [hy0, h1y]
      ring
    have hderiv2 : deriv (deriv (fun t : ℝ ↦ log ((1 - t) / t))) x =
        -(1 - x)⁻¹ ^ 2 + x⁻¹ ^ 2 := by
      rw [Filter.EventuallyEq.deriv_eq hderiv1]
      have hx0 : x ≠ 0 := hx.1.ne'
      have h1x : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 - t)⁻¹) (-(-(0 - 1) / (1 - x) ^ 2)) x := by
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
          (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
        exact (hsub.fun_inv h1x).fun_neg
      have hd2 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
      have htot := hd1.fun_sub hd2
      rw [htot.deriv]
      field_simp [hx0, h1x]
      ring
    rw [hderiv2]
    have hx_lt : x < 1 - x := by linarith [hx.2]
    have hinv_lt : (1 - x)⁻¹ < x⁻¹ := inv_strictAnti₀ hx.1 hx_lt
    have hsq_lt : (1 - x)⁻¹ ^ 2 < x⁻¹ ^ 2 := by
      nlinarith [inv_pos.mpr (by linarith [hx.2] : 0 < 1 - x)]
    linarith

/-! ### 4. Remark 3.4: Alzer, Bennett, Power-Sum, Stirling, Limit, and Minc--Sathre Refinements -/

section Remark34

private lemma sum_Icc_zero_rpow_eq_Icc_one {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∑ i ∈ Icc 0 k, (i : ℝ) ^ r = ∑ i ∈ Icc 1 k, (i : ℝ) ^ r := by
  have h0 : (0 : ℕ) ∉ Icc 1 k := by simp
  have hu : Icc 0 k = insert 0 (Icc 1 k) := by ext j; simp; omega
  rw [hu, sum_insert h0, Nat.cast_zero, zero_rpow hr.ne', zero_add]

private lemma sum_Icc_cast_rpow_pos (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∑ i ∈ Icc 1 k, (i : ℝ) ^ r :=
  sum_pos (fun i hi ↦ rpow_pos_of_pos (Nat.cast_pos.mpr (by have := (mem_Icc.mp hi).1; omega)) r)
    ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩

/-- For `r > 1` and `n ≥ 1`, two-sided Alzer--Bennett power-sum ratio bounds:
`(((n + 1) ∑_{i=1}^n i^r) / (n ∑_{i=1}^{n+1} i^r))^(1/r)` lies strictly between
`(n / (n + 1)) * (1 + 1 / (n * (n + 2)))^(1/r)` and `(n + 1) / (n + 2)`. -/
theorem alzer_bennett_refinement_gt_one {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (1 / r) <
        (((n : ℝ) + 1) * (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) ^ (1 / r) ∧
      (((n : ℝ) + 1) * (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) ^ (1 / r) <
        ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hS_n : 0 < ∑ i ∈ Icc 1 n, (i : ℝ) ^ r := sum_Icc_cast_rpow_pos r hn
  have hS_n1 : 0 < ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r := sum_Icc_cast_rpow_pos r (by omega)
  constructor
  · have hR := powerSum_lt_ratio_of_gt_one le_rfl zero_lt_one hr hn
    simp only [mul_zero, zero_add, mul_one] at hR
    rw [sum_Icc_zero_rpow_eq_Icc_one hr0 n, sum_Icc_zero_rpow_eq_Icc_one hr0 (n + 1)] at hR
    have hfactor : (((n : ℝ) + 1) * ∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r) =
        (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) *
          ((((n : ℝ) + 2) * ∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
            (((n : ℝ) + 1) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) := by
      field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hS_n1.ne']; ring
    rw [hfactor, mul_rpow (by positivity) (div_nonneg (mul_nonneg hn2_pos.le hS_n.le)
      (mul_pos hn1_pos hS_n1).le), mul_comm ((1 + _) ^ (1 / r))]
    exact mul_lt_mul_of_pos_right hR (rpow_pos_of_pos (by positivity) (1 / r))
  · have hL := powerSum_ratio_lt_of_gt_one le_rfl zero_lt_one hr (n := n + 1) (by omega)
    simp only [mul_zero, zero_add, mul_one, Nat.add_sub_cancel] at hL
    push_cast at hL
    convert hL using 2 <;> ring

/-- For `0 < r < 1` and `n ≥ 1`, reversed Alzer--Bennett power-sum ratio bounds:
`(((n + 1) ∑_{i=1}^n i^r) / (n ∑_{i=1}^{n+1} i^r))^(1/r)` lies strictly between
`(n + 1) / (n + 2)` and `(n / (n + 1)) * (1 + 1 / (n * (n + 2)))^(1/r)`. -/
theorem alzer_bennett_refinement_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) / ((n : ℝ) + 2) <
        (((n : ℝ) + 1) * (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) ^ (1 / r) ∧
      (((n : ℝ) + 1) * (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) ^ (1 / r) <
        ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) ^ (1 / r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hS_n : 0 < ∑ i ∈ Icc 1 n, (i : ℝ) ^ r := sum_Icc_cast_rpow_pos r hn
  have hS_n1 : 0 < ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r := sum_Icc_cast_rpow_pos r (by omega)
  constructor
  · have hL := powerSum_ratio_gt_of_lt_one zero_lt_one (Or.inl ⟨le_rfl, hr0, hr1⟩)
      (n := n + 1) (by omega)
    simp only [mul_zero, zero_add, mul_one, Nat.add_sub_cancel] at hL
    push_cast at hL
    convert hL using 2 <;> ring
  · have hR := powerSum_gt_ratio_of_lt_one zero_lt_one (Or.inl ⟨le_rfl, hr0, hr1⟩) hn
    simp only [mul_zero, zero_add, mul_one] at hR
    rw [sum_Icc_zero_rpow_eq_Icc_one hr0 n, sum_Icc_zero_rpow_eq_Icc_one hr0 (n + 1)] at hR
    have hfactor : (((n : ℝ) + 1) * ∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r) =
        (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) *
          ((((n : ℝ) + 2) * ∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
            (((n : ℝ) + 1) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) := by
      field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hS_n1.ne']; ring
    rw [hfactor, mul_rpow (by positivity) (div_nonneg (mul_nonneg hn2_pos.le hS_n.le)
      (mul_pos hn1_pos hS_n1).le), mul_comm ((1 + _) ^ (1 / r))]
    exact mul_lt_mul_of_pos_right hR (rpow_pos_of_pos (by positivity) (1 / r))

/-- Stirling-type factorial lower bound: `(n!)^{1/n} ≥ (n + 1) / e` for all `n ≥ 1`. -/
theorem factorial_root_ge_div_exp {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) / exp 1 ≤ ((Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) := by
  have hbound : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      identricMean a 1 ≤
        (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / (n : ℝ)) /
          ((n : ℝ) + 1) := fun a ha ↦ by
    have h := identricMean_lt_prod_root ha.1 ha.2 (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel, mul_one] at h
    push_cast at h
    have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    rw [hsub] at h
    exact h.le
  have hlimL : Tendsto (fun a : ℝ ↦ identricMean a 1) (𝓝[>] 0) (𝓝 (1 / exp 1)) :=
    tendsto_identricMean_zero_right zero_lt_one
  have hprod_fact := prod_Icc_cast_eq_factorial n
  have hlimR : Tendsto
      (fun a : ℝ ↦ (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / (n : ℝ)) /
        ((n : ℝ) + 1))
      (𝓝[>] 0) (𝓝 (((Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) / ((n : ℝ) + 1))) := by
    have hcont : Continuous (fun a : ℝ ↦
        (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / (n : ℝ)) /
          ((n : ℝ) + 1)) := by
      refine (Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)).div_const _
      exact continuous_finset_prod_real fun _ _ ↦
        (continuous_const.mul continuous_id).add continuous_const
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hprod_fact] using h0
  have hle : 1 / exp 1 ≤ ((Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) / ((n : ℝ) + 1) :=
    le_of_tendsto_of_tendsto hlimL hlimR
      (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hn1_pos.le
  rw [div_mul_cancel₀ _ hn1_pos.ne'] at hmul
  linarith [show 1 / exp 1 * ((n : ℝ) + 1) = ((n : ℝ) + 1) / exp 1 by ring]

/-- Bennett's power-sum ratio inequality for negative exponents: for `r < 0` and `n ≥ 1`,
`(n + 1) / (n + 2) ≤ (((n + 1) ∑_{i=1}^n i^r) / (n ∑_{i=1}^{n+1} i^r))^(1/r)`. -/
theorem bennett_neg_rpow {r : ℝ} (hr : r < 0) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤
      (((n : ℝ) + 1) * (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
        ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) ^ (1 / r) := by
  have hbound : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤
        ((((n : ℝ) + 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r)) ^
          (1 / r) := fun a ha ↦ by
    have h := powerSum_ratio_gt_of_lt_one ha.2 (Or.inr ⟨ha.1, hr⟩) (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel, mul_one] at h
    push_cast at h
    have h1 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [h1, h2] at h
    exact h.le
  have hS_n : 0 < ∑ i ∈ Icc 1 n, (i : ℝ) ^ r := sum_Icc_cast_rpow_pos r hn
  have hS_n1 : 0 < ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r := sum_Icc_cast_rpow_pos r (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlim : Tendsto
      (fun a : ℝ ↦
        ((((n : ℝ) + 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r)) ^
          (1 / r))
      (𝓝[>] 0)
      (𝓝 ((((n : ℝ) + 1) * (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
        ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r)) ^ (1 / r))) := by
    have hcont1 : ContinuousAt
        (fun a : ℝ ↦ ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r) 0 := by
      refine continuousAt_finset_sum_real fun i hi ↦ ?_
      have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hi).1; omega)
      refine ContinuousAt.rpow_const ?_ (Or.inl (by simpa using hi0.ne'))
      exact (continuousAt_const.mul continuousAt_id).add continuousAt_const
    have hcont2 : ContinuousAt
        (fun a : ℝ ↦ ∑ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r) 0 := by
      refine continuousAt_finset_sum_real fun i hi ↦ ?_
      have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hi).1; omega)
      refine ContinuousAt.rpow_const ?_ (Or.inl (by simpa using hi0.ne'))
      exact (continuousAt_const.mul continuousAt_id).add continuousAt_const
    have hdiv_cont : ContinuousAt
        (fun a : ℝ ↦ (((n : ℝ) + 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r) /
          ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r)) 0 := by
      refine (continuousAt_const.mul hcont1).div (continuousAt_const.mul hcont2) ?_
      simpa using (mul_pos hn_pos hS_n1).ne'
    have hq_pos : 0 < (((n : ℝ) + 1) * ∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
        ((n : ℝ) * ∑ i ∈ Icc 1 (n + 1), (i : ℝ) ^ r) :=
      div_pos (mul_pos (by positivity) hS_n) (mul_pos hn_pos hS_n1)
    have hpow_cont := hdiv_cont.rpow_const (p := 1 / r) (Or.inl (by simpa using hq_pos.ne'))
    have h := hpow_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)

/-- For `r > 1` and `n ≥ 1`,
`(n + 1) * n^r / (r + 1) < ∑_{i=1}^n i^r < n * (n + 1)^r / (r + 1)`. -/
theorem sum_rpow_bounds_gt_one {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) + 1) * (n : ℝ) ^ r) / (r + 1) < ∑ i ∈ Icc 1 n, (i : ℝ) ^ r ∧
      ∑ i ∈ Icc 1 n, (i : ℝ) ^ r < ((n : ℝ) * ((n : ℝ) + 1) ^ r) / (r + 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r + 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpLog_eq : pLogMean r 0 1 = (1 / (r + 1)) ^ (1 / r) := by
    rw [pLogMean_of_gt_neg_one_ne hr0.ne' (by linarith) le_rfl zero_le_one zero_ne_one]
    simp [zero_rpow hr1.ne']
  have h1r_nonneg : 0 ≤ 1 / (r + 1) := by positivity
  constructor
  · have hR := pLogMean_lt_powerSum_of_gt_one le_rfl zero_lt_one hr hn
    simp only [mul_zero, zero_add, mul_one] at hR
    rw [sum_Icc_zero_rpow_eq_Icc_one hr0 n, hpLog_eq] at hR
    have hq_nonneg : 0 ≤ (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) / ((n : ℝ) ^ r * ((n : ℝ) + 1)) :=
      div_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) r) (by positivity)
    have hpow := rpow_lt_rpow (rpow_nonneg h1r_nonneg _) hR hr0
    rw [← rpow_mul h1r_nonneg, ← rpow_mul hq_nonneg, one_div_mul_cancel hr0.ne',
      rpow_one, rpow_one] at hpow
    rw [div_lt_div_iff₀ hr1 (mul_pos (rpow_pos_of_pos hn_pos r) hn1_pos), one_mul] at hpow
    rw [div_lt_iff₀ hr1]; linarith
  · have hL := powerSum_lt_pLogMean_of_gt_one le_rfl zero_lt_one hr (n := n + 1) (by omega)
    simp only [mul_zero, zero_add, mul_one, Nat.add_sub_cancel] at hL
    rw [hpLog_eq] at hL
    have hq_nonneg : 0 ≤ (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
        (((n + 1 : ℕ) : ℝ) ^ r * (((n + 1 : ℕ) : ℝ) - 1)) :=
      div_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) r)
        (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) r) (by push_cast; linarith))
    have hpow := rpow_lt_rpow (rpow_nonneg hq_nonneg _) hL hr0
    rw [← rpow_mul hq_nonneg, ← rpow_mul h1r_nonneg, one_div_mul_cancel hr0.ne',
      rpow_one, rpow_one] at hpow
    push_cast at hpow
    have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    rw [hsub, div_lt_div_iff₀ (mul_pos (rpow_pos_of_pos hn1_pos r) hn_pos) hr1, one_mul] at hpow
    rw [lt_div_iff₀ hr1]; linarith

/-- For `0 < r < 1` and `n ≥ 1`,
`n * (n + 1)^r / (r + 1) < ∑_{i=1}^n i^r < (n + 1) * n^r / (r + 1)`. -/
theorem sum_rpow_bounds_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * ((n : ℝ) + 1) ^ r) / (r + 1) < ∑ i ∈ Icc 1 n, (i : ℝ) ^ r ∧
      ∑ i ∈ Icc 1 n, (i : ℝ) ^ r < (((n : ℝ) + 1) * (n : ℝ) ^ r) / (r + 1) := by
  have hrp1 : 0 < r + 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpLog_eq : pLogMean r 0 1 = (1 / (r + 1)) ^ (1 / r) := by
    rw [pLogMean_of_gt_neg_one_ne hr0.ne' (by linarith) le_rfl zero_le_one zero_ne_one]
    simp [zero_rpow hrp1.ne']
  have h1r_nonneg : 0 ≤ 1 / (r + 1) := by positivity
  constructor
  · have hL := pLogMean_lt_powerSum_of_lt_one zero_lt_one (Or.inl ⟨le_rfl, hr0, hr1⟩)
      (n := n + 1) (by omega)
    simp only [mul_zero, zero_add, mul_one, Nat.add_sub_cancel] at hL
    rw [hpLog_eq] at hL
    have hq_nonneg : 0 ≤ (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) /
        (((n + 1 : ℕ) : ℝ) ^ r * (((n + 1 : ℕ) : ℝ) - 1)) :=
      div_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) r)
        (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) r) (by push_cast; linarith))
    have hpow := rpow_lt_rpow (rpow_nonneg h1r_nonneg _) hL hr0
    rw [← rpow_mul h1r_nonneg, ← rpow_mul hq_nonneg, one_div_mul_cancel hr0.ne',
      rpow_one, rpow_one] at hpow
    push_cast at hpow
    have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    rw [hsub, div_lt_div_iff₀ hrp1 (mul_pos (rpow_pos_of_pos hn1_pos r) hn_pos), one_mul] at hpow
    rw [div_lt_iff₀ hrp1]; linarith
  · have hR := powerSum_lt_pLogMean_of_lt_one zero_lt_one (Or.inl ⟨le_rfl, hr0, hr1⟩) hn
    simp only [mul_zero, zero_add, mul_one] at hR
    rw [sum_Icc_zero_rpow_eq_Icc_one hr0 n, hpLog_eq] at hR
    have hq_nonneg : 0 ≤ (∑ i ∈ Icc 1 n, (i : ℝ) ^ r) / ((n : ℝ) ^ r * ((n : ℝ) + 1)) :=
      div_nonneg (sum_nonneg fun _ _ ↦ rpow_nonneg (Nat.cast_nonneg _) r) (by positivity)
    have hpow := rpow_lt_rpow (rpow_nonneg hq_nonneg _) hR hr0
    rw [← rpow_mul hq_nonneg, ← rpow_mul h1r_nonneg, one_div_mul_cancel hr0.ne',
      rpow_one, rpow_one] at hpow
    rw [div_lt_div_iff₀ (mul_pos (rpow_pos_of_pos hn_pos r) hn1_pos) hrp1, one_mul] at hpow
    rw [lt_div_iff₀ hrp1]; linarith

/-- For `-1 < r < 0` and `n ≥ 1`,
`∑_{i=1}^n i^r ≤ n * (n + 1)^r / (r + 1)`. -/
theorem sum_rpow_le_of_neg {r : ℝ} (hr1 : -1 < r) (hr0 : r < 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Icc 1 n, (i : ℝ) ^ r ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ r) / (r + 1) := by
  have hrp1 : 0 < r + 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hbound : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r ≤
        ((n : ℝ) * ((n : ℝ) + 1) ^ r) * ((1 - a ^ (r + 1)) / ((r + 1) * (1 - a))) := fun a ha ↦ by
    have h := pLogMean_lt_powerSum_of_lt_one ha.2 (Or.inr ⟨ha.1, hr0⟩) (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel, mul_one] at h
    push_cast at h
    have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
    rw [hsub] at h
    have hpLog_pos : 0 < pLogMean r a 1 := by
      rw [pLogMean_of_pos_ne hr0.ne (ne_of_gt hr1) ha.1 zero_lt_one ha.2.ne]
      have hq : 0 < (1 ^ (r + 1) - a ^ (r + 1)) / ((r + 1) * (1 - a)) :=
        div_pos (sub_pos.mpr (by simpa using rpow_lt_rpow ha.1.le ha.2 hrp1))
          (mul_pos hrp1 (sub_pos.mpr ha.2))
      exact rpow_pos_of_pos hq _
    have hpow := rpow_lt_rpow_of_neg hpLog_pos h hr0
    have hnum_pos : 0 < ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r :=
      sum_pos (fun i hi ↦ rpow_pos_of_pos (by
        have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hi).1; omega)
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1 - i)) ha.1.le]) r)
        ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hden_pos : 0 < ((n : ℝ) + 1) ^ r * (n : ℝ) := mul_pos (rpow_pos_of_pos hn1_pos r) hn_pos
    rw [← rpow_mul (div_pos hnum_pos hden_pos).le, one_div_mul_cancel hr0.ne, rpow_one,
      pLogMean_of_pos_ne hr0.ne (ne_of_gt hr1) ha.1 zero_lt_one ha.2.ne,
      ← rpow_mul (div_pos (sub_pos.mpr (by simpa using rpow_lt_rpow ha.1.le ha.2 hrp1))
        (mul_pos hrp1 (sub_pos.mpr ha.2))).le,
      one_div_mul_cancel hr0.ne, rpow_one, one_rpow] at hpow
    have hmul := (div_lt_iff₀ hden_pos).mp hpow
    linarith
  have hlimL : Tendsto (fun a : ℝ ↦ ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r)
      (𝓝[>] 0) (𝓝 (∑ i ∈ Icc 1 n, (i : ℝ) ^ r)) := by
    have hcont : ContinuousAt
        (fun a : ℝ ↦ ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ)) ^ r) 0 := by
      refine continuousAt_finset_sum_real fun i hi ↦ ?_
      have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hi).1; omega)
      refine ContinuousAt.rpow_const ?_ (Or.inl (by simpa using hi0.ne'))
      exact (continuousAt_const.mul continuousAt_id).add continuousAt_const
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlimR : Tendsto
      (fun a : ℝ ↦ ((n : ℝ) * ((n : ℝ) + 1) ^ r) * ((1 - a ^ (r + 1)) / ((r + 1) * (1 - a))))
      (𝓝[>] 0) (𝓝 (((n : ℝ) * ((n : ℝ) + 1) ^ r) / (r + 1))) := by
    have hpow0 : Tendsto (fun a : ℝ ↦ a ^ (r + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun a : ℝ ↦ a ^ (r + 1)) 0 :=
        continuousAt_id.rpow_const (Or.inr hrp1.le)
      simpa [zero_rpow hrp1.ne'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hnum : Tendsto (fun a : ℝ ↦ 1 - a ^ (r + 1)) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow0
    have hden : Tendsto (fun a : ℝ ↦ (r + 1) * (1 - a)) (𝓝[>] 0) (𝓝 ((r + 1) * (1 - 0))) :=
      tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    have hdiv := hnum.div hden (by simpa using hrp1.ne')
    have hmul := hdiv.const_mul ((n : ℝ) * ((n : ℝ) + 1) ^ r)
    convert hmul using 2
    field_simp [hrp1.ne']
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)

/-- For any nonempty finite index set `s` and positive weights `c i > 0` (`i ∈ s`), the discrete
`r`-power mean `((∑_{i ∈ s} (c i)^r) / |s|)^(1/r)` converges to the geometric mean
`(∏_{i ∈ s} c i)^(1/|s|)` as `r → 0`. -/
theorem tendsto_powerSum_zero_recovers_prod_root {s : Finset ℕ} (hs : s.Nonempty)
    {c : ℕ → ℝ} (hc : ∀ i ∈ s, 0 < c i) :
    Tendsto (fun r : ℝ ↦ ((∑ i ∈ s, (c i) ^ r) / (s.card : ℝ)) ^ (1 / r))
      (𝓝[≠] 0) (𝓝 ((∏ i ∈ s, c i) ^ (1 / (s.card : ℝ)))) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let q : ℝ → ℝ := fun r ↦ (∑ i ∈ s, (c i) ^ r) / (s.card : ℝ)
  have hq0 : q 0 = 1 := by
    simp only [q, rpow_zero, sum_const, nsmul_eq_mul, mul_one, div_self hcard.ne']
  have hq_deriv : HasDerivAt q ((∑ i ∈ s, log (c i)) / (s.card : ℝ)) 0 := by
    have hsum : HasDerivAt (fun r : ℝ ↦ ∑ i ∈ s, (c i) ^ r) (∑ i ∈ s, log (c i)) 0 :=
      HasDerivAt.fun_sum fun i hi ↦ by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_rpow (hc i hi)
    exact hsum.div_const (s.card : ℝ)
  have hlogq : HasDerivAt (fun r ↦ log (q r)) ((∑ i ∈ s, log (c i)) / (s.card : ℝ)) 0 := by
    simpa [hq0] using hq_deriv.log (by rw [hq0]; exact one_ne_zero)
  have hslope : Tendsto (fun r ↦ log (q r) / r) (𝓝[≠] 0)
      (𝓝 ((∑ i ∈ s, log (c i)) / (s.card : ℝ))) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hlogq
    refine h.congr fun r ↦ ?_
    simp [slope_def_field, hq0, log_one]
  have hexp : Tendsto (fun r ↦ exp (log (q r) / r)) (𝓝[≠] 0)
      (𝓝 ((∏ i ∈ s, c i) ^ (1 / (s.card : ℝ)))) := by
    have hval : exp ((∑ i ∈ s, log (c i)) / (s.card : ℝ)) =
        (∏ i ∈ s, c i) ^ (1 / (s.card : ℝ)) := by
      rw [rpow_def_of_pos (prod_pos hc), log_prod (fun i hi ↦ (hc i hi).ne'), div_eq_mul_inv,
        one_div]
    rw [← hval]
    exact (continuous_exp.tendsto _).comp hslope
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  have hq_pos : 0 < q r :=
    div_pos (sum_pos (fun i hi ↦ rpow_pos_of_pos (hc i hi) r) hs) hcard
  rw [rpow_def_of_pos hq_pos, one_div, div_eq_mul_inv]

/-- Alzer's refinement of the Minc--Sathre factorial-root ratio inequality: for `n ≥ 1`,
`(n + 1) / (n + 2) ≤ (n!)^{1/n} / ((n + 1)!)^{1/(n + 1)}`. -/
theorem minc_sathre_alzer_refinement {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤
      ((Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) /
        ((Nat.factorial (n + 1) : ℝ)) ^ (1 / ((n : ℝ) + 1)) := by
  have hbound : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤
        (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / (n : ℝ)) /
          (∏ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / ((n : ℝ) + 1)) :=
    fun a ha ↦ by
      have h := lt_prod_root_ratio ha.1 ha.2 (n := n + 1) (by omega)
      simp only [Nat.add_sub_cancel, mul_one] at h
      push_cast at h
      have h1 : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
      have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [h1, h2] at h
      exact h.le
  have hprod_fact := prod_Icc_cast_eq_factorial
  have hlim : Tendsto
      (fun a : ℝ ↦
        (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / (n : ℝ)) /
          (∏ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / ((n : ℝ) + 1)))
      (𝓝[>] 0)
      (𝓝 (((Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) /
        ((Nat.factorial (n + 1) : ℝ)) ^ (1 / ((n : ℝ) + 1)))) := by
    have hcont1 : Continuous
        (fun a : ℝ ↦ (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / (n : ℝ))) :=
      (continuous_finset_prod_real fun _ _ ↦
        (continuous_const.mul continuous_id).add continuous_const).rpow_const
        fun _ ↦ Or.inr (by positivity)
    have hcont2 : Continuous
        (fun a : ℝ ↦
          (∏ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / ((n : ℝ) + 1))) :=
      (continuous_finset_prod_real fun _ _ ↦
        (continuous_const.mul continuous_id).add continuous_const).rpow_const
        fun _ ↦ Or.inr (by positivity)
    have hne : (∏ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * (0 : ℝ) + (i : ℝ))) ^
        (1 / ((n : ℝ) + 1)) ≠ 0 := by
      simp only [mul_zero, zero_add, hprod_fact]
      exact (rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))) _).ne'
    have hc : ContinuousAt
        (fun a : ℝ ↦
          (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ))) ^ (1 / (n : ℝ)) /
            (∏ i ∈ Icc 1 (n + 1), (((n + 2 - i : ℕ) : ℝ) * a + (i : ℝ))) ^
              (1 / ((n : ℝ) + 1))) 0 :=
      hcont1.continuousAt.div hcont2.continuousAt hne
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [hprod_fact] using h
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)

end Remark34

/-! ### 5. Theorem 3.5: Ky Fan--Type Identric Mean Inequalities and Central Binomial Limit -/

section Theorem35

private lemma one_sub_div_unifNode {a b : ℝ} {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    (1 - unifNode a b k i) / unifNode a b k i =
      ((k : ℝ) - ((k - i : ℕ) : ℝ) * a - (i : ℝ) * b) /
        (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [unifNode_eq_weighted a b (by omega) hi]
  field_simp [hk0]; ring

private lemma kyFan_integral_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2) :
    exp ((b - a)⁻¹ * ∫ t in a..b, log ((1 - t) / t)) =
      identricMean (1 - a) (1 - b) / identricMean a b := by
  have h1b : 0 < 1 - b := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hlt1 : 1 - b < 1 - a := by linarith
  have hcont1 : ContinuousOn (fun t : ℝ ↦ log (1 - t)) (Set.uIcc a b) := by
    refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx; linarith [hx.2]
  have hcont2 : ContinuousOn log (Set.uIcc a b) := by
    refine continuousOn_log.mono fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx; exact (ha.trans_le hx.1).ne'
  have hcongr : ∫ t in a..b, log ((1 - t) / t) =
      (∫ t in a..b, log (1 - t)) - ∫ t in a..b, log t := by
    rw [← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    exact log_div (by linarith [ht.2]) (ha.trans_le ht.1).ne'
  have hsub_int : ∫ t in a..b, log (1 - t) = ∫ u in (1 - b)..(1 - a), log u := by
    exact intervalIntegral.integral_comp_sub_left log 1
  rw [hcongr, hsub_int, mul_sub, exp_sub, ← identricMean_eq_exp_integral_log ha hab,
    identricMean_comm (1 - a) (1 - b), identricMean_eq_exp_integral_log h1b hlt1]
  have hba : (1 - a) - (1 - b) = b - a := by ring
  rw [hba]

private lemma strictConvexOn_log_one_sub_div_Icc {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1 / 2) :
    StrictConvexOn ℝ (Set.Icc a b) (fun t : ℝ ↦ log ((1 - t) / t)) :=
  strictConvexOn_log_one_sub_div_Ioc.subset
    (fun _ hx ↦ ⟨lt_of_lt_of_le ha hx.1, hx.2.trans hb⟩) (convex_Icc a b)

private lemma one_sub_div_pos_on_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2) :
    ∀ x ∈ Set.Icc a b, 0 < (1 - x) / x := fun _ hx ↦
  div_pos (by linarith [hx.2, hab, hb]) (lt_of_lt_of_le ha hx.1)

/-- For `0 < a < b ≤ 1/2` and `m ≥ 2`, the ratio of the `(m - 1)`-th and `m`-th geometric averages
of `(1 - t) / t` at interior uniform nodes is `< 1`. -/
theorem kyFan_prod_ratio_lt_one {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2)
    {m : ℕ} (hm : 2 ≤ m) :
    (∏ i ∈ Icc 1 (m - 1),
        (((m : ℝ) - ((m - i : ℕ) : ℝ) * a - (i : ℝ) * b) /
          (((m - i : ℕ) : ℝ) * a + (i : ℝ) * b))) ^ (1 / ((m : ℝ) - 1)) /
      (∏ i ∈ Icc 1 m,
        ((((m : ℝ) + 1) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) * b) /
          (((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b))) ^ (1 / (m : ℝ)) < 1 := by
  have hcor := logConvex_geomAvg_ratio_lt_one hab (one_sub_div_pos_on_Icc ha hab hb)
    (strictConvexOn_log_one_sub_div_Icc ha hb) hm
  convert hcor using 2
  · congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_Icc.mp hi
    exact (one_sub_div_unifNode (by omega) (le_trans hi'.2 (Nat.sub_le m 1))).symm
  · congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_Icc.mp hi
    have h := (one_sub_div_unifNode (a := a) (b := b) (k := m + 1) (i := i) (by omega)
      (by omega)).symm
    push_cast at h
    exact h

/-- For `0 < a < b ≤ 1/2` and `n ≥ 1`, the ratio of the `(n + 1)`-th and `(n + 2)`-th
full-partition geometric averages of `(1 - t) / t` is `> 1`. -/
theorem kyFan_one_lt_prod_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) :
    1 < (∏ i ∈ Icc 0 n,
          (((n : ℝ) - ((n - i : ℕ) : ℝ) * a - (i : ℝ) * b) /
            (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b))) ^ (1 / ((n : ℝ) + 1)) /
        (∏ i ∈ Icc 0 (n + 1),
          ((((n : ℝ) + 1) - ((n + 1 - i : ℕ) : ℝ) * a - (i : ℝ) * b) /
            (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b))) ^ (1 / ((n : ℝ) + 2)) := by
  have hcor := logConvex_one_lt_geomAvg_ratio hab (one_sub_div_pos_on_Icc ha hab hb)
    (strictConvexOn_log_one_sub_div_Icc ha hb) hn
  convert hcor using 2
  · congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    exact (one_sub_div_unifNode hn (mem_Icc.mp hi).2).symm
  · congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    have h := (one_sub_div_unifNode (a := a) (b := b) (k := n + 1) (i := i) (by omega)
      (mem_Icc.mp hi).2).symm
    push_cast at h
    exact h

/-- For `0 < a < b ≤ 1/2`, `m ≥ 2`, and `n ≥ 1`, the identric-mean ratio
`I(1 - a, 1 - b) / I(a, b)` lies strictly between the interior and full-partition Ky Fan geometric
averages. -/
theorem kyFan_identricMean_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∏ i ∈ Icc 1 (m - 1),
        (((m : ℝ) - ((m - i : ℕ) : ℝ) * a - (i : ℝ) * b) /
          (((m - i : ℕ) : ℝ) * a + (i : ℝ) * b))) ^ (1 / ((m : ℝ) - 1)) <
        identricMean (1 - a) (1 - b) / identricMean a b ∧
      identricMean (1 - a) (1 - b) / identricMean a b <
        (∏ i ∈ Icc 0 n,
          (((n : ℝ) - ((n - i : ℕ) : ℝ) * a - (i : ℝ) * b) /
            (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b))) ^ (1 / ((n : ℝ) + 1)) := by
  have hcor := logConvex_geomAvg_lt_exp_integral hab (one_sub_div_pos_on_Icc ha hab hb)
    (strictConvexOn_log_one_sub_div_Icc ha hb) hm hn
  rw [kyFan_integral_eq ha hab hb] at hcor
  constructor
  · convert hcor.1 using 2
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_Icc.mp hi
    exact (one_sub_div_unifNode (by omega) (le_trans hi'.2 (Nat.sub_le m 1))).symm
  · convert hcor.2 using 2
    refine prod_congr rfl fun i hi ↦ ?_
    exact (one_sub_div_unifNode hn (mem_Icc.mp hi).2).symm

/-- Product formula relating `∏_{i=1}^{k} (2(k+1) - i) / i` to `Nat.choose (2*k + 1) k`. -/
private lemma prod_centralBinom_eq (k : ℕ) :
    (∏ i ∈ Icc 1 k, (((k : ℝ) + 1 - (i : ℝ) / 2) / ((i : ℝ) / 2))) =
      ((Nat.choose (2 * k + 1) k : ℕ) : ℝ) := by
  have hrew : ∀ i ∈ Icc 1 k,
      (((k : ℝ) + 1 - (i : ℝ) / 2) / ((i : ℝ) / 2)) =
        (((2 * k + 2 - i : ℕ) : ℝ) / (i : ℝ)) := fun i hi ↦ by
    have hi' := mem_Icc.mp hi
    rw [Nat.cast_sub (by omega : i ≤ 2 * k + 2)]
    push_cast
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hi0]
  rw [prod_congr rfl hrew, prod_div_distrib]
  have hden := prod_Icc_cast_eq_factorial k
  have hnum : (∏ i ∈ Icc 1 k, ((2 * k + 2 - i : ℕ) : ℝ)) * (Nat.factorial (k + 1) : ℝ) =
      (Nat.factorial (2 * k + 1) : ℝ) := by
    have hnat : (∏ i ∈ Icc 1 k, (2 * k + 2 - i)) * Nat.factorial (k + 1) =
        Nat.factorial (2 * k + 1) := by
      have hshift : ∏ i ∈ Icc 1 k, (2 * k + 2 - i) = ∏ j ∈ Icc (k + 2) (2 * k + 1), j := by
        refine prod_nbij (fun i ↦ 2 * k + 2 - i) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' := mem_Icc.mp hi
          exact mem_Icc.mpr ⟨by omega, by omega⟩
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := mem_Icc.mp hi₁
          have h2 := mem_Icc.mp hi₂
          dsimp at h; omega
        · intro j hj
          have hj' : j ∈ Icc (k + 2) (2 * k + 1) := hj
          have hj_bounds := mem_Icc.mp hj'
          exact ⟨2 * k + 2 - j, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
        · intro i _; rfl
      rw [hshift, mul_comm]
      have hprod_id : ∀ m : ℕ, ∏ j ∈ Icc 1 m, j = Nat.factorial m := fun m ↦ by
        induction m with
        | zero => simp
        | succ r ih =>
          have ht : r + 1 ∉ Icc 1 r := by simp
          have hu : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by ext t; simp; omega
          rw [hu, prod_insert ht, ih, Nat.factorial_succ]
      rw [← hprod_id (k + 1), ← hprod_id (2 * k + 1)]
      have hdisj : Disjoint (Icc 1 (k + 1)) (Icc (k + 2) (2 * k + 1)) := by
        rw [disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      have hunion : Icc 1 (k + 1) ∪ Icc (k + 2) (2 * k + 1) = Icc 1 (2 * k + 1) := by
        ext j; simp; omega
      rw [← prod_union hdisj, hunion]
    exact_mod_cast hnat
  have hchoose :
      (Nat.choose (2 * k + 1) k : ℝ) * ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) =
        (Nat.factorial (2 * k + 1) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub, mul_assoc] at h
    exact_mod_cast h
  have hf1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : (Nat.factorial (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  rw [hden, div_eq_iff hf1]
  exact mul_right_cancel₀ hf2 (by linarith)

/-- Auxiliary geometric-average function `u(m, a)` at `b = 1/2`. -/
private noncomputable def kyFanAux (m : ℕ) (a : ℝ) : ℝ :=
  (∏ i ∈ Icc 1 (m - 1),
    (((m : ℝ) - ((m - i : ℕ) : ℝ) * a - (i : ℝ) / 2) /
      (((m - i : ℕ) : ℝ) * a + (i : ℝ) / 2))) ^ (1 / ((m : ℝ) - 1))

private lemma kyFanAux_term_pos {m i : ℕ} {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hi : i ∈ Icc 1 m) :
    0 < (((m + 1 : ℕ) : ℝ) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) / 2) /
      (((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2) := by
  have hi' := mem_Icc.mp hi
  have hden : 0 < ((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2 := by
    have : (0 : ℝ) < (i : ℝ) / 2 := by
      have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1 - i)) ha.1.le]
  have hnum : 0 < ((m + 1 : ℕ) : ℝ) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) / 2 := by
    have hc : ((m + 1 - i : ℕ) : ℝ) = (m : ℝ) + 1 - (i : ℝ) := by
      rw [Nat.cast_sub (by omega : i ≤ m + 1)]; push_cast; ring
    rw [hc]; push_cast
    have : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hi'.2
    nlinarith [ha.1, ha.2]
  exact div_pos hnum hden

private lemma tendsto_kyFanAux_zero {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun a ↦ kyFanAux m a) (𝓝[>] 0)
      (𝓝 (((Nat.choose (2 * m - 1) (m - 1) : ℕ) : ℝ) ^ (1 / ((m : ℝ) - 1)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
  have hsub2 : 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 := by omega
  have hcont : ContinuousAt (kyFanAux (k + 1 + 1)) 0 := by
    refine ContinuousAt.rpow_const ?_ (Or.inr (one_div_nonneg.mpr (by push_cast; linarith)))
    refine continuousAt_finset_prod_real fun i hi ↦ ?_
    have hi' := mem_Icc.mp hi
    have hi0 : (0 : ℝ) < (i : ℝ) / 2 := by
      have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    refine ContinuousAt.div ?_ ?_ (by simpa using hi0.ne')
    · exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub continuousAt_const
    · exact (continuousAt_const.mul continuousAt_id).add continuousAt_const
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hval : kyFanAux (k + 1 + 1) 0 =
      ((Nat.choose (2 * (k + 1 + 1) - 1) (k + 1 + 1 - 1) : ℕ) : ℝ) ^
        (1 / (((k + 1 + 1 : ℕ) : ℝ) - 1)) := by
    simp only [kyFanAux, hsub1, hsub2, mul_zero, sub_zero, zero_add]
    congr 1
    have hp := prod_centralBinom_eq (k + 1)
    convert hp using 2 with i _
    push_cast; ring
  rwa [hval] at hlim

/-- Monotonicity of central-binomial roots: for all `m ≥ 2`,
`((2m - 1).choose (m - 1))^{1/(m - 1)} ≤ ((2m + 1).choose m)^{1/m}`. -/
theorem centralBinom_root_mono {m : ℕ} (hm : 2 ≤ m) :
    ((Nat.choose (2 * m - 1) (m - 1) : ℕ) : ℝ) ^ (1 / ((m : ℝ) - 1)) ≤
      ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
  have hbound : ∀ a ∈ Set.Ioo (0 : ℝ) (1 / 2), kyFanAux m a ≤ kyFanAux (m + 1) a := fun a ha ↦ by
    have h := kyFan_prod_ratio_lt_one ha.1 ha.2 le_rfl hm
    have hpos : 0 < kyFanAux (m + 1) a :=
      rpow_pos_of_pos (prod_pos fun i hi ↦ kyFanAux_term_pos ha
        (by simpa [Nat.add_sub_cancel] using hi)) _
    have heq : kyFanAux m a / kyFanAux (m + 1) a < 1 := by
      convert h using 2
      · simp only [kyFanAux]
        congr 1; refine prod_congr rfl fun i _ ↦ by ring
      · simp only [kyFanAux, Nat.add_sub_cancel]
        congr 1
        · refine prod_congr rfl fun i _ ↦ by push_cast; ring
        · push_cast; ring
    exact ((div_lt_one hpos).mp heq).le
  have hlim1 := tendsto_kyFanAux_zero hm
  have hlim2 := tendsto_kyFanAux_zero (m := m + 1) (by omega)
  have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  have hsub3 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [hsub1, hsub2, hsub3] at hlim2
  exact le_of_tendsto_of_tendsto hlim1 hlim2
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hbound)

private lemma centralBinom_root_le_four {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ^ (1 / (m : ℝ)) ≤ 4 := by
  have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
    have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
      rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega)]
      congr 1; omega
    have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
        ∑ k ∈ range (2 * m + 2), Nat.choose (2 * m + 1) k := by
      have hsub : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
        intro k hk; simp at hk ⊢; omega
      have hpair := sum_le_sum_of_subset (f := fun k ↦ Nat.choose (2 * m + 1) k) hsub
      rw [sum_pair (by omega : m ≠ m + 1)] at hpair
      exact hpair
    rw [hsym, Nat.sum_range_choose] at hsum
    have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ', pow_mul]; norm_num
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hchoose_le
  calc ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ^ (1 / (m : ℝ))
      ≤ ((4 : ℝ) ^ m) ^ (1 / (m : ℝ)) :=
        rpow_le_rpow (Nat.cast_nonneg _) hle (one_div_nonneg.mpr hm_pos.le)
    _ = 4 := by
        rw [← rpow_natCast (4 : ℝ) m, ← rpow_mul (by norm_num),
          mul_one_div_cancel hm_pos.ne', rpow_one]

private lemma kyFanAux_le_centralBinom_root {m : ℕ} (hm : 1 ≤ m) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    kyFanAux (m + 1) a ≤ ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
  have hexp_nonneg : 0 ≤ 1 / (((m + 1 : ℕ) : ℝ) - 1) :=
    one_div_nonneg.mpr (by push_cast; linarith)
  have hanti : ∀ t ∈ Set.Ioo (0 : ℝ) a, kyFanAux (m + 1) a ≤ kyFanAux (m + 1) t := fun t ht ↦ by
    have ht_half : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans ha.2⟩
    simp only [kyFanAux, Nat.add_sub_cancel]
    refine rpow_le_rpow (prod_nonneg fun i hi ↦ (kyFanAux_term_pos ha hi).le) ?_ hexp_nonneg
    rw [← exp_log (prod_pos fun i hi ↦ kyFanAux_term_pos ha hi),
      ← exp_log (prod_pos fun i hi ↦ kyFanAux_term_pos ht_half hi), exp_le_exp,
      log_prod (fun i hi ↦ (kyFanAux_term_pos ha hi).ne'),
      log_prod (fun i hi ↦ (kyFanAux_term_pos ht_half hi).ne')]
    refine sum_le_sum fun i hi ↦ log_le_log (kyFanAux_term_pos ha hi) ?_
    have hi' := mem_Icc.mp hi
    have hda : 0 < ((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2 := by
      have : (0 : ℝ) < (i : ℝ) / 2 := by
        have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega); linarith
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1 - i)) ha.1.le]
    have hdt : 0 < ((m + 1 - i : ℕ) : ℝ) * t + (i : ℝ) / 2 := by
      have : (0 : ℝ) < (i : ℝ) / 2 := by
        have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega); linarith
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1 - i)) ht.1.le]
    rw [div_le_div_iff₀ hda hdt]
    have hle_d : ((m + 1 - i : ℕ) : ℝ) * t ≤ ((m + 1 - i : ℕ) : ℝ) * a :=
      mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg _)
    nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
  have hlim := tendsto_kyFanAux_zero (m := m + 1) (by omega)
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2 : m + 1 - 1 = m := by omega
  have h3 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [h1, h2, h3] at hlim
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT ha.1) hanti)

/-- Central binomial root limit: `lim_{m → ∞} ((2m + 1).choose m)^{1/m} = 4`. -/
theorem tendsto_centralBinom_root :
    Tendsto (fun m : ℕ ↦ ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ^ (1 / (m : ℝ))) atTop (𝓝 4) := by
  let c : ℕ → ℝ := fun m ↦ ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ^ (1 / (m : ℝ))
  have hu_lim_m : ∀ a ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Tendsto (fun m : ℕ ↦ kyFanAux (m + 1) a) atTop
        (𝓝 (identricMean (1 - a) (1 / 2) / identricMean a (1 / 2))) := by
    intro a ha
    have hconv : ConvexOn ℝ (Set.Icc a (1 / 2)) (fun t : ℝ ↦ log ((1 - t) / t)) :=
      (strictConvexOn_log_one_sub_div_Ioc.subset
        (fun (_ : ℝ) (hx : _ ∈ Set.Icc a (1 / 2)) ↦ ⟨lt_of_lt_of_le ha.1 hx.1, hx.2⟩)
        (convex_Icc a (1 / 2))).convexOn
    have hB_lim := (tendsto_lowerRiemannAvg ha.2 hconv).comp (tendsto_add_atTop_nat 1)
    have hscale := hB_lim.const_mul ((1 / 2 - a)⁻¹)
    have hexp_lim := (continuous_exp.tendsto _).comp hscale
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [kyFan_integral_eq ha.1 ha.2 le_rfl, hhalf] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    simp only [Function.comp_apply, kyFanAux, lowerRiemannAvg_def, Nat.add_sub_cancel]
    have hba : (1 / 2 : ℝ) - a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
    have hprod_pos : ∀ i ∈ Icc 1 m,
        0 < (((m + 1 : ℕ) : ℝ) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) / 2) /
          (((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2) := fun _ hi ↦ kyFanAux_term_pos ha hi
    rw [rpow_def_of_pos (prod_pos hprod_pos), log_prod (fun i hi ↦ (hprod_pos i hi).ne')]
    congr 1
    have hsum_eq : ∑ i ∈ Icc 1 m, log ((1 - unifNode a (1 / 2) (m + 1) i) /
          unifNode a (1 / 2) (m + 1) i) =
        ∑ i ∈ Icc 1 m, log ((((m + 1 : ℕ) : ℝ) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) / 2) /
          (((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi' := mem_Icc.mp hi
      rw [one_sub_div_unifNode (by omega) (by omega)]
      congr 1; ring
    rw [hsum_eq]
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub]
    calc (1 / 2 - a)⁻¹ * ((1 / 2 - a) / (m : ℝ) *
            ∑ i ∈ Icc 1 m, log ((((m + 1 : ℕ) : ℝ) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) / 2) /
              (((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2)))
        = ((1 / 2 - a)⁻¹ * (1 / 2 - a)) * ((1 / (m : ℝ)) *
            ∑ i ∈ Icc 1 m, log ((((m + 1 : ℕ) : ℝ) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) / 2) /
              (((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2))) := by ring
      _ = (∑ i ∈ Icc 1 m, log ((((m + 1 : ℕ) : ℝ) - ((m + 1 - i : ℕ) : ℝ) * a - (i : ℝ) / 2) /
            (((m + 1 - i : ℕ) : ℝ) * a + (i : ℝ) / 2))) * (1 / (m : ℝ)) := by
          rw [inv_mul_cancel₀ hba]; ring
  have hI_lim : Tendsto (fun a : ℝ ↦ identricMean (1 - a) (1 / 2) / identricMean a (1 / 2))
      (𝓝[>] 0) (𝓝 4) := by
    have hnum : Tendsto (fun a : ℝ ↦ identricMean (1 - a) (1 / 2)) (𝓝[>] 0)
        (𝓝 (identricMean 1 (1 / 2))) := by
      have hev : (fun a : ℝ ↦ identricMean (1 - a) (1 / 2)) =ᶠ[𝓝[>] 0]
          fun a ↦ exp (((1 / 2 : ℝ) * log (1 / 2) - (1 - a) * log (1 - a)) /
            ((1 / 2 : ℝ) - (1 - a)) - 1) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ha
        exact identricMean_eq_exp (by linarith [ha.2]) (by norm_num) (by linarith [ha.2])
      rw [tendsto_congr' hev, identricMean_eq_exp zero_lt_one (by norm_num) (by norm_num)]
      have hcont_inner : ContinuousAt (fun a : ℝ ↦
          ((1 / 2 : ℝ) * log (1 / 2) - (1 - a) * log (1 - a)) /
            ((1 / 2 : ℝ) - (1 - a)) - 1) 0 := by
        refine ContinuousAt.sub ?_ continuousAt_const
        refine ContinuousAt.div ?_ ?_ (by norm_num)
        · refine continuousAt_const.sub ?_
          exact (continuousAt_const.sub continuousAt_id).mul
            ((continuousAt_const.sub continuousAt_id).log (by norm_num))
        · exact continuousAt_const.sub (continuousAt_const.sub continuousAt_id)
      have hcont : ContinuousAt (fun a : ℝ ↦
          exp (((1 / 2 : ℝ) * log (1 / 2) - (1 - a) * log (1 - a)) /
            ((1 / 2 : ℝ) - (1 - a)) - 1)) 0 :=
        (continuous_exp.continuousAt).comp hcont_inner
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hden := tendsto_identricMean_zero_right (b := 1 / 2) (by norm_num)
    have hdiv := hnum.div hden (by positivity)
    have hval : identricMean 1 (1 / 2) / ((1 / 2 : ℝ) / exp 1) = 4 := by
      rw [identricMean_eq_exp zero_lt_one (by norm_num) (by norm_num)]
      have h1 : ((1 / 2 : ℝ) * log (1 / 2) - 1 * log 1) / ((1 / 2 : ℝ) - 1) - 1 =
          log 2 - 1 := by
        rw [log_one, mul_zero, sub_zero, one_div, log_inv]
        ring
      rw [h1, exp_sub, exp_log (by norm_num : (0 : ℝ) < 2)]
      field_simp [(exp_pos 1).ne']
      ring
    rwa [hval] at hdiv
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnear :
      ∀ᶠ a in 𝓝[>] 0, |identricMean (1 - a) (1 / 2) / identricMean a (1 / 2) - 4| < ε / 2 :=
    Metric.tendsto_nhds.mp hI_lim (ε / 2) (half_pos hε)
  have hcomb := hnear.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨a, ha_near, ha_Ioo⟩ := hcomb.exists
  have ha_gt : 4 - ε / 2 < identricMean (1 - a) (1 / 2) / identricMean a (1 / 2) := by
    linarith [(abs_lt.mp ha_near).1]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu_lim_m a ha_Ioo) (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun m hm ↦ ?_⟩
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have h1 : c m ≤ 4 := centralBinom_root_le_four hm1
  have h2 : kyFanAux (m + 1) a ≤ c m := kyFanAux_le_centralBinom_root hm1 ha_Ioo
  have h3 : identricMean (1 - a) (1 / 2) / identricMean a (1 / 2) - ε / 2 < kyFanAux (m + 1) a := by
    have hd := hN m hmN
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Rooin--Hassani identric-mean inequality: for `0 < a < b ≤ 1/2`,
`(2 - a - b) / (a + b) < I(1 - a, 1 - b) / I(a, b) < √((1 - a) * (1 - b) / (a * b))`. -/
theorem rooin_hassani_identricMean_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1 / 2) :
    (2 - a - b) / (a + b) < identricMean (1 - a) (1 - b) / identricMean a b ∧
      identricMean (1 - a) (1 - b) / identricMean a b < sqrt ((1 - a) * (1 - b) / (a * b)) := by
  have h := kyFan_identricMean_bounds ha hab hb (m := 2) (n := 1) le_rfl le_rfl
  constructor
  · convert h.1 using 1
    simp only [Nat.reduceSub, Icc_self, prod_singleton, Nat.cast_ofNat,
      Nat.cast_one, one_mul]
    norm_num
  · convert h.2 using 1
    have h01 : Icc 0 1 = {0, 1} := by decide
    rw [h01, prod_pair (by norm_num : (0 : ℕ) ≠ 1), sqrt_eq_rpow]
    norm_num
    congr 1
    field_simp [ha.ne', (ha.trans hab).ne']

end Theorem35

end Papers.arxiv_1310_6698
