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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1310_6698.Means
public import Papers.arxiv_1310_6698.RiemannConvergence

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Applications to Power Functions and Logarithmic Means

This module formalizes Section 3.2, Theorems 3.2 and 3.3, of Rooin and Dehghan
(`arXiv:1310.6698v1`):
- Theorem 3.2: strict power-sum and $p$-logarithmic mean inequalities `(3.2)` and `(3.3)` for
  $r > 1$, and their reversals for $0 < r < 1$ and for $r < 0$ ($a > 0$);
- Theorem 3.3: strict product-root and identric mean inequalities `(3.4)` and `(3.5)` for
  $0 < a < b$.

## Main declarations

* `powerSum_ratio_lt_of_gt_one`, `powerSum_lt_ratio_of_gt_one`,
  `powerSum_lt_pLogMean_of_gt_one`, `pLogMean_lt_powerSum_of_gt_one`:
  Theorem 3.2, `(3.2)` and `(3.3)` for $r > 1$.
* `powerSum_ratio_gt_of_lt_one`, `powerSum_gt_ratio_of_lt_one`,
  `pLogMean_lt_powerSum_of_lt_one`, `powerSum_lt_pLogMean_of_lt_one`:
  Theorem 3.2, reversed `(3.2)` and `(3.3)` for $0 < r < 1$ and $r < 0$.
* `prod_root_ratio_lt`, `lt_prod_root_ratio`, `prod_root_lt_identricMean`,
  `identricMean_lt_prod_root`: Theorem 3.3, `(3.4)` and `(3.5)`.

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

* Section 3.2, Theorem 3.2 (equations `(3.2)`--`(3.3)`, lines 432--456):
  `powerSum_ratio_lt_of_gt_one`, `powerSum_lt_ratio_of_gt_one`,
  `powerSum_lt_pLogMean_of_gt_one`, `pLogMean_lt_powerSum_of_gt_one`,
  `powerSum_ratio_gt_of_lt_one`, `powerSum_gt_ratio_of_lt_one`,
  `pLogMean_lt_powerSum_of_lt_one`, `powerSum_lt_pLogMean_of_lt_one`.
* Section 3.2, Theorem 3.3 (equations `(3.4)`--`(3.5)`, lines 457--474):
  `prod_root_ratio_lt`, `lt_prod_root_ratio`, `prod_root_lt_identricMean`,
  `identricMean_lt_prod_root`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_1310_6698

/-! ### 1. Strict Convexity Helpers -/

section Helpers

/-- For `r < 0`, `x ↦ x ^ r` is strictly convex on `(0, ∞)`. -/
private lemma strictConvexOn_rpow_Ioi_of_neg {r : ℝ} (hr : r < 0) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ r) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)
  · intro x hx
    rw [interior_Ioi] at hx
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hderiv1 : ∀ᶠ y in 𝓝 x, deriv (fun t : ℝ ↦ t ^ r) y = r * y ^ (r - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (hasDerivAt_rpow_const (p := r) (Or.inl hy.ne')).deriv
    have hderiv2 : deriv (deriv (fun t : ℝ ↦ t ^ r)) x = r * (r - 1) * x ^ (r - 2) := by
      rw [Filter.EventuallyEq.deriv_eq hderiv1]
      have hd : HasDerivAt (fun y : ℝ ↦ r * y ^ (r - 1)) (r * ((r - 1) * x ^ (r - 1 - 1))) x :=
        (hasDerivAt_rpow_const (p := r - 1) (Or.inl hx.ne')).const_mul r
      rw [hd.deriv]
      have hsub : r - 1 - 1 = r - 2 := by ring
      rw [hsub, mul_assoc]
    rw [hderiv2]
    have hrr : 0 < r * (r - 1) := mul_pos_of_neg_of_neg hr (by linarith)
    exact mul_pos hrr (rpow_pos_of_pos hx (r - 2))

/-- `f(t) = t⁻¹` is strictly logarithmically convex on `(0, ∞)`, i.e. `t ↦ log (t⁻¹)` is
strictly convex on `(0, ∞)`. -/
private lemma strictConvexOn_log_inv_Ioi :
    StrictConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ log t⁻¹) := by
  have h : (fun t : ℝ ↦ log t⁻¹) = fun t : ℝ ↦ -log t := by ext t; exact log_inv t
  rw [h]
  exact strictConcaveOn_log_Ioi.neg

private lemma unifNode_rpow_eq {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k i : ℕ}
    (hk : 1 ≤ k) (hi : i ≤ k) :
    (unifNode a b k i) ^ r = (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r / (k : ℝ) ^ r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ ((k - i : ℕ) : ℝ) * a + (i : ℝ) * b :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (mul_nonneg (Nat.cast_nonneg _) hb)
  rw [unifNode_eq_weighted a b (by omega) hi, div_rpow hnonneg hkpos.le]

private lemma weighted_rpow_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (k i : ℕ) (r : ℝ) :
    0 ≤ (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
  rpow_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) ha)
    (mul_nonneg (Nat.cast_nonneg _) (ha.trans hab.le))) r

private lemma sum_weighted_rpow_pos {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {s : Finset ℕ} {k : ℕ} (hs : ∃ i ∈ s, 0 < i ∧ i ≤ k) :
    0 < ∑ i ∈ s, (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r := by
  obtain ⟨i₀, hi₀, hi₀_pos, _⟩ := hs
  refine sum_pos' (fun i _ ↦ weighted_rpow_nonneg ha hab _ _ r) ⟨i₀, hi₀, ?_⟩
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hterm : 0 < ((k - i₀ : ℕ) : ℝ) * a + (i₀ : ℝ) * b := by
    have h1 : 0 ≤ ((k - i₀ : ℕ) : ℝ) * a := by positivity
    have h2 : 0 < (i₀ : ℝ) * b := mul_pos (Nat.cast_pos.mpr hi₀_pos) hb_pos
    linarith
  exact rpow_pos_of_pos hterm r

end Helpers

/-! ### 2. Theorem 3.2: Power Functions and `p`-Logarithmic Means -/

section Theorem32

private lemma cancel_power_factors_lower {u v p q S : ℝ} (hu : u ≠ 0) (hp : p ≠ 0) :
    u * v * (p * q) * (1 / u * (S / p)) = v * S * q := by field_simp [hu, hp]

private lemma cancel_power_factors_lower_succ {u v p q S : ℝ} (hv : v ≠ 0) (hq : q ≠ 0) :
    u * v * (p * q) * (1 / v * (S / q)) = p * (u * S) := by field_simp [hv, hq]

private lemma cancel_power_factors_upper_succ {u v p q S : ℝ} (hv : v ≠ 0) (hq : q ≠ 0) :
    u * v * (p * q) * (1 / v * (S / q)) = p * (u * S) := by field_simp [hv, hq]

private lemma cancel_power_factors_upper {u v p q S : ℝ} (hu : u ≠ 0) (hp : p ≠ 0) :
    u * v * (p * q) * (1 / u * (S / p)) = v * S * q := by field_simp [hu, hp]

private lemma sum_unifNode_rpow_eq {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s : Finset ℕ}
    {k : ℕ} (hk : 1 ≤ k) (hs : ∀ i ∈ s, i ≤ k) :
    ∑ i ∈ s, (unifNode a b k i) ^ r =
      (∑ i ∈ s, (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (k : ℝ) ^ r := by
  rw [sum_div]
  exact sum_congr rfl fun i hi ↦ unifNode_rpow_eq ha hb hk (hs i hi)

private lemma powerSum_ratio_core_lt {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r)) {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) <
      ((n : ℝ) / ((n : ℝ) + 1)) ^ r := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden_pos : 0 < ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
    sum_weighted_rpow_pos ha hab ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
  have hB := lowerRiemannAvg_lt_succ hab hconv hn
  rw [lowerRiemannAvg_def, lowerRiemannAvg_def, Nat.add_sub_cancel,
    sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le n 1)),
    sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.le_succ n))]
    at hB
  have hba : 0 < b - a := sub_pos.mpr hab
  push_cast at hB
  have hB' : 1 / ((n : ℝ) - 1) *
        ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) <
      1 / (n : ℝ) *
        ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          ((n : ℝ) + 1) ^ r) := by
    have h1 : (b - a) / ((n : ℝ) - 1) *
          ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) =
        (b - a) * (1 / ((n : ℝ) - 1) *
          ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) := by
      ring
    have h2 : (b - a) / ((n : ℝ) + 1 - 1) *
          ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
            ((n : ℝ) + 1) ^ r) =
        (b - a) * (1 / (n : ℝ) *
          ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
            ((n : ℝ) + 1) ^ r)) := by ring
    rw [h1, h2] at hB
    exact lt_of_mul_lt_mul_left hB hba.le
  rw [div_rpow hn_pos.le hn1_pos.le,
    div_lt_div_iff₀ (mul_pos hnm1_pos hden_pos) (rpow_pos_of_pos hn1_pos r)]
  have hmul := mul_lt_mul_of_pos_left hB'
    (mul_pos (mul_pos hnm1_pos hn_pos)
      (mul_pos (rpow_pos_of_pos hn_pos r) (rpow_pos_of_pos hn1_pos r)))
  have hnp : (n : ℝ) ^ r ≠ 0 := (rpow_pos_of_pos hn_pos r).ne'
  have hn1p : ((n : ℝ) + 1) ^ r ≠ 0 := (rpow_pos_of_pos hn1_pos r).ne'
  have hL : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
      (1 / ((n : ℝ) - 1) *
        ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) =
      (n : ℝ) * (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) *
        ((n : ℝ) + 1) ^ r := cancel_power_factors_lower hnm1_pos.ne' hnp
  have hR : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
      (1 / (n : ℝ) *
        ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          ((n : ℝ) + 1) ^ r)) =
      (n : ℝ) ^ r *
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) := by
    exact cancel_power_factors_lower_succ hn_pos.ne' hn1p
  rw [hL, hR] at hmul
  exact hmul

private lemma powerSum_lt_ratio_core {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r)) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 1)) ^ r <
      (((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hden_pos : 0 < ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
    sum_weighted_rpow_pos ha hab ⟨n + 1, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, by omega, le_rfl⟩
  have hA := upperRiemannAvg_succ_lt hab hconv hn
  rw [upperRiemannAvg_def, upperRiemannAvg_def,
    sum_unifNode_rpow_eq ha hb hn (fun _ hi ↦ (mem_Icc.mp hi).2),
    sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2)] at hA
  have hba : 0 < b - a := sub_pos.mpr hab
  push_cast at hA
  have hA' : 1 / ((n : ℝ) + 2) *
        ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          ((n : ℝ) + 1) ^ r) <
      1 / ((n : ℝ) + 1) *
        ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) := by
    have h1 : (b - a) / ((n : ℝ) + 1 + 1) *
          ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
            ((n : ℝ) + 1) ^ r) =
        (b - a) * (1 / ((n : ℝ) + 2) *
          ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
            ((n : ℝ) + 1) ^ r)) := by ring
    have h2 : (b - a) / ((n : ℝ) + 1) *
          ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) =
        (b - a) * (1 / ((n : ℝ) + 1) *
          ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) := by
      ring
    rw [h1, h2] at hA
    exact lt_of_mul_lt_mul_left hA hba.le
  rw [div_rpow hn_pos.le hn1_pos.le,
    div_lt_div_iff₀ (rpow_pos_of_pos hn1_pos r) (mul_pos hn1_pos hden_pos)]
  have hmul := mul_lt_mul_of_pos_left hA'
    (mul_pos (mul_pos hn1_pos hn2_pos)
      (mul_pos (rpow_pos_of_pos hn_pos r) (rpow_pos_of_pos hn1_pos r)))
  have hnp : (n : ℝ) ^ r ≠ 0 := (rpow_pos_of_pos hn_pos r).ne'
  have hn1p : ((n : ℝ) + 1) ^ r ≠ 0 := (rpow_pos_of_pos hn1_pos r).ne'
  have hL : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
      (1 / ((n : ℝ) + 2) *
        ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          ((n : ℝ) + 1) ^ r)) =
      (n : ℝ) ^ r *
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) := by
    exact cancel_power_factors_upper_succ hn2_pos.ne' hn1p
  have hR : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
      (1 / ((n : ℝ) + 1) *
        ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) =
      ((n : ℝ) + 2) * (∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) *
        ((n : ℝ) + 1) ^ r := cancel_power_factors_upper hn1_pos.ne' hnp
  rw [hL, hR] at hmul
  exact hmul

/-- For `0 ≤ a < b`, `r > 1`, and `n ≥ 2`, the `(1/r)`-th power of
`(n * ∑_{i=1}^{n-1} ((n - i)a + ib)^r) / ((n - 1) * ∑_{i=1}^n ((n + 1 - i)a + ib)^r)` is strictly
less than `n / (n + 1)`. -/
theorem powerSum_ratio_lt_of_gt_one {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 1 < r)
    {n : ℕ} (hn : 2 ≤ n) :
    (((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r)) ^
        (1 / r) <
      (n : ℝ) / ((n : ℝ) + 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
    (strictConvexOn_rpow hr).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
  have hcore := powerSum_ratio_core_lt ha hab hconv hn
  have hnonneg : 0 ≤ ((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
      (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) :=
    div_nonneg (mul_nonneg hn_pos.le (sum_nonneg fun _ _ ↦ weighted_rpow_nonneg ha hab _ _ r))
      (mul_nonneg hnm1_pos.le (sum_nonneg fun _ _ ↦ weighted_rpow_nonneg ha hab _ _ r))
  calc _ < (((n : ℝ) / ((n : ℝ) + 1)) ^ r) ^ (1 / r) :=
        rpow_lt_rpow hnonneg hcore (one_div_pos.mpr hr0)
    _ = (n : ℝ) / ((n : ℝ) + 1) := by
        rw [← rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hr0.ne', rpow_one]

/-- For `0 ≤ a < b`, `r > 1`, and `n ≥ 1`, `n / (n + 1)` is strictly less than the `(1/r)`-th power
of `((n + 2) * ∑_{i=0}^n ((n - i)a + ib)^r) / ((n + 1) * ∑_{i=0}^{n+1} ((n + 1 - i)a + ib)^r)`. -/
theorem powerSum_lt_ratio_of_gt_one {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 1 < r)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 1) <
      ((((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r)) ^
        (1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
    (strictConvexOn_rpow hr).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
  have hcore := powerSum_lt_ratio_core ha hab hconv hn
  calc (n : ℝ) / ((n : ℝ) + 1)
      = (((n : ℝ) / ((n : ℝ) + 1)) ^ r) ^ (1 / r) := by
        rw [← rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hr0.ne', rpow_one]
    _ < _ := rpow_lt_rpow (rpow_nonneg (div_nonneg hn_pos.le hn1_pos.le) r) hcore
        (one_div_pos.mpr hr0)

/-- For `0 ≤ a < b`, `r > 1`, and `n ≥ 2`,
`((∑_{i=1}^{n-1} ((n - i)a + ib)^r) / (n^r (n - 1)))^(1/r) < L_r(a, b)`. -/
theorem powerSum_lt_pLogMean_of_gt_one {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 1 < r)
    {n : ℕ} (hn : 2 ≤ n) :
    ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) - 1))) ^ (1 / r) < pLogMean r a b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
    (strictConvexOn_rpow hr).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
  have hlow := lowerRiemannAvg_lt_integral_avg hab hconv hn
  rw [sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le n 1)),
    ← pLogMean_rpow_eq_integral hr0.ne' (by linarith) (Or.inr ⟨by linarith, ha, hab⟩)] at hlow
  have hlow' : (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
      ((n : ℝ) ^ r * ((n : ℝ) - 1)) < (pLogMean r a b) ^ r := by
    convert hlow using 1; rw [div_mul_eq_div_div_swap]; ring
  have hnonneg : 0 ≤ (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
      ((n : ℝ) ^ r * ((n : ℝ) - 1)) := by
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact div_nonneg (sum_nonneg fun _ _ ↦ weighted_rpow_nonneg ha hab _ _ r)
      (mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) r) hnm1.le)
  have hpLog_nonneg : 0 ≤ pLogMean r a b := by
    rw [pLogMean_of_gt_neg_one_ne hr0.ne' (by linarith) ha hb hab.ne]
    exact rpow_nonneg (div_nonneg (sub_nonneg.mpr (rpow_le_rpow ha hab.le (by linarith)))
      (mul_nonneg (by linarith) (sub_nonneg.mpr hab.le))) _
  calc _ < ((pLogMean r a b) ^ r) ^ (1 / r) := rpow_lt_rpow hnonneg hlow' (one_div_pos.mpr hr0)
    _ = pLogMean r a b := by rw [← rpow_mul hpLog_nonneg, mul_one_div_cancel hr0.ne', rpow_one]

/-- For `0 ≤ a < b`, `r > 1`, and `n ≥ 1`,
`L_r(a, b) < ((∑_{i=0}^n ((n - i)a + ib)^r) / (n^r (n + 1)))^(1/r)`. -/
theorem pLogMean_lt_powerSum_of_gt_one {a b r : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 1 < r)
    {n : ℕ} (hn : 1 ≤ n) :
    pLogMean r a b <
      ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) + 1))) ^ (1 / r) := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
    (strictConvexOn_rpow hr).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
  have hup := integral_avg_lt_upperRiemannAvg hab hconv hn
  rw [sum_unifNode_rpow_eq ha hb hn (fun _ hi ↦ (mem_Icc.mp hi).2),
    ← pLogMean_rpow_eq_integral hr0.ne' (by linarith) (Or.inr ⟨by linarith, ha, hab⟩)] at hup
  have hup' : (pLogMean r a b) ^ r <
      (∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) + 1)) := by
    convert hup using 1; rw [div_mul_eq_div_div_swap]; ring
  have hpLog_nonneg : 0 ≤ pLogMean r a b := by
    rw [pLogMean_of_gt_neg_one_ne hr0.ne' (by linarith) ha hb hab.ne]
    exact rpow_nonneg (div_nonneg (sub_nonneg.mpr (rpow_le_rpow ha hab.le (by linarith)))
      (mul_nonneg (by linarith) (sub_nonneg.mpr hab.le))) _
  calc pLogMean r a b = ((pLogMean r a b) ^ r) ^ (1 / r) := by
        rw [← rpow_mul hpLog_nonneg, mul_one_div_cancel hr0.ne', rpow_one]
    _ < _ := rpow_lt_rpow (rpow_nonneg hpLog_nonneg r) hup' (one_div_pos.mpr hr0)

/-- When `0 < r < 1` (with `0 ≤ a < b`) or `r < 0` (with `0 < a < b`) and `n ≥ 2`, `n / (n + 1)`
is strictly less than
`((n * ∑_{i=1}^{n-1} ((n - i)a + ib)^r) / ((n - 1) * ∑_{i=1}^n ((n + 1 - i)a + ib)^r))^(1/r)`. -/
theorem powerSum_ratio_gt_of_lt_one {a b r : ℝ} (hab : a < b)
    (hr : (0 ≤ a ∧ 0 < r ∧ r < 1) ∨ (0 < a ∧ r < 0)) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 1) <
      (((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r)) ^
        (1 / r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases hr with ⟨ha, hr0, hr1⟩ | ⟨ha, hr0⟩
  · have hb : 0 ≤ b := ha.trans hab.le
    have hconc : StrictConcaveOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConcaveOn_rpow hr0 hr1).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
    have hB := lowerRiemannAvg_lt_succ hab hconc.neg hn
    rw [lowerRiemannAvg_def, lowerRiemannAvg_def, Nat.add_sub_cancel] at hB
    simp only [Pi.neg_apply, sum_neg_distrib, mul_neg, neg_lt_neg_iff] at hB
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le n 1)),
      sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.le_succ n))]
      at hB
    push_cast at hB
    have hden_pos : 0 < ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
      sum_weighted_rpow_pos ha hab ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
    have hB' : 1 / (n : ℝ) *
          ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
            ((n : ℝ) + 1) ^ r) <
        1 / ((n : ℝ) - 1) *
          ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) := by
      have h1 : (b - a) / ((n : ℝ) + 1 - 1) *
            ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
              ((n : ℝ) + 1) ^ r) =
          (b - a) * (1 / (n : ℝ) *
            ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
              ((n : ℝ) + 1) ^ r)) := by ring
      have h2 : (b - a) / ((n : ℝ) - 1) *
            ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) =
          (b - a) * (1 / ((n : ℝ) - 1) *
            ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) := by
        ring
      rw [h1, h2] at hB
      exact lt_of_mul_lt_mul_left hB hba.le
    have hcore : ((n : ℝ) / ((n : ℝ) + 1)) ^ r <
        ((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) := by
      rw [div_rpow hn_pos.le hn1_pos.le,
        div_lt_div_iff₀ (rpow_pos_of_pos hn1_pos r) (mul_pos hnm1_pos hden_pos)]
      have hmul := mul_lt_mul_of_pos_left hB'
        (mul_pos (mul_pos hnm1_pos hn_pos)
          (mul_pos (rpow_pos_of_pos hn_pos r) (rpow_pos_of_pos hn1_pos r)))
      have hnp : (n : ℝ) ^ r ≠ 0 := (rpow_pos_of_pos hn_pos r).ne'
      have hn1p : ((n : ℝ) + 1) ^ r ≠ 0 := (rpow_pos_of_pos hn1_pos r).ne'
      have hL : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
          (1 / (n : ℝ) *
            ((∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
              ((n : ℝ) + 1) ^ r)) =
          (n : ℝ) ^ r *
            (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) := by
        exact cancel_power_factors_lower_succ hn_pos.ne' hn1p
      have hR : ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
          (1 / ((n : ℝ) - 1) *
            ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) =
          (n : ℝ) * (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) *
            ((n : ℝ) + 1) ^ r := cancel_power_factors_lower hnm1_pos.ne' hnp
      rw [hL, hR] at hmul
      exact hmul
    calc (n : ℝ) / ((n : ℝ) + 1)
        = (((n : ℝ) / ((n : ℝ) + 1)) ^ r) ^ (1 / r) := by
          rw [← rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hr0.ne', rpow_one]
      _ < _ := rpow_lt_rpow (rpow_nonneg (div_nonneg hn_pos.le hn1_pos.le) r) hcore
          (one_div_pos.mpr hr0)
  · have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConvexOn_rpow_Ioi_of_neg hr0).subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1)
        (convex_Icc a b)
    have hcore := powerSum_ratio_core_lt ha.le hab hconv hn
    have hnum_pos : 0 < ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
      sum_weighted_rpow_pos ha.le hab ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
    have hden_pos : 0 < ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
      sum_weighted_rpow_pos ha.le hab ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
    have hpos : 0 < ((n : ℝ) * ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        (((n : ℝ) - 1) * ∑ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) :=
      div_pos (mul_pos hn_pos hnum_pos) (mul_pos hnm1_pos hden_pos)
    calc (n : ℝ) / ((n : ℝ) + 1)
        = (((n : ℝ) / ((n : ℝ) + 1)) ^ r) ^ (1 / r) := by
          rw [← rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hr0.ne, rpow_one]
      _ < _ := rpow_lt_rpow_of_neg hpos hcore (one_div_neg.mpr hr0)

/-- When `0 < r < 1` (`0 ≤ a < b`) or `r < 0` (`0 < a < b`) and `n ≥ 1`, the `(1/r)`-th power of
`((n + 2) * ∑_{i=0}^n ((n - i)a + ib)^r) / ((n + 1) * ∑_{i=0}^{n+1} ((n + 1 - i)a + ib)^r)` is
strictly less than `n / (n + 1)`. -/
theorem powerSum_gt_ratio_of_lt_one {a b r : ℝ} (hab : a < b)
    (hr : (0 ≤ a ∧ 0 < r ∧ r < 1) ∨ (0 < a ∧ r < 0)) {n : ℕ} (hn : 1 ≤ n) :
    ((((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r)) ^
        (1 / r) <
      (n : ℝ) / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rcases hr with ⟨ha, hr0, hr1⟩ | ⟨ha, hr0⟩
  · have hb : 0 ≤ b := ha.trans hab.le
    have hconc : StrictConcaveOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConcaveOn_rpow hr0 hr1).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
    have hA := upperRiemannAvg_succ_lt hab hconc.neg hn
    rw [upperRiemannAvg_def, upperRiemannAvg_def] at hA
    simp only [Pi.neg_apply, sum_neg_distrib, mul_neg, neg_lt_neg_iff] at hA
    have hba : 0 < b - a := sub_pos.mpr hab
    rw [sum_unifNode_rpow_eq ha hb hn (fun _ hi ↦ (mem_Icc.mp hi).2),
      sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2)] at hA
    push_cast at hA
    have hden_pos : 0 < ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
      sum_weighted_rpow_pos ha hab ⟨n + 1, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, by omega, le_rfl⟩
    have hA' : 1 / ((n : ℝ) + 1) *
          ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) <
        1 / ((n : ℝ) + 2) *
          ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
            ((n : ℝ) + 1) ^ r) := by
      have h1 : (b - a) / ((n : ℝ) + 1) *
            ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r) =
          (b - a) * (1 / ((n : ℝ) + 1) *
            ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) := by
        ring
      have h2 : (b - a) / ((n : ℝ) + 1 + 1) *
            ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
              ((n : ℝ) + 1) ^ r) =
          (b - a) * (1 / ((n : ℝ) + 2) *
            ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
              ((n : ℝ) + 1) ^ r)) := by ring
      rw [h1, h2] at hA
      exact lt_of_mul_lt_mul_left hA hba.le
    have hcore :
        (((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) <
        ((n : ℝ) / ((n : ℝ) + 1)) ^ r := by
      rw [div_rpow hn_pos.le hn1_pos.le,
        div_lt_div_iff₀ (mul_pos hn1_pos hden_pos) (rpow_pos_of_pos hn1_pos r)]
      have hmul := mul_lt_mul_of_pos_left hA'
        (mul_pos (mul_pos hn1_pos hn2_pos)
          (mul_pos (rpow_pos_of_pos hn_pos r) (rpow_pos_of_pos hn1_pos r)))
      have hnp : (n : ℝ) ^ r ≠ 0 := (rpow_pos_of_pos hn_pos r).ne'
      have hn1p : ((n : ℝ) + 1) ^ r ≠ 0 := (rpow_pos_of_pos hn1_pos r).ne'
      have hL : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
          (1 / ((n : ℝ) + 1) *
            ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) / (n : ℝ) ^ r)) =
          ((n : ℝ) + 2) * (∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) *
            ((n : ℝ) + 1) ^ r := cancel_power_factors_upper hn1_pos.ne' hnp
      have hR : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) ^ r * ((n : ℝ) + 1) ^ r) *
          (1 / ((n : ℝ) + 2) *
            ((∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
              ((n : ℝ) + 1) ^ r)) =
          (n : ℝ) ^ r *
            (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1),
              (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) := by
        exact cancel_power_factors_upper_succ hn2_pos.ne' hn1p
      rw [hL, hR] at hmul
      exact hmul
    have hnonneg : 0 ≤
        (((n : ℝ) + 2) * ∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          (((n : ℝ) + 1) * ∑ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) :=
      div_nonneg (mul_nonneg hn2_pos.le (sum_nonneg fun _ _ ↦ weighted_rpow_nonneg ha hab _ _ r))
        (mul_pos hn1_pos hden_pos).le
    calc _ < (((n : ℝ) / ((n : ℝ) + 1)) ^ r) ^ (1 / r) :=
          rpow_lt_rpow hnonneg hcore (one_div_pos.mpr hr0)
      _ = (n : ℝ) / ((n : ℝ) + 1) := by
          rw [← rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hr0.ne', rpow_one]
  · have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConvexOn_rpow_Ioi_of_neg hr0).subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1)
        (convex_Icc a b)
    have hcore := powerSum_lt_ratio_core ha.le hab hconv hn
    have hpos : 0 < ((n : ℝ) / ((n : ℝ) + 1)) ^ r := rpow_pos_of_pos (div_pos hn_pos hn1_pos) r
    calc _ < (((n : ℝ) / ((n : ℝ) + 1)) ^ r) ^ (1 / r) :=
          rpow_lt_rpow_of_neg hpos hcore (one_div_neg.mpr hr0)
      _ = (n : ℝ) / ((n : ℝ) + 1) := by
          rw [← rpow_mul (div_nonneg hn_pos.le hn1_pos.le), mul_one_div_cancel hr0.ne, rpow_one]

/-- When `0 < r < 1` (`0 ≤ a < b`) or `r < 0` (`0 < a < b`) and `n ≥ 2`,
`L_r(a, b) < (∑_{i=1}^{n-1} ((n - i)a + ib)^r / (n^r (n - 1)))^(1/r)`. -/
theorem pLogMean_lt_powerSum_of_lt_one {a b r : ℝ} (hab : a < b)
    (hr : (0 ≤ a ∧ 0 < r ∧ r < 1) ∨ (0 < a ∧ r < 0)) {n : ℕ} (hn : 2 ≤ n) :
    pLogMean r a b <
      ((∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) - 1))) ^ (1 / r) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases hr with ⟨ha, hr0, hr1⟩ | ⟨ha, hr0⟩
  · have hb : 0 ≤ b := ha.trans hab.le
    have hconc : StrictConcaveOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConcaveOn_rpow hr0 hr1).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
    have hlow := lowerRiemannAvg_lt_integral_avg hab hconc.neg hn
    simp only [Pi.neg_apply, sum_neg_distrib, intervalIntegral.integral_neg, mul_neg,
      neg_lt_neg_iff] at hlow
    rw [sum_unifNode_rpow_eq ha hb (by omega) (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le n 1)),
      ← pLogMean_rpow_eq_integral hr0.ne' (by linarith) (Or.inr ⟨by linarith, ha, hab⟩)] at hlow
    have hlow' : (pLogMean r a b) ^ r <
        (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          ((n : ℝ) ^ r * ((n : ℝ) - 1)) := by
        convert hlow using 1; rw [div_mul_eq_div_div_swap]; ring
    have hpLog_nonneg : 0 ≤ pLogMean r a b := by
      rw [pLogMean_of_gt_neg_one_ne hr0.ne' (by linarith) ha hb hab.ne]
      exact rpow_nonneg (div_nonneg (sub_nonneg.mpr (rpow_le_rpow ha hab.le (by linarith)))
        (mul_nonneg (by linarith) (sub_nonneg.mpr hab.le))) _
    calc pLogMean r a b = ((pLogMean r a b) ^ r) ^ (1 / r) := by
          rw [← rpow_mul hpLog_nonneg, mul_one_div_cancel hr0.ne', rpow_one]
      _ < _ := rpow_lt_rpow (rpow_nonneg hpLog_nonneg r) hlow' (one_div_pos.mpr hr0)
  · have hb : 0 < b := ha.trans hab
    have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConvexOn_rpow_Ioi_of_neg hr0).subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1)
        (convex_Icc a b)
    have hlow := lowerRiemannAvg_lt_integral_avg hab hconv hn
    rw [sum_unifNode_rpow_eq ha.le hb.le (by omega)
      (fun _ hi ↦ (mem_Icc.mp hi).2.trans (Nat.sub_le n 1))] at hlow
    have hnum_pos : 0 < ∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r :=
      sum_weighted_rpow_pos ha.le hab ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, by omega⟩
    have hpos : 0 < (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) - 1)) :=
      div_pos hnum_pos (mul_pos (rpow_pos_of_pos hn_pos r) hnm1_pos)
    by_cases hr1 : r = -1
    · subst hr1
      simp only [pLogMean_neg_one, rpow_neg_one] at hlow ⊢
      rw [← logarithmicMean_inv_eq_integral ha hab] at hlow
      simp only [rpow_neg_one] at hpos
      have hlow' : (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)⁻¹) /
          ((n : ℝ)⁻¹ * ((n : ℝ) - 1)) < (logarithmicMean a b)⁻¹ := by
        convert hlow using 1; rw [div_mul_eq_div_div_swap]; ring
      have h1 : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
      rw [h1, rpow_neg_one]
      have hLpos : 0 < logarithmicMean a b := logarithmicMean_pos ha hb
      rwa [lt_inv_comm₀ hLpos hpos]
    · rw [← pLogMean_rpow_eq_integral hr0.ne hr1 (Or.inl ⟨ha, hab⟩)] at hlow
      have hlow' : (∑ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
          ((n : ℝ) ^ r * ((n : ℝ) - 1)) < (pLogMean r a b) ^ r := by
        convert hlow using 1; rw [div_mul_eq_div_div_swap]; ring
      have hpLog_pos : 0 < pLogMean r a b := by
        rw [pLogMean_of_pos_ne hr0.ne hr1 ha hb hab.ne]
        have hq : 0 < (b ^ (r + 1) - a ^ (r + 1)) / ((r + 1) * (b - a)) := by
          rcases lt_or_gt_of_ne hr1 with hlt | hgt
          · have hrp : r + 1 < 0 := by linarith
            exact div_pos_of_neg_of_neg (sub_neg.mpr (rpow_lt_rpow_of_neg ha hab hrp))
              (mul_neg_of_neg_of_pos hrp (sub_pos.mpr hab))
          · have hrp : 0 < r + 1 := by linarith
            exact div_pos (sub_pos.mpr (rpow_lt_rpow ha.le hab hrp))
              (mul_pos hrp (sub_pos.mpr hab))
        exact rpow_pos_of_pos hq _
      calc pLogMean r a b = ((pLogMean r a b) ^ r) ^ (1 / r) := by
            rw [← rpow_mul hpLog_pos.le, mul_one_div_cancel hr0.ne, rpow_one]
        _ < _ := rpow_lt_rpow_of_neg hpos hlow' (one_div_neg.mpr hr0)

/-- When `0 < r < 1` (`0 ≤ a < b`) or `r < 0` (`0 < a < b`) and `n ≥ 1`,
`(∑_{i=0}^n ((n - i)a + ib)^r / (n^r (n + 1)))^(1/r) < L_r(a, b)`. -/
theorem powerSum_lt_pLogMean_of_lt_one {a b r : ℝ} (hab : a < b)
    (hr : (0 ≤ a ∧ 0 < r ∧ r < 1) ∨ (0 < a ∧ r < 0)) {n : ℕ} (hn : 1 ≤ n) :
    ((∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) + 1))) ^ (1 / r) < pLogMean r a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases hr with ⟨ha, hr0, hr1⟩ | ⟨ha, hr0⟩
  · have hb : 0 ≤ b := ha.trans hab.le
    have hconc : StrictConcaveOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConcaveOn_rpow hr0 hr1).subset (fun _ hx ↦ ha.trans hx.1) (convex_Icc a b)
    have hup := integral_avg_lt_upperRiemannAvg hab hconc.neg hn
    simp only [Pi.neg_apply, sum_neg_distrib, intervalIntegral.integral_neg, mul_neg,
      neg_lt_neg_iff] at hup
    rw [sum_unifNode_rpow_eq ha hb hn (fun _ hi ↦ (mem_Icc.mp hi).2),
      ← pLogMean_rpow_eq_integral hr0.ne' (by linarith) (Or.inr ⟨by linarith, ha, hab⟩)] at hup
    have hup' : (∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) + 1)) < (pLogMean r a b) ^ r := by
        convert hup using 1; rw [div_mul_eq_div_div_swap]; ring
    have hnonneg : 0 ≤ (∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
        ((n : ℝ) ^ r * ((n : ℝ) + 1)) :=
      div_nonneg (sum_nonneg fun _ _ ↦ weighted_rpow_nonneg ha hab _ _ r)
        (mul_pos (rpow_pos_of_pos hn_pos r) hn1_pos).le
    have hpLog_nonneg : 0 ≤ pLogMean r a b := by
      rw [pLogMean_of_gt_neg_one_ne hr0.ne' (by linarith) ha hb hab.ne]
      exact rpow_nonneg (div_nonneg (sub_nonneg.mpr (rpow_le_rpow ha hab.le (by linarith)))
        (mul_nonneg (by linarith) (sub_nonneg.mpr hab.le))) _
    calc _ < ((pLogMean r a b) ^ r) ^ (1 / r) := rpow_lt_rpow hnonneg hup' (one_div_pos.mpr hr0)
      _ = pLogMean r a b := by rw [← rpow_mul hpLog_nonneg, mul_one_div_cancel hr0.ne', rpow_one]
  · have hb : 0 < b := ha.trans hab
    have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x ^ r) :=
      (strictConvexOn_rpow_Ioi_of_neg hr0).subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1)
        (convex_Icc a b)
    have hup := integral_avg_lt_upperRiemannAvg hab hconv hn
    rw [sum_unifNode_rpow_eq ha.le hb.le hn (fun _ hi ↦ (mem_Icc.mp hi).2)] at hup
    by_cases hr1 : r = -1
    · subst hr1
      simp only [pLogMean_neg_one, rpow_neg_one] at hup ⊢
      rw [← logarithmicMean_inv_eq_integral ha hab] at hup
      have hup' : (logarithmicMean a b)⁻¹ <
          (∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)⁻¹) /
            ((n : ℝ)⁻¹ * ((n : ℝ) + 1)) := by
        convert hup using 1; rw [div_mul_eq_div_div_swap]; ring
      have h1 : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
      rw [h1, rpow_neg_one]
      have hLpos : 0 < logarithmicMean a b := logarithmicMean_pos ha hb
      rwa [inv_lt_comm₀ (lt_trans (inv_pos.mpr hLpos) hup') hLpos]
    · rw [← pLogMean_rpow_eq_integral hr0.ne hr1 (Or.inl ⟨ha, hab⟩)] at hup
      have hup' : (pLogMean r a b) ^ r <
          (∑ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) ^ r) /
            ((n : ℝ) ^ r * ((n : ℝ) + 1)) := by
        convert hup using 1; rw [div_mul_eq_div_div_swap]; ring
      have hpLog_pos : 0 < pLogMean r a b := by
        rw [pLogMean_of_pos_ne hr0.ne hr1 ha hb hab.ne]
        have hq : 0 < (b ^ (r + 1) - a ^ (r + 1)) / ((r + 1) * (b - a)) := by
          rcases lt_or_gt_of_ne hr1 with hlt | hgt
          · have hrp : r + 1 < 0 := by linarith
            exact div_pos_of_neg_of_neg (sub_neg.mpr (rpow_lt_rpow_of_neg ha hab hrp))
              (mul_neg_of_neg_of_pos hrp (sub_pos.mpr hab))
          · have hrp : 0 < r + 1 := by linarith
            exact div_pos (sub_pos.mpr (rpow_lt_rpow ha.le hab hrp))
              (mul_pos hrp (sub_pos.mpr hab))
        exact rpow_pos_of_pos hq _
      calc _ < ((pLogMean r a b) ^ r) ^ (1 / r) :=
            rpow_lt_rpow_of_neg (rpow_pos_of_pos hpLog_pos r) hup' (one_div_neg.mpr hr0)
        _ = pLogMean r a b := by rw [← rpow_mul hpLog_pos.le, mul_one_div_cancel hr0.ne, rpow_one]

end Theorem32

/-! ### 3. Theorem 3.3: Product-Root Inequalities and Identric Mean -/

section Theorem33

private lemma prod_unifNode_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    {s : Finset ℕ} (hs_ne : s.Nonempty) (hs : ∀ i ∈ s, i ≤ k) :
    (∏ i ∈ s, (unifNode a b k i)⁻¹) ^ (1 / (s.card : ℝ)) =
      (k : ℝ) / (∏ i ∈ s, (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / (s.card : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ i ∈ s, (unifNode a b k i)⁻¹ =
      (k : ℝ) / (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b) := fun i hi ↦ by
    rw [unifNode_eq_weighted a b (by omega) (hs i hi), inv_div]
  rw [prod_congr rfl hterm, prod_div_distrib, prod_const]
  have hpos_num : 0 ≤ (k : ℝ) ^ s.card := pow_nonneg hkpos.le s.card
  have hpos_den : 0 < ∏ i ∈ s, (((k - i : ℕ) : ℝ) * a + (i : ℝ) * b) := by
    refine prod_pos fun i hi ↦ ?_
    have hle := hs i hi
    have hb : 0 < b := ha.trans hab
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]; exact mul_pos hkpos ha
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k - i)) ha.le,
        mul_pos (Nat.cast_pos.mpr hipos) hb]
  have hpos : 0 < s.card := hs_ne.card_pos
  rw [div_rpow hpos_num hpos_den.le, ← rpow_natCast (k : ℝ) s.card, ← rpow_mul hkpos.le,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hpos.ne'), rpow_one]

/-- For `0 < a < b` and `n ≥ 1`,
`(∏_{i=0}^n ((n-i)a + ib))^{1/(n+1)} / (∏_{i=0}^{n+1} ((n+1-i)a + ib))^{1/(n+2)} < n / (n + 1)`. -/
theorem prod_root_ratio_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / ((n : ℝ) + 1)) /
        (∏ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / ((n : ℝ) + 2)) <
      (n : ℝ) / ((n : ℝ) + 1) := by
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ log x⁻¹) :=
    strictConvexOn_log_inv_Ioi.subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1) (convex_Icc a b)
  have hf_pos : ∀ x ∈ Set.Icc a b, 0 < x⁻¹ := fun _ hx ↦ inv_pos.mpr (lt_of_lt_of_le ha hx.1)
  have hcor := logConvex_one_lt_geomAvg_ratio hab hf_pos hconv hn
  have hcard1 : ((Icc 0 n).card : ℝ) = (n : ℝ) + 1 := by simp
  have hcard2 : ((Icc 0 (n + 1)).card : ℝ) = (n : ℝ) + 2 := by simp; ring
  have hp1 := prod_unifNode_inv ha hab hn (s := Icc 0 n)
    ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ (fun _ hi ↦ (mem_Icc.mp hi).2)
  have hp2 := prod_unifNode_inv ha hab (by omega : 1 ≤ n + 1) (s := Icc 0 (n + 1))
    ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
    (fun _ hi ↦ (mem_Icc.mp hi).2)
  rw [hcard1] at hp1
  rw [hcard2] at hp2
  rw [hp1, hp2] at hcor
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hP1 : 0 < (∏ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / ((n : ℝ) + 1)) := by
    refine rpow_pos_of_pos (prod_pos fun i hi ↦ ?_) _
    have hi' := mem_Icc.mp hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]; exact mul_pos hn_pos ha
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n - i)) ha.le,
        mul_pos (Nat.cast_pos.mpr hipos) (ha.trans hab)]
  have hP2 : 0 < (∏ i ∈ Icc 0 (n + 1), (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^
      (1 / ((n : ℝ) + 2)) := by
    refine rpow_pos_of_pos (prod_pos fun i hi ↦ ?_) _
    have hi' := mem_Icc.mp hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]; exact mul_pos (by positivity) ha
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1 - i)) ha.le,
        mul_pos (Nat.cast_pos.mpr hipos) (ha.trans hab)]
  rw [one_lt_div (div_pos (by exact_mod_cast (by omega : 0 < n + 1)) hP2),
    div_lt_div_iff₀ hP2 hP1] at hcor
  rw [div_lt_div_iff₀ hP2 hn1_pos]
  push_cast at hcor
  linarith

/-- For `0 < a < b` and `n ≥ 2`,
`n / (n + 1) < (∏_{i=1}^{n-1} ((n-i)a + ib))^{1/(n-1)} / (∏_{i=1}^n ((n+1-i)a + ib))^{1/n}`. -/
theorem lt_prod_root_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 1) <
      (∏ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / ((n : ℝ) - 1)) /
        (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / (n : ℝ)) := by
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ log x⁻¹) :=
    strictConvexOn_log_inv_Ioi.subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1) (convex_Icc a b)
  have hf_pos : ∀ x ∈ Set.Icc a b, 0 < x⁻¹ := fun _ hx ↦ inv_pos.mpr (lt_of_lt_of_le ha hx.1)
  have hcor := logConvex_geomAvg_ratio_lt_one hab hf_pos hconv hn
  have hcard1 : ((Icc 1 (n - 1)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcard2 : ((Icc 1 n).card : ℝ) = (n : ℝ) := by simp
  have hp1 := prod_unifNode_inv ha hab (by omega : 1 ≤ n) (s := Icc 1 (n - 1))
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun _ hi ↦ le_trans (mem_Icc.mp hi).2 (Nat.sub_le n 1))
  have hp2 := prod_unifNode_inv ha hab (by omega : 1 ≤ n + 1) (s := Icc 1 n)
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun _ hi ↦ by have := (mem_Icc.mp hi).2; omega)
  rw [hcard1] at hp1
  rw [hcard2] at hp2
  rw [hp1, hp2] at hcor
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hP1 : 0 < (∏ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^
      (1 / ((n : ℝ) - 1)) := by
    refine rpow_pos_of_pos (prod_pos fun i hi ↦ ?_) _
    have hi' := mem_Icc.mp hi
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n - i)) ha.le,
      mul_pos (Nat.cast_pos.mpr (by omega : 0 < i)) (ha.trans hab)]
  have hP2 : 0 < (∏ i ∈ Icc 1 n, (((n + 1 - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^
      (1 / (n : ℝ)) := by
    refine rpow_pos_of_pos (prod_pos fun i hi ↦ ?_) _
    have hi' := mem_Icc.mp hi
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1 - i)) ha.le,
      mul_pos (Nat.cast_pos.mpr (by omega : 0 < i)) (ha.trans hab)]
  rw [div_lt_one (div_pos (by exact_mod_cast (by omega : 0 < n + 1)) hP2),
    div_lt_div_iff₀ hP1 hP2] at hcor
  rw [div_lt_div_iff₀ hn1_pos hP2]
  push_cast at hcor
  linarith

/-- For `0 < a < b` and `n ≥ 1`,
`(∏_{i=0}^n ((n-i)a + ib))^{1/(n+1)} / n < I(a, b)`. -/
theorem prod_root_lt_identricMean {a b : ℝ} (ha : 0 < a) (hab : a < b) {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / ((n : ℝ) + 1)) / (n : ℝ) <
      identricMean a b := by
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ log x⁻¹) :=
    strictConvexOn_log_inv_Ioi.subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1) (convex_Icc a b)
  have hf_pos : ∀ x ∈ Set.Icc a b, 0 < x⁻¹ := fun _ hx ↦ inv_pos.mpr (lt_of_lt_of_le ha hx.1)
  have hcor := (logConvex_geomAvg_lt_exp_integral hab hf_pos hconv (m := 2) (n := n) le_rfl hn).2
  have hcard : ((Icc 0 n).card : ℝ) = (n : ℝ) + 1 := by simp
  have hp := prod_unifNode_inv ha hab hn (s := Icc 0 n)
    ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ (fun _ hi ↦ (mem_Icc.mp hi).2)
  rw [hcard] at hp
  rw [hp] at hcor
  have hexp_inv : exp ((b - a)⁻¹ * ∫ t in a..b, log t⁻¹) = (identricMean a b)⁻¹ := by
    have hlog : (fun t : ℝ ↦ log t⁻¹) = fun t : ℝ ↦ -log t := by ext t; exact log_inv t
    rw [hlog, intervalIntegral.integral_neg, mul_neg, exp_neg,
      identricMean_eq_exp_integral_log ha hab]
  rw [hexp_inv] at hcor
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_pos : 0 < identricMean a b := identricMean_pos ha (ha.trans hab)
  have hP : 0 < (∏ i ∈ Icc 0 n, (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / ((n : ℝ) + 1)) := by
    refine rpow_pos_of_pos (prod_pos fun i hi ↦ ?_) _
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]; exact mul_pos hn_pos ha
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n - i)) ha.le,
        mul_pos (Nat.cast_pos.mpr hipos) (ha.trans hab)]
  rw [inv_eq_one_div, div_lt_div_iff₀ hI_pos hP, one_mul] at hcor
  exact (div_lt_iff₀ hn_pos).mpr (by linarith)

/-- For `0 < a < b` and `n ≥ 2`,
`I(a, b) < (∏_{i=1}^{n-1} ((n-i)a + ib))^{1/(n-1)} / n`. -/
theorem identricMean_lt_prod_root {a b : ℝ} (ha : 0 < a) (hab : a < b) {n : ℕ} (hn : 2 ≤ n) :
    identricMean a b <
      (∏ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^ (1 / ((n : ℝ) - 1)) /
        (n : ℝ) := by
  have hconv : StrictConvexOn ℝ (Set.Icc a b) (fun x : ℝ ↦ log x⁻¹) :=
    strictConvexOn_log_inv_Ioi.subset (fun _ hx ↦ lt_of_lt_of_le ha hx.1) (convex_Icc a b)
  have hf_pos : ∀ x ∈ Set.Icc a b, 0 < x⁻¹ := fun _ hx ↦ inv_pos.mpr (lt_of_lt_of_le ha hx.1)
  have hcor := (logConvex_geomAvg_lt_exp_integral hab hf_pos hconv (m := n) (n := 1) hn le_rfl).1
  have hcard : ((Icc 1 (n - 1)).card : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hp := prod_unifNode_inv ha hab (by omega : 1 ≤ n) (s := Icc 1 (n - 1))
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    (fun _ hi ↦ le_trans (mem_Icc.mp hi).2 (Nat.sub_le n 1))
  rw [hcard] at hp
  rw [hp] at hcor
  have hexp_inv : exp ((b - a)⁻¹ * ∫ t in a..b, log t⁻¹) = (identricMean a b)⁻¹ := by
    have hlog : (fun t : ℝ ↦ log t⁻¹) = fun t : ℝ ↦ -log t := by ext t; exact log_inv t
    rw [hlog, intervalIntegral.integral_neg, mul_neg, exp_neg,
      identricMean_eq_exp_integral_log ha hab]
  rw [hexp_inv] at hcor
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hI_pos : 0 < identricMean a b := identricMean_pos ha (ha.trans hab)
  have hP : 0 < (∏ i ∈ Icc 1 (n - 1), (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b)) ^
      (1 / ((n : ℝ) - 1)) := by
    refine rpow_pos_of_pos (prod_pos fun i hi ↦ ?_) _
    have hi' := mem_Icc.mp hi
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n - i)) ha.le,
      mul_pos (Nat.cast_pos.mpr (by omega : 0 < i)) (ha.trans hab)]
  rw [inv_eq_one_div, div_lt_div_iff₀ hP hI_pos, one_mul] at hcor
  exact (lt_div_iff₀ hn_pos).mpr (by linarith)

end Theorem33

end Papers.arxiv_1310_6698
