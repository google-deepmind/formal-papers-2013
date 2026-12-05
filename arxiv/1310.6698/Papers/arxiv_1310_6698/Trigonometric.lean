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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1310_6698.RiemannConvergence

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Applications to Trigonometric Functions and Rational Approximations

This module formalizes Section 3.3 (Theorem 3.6, Remark 3.7, and the closing Conjecture) of Rooin
and Dehghan (`arXiv:1310.6698v1`):
- Theorem 3.6: cotangent and sinc inequalities `(3.13)`--`(3.15)` for $0 < x \le \pi / 2$ derived
  from strict concavity of $\sin$ on $[0, 2x] \subseteq [0, \pi]$;
- Remark 3.7: the tangent-ratio inequality `(3.16)`, the bound `(3.17)` on $\tan(\pi / (2n))$,
  the rational approximations `(3.18)`--`(3.20)` for $\tan(\pi / n)$, $\cos(\pi / n)$, and
  $\sin(\pi / n)$ for $n \ge 3$, their exact algebraic gap identities, and the resulting
  big-$O$ asymptotics;
- The closing Conjecture of Section 3.3: we prove unconditionally that `(3.18)`--`(3.20)` hold
  for every real $x > 2$ (via the continuous bound $1/(x - 1) < \tan(\pi / (2x)) < 3/(x + 1)$ for
  all $x > 2$), settling the paper's conjecture affirmatively.

## Main declarations

* `cot_gt_of_le_pi_div_two`, `cot_lt_of_le_pi_div_two`, `sin_div_gt_of_le_pi_div_two`,
  `sin_div_lt_of_le_pi_div_two`, `cot_pi_div_two_mul_bounds`: Theorem 3.6, equations
  `(3.13)`--`(3.15)`.
* `tan_pi_div_two_mul_ratio_bounds`, `tan_pi_div_two_mul_bounds`, `tan_pi_div_nat_bounds`,
  `cos_pi_div_nat_bounds`, `sin_pi_div_nat_bounds`, `tan_pi_div_nat_isBigO`,
  `cos_pi_div_nat_isBigO`, `sin_pi_div_nat_isBigO`: Remark 3.7, equations `(3.16)`--`(3.20)` and
  big-$O$ asymptotics.
* `tan_pi_div_two_mul_real_bounds`, `tan_pi_div_real_bounds`, `cos_pi_div_real_bounds`,
  `sin_pi_div_real_bounds`: affirmative resolution of the closing Conjecture of Section 3.3 for
  all real $x > 2$.

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

* Section 3.3, Theorem 3.6 (equations `(3.13)`--`(3.15)`, lines 596--627):
  `cot_gt_of_le_pi_div_two`, `cot_lt_of_le_pi_div_two`, `sin_div_gt_of_le_pi_div_two`,
  `sin_div_lt_of_le_pi_div_two`, `cot_pi_div_two_mul_bounds`.
* Section 3.3, Remark 3.7 (equations `(3.16)`--`(3.20)` and big-$O$ estimates, lines 628--674):
  `tan_pi_div_two_mul_ratio_bounds`, `tan_pi_div_two_mul_bounds`, `tan_pi_div_nat_bounds`,
  `cos_pi_div_nat_bounds`, `sin_pi_div_nat_bounds`, `tan_pi_div_nat_isBigO`,
  `cos_pi_div_nat_isBigO`, `sin_pi_div_nat_isBigO`.
* Section 3.3, Conjecture (lines 675--678): `tan_pi_div_real_bounds`, `cos_pi_div_real_bounds`,
  `sin_pi_div_real_bounds`.
-/

public section

open Asymptotics Filter Finset Real
open scoped Topology

namespace Papers.arxiv_1310_6698

/-! ### 1. Dirichlet-Type Sine Sum Identities and Theorem 3.6 -/

section Theorem36

private lemma sum_sin_mul_sin_eq (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Icc 0 n, sin (2 * (i : ℝ) * x / (n : ℝ))) * sin (x / (n : ℝ)) =
      sin ((n + 1 : ℕ) * x / (n : ℝ)) * sin x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : ∀ i : ℕ, 2 * sin (2 * (i : ℝ) * x / (n : ℝ)) * sin (x / (n : ℝ)) =
      cos ((2 * (i : ℝ) - 1) * x / (n : ℝ)) - cos ((2 * (i : ℝ) + 1) * x / (n : ℝ)) := fun i ↦ by
    have h := two_mul_sin_mul_sin (2 * (i : ℝ) * x / (n : ℝ)) (x / (n : ℝ))
    have h1 : 2 * (i : ℝ) * x / (n : ℝ) - x / (n : ℝ) = (2 * (i : ℝ) - 1) * x / (n : ℝ) := by ring
    have h2 : 2 * (i : ℝ) * x / (n : ℝ) + x / (n : ℝ) = (2 * (i : ℝ) + 1) * x / (n : ℝ) := by ring
    rw [h1, h2] at h
    exact h
  have htel : 2 * ((∑ i ∈ Icc 0 n, sin (2 * (i : ℝ) * x / (n : ℝ))) * sin (x / (n : ℝ))) =
      cos (-x / (n : ℝ)) - cos ((2 * (n : ℝ) + 1) * x / (n : ℝ)) := by
    have hdist : 2 * ((∑ i ∈ Icc 0 n, sin (2 * (i : ℝ) * x / (n : ℝ))) * sin (x / (n : ℝ))) =
        ∑ i ∈ Icc 0 n, 2 * sin (2 * (i : ℝ) * x / (n : ℝ)) * sin (x / (n : ℝ)) := by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
    rw [hdist]
    have hrew : ∑ i ∈ Icc 0 n, 2 * sin (2 * (i : ℝ) * x / (n : ℝ)) * sin (x / (n : ℝ)) =
        ∑ i ∈ range (n + 1),
          (cos ((2 * (i : ℝ) - 1) * x / (n : ℝ)) - cos ((2 * (i : ℝ) + 1) * x / (n : ℝ))) := by
      have hIcc : Icc 0 n = range (n + 1) := by ext k; simp
      rw [hIcc]
      exact sum_congr rfl fun i _ ↦ hstep i
    rw [hrew]
    let g : ℕ → ℝ := fun i ↦ cos ((2 * (i : ℝ) - 1) * x / (n : ℝ))
    have hcongr : ∑ i ∈ range (n + 1),
        (cos ((2 * (i : ℝ) - 1) * x / (n : ℝ)) - cos ((2 * (i : ℝ) + 1) * x / (n : ℝ))) =
        ∑ i ∈ range (n + 1), (g i - g (i + 1)) := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [g, Nat.cast_add, Nat.cast_one]
      congr 2; ring
    rw [hcongr, sum_range_sub']
    simp only [g, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    congr 2 <;> ring
  have hprod : 2 * (sin ((n + 1 : ℕ) * x / (n : ℝ)) * sin x) =
      cos (-x / (n : ℝ)) - cos ((2 * (n : ℝ) + 1) * x / (n : ℝ)) := by
    have h := two_mul_sin_mul_sin ((n + 1 : ℕ) * x / (n : ℝ)) x
    have h1 : ((n + 1 : ℕ) : ℝ) * x / (n : ℝ) - x = x / (n : ℝ) := by
      push_cast; field_simp [hn0]; ring
    have h2 : ((n + 1 : ℕ) : ℝ) * x / (n : ℝ) + x = (2 * (n : ℝ) + 1) * x / (n : ℝ) := by
      push_cast; field_simp [hn0]; ring
    rw [h1, h2] at h
    have hcos : cos (-x / (n : ℝ)) = cos (x / (n : ℝ)) := by rw [neg_div, cos_neg]
    rw [hcos, ← mul_assoc]
    exact h
  linarith

private lemma sum_sin_full_eq {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Icc 0 n, sin (2 * (i : ℝ) * x / (n : ℝ)) =
      (sin x) ^ 2 * cot (x / (n : ℝ)) + sin x * cos x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxn_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
  have hxn_lt : x / (n : ℝ) < π := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hdiv : x / (n : ℝ) ≤ x := div_le_self hx0.le h1
    linarith [pi_pos]
  have hsin_pos : 0 < sin (x / (n : ℝ)) := sin_pos_of_pos_of_lt_pi hxn_pos hxn_lt
  have hkey := sum_sin_mul_sin_eq x hn
  have hexpand : sin ((n + 1 : ℕ) * x / (n : ℝ)) =
      sin x * cos (x / (n : ℝ)) + cos x * sin (x / (n : ℝ)) := by
    have harg : ((n + 1 : ℕ) : ℝ) * x / (n : ℝ) = x + x / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']
    rw [harg, sin_add]
  rw [hexpand] at hkey
  rw [cot_eq_cos_div_sin]
  have hmul : (∑ i ∈ Icc 0 n, sin (2 * (i : ℝ) * x / (n : ℝ))) * sin (x / (n : ℝ)) =
      ((sin x) ^ 2 * (cos (x / (n : ℝ)) / sin (x / (n : ℝ))) + sin x * cos x) *
        sin (x / (n : ℝ)) := by
    rw [hkey]
    field_simp [hsin_pos.ne']
  exact mul_right_cancel₀ hsin_pos.ne' hmul

private lemma sum_sin_interior_eq {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Icc 1 (n - 1), sin (2 * (i : ℝ) * x / (n : ℝ)) =
      (sin x) ^ 2 * cot (x / (n : ℝ)) - sin x * cos x := by
  have hfull := sum_sin_full_eq hx0 hx (by omega : 1 ≤ n)
  have h0 : (0 : ℕ) ∉ Icc 1 n := by simp
  have hu1 : Icc 0 n = insert 0 (Icc 1 n) := by ext k; simp; omega
  have ht : n ∉ Icc 1 (n - 1) := by simp; omega
  have hu2 : Icc 1 n = insert n (Icc 1 (n - 1)) := by ext k; simp; omega
  rw [hu1, sum_insert h0, hu2, sum_insert ht] at hfull
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm0 : sin (2 * ((0 : ℕ) : ℝ) * x / (n : ℝ)) = 0 := by simp
  have htermn : sin (2 * (n : ℝ) * x / (n : ℝ)) = 2 * sin x * cos x := by
    have harg : 2 * (n : ℝ) * x / (n : ℝ) = 2 * x := by field_simp [hn0]
    rw [harg, sin_two_mul]
  rw [hterm0, htermn] at hfull
  linarith

private lemma strictConcaveOn_sin_zero_two_mul {x : ℝ} (hx : x ≤ π / 2) :
    StrictConcaveOn ℝ (Set.Icc 0 (2 * x)) sin :=
  strictConcaveOn_sin_Icc.subset (fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩) (convex_Icc 0 (2 * x))

/-- For `0 < x ≤ π / 2` and `n ≥ 2`,
`((n - 1) / n) * cot (x / (n + 1)) + (1 / n) * cot x < cot (x / n)`. -/
theorem cot_gt_of_le_pi_div_two {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) {n : ℕ} (hn : 2 ≤ n) :
    (((n : ℝ) - 1) / (n : ℝ)) * cot (x / ((n : ℝ) + 1)) + (1 / (n : ℝ)) * cot x <
      cot (x / (n : ℝ)) := by
  have h2x : (0 : ℝ) < 2 * x := by linarith
  have hconc := strictConcaveOn_sin_zero_two_mul hx
  have hB := lowerRiemannAvg_lt_succ h2x hconc.neg hn
  rw [lowerRiemannAvg_def, lowerRiemannAvg_def, Nat.add_sub_cancel] at hB
  simp only [Pi.neg_apply, sum_neg_distrib, mul_neg, neg_lt_neg_iff, sub_zero] at hB
  have hnode : ∀ k i : ℕ, unifNode 0 (2 * x) k i = 2 * (i : ℝ) * x / (k : ℝ) := fun k i ↦ by
    rw [unifNode_def]; ring
  simp_rw [hnode] at hB
  have hs1 := sum_sin_interior_eq hx0 hx hn
  have hs2 := sum_sin_interior_eq hx0 hx (n := n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hs2
  rw [hs1, hs2] at hB
  push_cast at hB
  have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  rw [hsub] at hB
  have hsin_pos : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hB1 : 1 / (n : ℝ) * ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) - sin x * cos x) <
      1 / ((n : ℝ) - 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) - sin x * cos x) := by
    have h1 : 2 * x / (n : ℝ) * ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) - sin x * cos x) =
        (2 * x) * (1 / (n : ℝ) * ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) - sin x * cos x)) := by
      ring
    have h2 : 2 * x / ((n : ℝ) - 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) - sin x * cos x) =
        (2 * x) * (1 / ((n : ℝ) - 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) - sin x * cos x)) := by
      ring
    rw [h1, h2] at hB
    exact lt_of_mul_lt_mul_left hB h2x.le
  have hB2 := mul_lt_mul_of_pos_left hB1 hnm1_pos
  have hR : ((n : ℝ) - 1) *
        (1 / ((n : ℝ) - 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) - sin x * cos x)) =
      (sin x) ^ 2 * cot (x / (n : ℝ)) - sin x * cos x := by
    field_simp [hnm1_pos.ne']
  rw [hR] at hB2
  have hcot_eq : sin x * cos x = (sin x) ^ 2 * cot x := by
    rw [cot_eq_cos_div_sin]; field_simp [hsin_pos.ne']
  rw [hcot_eq] at hB2
  have hfactor : (sin x) ^ 2 *
      ((((n : ℝ) - 1) / (n : ℝ)) * cot (x / ((n : ℝ) + 1)) + (1 / (n : ℝ)) * cot x) <
      (sin x) ^ 2 * cot (x / (n : ℝ)) := by
    have hL : ((n : ℝ) - 1) * (1 / (n : ℝ) * ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) -
          (sin x) ^ 2 * cot x)) =
        (sin x) ^ 2 * ((((n : ℝ) - 1) / (n : ℝ)) * cot (x / ((n : ℝ) + 1)) -
          (((n : ℝ) - 1) / (n : ℝ)) * cot x) := by ring
    rw [hL] at hB2
    have hadd : (sin x) ^ 2 * ((((n : ℝ) - 1) / (n : ℝ)) * cot (x / ((n : ℝ) + 1)) -
          (((n : ℝ) - 1) / (n : ℝ)) * cot x) + (sin x) ^ 2 * cot x =
        (sin x) ^ 2 * ((((n : ℝ) - 1) / (n : ℝ)) * cot (x / ((n : ℝ) + 1)) +
          (1 / (n : ℝ)) * cot x) := by
      field_simp [hn_pos.ne']; ring
    linarith
  exact lt_of_mul_lt_mul_left hfactor (sq_pos_of_pos hsin_pos).le

/-- For `0 < x ≤ π / 2` and `n ≥ 1`,
`cot (x / n) < ((n + 1) / (n + 2)) * cot (x / (n + 1)) - (1 / (n + 2)) * cot x`. -/
theorem cot_lt_of_le_pi_div_two {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) {n : ℕ} (hn : 1 ≤ n) :
    cot (x / (n : ℝ)) <
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) * cot (x / ((n : ℝ) + 1)) -
        (1 / ((n : ℝ) + 2)) * cot x := by
  have h2x : (0 : ℝ) < 2 * x := by linarith
  have hconc := strictConcaveOn_sin_zero_two_mul hx
  have hA := upperRiemannAvg_succ_lt h2x hconc.neg hn
  rw [upperRiemannAvg_def, upperRiemannAvg_def] at hA
  simp only [Pi.neg_apply, sum_neg_distrib, mul_neg, neg_lt_neg_iff, sub_zero] at hA
  have hnode : ∀ k i : ℕ, unifNode 0 (2 * x) k i = 2 * (i : ℝ) * x / (k : ℝ) := fun k i ↦ by
    rw [unifNode_def]; ring
  simp_rw [hnode] at hA
  rw [sum_sin_full_eq hx0 hx hn, sum_sin_full_eq hx0 hx (by omega : 1 ≤ n + 1)] at hA
  push_cast at hA
  have hsin_pos : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hA1 : 1 / ((n : ℝ) + 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) + sin x * cos x) <
      1 / ((n : ℝ) + 2) * ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) + sin x * cos x) := by
    have h1 : 2 * x / ((n : ℝ) + 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) + sin x * cos x) =
        (2 * x) * (1 / ((n : ℝ) + 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) + sin x * cos x)) := by
      ring
    have h2 : 2 * x / ((n : ℝ) + 1 + 1) *
          ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) + sin x * cos x) =
        (2 * x) * (1 / ((n : ℝ) + 2) *
          ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) + sin x * cos x)) := by
      ring
    rw [h1, h2] at hA
    exact lt_of_mul_lt_mul_left hA h2x.le
  have hA2 := mul_lt_mul_of_pos_left hA1 hn1_pos
  have hL : ((n : ℝ) + 1) *
        (1 / ((n : ℝ) + 1) * ((sin x) ^ 2 * cot (x / (n : ℝ)) + sin x * cos x)) =
      (sin x) ^ 2 * cot (x / (n : ℝ)) + sin x * cos x := by
    field_simp [hn1_pos.ne']
  rw [hL] at hA2
  have hcot_eq : sin x * cos x = (sin x) ^ 2 * cot x := by
    rw [cot_eq_cos_div_sin]; field_simp [hsin_pos.ne']
  rw [hcot_eq] at hA2
  have hfactor : (sin x) ^ 2 * cot (x / (n : ℝ)) <
      (sin x) ^ 2 *
        ((((n : ℝ) + 1) / ((n : ℝ) + 2)) * cot (x / ((n : ℝ) + 1)) -
          (1 / ((n : ℝ) + 2)) * cot x) := by
    have hR : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 2) * ((sin x) ^ 2 * cot (x / ((n : ℝ) + 1)) +
          (sin x) ^ 2 * cot x)) - (sin x) ^ 2 * cot x =
        (sin x) ^ 2 * ((((n : ℝ) + 1) / ((n : ℝ) + 2)) * cot (x / ((n : ℝ) + 1)) -
          (1 / ((n : ℝ) + 2)) * cot x) := by
      field_simp [hn2_pos.ne']; ring
    linarith
  exact lt_of_mul_lt_mul_left hfactor (sq_pos_of_pos hsin_pos).le

private lemma integral_sin_zero_two_mul (x : ℝ) :
    ∫ t in (0 : ℝ)..(2 * x), sin t = 2 * (sin x) ^ 2 := by
  rw [integral_sin, cos_zero, cos_two_mul']
  linarith [sin_sq_add_cos_sq x]

/-- For `0 < x ≤ π / 2` and `n ≥ 1`,
`(1 / (n + 1)) * (sin x * cot (x / n) + cos x) < sin x / x`. -/
theorem sin_div_gt_of_le_pi_div_two {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((n : ℝ) + 1)) * (sin x * cot (x / (n : ℝ)) + cos x) < sin x / x := by
  have h2x : (0 : ℝ) < 2 * x := by linarith
  have hconc := strictConcaveOn_sin_zero_two_mul hx
  have hup := integral_avg_lt_upperRiemannAvg h2x hconc.neg hn
  simp only [Pi.neg_apply, sum_neg_distrib, intervalIntegral.integral_neg, mul_neg,
    neg_lt_neg_iff, sub_zero] at hup
  have hnode : ∀ i : ℕ, unifNode 0 (2 * x) n i = 2 * (i : ℝ) * x / (n : ℝ) := fun i ↦ by
    rw [unifNode_def]; ring
  simp_rw [hnode] at hup
  rw [sum_sin_full_eq hx0 hx hn, integral_sin_zero_two_mul] at hup
  have hsin_pos : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hL : ((n : ℝ) + 1)⁻¹ * ((sin x) ^ 2 * cot (x / (n : ℝ)) + sin x * cos x) =
      sin x * ((1 / ((n : ℝ) + 1)) * (sin x * cot (x / (n : ℝ)) + cos x)) := by ring
  have hR : (2 * x)⁻¹ * (2 * (sin x) ^ 2) = sin x * (sin x / x) := by
    field_simp [hx0.ne']
  rw [hL, hR] at hup
  exact lt_of_mul_lt_mul_left hup hsin_pos.le

/-- For `0 < x ≤ π / 2` and `n ≥ 2`,
`sin x / x < (1 / (n - 1)) * (sin x * cot (x / n) - cos x)`. -/
theorem sin_div_lt_of_le_pi_div_two {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) {n : ℕ} (hn : 2 ≤ n) :
    sin x / x < (1 / ((n : ℝ) - 1)) * (sin x * cot (x / (n : ℝ)) - cos x) := by
  have h2x : (0 : ℝ) < 2 * x := by linarith
  have hconc := strictConcaveOn_sin_zero_two_mul hx
  have hlow := lowerRiemannAvg_lt_integral_avg h2x hconc.neg hn
  simp only [Pi.neg_apply, sum_neg_distrib, intervalIntegral.integral_neg, mul_neg,
    neg_lt_neg_iff, sub_zero] at hlow
  have hnode : ∀ i : ℕ, unifNode 0 (2 * x) n i = 2 * (i : ℝ) * x / (n : ℝ) := fun i ↦ by
    rw [unifNode_def]; ring
  simp_rw [hnode] at hlow
  rw [sum_sin_interior_eq hx0 hx hn, integral_sin_zero_two_mul] at hlow
  have hsin_pos : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hL : (2 * x)⁻¹ * (2 * (sin x) ^ 2) = sin x * (sin x / x) := by
    field_simp [hx0.ne']
  have hR : ((n : ℝ) - 1)⁻¹ * ((sin x) ^ 2 * cot (x / (n : ℝ)) - sin x * cos x) =
      sin x * ((1 / ((n : ℝ) - 1)) * (sin x * cot (x / (n : ℝ)) - cos x)) := by ring
  rw [hL, hR] at hlow
  exact lt_of_mul_lt_mul_left hlow hsin_pos.le

/-- Specializing `x = π / 2` gives `((n - 1) / n) * cot (π / (2 (n + 1))) < cot (π / (2 n))` for
`n ≥ 2` and `cot (π / (2 n)) < ((n + 1) / (n + 2)) * cot (π / (2 (n + 1)))` for `n ≥ 1`. -/
theorem cot_pi_div_two_mul_bounds :
    (∀ n : ℕ, 2 ≤ n →
      (((n : ℝ) - 1) / (n : ℝ)) * cot (π / (2 * ((n : ℝ) + 1))) < cot (π / (2 * (n : ℝ)))) ∧
    (∀ n : ℕ, 1 ≤ n →
      cot (π / (2 * (n : ℝ))) <
        (((n : ℝ) + 1) / ((n : ℝ) + 2)) * cot (π / (2 * ((n : ℝ) + 1)))) := by
  have hcot_pi2 : cot (π / 2) = 0 := by rw [cot_eq_cos_div_sin, cos_pi_div_two, zero_div]
  constructor
  · intro n hn
    have h := cot_gt_of_le_pi_div_two pi_div_two_pos le_rfl hn
    rw [hcot_pi2, mul_zero, add_zero, div_div, div_div] at h
    exact h
  · intro n hn
    have h := cot_lt_of_le_pi_div_two pi_div_two_pos le_rfl hn
    rw [hcot_pi2, mul_zero, sub_zero, div_div, div_div] at h
    exact h

end Theorem36

/-! ### 2. Remark 3.7: Rational Approximations and Asymptotics -/

section Remark37

private lemma tan_pi_div_two_mul_pos {x : ℝ} (hx : 1 < x) : 0 < tan (π / (2 * x)) := by
  have hpos : 0 < π / (2 * x) := div_pos pi_pos (by linarith)
  have hlt : π / (2 * x) < π / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [pi_pos]
  exact tan_pos_of_pos_of_lt_pi_div_two hpos hlt

private lemma cot_eq_tan_inv (y : ℝ) : cot y = (tan y)⁻¹ := by
  rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, inv_div]

/-- For all `k ≥ 2`,
`(k - 1) / k < tan (π / (2 (k + 1))) / tan (π / (2 k)) < (k + 1) / (k + 2)`. -/
theorem tan_pi_div_two_mul_ratio_bounds {k : ℕ} (hk : 2 ≤ k) :
    (((k : ℝ) - 1) / (k : ℝ)) <
        tan (π / (2 * ((k : ℝ) + 1))) / tan (π / (2 * (k : ℝ))) ∧
      tan (π / (2 * ((k : ℝ) + 1))) / tan (π / (2 * (k : ℝ))) <
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
  have hk1_gt1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith
  have ht1 : 0 < tan (π / (2 * (k : ℝ))) := tan_pi_div_two_mul_pos hk_gt1
  have ht2 : 0 < tan (π / (2 * ((k : ℝ) + 1))) := tan_pi_div_two_mul_pos hk1_gt1
  have hL := cot_pi_div_two_mul_bounds.1 k hk
  have hR := cot_pi_div_two_mul_bounds.2 k (by omega)
  rw [cot_eq_tan_inv, cot_eq_tan_inv] at hL hR
  constructor
  · rw [lt_div_iff₀ ht1]
    have hmul := mul_lt_mul_of_pos_right hL (mul_pos ht1 ht2)
    have h1 : (((k : ℝ) - 1) / (k : ℝ)) * (tan (π / (2 * ((k : ℝ) + 1))))⁻¹ *
        (tan (π / (2 * (k : ℝ))) * tan (π / (2 * ((k : ℝ) + 1)))) =
        (((k : ℝ) - 1) / (k : ℝ)) * tan (π / (2 * (k : ℝ))) := by field_simp [ht2.ne']
    have h2 : (tan (π / (2 * (k : ℝ))))⁻¹ *
        (tan (π / (2 * (k : ℝ))) * tan (π / (2 * ((k : ℝ) + 1)))) =
        tan (π / (2 * ((k : ℝ) + 1))) := by field_simp [ht1.ne']
    rw [h1, h2] at hmul; exact hmul
  · rw [div_lt_iff₀ ht1]
    have hmul := mul_lt_mul_of_pos_right hR (mul_pos ht1 ht2)
    have h1 : (tan (π / (2 * (k : ℝ))))⁻¹ *
        (tan (π / (2 * (k : ℝ))) * tan (π / (2 * ((k : ℝ) + 1)))) =
        tan (π / (2 * ((k : ℝ) + 1))) := by field_simp [ht1.ne']
    have h2 : (((k : ℝ) + 1) / ((k : ℝ) + 2)) * (tan (π / (2 * ((k : ℝ) + 1))))⁻¹ *
        (tan (π / (2 * (k : ℝ))) * tan (π / (2 * ((k : ℝ) + 1)))) =
        (((k : ℝ) + 1) / ((k : ℝ) + 2)) * tan (π / (2 * (k : ℝ))) := by
      calc (((k : ℝ) + 1) / ((k : ℝ) + 2)) * (tan (π / (2 * ((k : ℝ) + 1))))⁻¹ *
            (tan (π / (2 * (k : ℝ))) * tan (π / (2 * ((k : ℝ) + 1))))
          = (((k : ℝ) + 1) / ((k : ℝ) + 2)) * tan (π / (2 * (k : ℝ))) *
              ((tan (π / (2 * ((k : ℝ) + 1))))⁻¹ * tan (π / (2 * ((k : ℝ) + 1)))) := by ring
        _ = (((k : ℝ) + 1) / ((k : ℝ) + 2)) * tan (π / (2 * (k : ℝ))) := by
            rw [inv_mul_cancel₀ ht2.ne', mul_one]
    rw [h1, h2] at hmul; exact hmul

/-- For all `n ≥ 3`, `1 / (n - 1) < tan (π / (2 n)) < 3 / (n + 1)`. -/
theorem tan_pi_div_two_mul_bounds {n : ℕ} (hn : 3 ≤ n) :
    1 / ((n : ℝ) - 1) < tan (π / (2 * (n : ℝ))) ∧
      tan (π / (2 * (n : ℝ))) < 3 / ((n : ℝ) + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := tan_pi_div_two_mul_ratio_bounds (k := 2) le_rfl
    have htan4 : tan (π / (2 * ((2 : ℕ) : ℝ))) = 1 := by
      have harg : π / (2 * ((2 : ℕ) : ℝ)) = π / 4 := by push_cast; ring
      rw [harg, tan_pi_div_four]
    rw [htan4, div_one] at h
    norm_num at h ⊢
    exact h
  | succ m hm ih =>
    have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep := tan_pi_div_two_mul_ratio_bounds (k := m) (by omega)
    have ht_pos : 0 < tan (π / (2 * (m : ℝ))) := tan_pi_div_two_mul_pos (by linarith)
    have hL_step := (lt_div_iff₀ ht_pos).mp hstep.1
    have hR_step := (div_lt_iff₀ ht_pos).mp hstep.2
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_plus1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm_plus2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    push_cast
    constructor
    · have hmul := mul_lt_mul_of_pos_left ih.1 (div_pos hm1_pos hm_pos)
      calc 1 / ((m : ℝ) + 1 - 1)
          = (((m : ℝ) - 1) / (m : ℝ)) * (1 / ((m : ℝ) - 1)) := by
            have : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
            rw [this]; field_simp [hm_pos.ne', hm1_pos.ne']
        _ < (((m : ℝ) - 1) / (m : ℝ)) * tan (π / (2 * (m : ℝ))) := hmul
        _ < tan (π / (2 * ((m : ℝ) + 1))) := hL_step
    · have hmul := mul_lt_mul_of_pos_left ih.2 (div_pos hm_plus1_pos hm_plus2_pos)
      calc tan (π / (2 * ((m : ℝ) + 1)))
          < (((m : ℝ) + 1) / ((m : ℝ) + 2)) * tan (π / (2 * (m : ℝ))) := hR_step
        _ < (((m : ℝ) + 1) / ((m : ℝ) + 2)) * (3 / ((m : ℝ) + 1)) := hmul
        _ = 3 / ((m : ℝ) + 1 + 1) := by
            have : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
            rw [this]; field_simp [hm_plus1_pos.ne', hm_plus2_pos.ne']

private lemma double_angle_identities_of_gt_two {x : ℝ} (hx : 2 < x) :
    cos (π / x) = (1 - tan (π / (2 * x)) ^ 2) / (1 + tan (π / (2 * x)) ^ 2) ∧
      sin (π / x) = 2 * tan (π / (2 * x)) / (1 + tan (π / (2 * x)) ^ 2) ∧
      tan (π / x) = 2 * tan (π / (2 * x)) / (1 - tan (π / (2 * x)) ^ 2) := by
  set t := tan (π / (2 * x))
  have hcos_half_pos : 0 < cos (π / (2 * x)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [div_pos pi_pos (show (0 : ℝ) < 2 * x by linarith), pi_pos]
    · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [pi_pos]
  have h2arg : π / x = 2 * (π / (2 * x)) := by ring
  have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
  have hpyth : (cos (π / (2 * x))) ^ 2 + (sin (π / (2 * x))) ^ 2 = 1 := by
    linarith [sin_sq_add_cos_sq (π / (2 * x))]
  have hcos_eq : cos (π / x) = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [h2arg, cos_two_mul, eq_div_iff h1t2_pos.ne']
    have htan_def : t = sin (π / (2 * x)) / cos (π / (2 * x)) := tan_eq_sin_div_cos _
    rw [htan_def]; field_simp [hcos_half_pos.ne']; nlinarith [hpyth]
  have hsin_eq : sin (π / x) = 2 * t / (1 + t ^ 2) := by
    rw [h2arg, sin_two_mul, eq_div_iff h1t2_pos.ne']
    have htan_def : t = sin (π / (2 * x)) / cos (π / (2 * x)) := tan_eq_sin_div_cos _
    rw [htan_def]; field_simp [hcos_half_pos.ne']; rw [hpyth, mul_one]
  have htan_eq : tan (π / x) = 2 * t / (1 - t ^ 2) := by
    rw [tan_eq_sin_div_cos, hsin_eq, hcos_eq, div_div_div_cancel_right₀ h1t2_pos.ne']
  exact ⟨hcos_eq, hsin_eq, htan_eq⟩

private lemma tan_rational_bounds_of_tan_half {x : ℝ} (hx : 2 < x)
    (htan : 1 / (x - 1) < tan (π / (2 * x)) ∧ tan (π / (2 * x)) < 3 / (x + 1)) :
    2 * (x - 1) / (x * (x - 2)) < tan (π / x) ∧
      tan (π / x) < 6 * (x + 1) / ((x + 4) * (x - 2)) := by
  set t := tan (π / (2 * x))
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hxm2 : 0 < x - 2 := by linarith
  have hxp1 : 0 < x + 1 := by linarith
  have hxp4 : 0 < x + 4 := by linarith
  have ht_pos : 0 < t := lt_trans (one_div_pos.mpr hxm1) htan.1
  have ht_lt1 : t < 1 := lt_trans htan.2 (by rw [div_lt_one hxp1]; linarith)
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have ht_sq_gt : (1 / (x - 1)) ^ 2 < t ^ 2 :=
    sq_lt_sq' (by linarith [one_div_pos.mpr hxm1]) htan.1
  have ht_sq_lt : t ^ 2 < (3 / (x + 1)) ^ 2 :=
    sq_lt_sq' (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hxp1]) htan.2
  have hden_lo_pos : 0 < 1 - (3 / (x + 1)) ^ 2 := by
    rw [sub_pos, div_pow, div_lt_one (sq_pos_of_pos hxp1)]; nlinarith
  have hden_hi_pos : 0 < 1 - (1 / (x - 1)) ^ 2 := by
    rw [sub_pos, div_pow, div_lt_one (sq_pos_of_pos hxm1)]; nlinarith
  rw [(double_angle_identities_of_gt_two hx).2.2]
  constructor
  · have hstep : 2 * (1 / (x - 1)) / (1 - (1 / (x - 1)) ^ 2) < 2 * t / (1 - t ^ 2) := by
      rw [div_lt_div_iff₀ hden_hi_pos h1mt2_pos]
      have h1 : 2 * (1 / (x - 1)) * (1 - t ^ 2) < 2 * t * (1 - t ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith [htan.1]) h1mt2_pos
      have h2 : 2 * t * (1 - t ^ 2) < 2 * t * (1 - (1 / (x - 1)) ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      exact h1.trans h2
    have halg : 2 * (1 / (x - 1)) / (1 - (1 / (x - 1)) ^ 2) = 2 * (x - 1) / (x * (x - 2)) := by
      rw [div_eq_div_iff hden_hi_pos.ne' (mul_pos hx0 hxm2).ne']
      field_simp [hxm1.ne']; ring
    rwa [halg] at hstep
  · have hstep : 2 * t / (1 - t ^ 2) < 2 * (3 / (x + 1)) / (1 - (3 / (x + 1)) ^ 2) := by
      rw [div_lt_div_iff₀ h1mt2_pos hden_lo_pos]
      have h1 : 2 * t * (1 - (3 / (x + 1)) ^ 2) < 2 * (3 / (x + 1)) * (1 - (3 / (x + 1)) ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith [htan.2]) hden_lo_pos
      have h2 : 2 * (3 / (x + 1)) * (1 - (3 / (x + 1)) ^ 2) < 2 * (3 / (x + 1)) * (1 - t ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      exact h1.trans h2
    have halg : 2 * (3 / (x + 1)) / (1 - (3 / (x + 1)) ^ 2) =
        6 * (x + 1) / ((x + 4) * (x - 2)) := by
      rw [div_eq_div_iff hden_lo_pos.ne' (mul_pos hxp4 hxm2).ne']
      field_simp [hxp1.ne']; ring
    rwa [halg] at hstep

private lemma cos_sin_rational_bounds_of_tan_half {x : ℝ} (hx : 2 < x)
    (htan : 1 / (x - 1) < tan (π / (2 * x)) ∧ tan (π / (2 * x)) < 3 / (x + 1)) :
    ((x - 2) * (x + 4) / (x ^ 2 + 2 * x + 10) < cos (π / x) ∧
        cos (π / x) < x * (x - 2) / (x ^ 2 - 2 * x + 2)) ∧
    (2 * (x + 1) ^ 2 / ((x - 1) * (x ^ 2 + 2 * x + 10)) < sin (π / x) ∧
        sin (π / x) < 6 * (x - 1) ^ 2 / ((x + 1) * (x ^ 2 - 2 * x + 2))) := by
  set t := tan (π / (2 * x))
  have hxm1 : 0 < x - 1 := by linarith
  have hxp1 : 0 < x + 1 := by linarith
  have ht_pos : 0 < t := lt_trans (one_div_pos.mpr hxm1) htan.1
  have h1t2_pos : 0 < 1 + t ^ 2 := by positivity
  have ht_sq_gt : (1 / (x - 1)) ^ 2 < t ^ 2 :=
    sq_lt_sq' (by linarith [one_div_pos.mpr hxm1]) htan.1
  have ht_sq_lt : t ^ 2 < (3 / (x + 1)) ^ 2 :=
    sq_lt_sq' (by linarith [div_pos (by norm_num : (0 : ℝ) < 3) hxp1]) htan.2
  have hq1_pos : 0 < x ^ 2 + 2 * x + 10 := by nlinarith
  have hq2_pos : 0 < x ^ 2 - 2 * x + 2 := by nlinarith
  obtain ⟨hcos_eq, hsin_eq, _⟩ := double_angle_identities_of_gt_two hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hcos_eq]
    have hstep : (1 - (3 / (x + 1)) ^ 2) / (1 + (3 / (x + 1)) ^ 2) < (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) h1t2_pos]; linarith
    have halg : (1 - (3 / (x + 1)) ^ 2) / (1 + (3 / (x + 1)) ^ 2) =
        (x - 2) * (x + 4) / (x ^ 2 + 2 * x + 10) := by
      rw [div_eq_div_iff (by positivity) hq1_pos.ne']
      field_simp [hxp1.ne']; ring
    rwa [halg] at hstep
  · rw [hcos_eq]
    have hstep : (1 - t ^ 2) / (1 + t ^ 2) < (1 - (1 / (x - 1)) ^ 2) / (1 + (1 / (x - 1)) ^ 2) := by
      rw [div_lt_div_iff₀ h1t2_pos (by positivity)]; linarith
    have halg : (1 - (1 / (x - 1)) ^ 2) / (1 + (1 / (x - 1)) ^ 2) =
        x * (x - 2) / (x ^ 2 - 2 * x + 2) := by
      rw [div_eq_div_iff (by positivity) hq2_pos.ne']
      field_simp [hxm1.ne']; ring
    rwa [halg] at hstep
  · rw [hsin_eq]
    have hstep : 2 * (1 / (x - 1)) / (1 + (3 / (x + 1)) ^ 2) < 2 * t / (1 + t ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) h1t2_pos]
      have h1 : 2 * (1 / (x - 1)) * (1 + t ^ 2) < 2 * t * (1 + t ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith [htan.1]) h1t2_pos
      have h2 : 2 * t * (1 + t ^ 2) < 2 * t * (1 + (3 / (x + 1)) ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      exact h1.trans h2
    have halg : 2 * (1 / (x - 1)) / (1 + (3 / (x + 1)) ^ 2) =
        2 * (x + 1) ^ 2 / ((x - 1) * (x ^ 2 + 2 * x + 10)) := by
      rw [div_eq_div_iff (by positivity) (mul_pos hxm1 hq1_pos).ne']
      field_simp [hxm1.ne', hxp1.ne']; ring
    rwa [halg] at hstep
  · rw [hsin_eq]
    have hstep : 2 * t / (1 + t ^ 2) < 2 * (3 / (x + 1)) / (1 + (1 / (x - 1)) ^ 2) := by
      rw [div_lt_div_iff₀ h1t2_pos (by positivity)]
      have h1 : 2 * t * (1 + (1 / (x - 1)) ^ 2) < 2 * (3 / (x + 1)) * (1 + (1 / (x - 1)) ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith [htan.2]) (by positivity)
      have h2 : 2 * (3 / (x + 1)) * (1 + (1 / (x - 1)) ^ 2) < 2 * (3 / (x + 1)) * (1 + t ^ 2) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      exact h1.trans h2
    have halg : 2 * (3 / (x + 1)) / (1 + (1 / (x - 1)) ^ 2) =
        6 * (x - 1) ^ 2 / ((x + 1) * (x ^ 2 - 2 * x + 2)) := by
      rw [div_eq_div_iff (by positivity) (mul_pos hxp1 hq2_pos).ne']
      field_simp [hxp1.ne', hxm1.ne']; ring
    rwa [halg] at hstep

private lemma trig_rational_bounds_of_tan_half {x : ℝ} (hx : 2 < x)
    (htan : 1 / (x - 1) < tan (π / (2 * x)) ∧ tan (π / (2 * x)) < 3 / (x + 1)) :
    (2 * (x - 1) / (x * (x - 2)) < tan (π / x) ∧
        tan (π / x) < 6 * (x + 1) / ((x + 4) * (x - 2))) ∧
    ((x - 2) * (x + 4) / (x ^ 2 + 2 * x + 10) < cos (π / x) ∧
        cos (π / x) < x * (x - 2) / (x ^ 2 - 2 * x + 2)) ∧
    (2 * (x + 1) ^ 2 / ((x - 1) * (x ^ 2 + 2 * x + 10)) < sin (π / x) ∧
        sin (π / x) < 6 * (x - 1) ^ 2 / ((x + 1) * (x ^ 2 - 2 * x + 2))) :=
  ⟨tan_rational_bounds_of_tan_half hx htan, cos_sin_rational_bounds_of_tan_half hx htan⟩

/-- Rational approximations for `tan (π / n)` when `n ≥ 3`:
`2(n - 1) / (n (n - 2)) < tan (π / n) < 6 (n + 1) / ((n + 4) (n - 2))`. -/
theorem tan_pi_div_nat_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) < tan (π / (n : ℝ)) ∧
      tan (π / (n : ℝ)) < 6 * ((n : ℝ) + 1) / (((n : ℝ) + 4) * ((n : ℝ) - 2)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (trig_rational_bounds_of_tan_half (by linarith) (tan_pi_div_two_mul_bounds hn)).1

/-- Rational approximations for `cos (π / n)` when `n ≥ 3`:
`(n - 2)(n + 4) / (n^2 + 2n + 10) < cos (π / n) < n (n - 2) / (n^2 - 2n + 2)`. -/
theorem cos_pi_div_nat_bounds {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10) < cos (π / (n : ℝ)) ∧
      cos (π / (n : ℝ)) < (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (trig_rational_bounds_of_tan_half (by linarith) (tan_pi_div_two_mul_bounds hn)).2.1

/-- Rational approximations for `sin (π / n)` when `n ≥ 3`:
`2 (n + 1)^2 / ((n - 1)(n^2 + 2n + 10)) < sin (π / n) < 6 (n - 1)^2 / ((n + 1)(n^2 - 2n + 2))`. -/
theorem sin_pi_div_nat_bounds {n : ℕ} (hn : 3 ≤ n) :
    2 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10)) <
        sin (π / (n : ℝ)) ∧
      sin (π / (n : ℝ)) <
        6 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (trig_rational_bounds_of_tan_half (by linarith) (tan_pi_div_two_mul_bounds hn)).2.2

/-- Asymptotic error estimate `tan (π / n) - 2(n - 1) / (n (n - 2)) = O(1 / n)` as `n → ∞`. -/
theorem tan_pi_div_nat_isBigO :
    (fun n : ℕ ↦ tan (π / (n : ℝ)) - 2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2))) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨8, eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := tan_pi_div_nat_bounds hn
  have hdiff_pos : 0 < tan (π / (n : ℝ)) - 2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) :=
    sub_pos.mpr h.1
  have hden_pos : 0 < (n : ℝ) ^ 2 + 2 * (n : ℝ) - 8 := by nlinarith
  have hgap : 6 * ((n : ℝ) + 1) / (((n : ℝ) + 4) * ((n : ℝ) - 2)) -
        2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) =
      (1 / (n : ℝ)) * ((4 * (n : ℝ) ^ 2 + 8) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 8)) := by
    have h1 : (n : ℝ) ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (n : ℝ) + 4 ≠ 0 := by linarith
    rw [one_div_mul_eq_div, div_div, div_sub_div _ _ (mul_ne_zero h3 h2) (mul_ne_zero h1 h2),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h3 h2) (mul_ne_zero h1 h2))
        (mul_ne_zero hden_pos.ne' h1)]
    ring
  have hfrac_le : (4 * (n : ℝ) ^ 2 + 8) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 8) ≤ 8 := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  rw [Real.norm_of_nonneg hdiff_pos.le, Real.norm_of_nonneg (by positivity)]
  have hlt : tan (π / (n : ℝ)) - 2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2)) ≤
      (1 / (n : ℝ)) * ((4 * (n : ℝ) ^ 2 + 8) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 8)) := by
    linarith [h.2, hgap]
  calc tan (π / (n : ℝ)) - 2 * ((n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 2))
      ≤ (1 / (n : ℝ)) * ((4 * (n : ℝ) ^ 2 + 8) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) - 8)) := hlt
    _ ≤ (1 / (n : ℝ)) * 8 := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    _ = 8 * (1 / (n : ℝ)) := by ring

/-- Asymptotic error estimate `cos (π / n) - (n - 2)(n + 4) / (n^2 + 2n + 10) = O(1 / n^2)` as
`n → ∞`. -/
theorem cos_pi_div_nat_isBigO :
    (fun n : ℕ ↦ cos (π / (n : ℝ)) -
        ((n : ℝ) - 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10)) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) := by
  rw [isBigO_iff]
  refine ⟨16, eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := cos_pi_div_nat_bounds hn
  have hdiff_pos : 0 < cos (π / (n : ℝ)) -
      ((n : ℝ) - 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10) := sub_pos.mpr h.1
  have hden_pos : 0 < (n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 20 := by
    have hfac : ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10) =
        (n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 20 := by ring
    rw [← hfac]; nlinarith
  have hgap : (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) -
        ((n : ℝ) - 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10) =
      (1 / ((n : ℝ) ^ 2)) *
        ((16 * (n : ℝ) ^ 4 - 40 * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2) /
          ((n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 20)) := by
    have h1 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have h2 : (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 ≠ 0 := by nlinarith
    have h3 : (n : ℝ) ^ 2 + 2 * (n : ℝ) + 10 ≠ 0 := by nlinarith
    rw [one_div_mul_eq_div, div_div, div_sub_div _ _ h2 h3,
      div_eq_div_iff (mul_ne_zero h2 h3) (mul_ne_zero hden_pos.ne' h1)]
    ring
  have hfrac_le : (16 * (n : ℝ) ^ 4 - 40 * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2) /
      ((n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 20) ≤ 16 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg ((n : ℝ) - 3), sq_nonneg (n : ℝ)]
  rw [Real.norm_of_nonneg hdiff_pos.le, Real.norm_of_nonneg (by positivity)]
  have hlt : cos (π / (n : ℝ)) -
      ((n : ℝ) - 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10) ≤
      (1 / ((n : ℝ) ^ 2)) *
        ((16 * (n : ℝ) ^ 4 - 40 * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2) /
          ((n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 20)) := by linarith [h.2, hgap]
  calc _ ≤ (1 / ((n : ℝ) ^ 2)) *
          ((16 * (n : ℝ) ^ 4 - 40 * (n : ℝ) ^ 3 + 16 * (n : ℝ) ^ 2) /
            ((n : ℝ) ^ 4 + 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 20)) := hlt
    _ ≤ (1 / ((n : ℝ) ^ 2)) * 16 := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    _ = 16 * (1 / ((n : ℝ) ^ 2)) := by ring

/-- Asymptotic error estimate `sin (π / n) - 2 (n + 1)^2 / ((n - 1)(n^2 + 2n + 10)) = O(1 / n)` as
`n → ∞`. -/
theorem sin_pi_div_nat_isBigO :
    (fun n : ℕ ↦ sin (π / (n : ℝ)) -
        2 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10))) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨8, eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := sin_pi_div_nat_bounds hn
  have hdiff_pos : 0 < sin (π / (n : ℝ)) -
      2 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10)) := sub_pos.mpr h.1
  have hfac : ((n : ℝ) + 1) * ((n : ℝ) - 1) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) *
        ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10) =
      (n : ℝ) ^ 6 + 7 * (n : ℝ) ^ 4 - 16 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 +
        16 * (n : ℝ) - 20 := by ring
  have hden_pos : 0 < (n : ℝ) ^ 6 + 7 * (n : ℝ) ^ 4 - 16 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 +
      16 * (n : ℝ) - 20 := by
    rw [← hfac]
    have hp1 : 0 < (n : ℝ) + 1 := by linarith
    have hp2 : 0 < (n : ℝ) - 1 := by linarith
    have hp3 : 0 < (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 := by nlinarith
    have hp4 : 0 < (n : ℝ) ^ 2 + 2 * (n : ℝ) + 10 := by nlinarith
    positivity
  have hgap : 6 * ((n : ℝ) - 1) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2)) -
        2 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10)) =
      (1 / (n : ℝ)) *
        ((4 * (n : ℝ) ^ 6 - 8 * (n : ℝ) ^ 5 + 44 * (n : ℝ) ^ 4 - 152 * (n : ℝ) ^ 3 +
          160 * (n : ℝ) ^ 2 - 64 * (n : ℝ)) /
          ((n : ℝ) ^ 6 + 7 * (n : ℝ) ^ 4 - 16 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 +
            16 * (n : ℝ) - 20)) := by
    have h1 : (n : ℝ) ≠ 0 := by linarith
    have h2 : ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) ≠ 0 := by nlinarith
    have h3 : ((n : ℝ) - 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10) ≠ 0 := by nlinarith
    rw [one_div_mul_eq_div, div_div, div_sub_div _ _ h2 h3,
      div_eq_div_iff (mul_ne_zero h2 h3) (mul_ne_zero hden_pos.ne' h1)]
    ring
  have hfrac_le : (4 * (n : ℝ) ^ 6 - 8 * (n : ℝ) ^ 5 + 44 * (n : ℝ) ^ 4 - 152 * (n : ℝ) ^ 3 +
        160 * (n : ℝ) ^ 2 - 64 * (n : ℝ)) /
      ((n : ℝ) ^ 6 + 7 * (n : ℝ) ^ 4 - 16 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 +
        16 * (n : ℝ) - 20) ≤ 8 := by
    rw [div_le_iff₀ hden_pos]
    have ht : 0 ≤ (n : ℝ) - 3 := by linarith
    have hpoly : 8 * ((n : ℝ) ^ 6 + 7 * (n : ℝ) ^ 4 - 16 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 +
          16 * (n : ℝ) - 20) -
        (4 * (n : ℝ) ^ 6 - 8 * (n : ℝ) ^ 5 + 44 * (n : ℝ) ^ 4 - 152 * (n : ℝ) ^ 3 +
          160 * (n : ℝ) ^ 2 - 64 * (n : ℝ)) =
        4 * ((n : ℝ) - 3) ^ 6 + 80 * ((n : ℝ) - 3) ^ 5 + 672 * ((n : ℝ) - 3) ^ 4 +
          3048 * ((n : ℝ) - 3) ^ 3 + 7820 * ((n : ℝ) - 3) ^ 2 + 10824 * ((n : ℝ) - 3) + 6320 := by
      ring
    nlinarith [pow_nonneg ht 6, pow_nonneg ht 5, pow_nonneg ht 4, pow_nonneg ht 3, pow_nonneg ht 2]
  rw [Real.norm_of_nonneg hdiff_pos.le, Real.norm_of_nonneg (by positivity)]
  have hlt : sin (π / (n : ℝ)) -
      2 * ((n : ℝ) + 1) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) ^ 2 + 2 * (n : ℝ) + 10)) ≤
      (1 / (n : ℝ)) *
        ((4 * (n : ℝ) ^ 6 - 8 * (n : ℝ) ^ 5 + 44 * (n : ℝ) ^ 4 - 152 * (n : ℝ) ^ 3 +
          160 * (n : ℝ) ^ 2 - 64 * (n : ℝ)) /
          ((n : ℝ) ^ 6 + 7 * (n : ℝ) ^ 4 - 16 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 +
            16 * (n : ℝ) - 20)) := by linarith [h.2, hgap]
  calc _ ≤ (1 / (n : ℝ)) *
          ((4 * (n : ℝ) ^ 6 - 8 * (n : ℝ) ^ 5 + 44 * (n : ℝ) ^ 4 - 152 * (n : ℝ) ^ 3 +
            160 * (n : ℝ) ^ 2 - 64 * (n : ℝ)) /
            ((n : ℝ) ^ 6 + 7 * (n : ℝ) ^ 4 - 16 * (n : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 +
              16 * (n : ℝ) - 20)) := hlt
    _ ≤ (1 / (n : ℝ)) * 8 := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    _ = 8 * (1 / (n : ℝ)) := by ring

end Remark37

/-! ### 3. Resolution of the Closing Conjecture for Real `x > 2` -/

section ConjectureResolution

private lemma cos_pos_on_Icc_pi_div_four :
    ∀ t ∈ Set.Icc (0 : ℝ) (π / 4), 0 < cos t := fun t ht ↦
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩

private lemma continuousOn_tan_Icc_pi_div_four : ContinuousOn tan (Set.Icc (0 : ℝ) (π / 4)) := by
  have heq : tan = fun t ↦ sin t / cos t := by ext t; exact tan_eq_sin_div_cos t
  rw [heq]
  exact continuousOn_sin.div continuousOn_cos fun t ht ↦ (cos_pos_on_Icc_pi_div_four t ht).ne'

private lemma tan_gt_on_Ioo_pi_div_four {θ : ℝ} (hθ0 : 0 < θ) (hθ_lt : θ < π / 4) :
    2 * θ < (π - 2 * θ) * tan θ := by
  let f : ℝ → ℝ := fun t ↦ (π - 2 * t) * tan t - 2 * t
  have hf_cont : ContinuousOn f (Set.Icc 0 (π / 4)) :=
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      continuousOn_tan_Icc_pi_div_four).sub (continuousOn_const.mul continuousOn_id)
  have hf_deriv1 : ∀ t ∈ Set.Ioo (0 : ℝ) (π / 4),
      HasDerivAt f (-2 * tan t + (π - 2 * t) / (cos t) ^ 2 - 2) t := by
    intro t ht
    have hc : cos t ≠ 0 := (cos_pos_on_Icc_pi_div_four t ⟨ht.1.le, ht.2.le⟩).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ π - 2 * s) (0 - 2 * 1) t :=
      (hasDerivAt_const t π).fun_sub ((hasDerivAt_id' t).const_mul 2)
    have h2 : HasDerivAt tan (1 / (cos t) ^ 2) t := hasDerivAt_tan hc
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
    have htot := (h1.fun_mul h2).fun_sub h3
    convert htot using 1; ring
  have hf_deriv2 : ∀ t ∈ Set.Ioo (0 : ℝ) (π / 4),
      deriv^[2] f t = 2 / (cos t) ^ 2 * ((π - 2 * t) * tan t - 2) := by
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hfeq : ∀ᶠ s in 𝓝 t, deriv f s = -2 * tan s + (π - 2 * s) / (cos s) ^ 2 - 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hf_deriv1 s hs).deriv
    rw [Filter.EventuallyEq.deriv_eq hfeq]
    have hc : cos t ≠ 0 := (cos_pos_on_Icc_pi_div_four t ⟨ht.1.le, ht.2.le⟩).ne'
    have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * tan s) (-2 * (1 / (cos t) ^ 2)) t :=
      (hasDerivAt_tan hc).const_mul (-2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (π - 2 * s) / (cos s) ^ 2)
        (((0 - 2 * 1) * (cos t) ^ 2 - (π - 2 * t) * ((2 : ℕ) * (cos t) ^ (2 - 1) * (-sin t))) /
          ((cos t) ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ π - 2 * s) (0 - 2 * 1) t :=
        (hasDerivAt_const t π).fun_sub ((hasDerivAt_id' t).const_mul 2)
      have hden : HasDerivAt (fun s : ℝ ↦ (cos s) ^ 2)
          ((2 : ℕ) * (cos t) ^ (2 - 1) * (-sin t)) t := (hasDerivAt_cos t).fun_pow 2
      exact hnum.fun_div hden (pow_ne_zero 2 hc)
    have htot := (hd1.fun_add hd2).fun_sub (hasDerivAt_const t (2 : ℝ))
    rw [htot.deriv, tan_eq_sin_div_cos]
    field_simp [hc]
    ring
  have hf_conc : StrictConcaveOn ℝ (Set.Icc 0 (π / 4)) f := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (π / 4)) hf_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [hf_deriv2 t ht]
    have hc_pos : 0 < cos t := cos_pos_on_Icc_pi_div_four t ⟨ht.1.le, ht.2.le⟩
    have hcos_ge : (7 : ℝ) / 10 < cos t := by
      have hanti : cos (π / 4) ≤ cos t :=
        strictAntiOn_cos.antitoneOn ⟨ht.1.le, by linarith [ht.2, pi_pos]⟩
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ht.2.le
      rw [cos_pi_div_four] at hanti
      have hsqrt : (7 : ℝ) / 5 < sqrt 2 := by rw [lt_sqrt (by norm_num)]; norm_num
      linarith
    have hsin_le : sin t ≤ t := sin_le ht.1.le
    have htan_bound : tan t < (10 / 7 : ℝ) * t := by
      rw [tan_eq_sin_div_cos, div_lt_iff₀ hc_pos]
      have h2 : t < (10 / 7 : ℝ) * t * cos t := by nlinarith [ht.1]
      linarith
    have hpi_lt : π < 3.15 := pi_lt_d2
    have hquad : (π - 2 * t) * ((10 / 7 : ℝ) * t) < 2 := by
      have hsq : 0 ≤ (t - π / 4) ^ 2 := sq_nonneg _
      have hmax : (π - 2 * t) * t ≤ π ^ 2 / 8 := by nlinarith
      nlinarith [pi_pos]
    have hneg : (π - 2 * t) * tan t - 2 < 0 := by
      have hpos_coeff : 0 < π - 2 * t := by linarith [ht.2, pi_pos]
      nlinarith [mul_lt_mul_of_pos_left htan_bound hpos_coeff]
    exact mul_neg_of_pos_of_neg (div_pos two_pos (sq_pos_of_pos hc_pos)) hneg
  have hf0 : f 0 = 0 := by simp [f]
  have hf4 : f (π / 4) = 0 := by simp [f, tan_pi_div_four]; ring
  have hw1 : 0 < 1 - 4 * θ / π := by rw [sub_pos, div_lt_one pi_pos]; linarith
  have hw2 : 0 < 4 * θ / π := div_pos (by linarith) pi_pos
  have hw_sum : (1 - 4 * θ / π) + 4 * θ / π = 1 := by ring
  have hcomb : (1 - 4 * θ / π) • (0 : ℝ) + (4 * θ / π) • (π / 4) = θ := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [pi_pos.ne']
  have hfθ_pos : 0 < f θ := by
    have h := hf_conc.2 ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩
      (by linarith [pi_pos] : (0 : ℝ) ≠ π / 4) hw1 hw2 hw_sum
    rw [hcomb, hf0, hf4] at h
    simpa using h
  simp only [f] at hfθ_pos
  linarith

private lemma tan_lt_on_Ioo_pi_div_four {θ : ℝ} (hθ0 : 0 < θ) (hθ_lt : θ < π / 4) :
    (π + 2 * θ) * tan θ < 6 * θ := by
  let g : ℝ → ℝ := fun t ↦ 6 * t - (π + 2 * t) * tan t
  have hg_cont : ContinuousOn g (Set.Icc 0 (π / 4)) :=
    (continuousOn_const.mul continuousOn_id).sub
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul
        continuousOn_tan_Icc_pi_div_four)
  have hg_deriv1 : ∀ t ∈ Set.Ioo (0 : ℝ) (π / 4),
      HasDerivAt g (6 - 2 * tan t - (π + 2 * t) / (cos t) ^ 2) t := by
    intro t ht
    have hc : cos t ≠ 0 := (cos_pos_on_Icc_pi_div_four t ⟨ht.1.le, ht.2.le⟩).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ 6 * s) (6 * 1) t := (hasDerivAt_id' t).const_mul 6
    have h2 : HasDerivAt (fun s : ℝ ↦ π + 2 * s) (0 + 2 * 1) t :=
      (hasDerivAt_const t π).fun_add ((hasDerivAt_id' t).const_mul 2)
    have h3 : HasDerivAt tan (1 / (cos t) ^ 2) t := hasDerivAt_tan hc
    have htot := h1.fun_sub (h2.fun_mul h3)
    convert htot using 1; ring
  have hg_deriv2 : ∀ t ∈ Set.Ioo (0 : ℝ) (π / 4),
      deriv^[2] g t = -(4 + 2 * (π + 2 * t) * tan t) / (cos t) ^ 2 := by
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hgeq : ∀ᶠ s in 𝓝 t, deriv g s = 6 - 2 * tan s - (π + 2 * s) / (cos s) ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hg_deriv1 s hs).deriv
    rw [Filter.EventuallyEq.deriv_eq hgeq]
    have hc : cos t ≠ 0 := (cos_pos_on_Icc_pi_div_four t ⟨ht.1.le, ht.2.le⟩).ne'
    have hd1 : HasDerivAt (fun s : ℝ ↦ 6 - 2 * tan s) (0 - 2 * (1 / (cos t) ^ 2)) t :=
      (hasDerivAt_const t (6 : ℝ)).fun_sub ((hasDerivAt_tan hc).const_mul 2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (π + 2 * s) / (cos s) ^ 2)
        (((0 + 2 * 1) * (cos t) ^ 2 - (π + 2 * t) * ((2 : ℕ) * (cos t) ^ (2 - 1) * (-sin t))) /
          ((cos t) ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ π + 2 * s) (0 + 2 * 1) t :=
        (hasDerivAt_const t π).fun_add ((hasDerivAt_id' t).const_mul 2)
      have hden : HasDerivAt (fun s : ℝ ↦ (cos s) ^ 2)
          ((2 : ℕ) * (cos t) ^ (2 - 1) * (-sin t)) t := (hasDerivAt_cos t).fun_pow 2
      exact hnum.fun_div hden (pow_ne_zero 2 hc)
    have htot := hd1.fun_sub hd2
    rw [htot.deriv, tan_eq_sin_div_cos]
    field_simp [hc]
    ring
  have hg_conc : StrictConcaveOn ℝ (Set.Icc 0 (π / 4)) g := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 (π / 4)) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [hg_deriv2 t ht]
    have hc_pos : 0 < cos t := cos_pos_on_Icc_pi_div_four t ⟨ht.1.le, ht.2.le⟩
    have ht_pos : 0 < tan t := tan_pos_of_pos_of_lt_pi_div_two ht.1 (by linarith [ht.2, pi_pos])
    have hnum : 0 < 4 + 2 * (π + 2 * t) * tan t := by
      have h1 : 0 < π + 2 * t := by linarith [ht.1, pi_pos]
      positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (sq_pos_of_pos hc_pos)
  have hg0 : g 0 = 0 := by simp [g]
  have hg4 : g (π / 4) = 0 := by simp [g, tan_pi_div_four]; ring
  have hw1 : 0 < 1 - 4 * θ / π := by rw [sub_pos, div_lt_one pi_pos]; linarith
  have hw2 : 0 < 4 * θ / π := div_pos (by linarith) pi_pos
  have hw_sum : (1 - 4 * θ / π) + 4 * θ / π = 1 := by ring
  have hcomb : (1 - 4 * θ / π) • (0 : ℝ) + (4 * θ / π) • (π / 4) = θ := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [pi_pos.ne']
  have hgθ_pos : 0 < g θ := by
    have h := hg_conc.2 ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩
      (by linarith [pi_pos] : (0 : ℝ) ≠ π / 4) hw1 hw2 hw_sum
    rw [hcomb, hg0, hg4] at h
    simpa using h
  simp only [g] at hgθ_pos
  linarith

/-- For every real `x > 2`, `1 / (x - 1) < tan (π / (2 x)) < 3 / (x + 1)`. -/
theorem tan_pi_div_two_mul_real_bounds {x : ℝ} (hx : 2 < x) :
    1 / (x - 1) < tan (π / (2 * x)) ∧ tan (π / (2 * x)) < 3 / (x + 1) := by
  set θ := π / (2 * x)
  have hθ0 : 0 < θ := div_pos pi_pos (by linarith)
  have hθ_lt : θ < π / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [pi_pos]
  have hx_eq : x = π / (2 * θ) := by
    simp only [θ]; field_simp [pi_pos.ne', (show (0 : ℝ) < x by linarith).ne']
  constructor
  · have hxm1 : 0 < x - 1 := by linarith
    rw [div_lt_iff₀ hxm1]
    have hmul := tan_gt_on_Ioo_pi_div_four hθ0 hθ_lt
    have hrel : (π - 2 * θ) / (2 * θ) = x - 1 := by rw [hx_eq]; field_simp [hθ0.ne']
    have h1 : 1 < tan θ * (x - 1) := by
      calc (1 : ℝ) = (2 * θ) / (2 * θ) := (div_self (by linarith)).symm
        _ < ((π - 2 * θ) * tan θ) / (2 * θ) := div_lt_div_of_pos_right hmul (by linarith)
        _ = tan θ * ((π - 2 * θ) / (2 * θ)) := by ring
        _ = tan θ * (x - 1) := by rw [hrel]
    linarith
  · have hxp1 : 0 < x + 1 := by linarith
    rw [lt_div_iff₀ hxp1]
    have hmul := tan_lt_on_Ioo_pi_div_four hθ0 hθ_lt
    have hrel : (π + 2 * θ) / (2 * θ) = x + 1 := by rw [hx_eq]; field_simp [hθ0.ne']
    calc tan θ * (x + 1) = ((π + 2 * θ) * tan θ) / (2 * θ) := by rw [← hrel]; ring
      _ < (6 * θ) / (2 * θ) := div_lt_div_of_pos_right hmul (by linarith)
      _ = 3 := by field_simp [hθ0.ne']; ring

/-- For every real `x > 2`,
`2 (x - 1) / (x (x - 2)) < tan (π / x) < 6 (x + 1) / ((x + 4) (x - 2))`. -/
theorem tan_pi_div_real_bounds {x : ℝ} (hx : 2 < x) :
    2 * (x - 1) / (x * (x - 2)) < tan (π / x) ∧
      tan (π / x) < 6 * (x + 1) / ((x + 4) * (x - 2)) :=
  (trig_rational_bounds_of_tan_half hx (tan_pi_div_two_mul_real_bounds hx)).1

/-- For every real `x > 2`,
`(x - 2)(x + 4) / (x^2 + 2x + 10) < cos (π / x) < x (x - 2) / (x^2 - 2x + 2)`. -/
theorem cos_pi_div_real_bounds {x : ℝ} (hx : 2 < x) :
    (x - 2) * (x + 4) / (x ^ 2 + 2 * x + 10) < cos (π / x) ∧
      cos (π / x) < x * (x - 2) / (x ^ 2 - 2 * x + 2) :=
  (trig_rational_bounds_of_tan_half hx (tan_pi_div_two_mul_real_bounds hx)).2.1

/-- For every real `x > 2`,
`2 (x + 1)^2 / ((x - 1)(x^2 + 2x + 10)) < sin (π / x) < 6 (x - 1)^2 / ((x + 1)(x^2 - 2x + 2))`. -/
theorem sin_pi_div_real_bounds {x : ℝ} (hx : 2 < x) :
    2 * (x + 1) ^ 2 / ((x - 1) * (x ^ 2 + 2 * x + 10)) < sin (π / x) ∧
      sin (π / x) < 6 * (x - 1) ^ 2 / ((x + 1) * (x ^ 2 - 2 * x + 2)) :=
  (trig_rational_bounds_of_tan_half hx (tan_pi_div_two_mul_real_bounds hx)).2.2

end ConjectureResolution

end Papers.arxiv_1310_6698
