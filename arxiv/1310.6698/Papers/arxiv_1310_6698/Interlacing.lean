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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interlacing Partitions and Monotonicity of Modified Riemann Sums

This module defines the uniform partition nodes $x_i^{(n)}$ and the four Riemann-sum sequences
$A_n, B_n, S_n, T_n$ on $[a, b]$, and formalizes Section 2, Theorem 2.1 (interlacing-partition
inequalities `(2.1)` and `(2.2)` with their strict forms), Remark 2.2 (combined inequality
`(2.4)`), and Corollary 2.3 (monotonicity `(2.5)` of $A_n$ and $B_n$ and its strict forms).

## Main declarations

* `unifNode`, `upperRiemannAvg`, `lowerRiemannAvg`, `rightRiemannSum`, `leftRiemannSum`: the
  uniform partition points and the Riemann sums $A_n, B_n, S_n, T_n$, together with algebraic
  relations connecting them.
* `extPart`: extended partition sequence with boundary conventions $x_{-1} = y_{-1} = a$ and
  $x_{n+1} = y_{n+2} = b$.
* `sum_interlaced_le_left`, `sum_interlaced_le_right`, `sum_interlaced_lt_left`,
  `sum_interlaced_lt_right`, `sum_interlaced_le_min`: Theorem 2.1 (`(2.1)`, `(2.2)`) and
  Remark 2.2 (`(2.4)`).
* `upperRiemannAvg_succ_le`, `lowerRiemannAvg_le_succ`, `upperRiemannAvg_succ_lt`,
  `lowerRiemannAvg_lt_succ`, `upperRiemannAvg_antitone`, `lowerRiemannAvg_monotone`:
  Corollary 2.3 (`(2.5)`).

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

* Section 1, unnumbered displays (lines 113--126): `unifNode`, `upperRiemannAvg`,
  `lowerRiemannAvg`, `rightRiemannSum`, `leftRiemannSum`.
* Section 2, Theorem 2.1 (equations `(2.1)`--`(2.2)`, lines 211--241): `sum_interlaced_le_left`,
  `sum_interlaced_le_right`, `sum_interlaced_lt_left`, `sum_interlaced_lt_right`.
* Section 2, Remark 2.2 (equation `(2.4)`, lines 242--249): `sum_interlaced_le_min`.
* Section 2, Corollary 2.3 (equation `(2.5)`, lines 251--264): `upperRiemannAvg_succ_le`,
  `lowerRiemannAvg_le_succ`, `upperRiemannAvg_succ_lt`, `lowerRiemannAvg_lt_succ`,
  `upperRiemannAvg_antitone`, `lowerRiemannAvg_monotone`.
-/

public section

open Finset

namespace Papers.arxiv_1310_6698

/-! ### 1. Uniform Partition Nodes and Riemann-Sum Sequences -/

section Defs

/-- The `i`-th uniform partition node `x_i^{(n)} = a + i * (b - a) / n` on `[a, b]`. -/
noncomputable def unifNode (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (n : ℝ))

/-- Definitional expansion of `unifNode`. -/
theorem unifNode_def (a b : ℝ) (n i : ℕ) :
    unifNode a b n i = a + (i : ℝ) * ((b - a) / (n : ℝ)) := by rfl

/-- At `i = 0`, `unifNode a b n 0 = a`. -/
@[simp, grind =] theorem unifNode_zero (a b : ℝ) (n : ℕ) : unifNode a b n 0 = a := by
  simp [unifNode_def]

/-- At `i = n` with `n ≠ 0`, `unifNode a b n n = b`. -/
@[simp, grind =] theorem unifNode_self (a b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    unifNode a b n n = b := by
  rw [unifNode_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']
  ring

/-- Weighted convex-combination form `unifNode a b n i = ((n - i) * a + i * b) / n`
for `i ≤ n` and `n ≠ 0`. -/
theorem unifNode_eq_weighted (a b : ℝ) {n i : ℕ} (hn : n ≠ 0) (hi : i ≤ n) :
    unifNode a b n i = (((n - i : ℕ) : ℝ) * a + (i : ℝ) * b) / (n : ℝ) := by
  rw [unifNode_def, Nat.cast_sub hi]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hn']
  ring

/-- Membership `unifNode a b n i ∈ Set.Icc a b` for `a ≤ b`, `0 < n`, `i ≤ n`. -/
theorem unifNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    unifNode a b n i ∈ Set.Icc a b := by
  rw [unifNode_def]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi' : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hi
  have hstep : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hab) hn'.le
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hstep]
  · have hmul : (i : ℝ) * ((b - a) / (n : ℝ)) ≤ (n : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hi' hstep
    rw [mul_div_cancel₀ _ hn'.ne'] at hmul
    linarith

/-- Strict interior membership `unifNode a b n i ∈ Set.Ioo a b` for `a < b`, `0 < i`, `i < n`. -/
theorem unifNode_mem_Ioo {a b : ℝ} (hab : a < b) {n i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    unifNode a b n i ∈ Set.Ioo a b := by
  rw [unifNode_def]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hi0.trans hin)
  have hstep : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) hn'
  constructor
  · linarith [mul_pos (Nat.cast_pos.mpr hi0) hstep]
  · have hmul : (i : ℝ) * ((b - a) / (n : ℝ)) < (n : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hin) hstep
    rw [mul_div_cancel₀ _ hn'.ne'] at hmul
    linarith

/-- The upper modified Riemann sum `A_n = ((b - a) / (n + 1)) * ∑_{i=0}^n f(x_i^{(n)})`. -/
noncomputable def upperRiemannAvg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, f (unifNode a b n i)

/-- Definitional expansion of `upperRiemannAvg`. -/
theorem upperRiemannAvg_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    upperRiemannAvg f a b n =
      ((b - a) / ((n : ℝ) + 1)) * ∑ i ∈ Icc 0 n, f (unifNode a b n i) := by rfl

/-- The lower modified Riemann sum `B_n = ((b - a) / (n - 1)) * ∑_{i=1}^{n-1} f(x_i^{(n)})`
(intended for `n ≥ 2`). -/
noncomputable def lowerRiemannAvg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / ((n : ℝ) - 1)) * ∑ i ∈ Icc 1 (n - 1), f (unifNode a b n i)

/-- Definitional expansion of `lowerRiemannAvg`. -/
theorem lowerRiemannAvg_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    lowerRiemannAvg f a b n =
      ((b - a) / ((n : ℝ) - 1)) * ∑ i ∈ Icc 1 (n - 1), f (unifNode a b n i) := by rfl

/-- The right-endpoint Riemann sum `S_n = ((b - a) / n) * ∑_{i=1}^n f(x_i^{(n)})`. -/
noncomputable def rightRiemannSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / (n : ℝ)) * ∑ i ∈ Icc 1 n, f (unifNode a b n i)

/-- Definitional expansion of `rightRiemannSum`. -/
theorem rightRiemannSum_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    rightRiemannSum f a b n =
      ((b - a) / (n : ℝ)) * ∑ i ∈ Icc 1 n, f (unifNode a b n i) := by rfl

/-- The left-endpoint Riemann sum `T_n = ((b - a) / n) * ∑_{i=0}^{n-1} f(x_i^{(n)})`. -/
noncomputable def leftRiemannSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / (n : ℝ)) * ∑ i ∈ Icc 0 (n - 1), f (unifNode a b n i)

/-- Definitional expansion of `leftRiemannSum`. -/
theorem leftRiemannSum_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    leftRiemannSum f a b n =
      ((b - a) / (n : ℝ)) * ∑ i ∈ Icc 0 (n - 1), f (unifNode a b n i) := by rfl

private lemma sum_Icc_zero_split (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Icc 0 m, g i = g 0 + ∑ i ∈ Icc 1 m, g i := by
  have h0 : (0 : ℕ) ∉ Icc 1 m := by simp
  have hu : Icc 0 m = insert 0 (Icc 1 m) := by ext k; simp; omega
  rw [hu, sum_insert h0]

private lemma sum_Icc_top_split (g : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) (hm : 1 ≤ m) :
    ∑ i ∈ Icc k m, g i = (∑ i ∈ Icc k (m - 1), g i) + g m := by
  have ht : m ∉ Icc k (m - 1) := by simp; omega
  have hu : Icc k m = insert m (Icc k (m - 1)) := by ext j; simp; omega
  rw [hu, sum_insert ht, add_comm]

private lemma sum_Icc_shift_up (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Icc 0 m, g (i + 1) = ∑ j ∈ Icc 1 (m + 1), g j := by
  refine sum_nbij (fun i ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; simp at hi ⊢; omega
  · intro i₁ _ i₂ _ h; dsimp at h; omega
  · intro j hj; simp at hj; exact ⟨j - 1, by simp; omega, by dsimp; omega⟩
  · intro i _; rfl

/-- Algebraic relation `A_n = (n / (n + 1)) * S_n + ((b - a) / (n + 1)) * f(a)` for `n ≥ 1`. -/
theorem upperRiemannAvg_eq_rightRiemannSum (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    upperRiemannAvg f a b n =
      ((n : ℝ) / ((n : ℝ) + 1)) * rightRiemannSum f a b n +
        ((b - a) / ((n : ℝ) + 1)) * f a := by
  rw [upperRiemannAvg_def, rightRiemannSum_def, sum_Icc_zero_split, unifNode_zero]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hn1]
  ring

/-- Algebraic relation `A_n = (n / (n + 1)) * T_n + ((b - a) / (n + 1)) * f(b)` for `n ≥ 1`. -/
theorem upperRiemannAvg_eq_leftRiemannSum (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    upperRiemannAvg f a b n =
      ((n : ℝ) / ((n : ℝ) + 1)) * leftRiemannSum f a b n +
        ((b - a) / ((n : ℝ) + 1)) * f b := by
  rw [upperRiemannAvg_def, leftRiemannSum_def,
    sum_Icc_top_split _ (Nat.zero_le n) hn, unifNode_self a b (by omega)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn0, hn1]

/-- Algebraic relation `B_n = (n / (n - 1)) * S_n - ((b - a) / (n - 1)) * f(b)` for `n ≥ 2`. -/
theorem lowerRiemannAvg_eq_rightRiemannSum (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    lowerRiemannAvg f a b n =
      ((n : ℝ) / ((n : ℝ) - 1)) * rightRiemannSum f a b n -
        ((b - a) / ((n : ℝ) - 1)) * f b := by
  rw [lowerRiemannAvg_def, rightRiemannSum_def,
    sum_Icc_top_split _ (by omega : 1 ≤ n) (by omega), unifNode_self a b (by omega)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]
  ring

/-- Algebraic relation `B_n = (n / (n - 1)) * T_n - ((b - a) / (n - 1)) * f(a)` for `n ≥ 2`. -/
theorem lowerRiemannAvg_eq_leftRiemannSum (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    lowerRiemannAvg f a b n =
      ((n : ℝ) / ((n : ℝ) - 1)) * leftRiemannSum f a b n -
        ((b - a) / ((n : ℝ) - 1)) * f a := by
  rw [lowerRiemannAvg_def, leftRiemannSum_def, sum_Icc_zero_split, unifNode_zero]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn0, hn1]
  ring

/-- Negation rule for `rightRiemannSum`. -/
@[simp] theorem rightRiemannSum_neg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    rightRiemannSum (fun x ↦ -f x) a b n = -rightRiemannSum f a b n := by
  simp [rightRiemannSum_def, sum_neg_distrib]

/-- Negation rule for `leftRiemannSum`. -/
@[simp] theorem leftRiemannSum_neg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    leftRiemannSum (fun x ↦ -f x) a b n = -leftRiemannSum f a b n := by
  simp [leftRiemannSum_def, sum_neg_distrib]

end Defs

/-! ### 2. Theorem 2.1 and Remark 2.2: Interlacing Partitions -/

section Interlacing

private lemma convexOn_mul_le {f : ℝ → ℝ} {a b u w v : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (huv : u < v) (huw : u ≤ w) (hwv : w ≤ v) :
    (v - u) * f w ≤ (v - w) * f u + (w - u) * f v := by
  have hpos : 0 < v - u := sub_pos.mpr huv
  have h1 : 0 ≤ (v - w) / (v - u) := div_nonneg (sub_nonneg.mpr hwv) hpos.le
  have h2 : 0 ≤ (w - u) / (v - u) := div_nonneg (sub_nonneg.mpr huw) hpos.le
  have hsum : (v - w) / (v - u) + (w - u) / (v - u) = 1 := by field_simp [hpos.ne']; ring
  have hw_eq : ((v - w) / (v - u)) • u + ((w - u) / (v - u)) • v = w := by
    simp only [smul_eq_mul]; field_simp [hpos.ne']; ring
  have hconv := hf.2 hu hv h1 h2 hsum
  rw [hw_eq] at hconv
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hpos.le
  calc (v - u) * f w
      ≤ (v - u) * ((v - w) / (v - u) * f u + (w - u) / (v - u) * f v) := hmul
    _ = (v - w) * f u + (w - u) * f v := by field_simp [hpos.ne']

private lemma strictConvexOn_mul_lt {f : ℝ → ℝ} {a b u w v : ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc a b) f)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (huw : u < w) (hwv : w < v) :
    (v - u) * f w < (v - w) * f u + (w - u) * f v := by
  have huv : u < v := huw.trans hwv
  have hpos : 0 < v - u := sub_pos.mpr huv
  have h1 : 0 < (v - w) / (v - u) := div_pos (sub_pos.mpr hwv) hpos
  have h2 : 0 < (w - u) / (v - u) := div_pos (sub_pos.mpr huw) hpos
  have hsum : (v - w) / (v - u) + (w - u) / (v - u) = 1 := by field_simp [hpos.ne']; ring
  have hw_eq : ((v - w) / (v - u)) • u + ((w - u) / (v - u)) • v = w := by
    simp only [smul_eq_mul]; field_simp [hpos.ne']; ring
  have hconv := hf.2 hu hv huv.ne h1 h2 hsum
  rw [hw_eq] at hconv
  simp only [smul_eq_mul] at hconv
  have hmul := mul_lt_mul_of_pos_left hconv hpos
  calc (v - u) * f w
      < (v - u) * ((v - w) / (v - u) * f u + (w - u) / (v - u) * f v) := hmul
    _ = (v - w) * f u + (w - u) * f v := by field_simp [hpos.ne']

/-- Extended partition function: `extPart a b m z k` equals `a` for `k < 0`, `z k` for
`0 ≤ k ≤ m`, and `b` for `k > m`, clamping out-of-range integer indices to the endpoints `a` and
`b`. -/
def extPart (a b : ℝ) (m : ℕ) (z : ℕ → ℝ) (k : ℤ) : ℝ :=
  if k < 0 then a
  else if k ≤ (m : ℤ) then z k.toNat
  else b

/-- Definitional expansion of `extPart`. -/
theorem extPart_def (a b : ℝ) (m : ℕ) (z : ℕ → ℝ) (k : ℤ) :
    extPart a b m z k =
      if k < 0 then a else if k ≤ (m : ℤ) then z k.toNat else b := by rfl

@[simp, grind =] theorem extPart_neg_one (a b : ℝ) (m : ℕ) (z : ℕ → ℝ) :
    extPart a b m z (-1) = a := by simp [extPart_def]

@[simp, grind =] theorem extPart_of_nat (a b : ℝ) (m : ℕ) (z : ℕ → ℝ) {i : ℕ} (hi : i ≤ m) :
    extPart a b m z (i : ℤ) = z i := by
  simp [extPart_def, Nat.cast_le.mpr hi]

@[simp, grind =] theorem extPart_succ_top (a b : ℝ) (m : ℕ) (z : ℕ → ℝ) :
    extPart a b m z ((m : ℤ) + 1) = b := by
  rw [extPart_def]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private lemma sum_interlaced_left_rhs_eq {a b : ℝ} {n : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ}
    (hy0 : y 0 = a) (hyn1 : y (n + 1) = b) :
    (∑ i ∈ Icc 1 n, ((x i - y i) * f (x (i - 1)) + (y i - x (i - 1)) * f (x i))) =
      ∑ i ∈ Icc 0 n,
        (extPart a b n x ((i : ℤ) + 1) - extPart a b n x ((i : ℤ) - 1) +
          extPart a b (n + 1) y (i : ℤ) - extPart a b (n + 1) y ((i : ℤ) + 1)) * f (x i) := by
  rw [sum_add_distrib]
  have h1 : ∑ i ∈ Icc 1 n, (x i - y i) * f (x (i - 1)) =
      ∑ i ∈ Icc 0 n,
        (extPart a b n x ((i : ℤ) + 1) - extPart a b (n + 1) y ((i : ℤ) + 1)) * f (x i) := by
    rcases n with _ | m
    · simp only [Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty, Icc_self, sum_singleton,
        Nat.cast_zero, zero_add]
      have hx' : extPart a b 0 x 1 = b := by simpa using extPart_succ_top a b 0 x
      have hy' : extPart a b 1 y 1 = b := by
        simpa using (extPart_of_nat a b 1 y (i := 1) le_rfl).trans hyn1
      rw [hx', hy', sub_self, zero_mul]
    · have hshift : ∑ i ∈ Icc 1 (m + 1), (x i - y i) * f (x (i - 1)) =
          ∑ j ∈ Icc 0 m, (x (j + 1) - y (j + 1)) * f (x j) := by
        have h := sum_Icc_shift_up (fun k ↦ (x k - y k) * f (x (k - 1))) m
        simpa using h.symm
      rw [hshift, sum_Icc_top_split _ (Nat.zero_le (m + 1)) (Nat.succ_pos m), Nat.add_sub_cancel]
      have hterm_top :
          (extPart a b (m + 1) x (((m + 1 : ℕ) : ℤ) + 1) -
            extPart a b (m + 1 + 1) y (((m + 1 : ℕ) : ℤ) + 1)) * f (x (m + 1)) = 0 := by
        have hx' : extPart a b (m + 1) x (((m + 1 : ℕ) : ℤ) + 1) = b :=
          extPart_succ_top a b (m + 1) x
        have hy' : extPart a b (m + 1 + 1) y (((m + 1 : ℕ) : ℤ) + 1) = b := by
          have h := extPart_of_nat a b (m + 1 + 1) y (i := m + 1 + 1) le_rfl
          rw [Nat.cast_add, Nat.cast_one] at h
          exact h.trans hyn1
        rw [hx', hy', sub_self, zero_mul]
      rw [hterm_top, add_zero]
      refine sum_congr rfl fun j hj ↦ ?_
      simp only [mem_Icc] at hj
      have hx' : extPart a b (m + 1) x ((j : ℤ) + 1) = x (j + 1) := by
        have := extPart_of_nat a b (m + 1) x (i := j + 1) (by omega)
        simpa [Nat.cast_add] using this
      have hy' : extPart a b (m + 1 + 1) y ((j : ℤ) + 1) = y (j + 1) := by
        have := extPart_of_nat a b (m + 1 + 1) y (i := j + 1) (by omega)
        simpa [Nat.cast_add] using this
      rw [hx', hy']
  have h2 : ∑ i ∈ Icc 1 n, (y i - x (i - 1)) * f (x i) =
      ∑ i ∈ Icc 0 n,
        (extPart a b (n + 1) y (i : ℤ) - extPart a b n x ((i : ℤ) - 1)) * f (x i) := by
    rw [sum_Icc_zero_split]
    have hterm0 :
        (extPart a b (n + 1) y ((0 : ℕ) : ℤ) - extPart a b n x (((0 : ℕ) : ℤ) - 1)) * f (x 0) =
        0 := by
      have hy' : extPart a b (n + 1) y ((0 : ℕ) : ℤ) = a :=
        (extPart_of_nat a b (n + 1) y (i := 0) (Nat.zero_le _)).trans hy0
      have hx' : extPart a b n x (((0 : ℕ) : ℤ) - 1) = a := by simp
      rw [hy', hx', sub_self, zero_mul]
    rw [hterm0, zero_add]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [mem_Icc] at hi
    have hy' : extPart a b (n + 1) y (i : ℤ) = y i :=
      extPart_of_nat a b (n + 1) y (by omega)
    have hx' : extPart a b n x ((i : ℤ) - 1) = x (i - 1) := by
      have := extPart_of_nat a b n x (i := i - 1) (by omega)
      have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rwa [hc] at this
    rw [hy', hx']
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ by ring

private lemma sum_interlaced_right_rhs_eq {a b : ℝ} {n : ℕ} {x y : ℕ → ℝ} {f : ℝ → ℝ} :
    (∑ i ∈ Icc 0 n, ((y (i + 1) - x i) * f (y i) + (x i - y i) * f (y (i + 1)))) =
      ∑ i ∈ Icc 0 (n + 1),
        (extPart a b (n + 1) y ((i : ℤ) + 1) - extPart a b (n + 1) y ((i : ℤ) - 1) +
          extPart a b n x ((i : ℤ) - 1) - extPart a b n x (i : ℤ)) * f (y i) := by
  rw [sum_add_distrib]
  have h1 : ∑ i ∈ Icc 0 n, (y (i + 1) - x i) * f (y i) =
      ∑ i ∈ Icc 0 (n + 1),
        (extPart a b (n + 1) y ((i : ℤ) + 1) - extPart a b n x (i : ℤ)) * f (y i) := by
    rw [sum_Icc_top_split _ (Nat.zero_le (n + 1)) (Nat.succ_pos n), Nat.add_sub_cancel]
    have hterm : (extPart a b (n + 1) y (((n + 1 : ℕ) : ℤ) + 1) -
        extPart a b n x ((n + 1 : ℕ) : ℤ)) * f (y (n + 1)) = 0 := by
      have hy' : extPart a b (n + 1) y (((n + 1 : ℕ) : ℤ) + 1) = b :=
        extPart_succ_top a b (n + 1) y
      have hx' : extPart a b n x ((n + 1 : ℕ) : ℤ) = b := by simp [Nat.cast_add]
      rw [hy', hx', sub_self, zero_mul]
    rw [hterm, add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [mem_Icc] at hi
    have hy' : extPart a b (n + 1) y ((i : ℤ) + 1) = y (i + 1) := by
      have := extPart_of_nat a b (n + 1) y (i := i + 1) (by omega)
      simpa [Nat.cast_add] using this
    have hx' : extPart a b n x (i : ℤ) = x i := extPart_of_nat a b n x hi.2
    rw [hy', hx']
  have h2 : ∑ i ∈ Icc 0 n, (x i - y i) * f (y (i + 1)) =
      ∑ i ∈ Icc 0 (n + 1),
        (extPart a b n x ((i : ℤ) - 1) - extPart a b (n + 1) y ((i : ℤ) - 1)) * f (y i) := by
    have hshift : ∑ i ∈ Icc 0 n, (x i - y i) * f (y (i + 1)) =
        ∑ j ∈ Icc 1 (n + 1), (x (j - 1) - y (j - 1)) * f (y j) := by
      simpa using sum_Icc_shift_up (fun j ↦ (x (j - 1) - y (j - 1)) * f (y j)) n
    rw [hshift, sum_Icc_zero_split]
    have hterm0 :
        (extPart a b n x (((0 : ℕ) : ℤ) - 1) - extPart a b (n + 1) y (((0 : ℕ) : ℤ) - 1)) *
          f (y 0) = 0 := by
      simp
    rw [hterm0, zero_add]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [mem_Icc] at hj
    have hx' : extPart a b n x ((j : ℤ) - 1) = x (j - 1) := by
      have := extPart_of_nat a b n x (i := j - 1) (by omega)
      have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rwa [hc] at this
    have hy' : extPart a b (n + 1) y ((j : ℤ) - 1) = y (j - 1) := by
      have := extPart_of_nat a b (n + 1) y (i := j - 1) (by omega)
      have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
      rwa [hc] at this
    rw [hx', hy']
  rw [h1, h2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ by ring

private lemma part_mem_Icc {a b : ℝ} {m : ℕ} {z : ℕ → ℝ}
    (hz0 : z 0 = a) (hzm : z m = b) (hz_mono : StrictMonoOn z (Set.Icc 0 m))
    {k : ℕ} (hk : k ≤ m) : z k ∈ Set.Icc a b := by
  constructor
  · rw [← hz0]
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | h0
    · rw [← h0]
    · exact (hz_mono ⟨le_rfl, Nat.zero_le m⟩ ⟨Nat.zero_le k, hk⟩ h0).le
  · rw [← hzm]
    rcases eq_or_lt_of_le hk with hkm | hkm
    · rw [hkm]
    · exact (hz_mono ⟨Nat.zero_le k, hk⟩ ⟨Nat.zero_le m, le_rfl⟩ hkm).le

/-- For interlaced partitions `a = x_0 < ⋯ < x_n = b` and `a = y_0 < ⋯ < y_{n+1} = b` with
`x_{i-1} ≤ y_i ≤ x_i` (`1 ≤ i ≤ n`) and a convex function `f` on `[a, b]`,
`∑_{i=1}^n (x_i - x_{i-1}) f(y_i) ≤ ∑_{i=0}^n (x_{i+1} - x_{i-1} + y_i - y_{i+1}) f(x_i)`. -/
theorem sum_interlaced_le_left {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {x y : ℕ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hx0 : x 0 = a) (hxn : x n = b) (hy0 : y 0 = a) (hyn1 : y (n + 1) = b)
    (hx_mono : StrictMonoOn x (Set.Icc 0 n))
    (hinter : ∀ i ∈ Icc 1 n, x (i - 1) ≤ y i ∧ y i ≤ x i) :
    ∑ i ∈ Icc 1 n, (x i - x (i - 1)) * f (y i) ≤
      ∑ i ∈ Icc 0 n,
        (extPart a b n x ((i : ℤ) + 1) - extPart a b n x ((i : ℤ) - 1) +
          extPart a b (n + 1) y (i : ℤ) - extPart a b (n + 1) y ((i : ℤ) + 1)) * f (x i) := by
  rw [← sum_interlaced_left_rhs_eq hy0 hyn1]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := mem_Icc.mp hi
  have hlt : x (i - 1) < x i :=
    hx_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hi'.2⟩ (by omega)
  exact convexOn_mul_le hf (part_mem_Icc hx0 hxn hx_mono (by omega))
    (part_mem_Icc hx0 hxn hx_mono hi'.2) hlt (hinter i hi).1 (hinter i hi).2

/-- For interlaced partitions `a = x_0 < ⋯ < x_n = b` and `a = y_0 < ⋯ < y_{n+1} = b` with
`x_{i-1} ≤ y_i ≤ x_i` (`1 ≤ i ≤ n`) and a convex function `f` on `[a, b]`,
`∑_{i=0}^n (y_{i+1} - y_i) f(x_i) ≤ ∑_{i=0}^{n+1} (y_{i+1} - y_{i-1} + x_{i-1} - x_i) f(y_i)`. -/
theorem sum_interlaced_le_right {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {x y : ℕ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hx0 : x 0 = a) (hxn : x n = b) (hy0 : y 0 = a) (hyn1 : y (n + 1) = b)
    (hy_mono : StrictMonoOn y (Set.Icc 0 (n + 1)))
    (hinter : ∀ i ∈ Icc 1 n, x (i - 1) ≤ y i ∧ y i ≤ x i) :
    ∑ i ∈ Icc 0 n, (y (i + 1) - y i) * f (x i) ≤
      ∑ i ∈ Icc 0 (n + 1),
        (extPart a b (n + 1) y ((i : ℤ) + 1) - extPart a b (n + 1) y ((i : ℤ) - 1) +
          extPart a b n x ((i : ℤ) - 1) - extPart a b n x (i : ℤ)) * f (y i) := by
  rw [← sum_interlaced_right_rhs_eq]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := mem_Icc.mp hi
  have hlt : y i < y (i + 1) :=
    hy_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
  have hlow : y i ≤ x i := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hy0, hx0]
    · exact (hinter i (mem_Icc.mpr ⟨hipos, hi'.2⟩)).2
  have hhi : x i ≤ y (i + 1) := by
    rcases eq_or_lt_of_le hi'.2 with rfl | hilt
    · rw [hxn, hyn1]
    · simpa using (hinter (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).1
  exact convexOn_mul_le hf (part_mem_Icc hy0 hyn1 hy_mono (by omega))
    (part_mem_Icc hy0 hyn1 hy_mono (by omega)) hlt hlow hhi

/-- For `n ≥ 1`, interlaced partitions `a = x_0 < ⋯ < x_n = b` and `a = y_0 < ⋯ < y_{n+1} = b`,
and convex `f` on `[a, b]`, the sum of cross-weighted evaluations is bounded above by the minimum
of the two trapezoidal sums. -/
theorem sum_interlaced_le_min {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) {x y : ℕ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f)
    (hx0 : x 0 = a) (hxn : x n = b) (hy0 : y 0 = a) (hyn1 : y (n + 1) = b)
    (hx_mono : StrictMonoOn x (Set.Icc 0 n)) (hy_mono : StrictMonoOn y (Set.Icc 0 (n + 1)))
    (hinter : ∀ i ∈ Icc 1 n, x (i - 1) ≤ y i ∧ y i ≤ x i) :
    (∑ i ∈ Icc 0 n, (y (i + 1) - y i) * f (x i)) +
        (∑ i ∈ Icc 0 (n - 1), (x (i + 1) - x i) * f (y (i + 1))) ≤
      min (∑ i ∈ Icc 0 n, (y (i + 1) - y i) * (f (y i) + f (y (i + 1))))
        (∑ i ∈ Icc 0 (n - 1), (x (i + 1) - x i) * (f (x i) + f (x (i + 1)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hshift_lhs : ∑ i ∈ Icc 0 m, (x (i + 1) - x i) * f (y (i + 1)) =
      ∑ i ∈ Icc 1 (m + 1), (x i - x (i - 1)) * f (y i) := by
    simpa using sum_Icc_shift_up (fun j ↦ (x j - x (j - 1)) * f (y j)) m
  rw [hshift_lhs]
  have htrap_y : ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * (f (y i) + f (y (i + 1))) =
      (∑ i ∈ Icc 0 (m + 1 + 1),
        (extPart a b (m + 1 + 1) y ((i : ℤ) + 1) - extPart a b (m + 1 + 1) y ((i : ℤ) - 1) +
          extPart a b (m + 1) x ((i : ℤ) - 1) - extPart a b (m + 1) x (i : ℤ)) * f (y i)) +
      ∑ i ∈ Icc 1 (m + 1), (x i - x (i - 1)) * f (y i) := by
    rw [← sum_interlaced_right_rhs_eq]
    have hsplit_trap : ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * (f (y i) + f (y (i + 1))) =
        (∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * f (y i)) +
        ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * f (y (i + 1)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by ring
    rw [hsplit_trap, sum_add_distrib]
    have hre : ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - x i) * f (y i) =
        (y 1 - a) * f a + ∑ i ∈ Icc 1 (m + 1), (y (i + 1) - x i) * f (y i) := by
      rw [sum_Icc_zero_split, hx0, hy0]
    have hre2 : ∑ i ∈ Icc 0 (m + 1), (x i - y i) * f (y (i + 1)) =
        (∑ j ∈ Icc 1 (m + 1), (x (j - 1) - y (j - 1)) * f (y j)) + (b - y (m + 1)) * f b := by
      have hs : ∑ i ∈ Icc 0 (m + 1), (x i - y i) * f (y (i + 1)) =
          ∑ j ∈ Icc 1 (m + 1 + 1), (x (j - 1) - y (j - 1)) * f (y j) := by
        simpa using sum_Icc_shift_up (fun j ↦ (x (j - 1) - y (j - 1)) * f (y j)) (m + 1)
      rw [hs, sum_Icc_top_split _ (by omega : 1 ≤ m + 1 + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [hxn, hyn1]
    have hre3 : ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * f (y i) =
        (y 1 - a) * f a + ∑ i ∈ Icc 1 (m + 1), (y (i + 1) - y i) * f (y i) := by
      rw [sum_Icc_zero_split, hy0]
    have hre4 : ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * f (y (i + 1)) =
        (∑ j ∈ Icc 1 (m + 1), (y j - y (j - 1)) * f (y j)) + (b - y (m + 1)) * f b := by
      have hs : ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * f (y (i + 1)) =
          ∑ j ∈ Icc 1 (m + 1 + 1), (y j - y (j - 1)) * f (y j) := by
        simpa using sum_Icc_shift_up (fun j ↦ (y j - y (j - 1)) * f (y j)) (m + 1)
      rw [hs, sum_Icc_top_split _ (by omega : 1 ≤ m + 1 + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [hyn1]
    rw [hre, hre2, hre3, hre4]
    have hcomb :
        (∑ i ∈ Icc 1 (m + 1), (y (i + 1) - x i) * f (y i)) +
        (∑ i ∈ Icc 1 (m + 1), (x (i - 1) - y (i - 1)) * f (y i)) +
        (∑ i ∈ Icc 1 (m + 1), (x i - x (i - 1)) * f (y i)) =
        (∑ i ∈ Icc 1 (m + 1), (y (i + 1) - y i) * f (y i)) +
        (∑ i ∈ Icc 1 (m + 1), (y i - y (i - 1)) * f (y i)) := by
      simp_rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    linarith
  have htrap_x : ∑ i ∈ Icc 0 m, (x (i + 1) - x i) * (f (x i) + f (x (i + 1))) =
      (∑ i ∈ Icc 0 (m + 1),
        (extPart a b (m + 1) x ((i : ℤ) + 1) - extPart a b (m + 1) x ((i : ℤ) - 1) +
          extPart a b (m + 1 + 1) y (i : ℤ) - extPart a b (m + 1 + 1) y ((i : ℤ) + 1)) * f (x i)) +
      ∑ i ∈ Icc 0 (m + 1), (y (i + 1) - y i) * f (x i) := by
    rw [← sum_interlaced_left_rhs_eq hy0 hyn1]
    have hLHS : ∑ i ∈ Icc 0 m, (x (i + 1) - x i) * (f (x i) + f (x (i + 1))) =
        (∑ i ∈ Icc 0 m, (x (i + 1) - x i) * f (x i)) +
        ∑ i ∈ Icc 1 (m + 1), (x i - x (i - 1)) * f (x i) := by
      have h1 : ∑ i ∈ Icc 0 m, (x (i + 1) - x i) * (f (x i) + f (x (i + 1))) =
          (∑ i ∈ Icc 0 m, (x (i + 1) - x i) * f (x i)) +
          ∑ i ∈ Icc 0 m, (x (i + 1) - x i) * f (x (i + 1)) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by ring
      rw [h1]
      congr 1
      simpa using sum_Icc_shift_up (fun j ↦ (x j - x (j - 1)) * f (x j)) m
    have hreB : ∑ i ∈ Icc 1 (m + 1), (x i - y i) * f (x (i - 1)) =
        ∑ j ∈ Icc 0 m, (x (j + 1) - y (j + 1)) * f (x j) := by
      simpa using (sum_Icc_shift_up (fun k ↦ (x k - y k) * f (x (k - 1))) m).symm
    rw [hLHS, sum_add_distrib, hreB, sum_Icc_zero_split (fun i ↦ (x (i + 1) - x i) * f (x i)),
      sum_Icc_zero_split (fun i ↦ (x (i + 1) - y (i + 1)) * f (x i)),
      sum_Icc_top_split (fun i ↦ (x i - x (i - 1)) * f (x i)) (by omega : 1 ≤ m + 1) (by omega),
      sum_Icc_top_split (fun i ↦ (y i - x (i - 1)) * f (x i)) (by omega : 1 ≤ m + 1) (by omega),
      sum_Icc_zero_split (fun i ↦ (y (i + 1) - y i) * f (x i)),
      sum_Icc_top_split (fun i ↦ (y (i + 1) - y i) * f (x i)) (by omega : 1 ≤ m + 1) (by omega),
      Nat.add_sub_cancel]
    have hcomb :
        (∑ i ∈ Icc 1 m, (x (i + 1) - x i) * f (x i)) +
        (∑ i ∈ Icc 1 m, (x i - x (i - 1)) * f (x i)) =
        (∑ i ∈ Icc 1 m, (x (i + 1) - y (i + 1)) * f (x i)) +
        (∑ i ∈ Icc 1 m, (y i - x (i - 1)) * f (x i)) +
        (∑ i ∈ Icc 1 m, (y (i + 1) - y i) * f (x i)) := by
      simp_rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hx0, hy0, hxn, hyn1]
    linarith
  refine le_min ?_ ?_
  · rw [htrap_y]
    linarith [sum_interlaced_le_right hf hx0 hxn hy0 hyn1 hy_mono hinter]
  · rw [htrap_x]
    linarith [sum_interlaced_le_left hf hx0 hxn hy0 hyn1 hx_mono hinter]

end Interlacing

section StrictInterlacing

/-- If `f` is strictly convex on `[a, b]` and `x_{i₀-1} < y_{i₀} < x_{i₀}` for some
`i₀ ∈ {1, …, n}`, then the left interlaced-partition convexity inequality is strict. -/
theorem sum_interlaced_lt_left {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {x y : ℕ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc a b) f)
    (hx0 : x 0 = a) (hxn : x n = b) (hy0 : y 0 = a) (hyn1 : y (n + 1) = b)
    (hx_mono : StrictMonoOn x (Set.Icc 0 n))
    (hinter : ∀ i ∈ Icc 1 n, x (i - 1) ≤ y i ∧ y i ≤ x i)
    {i₀ : ℕ} (hi₀ : i₀ ∈ Icc 1 n) (hstrict : x (i₀ - 1) < y i₀ ∧ y i₀ < x i₀) :
    ∑ i ∈ Icc 1 n, (x i - x (i - 1)) * f (y i) <
      ∑ i ∈ Icc 0 n,
        (extPart a b n x ((i : ℤ) + 1) - extPart a b n x ((i : ℤ) - 1) +
          extPart a b (n + 1) y (i : ℤ) - extPart a b (n + 1) y ((i : ℤ) + 1)) * f (x i) := by
  rw [← sum_interlaced_left_rhs_eq hy0 hyn1]
  refine sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · have hi' := mem_Icc.mp hi
    have hlt : x (i - 1) < x i :=
      hx_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, hi'.2⟩ (by omega)
    exact convexOn_mul_le hf.convexOn (part_mem_Icc hx0 hxn hx_mono (by omega))
      (part_mem_Icc hx0 hxn hx_mono hi'.2) hlt (hinter i hi).1 (hinter i hi).2
  · have hi₀' := mem_Icc.mp hi₀
    exact strictConvexOn_mul_lt hf (part_mem_Icc hx0 hxn hx_mono (by omega))
      (part_mem_Icc hx0 hxn hx_mono hi₀'.2) hstrict.1 hstrict.2

/-- If `f` is strictly convex on `[a, b]` and `y_{i₀} < x_{i₀} < y_{i₀+1}` for some
`i₀ ∈ {1, …, n - 1}`, then the right interlaced-partition convexity inequality is strict. -/
theorem sum_interlaced_lt_right {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} {x y : ℕ → ℝ}
    (hf : StrictConvexOn ℝ (Set.Icc a b) f)
    (hx0 : x 0 = a) (hxn : x n = b) (hy0 : y 0 = a) (hyn1 : y (n + 1) = b)
    (hy_mono : StrictMonoOn y (Set.Icc 0 (n + 1)))
    (hinter : ∀ i ∈ Icc 1 n, x (i - 1) ≤ y i ∧ y i ≤ x i)
    {i₀ : ℕ} (hi₀ : i₀ ∈ Icc 1 (n - 1)) (hstrict : y i₀ < x i₀ ∧ x i₀ < y (i₀ + 1)) :
    ∑ i ∈ Icc 0 n, (y (i + 1) - y i) * f (x i) <
      ∑ i ∈ Icc 0 (n + 1),
        (extPart a b (n + 1) y ((i : ℤ) + 1) - extPart a b (n + 1) y ((i : ℤ) - 1) +
          extPart a b n x ((i : ℤ) - 1) - extPart a b n x (i : ℤ)) * f (y i) := by
  rw [← sum_interlaced_right_rhs_eq]
  have hi₀' := mem_Icc.mp hi₀
  have hi₀_mem : i₀ ∈ Icc 0 n := mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  refine sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀_mem, ?_⟩
  · have hi' := mem_Icc.mp hi
    have hlt : y i < y (i + 1) :=
      hy_mono ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ (by omega)
    have hlow : y i ≤ x i := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [hy0, hx0]
      · exact (hinter i (mem_Icc.mpr ⟨hipos, hi'.2⟩)).2
    have hhi : x i ≤ y (i + 1) := by
      rcases eq_or_lt_of_le hi'.2 with rfl | hilt
      · rw [hxn, hyn1]
      · simpa using (hinter (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).1
    exact convexOn_mul_le hf.convexOn (part_mem_Icc hy0 hyn1 hy_mono (by omega))
      (part_mem_Icc hy0 hyn1 hy_mono (by omega)) hlt hlow hhi
  · exact strictConvexOn_mul_lt hf (part_mem_Icc hy0 hyn1 hy_mono (by omega))
      (part_mem_Icc hy0 hyn1 hy_mono (by omega)) hstrict.1 hstrict.2

end StrictInterlacing

/-! ### 3. Corollary 2.3: Monotonicity of `A_n` and `B_n` -/

section MonotonicityAB

private lemma strictMonoOn_unifNode {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (unifNode a b n) (Set.Icc 0 n) := by
  intro i _ j _ hij
  rw [unifNode_def, unifNode_def]
  have hstep : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hstep]

private lemma unifNode_interlaced_strict {a b : ℝ} (hab : a < b) {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    unifNode a b n (i - 1) < unifNode a b (n + 1) i ∧
      unifNode a b (n + 1) i < unifNode a b n i := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [unifNode_def, unifNode_def, unifNode_def]
  constructor
  · have hsub : ((i - 1 : ℕ) : ℝ) / (n : ℝ) < (i : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ hn hn1, Nat.cast_sub hi1, Nat.cast_add, Nat.cast_one]
      have : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hin
      nlinarith
    have hmul : ((i - 1 : ℕ) : ℝ) * ((b - a) / (n : ℝ)) <
        (i : ℝ) * ((b - a) / ((n + 1 : ℕ) : ℝ)) := by
      calc ((i - 1 : ℕ) : ℝ) * ((b - a) / (n : ℝ))
          = ((i - 1 : ℕ) : ℝ) / (n : ℝ) * (b - a) := by ring
        _ < (i : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) := mul_lt_mul_of_pos_right hsub hba
        _ = (i : ℝ) * ((b - a) / ((n + 1 : ℕ) : ℝ)) := by ring
    linarith
  · have hsub : (i : ℝ) / ((n + 1 : ℕ) : ℝ) < (i : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ hn1 hn, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hmul : (i : ℝ) * ((b - a) / ((n + 1 : ℕ) : ℝ)) <
        (i : ℝ) * ((b - a) / (n : ℝ)) := by
      calc (i : ℝ) * ((b - a) / ((n + 1 : ℕ) : ℝ))
          = (i : ℝ) / ((n + 1 : ℕ) : ℝ) * (b - a) := by ring
        _ < (i : ℝ) / (n : ℝ) * (b - a) := mul_lt_mul_of_pos_right hsub hba
        _ = (i : ℝ) * ((b - a) / (n : ℝ)) := by ring
    linarith

private lemma uniform_new2_lhs {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} :
    ∑ i ∈ Icc 1 n,
        (unifNode a b n i - unifNode a b n (i - 1)) * f (unifNode a b (n + 1) i) =
      ((b - a) / (n : ℝ)) * ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_Icc.mp hi
  rw [unifNode_def, unifNode_def, Nat.cast_sub hi'.1, Nat.cast_one]
  ring

private lemma uniform_new2_rhs {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Icc 0 n,
        (extPart a b n (unifNode a b n) ((i : ℤ) + 1) -
          extPart a b n (unifNode a b n) ((i : ℤ) - 1) +
          extPart a b (n + 1) (unifNode a b (n + 1)) (i : ℤ) -
          extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) + 1)) *
        f (unifNode a b n i)) =
      ((n : ℝ) + 2) / (n : ℝ) * upperRiemannAvg f a b n -
        ((b - a) / (n : ℝ)) * (f a + f b) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsplit : ∀ g : ℕ → ℝ, ∑ i ∈ Icc 0 n, g i =
      g 0 + g n + ∑ i ∈ Icc 1 (n - 1), g i := fun g ↦ by
    rw [sum_Icc_zero_split, sum_Icc_top_split _ hn hn]; ring
  rw [hsplit, upperRiemannAvg_def, hsplit]
  have h0_coeff :
      extPart a b n (unifNode a b n) (((0 : ℕ) : ℤ) + 1) -
        extPart a b n (unifNode a b n) (((0 : ℕ) : ℤ) - 1) +
        extPart a b (n + 1) (unifNode a b (n + 1)) ((0 : ℕ) : ℤ) -
        extPart a b (n + 1) (unifNode a b (n + 1)) (((0 : ℕ) : ℤ) + 1) =
      (b - a) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    have h1 : extPart a b n (unifNode a b n) (((0 : ℕ) : ℤ) + 1) = unifNode a b n 1 := by
      simpa using extPart_of_nat a b n (unifNode a b n) (i := 1) hn
    have h2 : extPart a b n (unifNode a b n) (((0 : ℕ) : ℤ) - 1) = a := by simp
    have h3 : extPart a b (n + 1) (unifNode a b (n + 1)) ((0 : ℕ) : ℤ) = a := by
      simpa using extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := 0) (Nat.zero_le _)
    have h4 : extPart a b (n + 1) (unifNode a b (n + 1)) (((0 : ℕ) : ℤ) + 1) =
        unifNode a b (n + 1) 1 := by
      simpa using extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := 1) (by omega)
    rw [h1, h2, h3, h4, unifNode_def, unifNode_def]
    push_cast; field_simp [hn0, hn1]; ring
  have hn_coeff :
      extPart a b n (unifNode a b n) ((n : ℤ) + 1) -
        extPart a b n (unifNode a b n) ((n : ℤ) - 1) +
        extPart a b (n + 1) (unifNode a b (n + 1)) (n : ℤ) -
        extPart a b (n + 1) (unifNode a b (n + 1)) ((n : ℤ) + 1) =
      (b - a) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    have h1 : extPart a b n (unifNode a b n) ((n : ℤ) + 1) = b :=
      extPart_succ_top a b n (unifNode a b n)
    have h2 : extPart a b n (unifNode a b n) ((n : ℤ) - 1) = unifNode a b n (n - 1) := by
      have := extPart_of_nat a b n (unifNode a b n) (i := n - 1) (by omega)
      have hc : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rwa [hc] at this
    have h3 : extPart a b (n + 1) (unifNode a b (n + 1)) (n : ℤ) = unifNode a b (n + 1) n :=
      extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (by omega)
    have h4 : extPart a b (n + 1) (unifNode a b (n + 1)) ((n : ℤ) + 1) = b := by
      have := extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := n + 1) le_rfl
      simpa [Nat.cast_add, unifNode_self a b (by omega : n + 1 ≠ 0)] using this
    rw [h1, h2, h3, h4, unifNode_def, unifNode_def, Nat.cast_sub hn]
    push_cast; field_simp [hn0, hn1]; ring
  have hmid : ∀ i ∈ Icc 1 (n - 1),
      (extPart a b n (unifNode a b n) ((i : ℤ) + 1) -
        extPart a b n (unifNode a b n) ((i : ℤ) - 1) +
        extPart a b (n + 1) (unifNode a b (n + 1)) (i : ℤ) -
        extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) + 1)) * f (unifNode a b n i) =
      (((n : ℝ) + 2) * (b - a) / ((n : ℝ) * ((n : ℝ) + 1))) * f (unifNode a b n i) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have h1 : extPart a b n (unifNode a b n) ((i : ℤ) + 1) = unifNode a b n (i + 1) := by
      have := extPart_of_nat a b n (unifNode a b n) (i := i + 1) (by omega)
      simpa [Nat.cast_add] using this
    have h2 : extPart a b n (unifNode a b n) ((i : ℤ) - 1) = unifNode a b n (i - 1) := by
      have := extPart_of_nat a b n (unifNode a b n) (i := i - 1) (by omega)
      have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rwa [hc] at this
    have h3 : extPart a b (n + 1) (unifNode a b (n + 1)) (i : ℤ) = unifNode a b (n + 1) i :=
      extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (by omega)
    have h4 : extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) + 1) =
        unifNode a b (n + 1) (i + 1) := by
      have := extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := i + 1) (by omega)
      simpa [Nat.cast_add] using this
    rw [h1, h2, h3, h4, unifNode_def, unifNode_def, unifNode_def, unifNode_def,
      Nat.cast_sub hi'.1]
    push_cast; congr 1; field_simp [hn0, hn1]; ring
  rw [h0_coeff, hn_coeff, unifNode_zero, unifNode_self a b (by omega), sum_congr rfl hmid,
    ← mul_sum]
  field_simp [hn0, hn1]; ring

private lemma uniform_new1_lhs {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Icc 0 n,
        (unifNode a b (n + 1) (i + 1) - unifNode a b (n + 1) i) * f (unifNode a b n i) =
      ((b - a) / ((n : ℝ) + 1)) * (f a + f b) +
        (((n : ℝ) - 1) / ((n : ℝ) + 1)) * lowerRiemannAvg f a b n := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hstep : ∀ i ∈ Icc 0 n,
      (unifNode a b (n + 1) (i + 1) - unifNode a b (n + 1) i) * f (unifNode a b n i) =
      ((b - a) / ((n : ℝ) + 1)) * f (unifNode a b n i) := by
    intro i _
    rw [unifNode_def, unifNode_def]; push_cast; ring
  rw [sum_congr rfl hstep, ← mul_sum, sum_Icc_zero_split,
    sum_Icc_top_split _ (by omega : 1 ≤ n) (by omega), unifNode_zero,
    unifNode_self a b (by omega), lowerRiemannAvg_def]
  field_simp [hn1, hnm1]; ring

private lemma uniform_new1_rhs {f : ℝ → ℝ} {a b : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    (∑ i ∈ Icc 0 (n + 1),
        (extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) + 1) -
          extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) - 1) +
          extPart a b n (unifNode a b n) ((i : ℤ) - 1) -
          extPart a b n (unifNode a b n) (i : ℤ)) *
        f (unifNode a b (n + 1) i)) =
      ((b - a) / ((n : ℝ) + 1)) * (f a + f b) +
        (((n : ℝ) - 1) / ((n : ℝ) + 1)) * lowerRiemannAvg f a b (n + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsplit : ∀ g : ℕ → ℝ, ∑ i ∈ Icc 0 (n + 1), g i =
      g 0 + g (n + 1) + ∑ i ∈ Icc 1 n, g i := fun g ↦ by
    rw [sum_Icc_zero_split, sum_Icc_top_split _ (by omega : 1 ≤ n + 1) (by omega),
      Nat.add_sub_cancel]; ring
  rw [hsplit]
  have h0_coeff :
      extPart a b (n + 1) (unifNode a b (n + 1)) (((0 : ℕ) : ℤ) + 1) -
        extPart a b (n + 1) (unifNode a b (n + 1)) (((0 : ℕ) : ℤ) - 1) +
        extPart a b n (unifNode a b n) (((0 : ℕ) : ℤ) - 1) -
        extPart a b n (unifNode a b n) ((0 : ℕ) : ℤ) =
      (b - a) / ((n : ℝ) + 1) := by
    have h1 : extPart a b (n + 1) (unifNode a b (n + 1)) (((0 : ℕ) : ℤ) + 1) =
        unifNode a b (n + 1) 1 := by
      simpa using extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := 1) (by omega)
    have h2 : extPart a b (n + 1) (unifNode a b (n + 1)) (((0 : ℕ) : ℤ) - 1) = a := by simp
    have h3 : extPart a b n (unifNode a b n) (((0 : ℕ) : ℤ) - 1) = a := by simp
    have h4 : extPart a b n (unifNode a b n) ((0 : ℕ) : ℤ) = a := by
      simpa using extPart_of_nat a b n (unifNode a b n) (i := 0) (Nat.zero_le _)
    rw [h1, h2, h3, h4, unifNode_def]; push_cast; ring
  have htop_coeff :
      extPart a b (n + 1) (unifNode a b (n + 1)) (((n + 1 : ℕ) : ℤ) + 1) -
        extPart a b (n + 1) (unifNode a b (n + 1)) (((n + 1 : ℕ) : ℤ) - 1) +
        extPart a b n (unifNode a b n) (((n + 1 : ℕ) : ℤ) - 1) -
        extPart a b n (unifNode a b n) ((n + 1 : ℕ) : ℤ) =
      (b - a) / ((n : ℝ) + 1) := by
    have h1 : extPart a b (n + 1) (unifNode a b (n + 1)) (((n + 1 : ℕ) : ℤ) + 1) = b :=
      extPart_succ_top a b (n + 1) (unifNode a b (n + 1))
    have h2 : extPart a b (n + 1) (unifNode a b (n + 1)) (((n + 1 : ℕ) : ℤ) - 1) =
        unifNode a b (n + 1) n := by
      have := extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := n) (by omega)
      have hc : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 := by omega
      rwa [hc] at this
    have h3 : extPart a b n (unifNode a b n) (((n + 1 : ℕ) : ℤ) - 1) = b := by
      have := extPart_of_nat a b n (unifNode a b n) (i := n) le_rfl
      have hc : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 := by omega
      rw [← hc, this, unifNode_self a b (by omega)]
    have h4 : extPart a b n (unifNode a b n) ((n + 1 : ℕ) : ℤ) = b := by simp [Nat.cast_add]
    rw [h1, h2, h3, h4, unifNode_def]; push_cast; field_simp [hn1]; ring
  have hmid : ∀ i ∈ Icc 1 n,
      (extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) + 1) -
        extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) - 1) +
        extPart a b n (unifNode a b n) ((i : ℤ) - 1) -
        extPart a b n (unifNode a b n) (i : ℤ)) * f (unifNode a b (n + 1) i) =
      (((n : ℝ) - 1) * (b - a) / ((n : ℝ) * ((n : ℝ) + 1))) * f (unifNode a b (n + 1) i) := by
    intro i hi
    have hi' := mem_Icc.mp hi
    have h1 : extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) + 1) =
        unifNode a b (n + 1) (i + 1) := by
      have := extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := i + 1) (by omega)
      simpa [Nat.cast_add] using this
    have h2 : extPart a b (n + 1) (unifNode a b (n + 1)) ((i : ℤ) - 1) =
        unifNode a b (n + 1) (i - 1) := by
      have := extPart_of_nat a b (n + 1) (unifNode a b (n + 1)) (i := i - 1) (by omega)
      have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rwa [hc] at this
    have h3 : extPart a b n (unifNode a b n) ((i : ℤ) - 1) = unifNode a b n (i - 1) := by
      have := extPart_of_nat a b n (unifNode a b n) (i := i - 1) (by omega)
      have hc : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rwa [hc] at this
    have h4 : extPart a b n (unifNode a b n) (i : ℤ) = unifNode a b n i :=
      extPart_of_nat a b n (unifNode a b n) hi'.2
    rw [h1, h2, h3, h4, unifNode_def, unifNode_def, unifNode_def, unifNode_def,
      Nat.cast_sub hi'.1]
    push_cast; congr 1; field_simp [hn0, hn1]; ring
  rw [h0_coeff, htop_coeff, unifNode_zero, unifNode_self a b (by omega : n + 1 ≠ 0),
    sum_congr rfl hmid, ← mul_sum, lowerRiemannAvg_def, Nat.add_sub_cancel]
  push_cast; field_simp [hn0, hn1]; ring

private lemma upperRiemannAvg_succ_expand (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    upperRiemannAvg f a b (n + 1) =
      ((b - a) / ((n : ℝ) + 2)) *
        (f a + f b + ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i)) := by
  rw [upperRiemannAvg_def, sum_Icc_zero_split,
    sum_Icc_top_split _ (by omega : 1 ≤ n + 1) (by omega), Nat.add_sub_cancel,
    unifNode_zero, unifNode_self a b (by omega : n + 1 ≠ 0)]
  push_cast; ring

private lemma unifNode_interlaced_le {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∀ i ∈ Icc 1 n, unifNode a b n (i - 1) ≤ unifNode a b (n + 1) i ∧
      unifNode a b (n + 1) i ≤ unifNode a b n i := fun i hi ↦ by
  have hi' := mem_Icc.mp hi
  have h := unifNode_interlaced_strict hab hi'.1 hi'.2
  exact ⟨h.1.le, h.2.le⟩

/-- If `f` is convex on `[a, b]` with `a < b`, then `A_{n+1} ≤ A_n` for all `n ≥ 1`. -/
theorem upperRiemannAvg_succ_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    upperRiemannAvg f a b (n + 1) ≤ upperRiemannAvg f a b n := by
  have hmain := sum_interlaced_le_left hf (unifNode_zero a b n) (unifNode_self a b (by omega))
    (unifNode_zero a b (n + 1)) (unifNode_self a b (by omega))
    (strictMonoOn_unifNode hab (by omega)) (unifNode_interlaced_le hab n)
  rw [uniform_new2_lhs, uniform_new2_rhs hn] at hmain
  rw [upperRiemannAvg_succ_expand]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmul : ((b - a) / (n : ℝ)) * (f a + f b + ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i)) ≤
      ((n : ℝ) + 2) / (n : ℝ) * upperRiemannAvg f a b n := by linarith
  have hmul' := mul_le_mul_of_nonneg_left hmul (div_nonneg hn_pos.le hn2_pos.le)
  calc ((b - a) / ((n : ℝ) + 2)) * (f a + f b + ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i))
      = ((n : ℝ) / ((n : ℝ) + 2)) *
          (((b - a) / (n : ℝ)) * (f a + f b + ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i))) := by
        field_simp [hn_pos.ne', hn2_pos.ne']
    _ ≤ ((n : ℝ) / ((n : ℝ) + 2)) * (((n : ℝ) + 2) / (n : ℝ) * upperRiemannAvg f a b n) := hmul'
    _ = upperRiemannAvg f a b n := by field_simp [hn_pos.ne', hn2_pos.ne']

/-- If `f` is convex on `[a, b]` with `a < b`, then `B_n ≤ B_{n+1}` for all `n ≥ 2`. -/
theorem lowerRiemannAvg_le_succ {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 2 ≤ n) :
    lowerRiemannAvg f a b n ≤ lowerRiemannAvg f a b (n + 1) := by
  have hmain := sum_interlaced_le_right hf (unifNode_zero a b n) (unifNode_self a b (by omega))
    (unifNode_zero a b (n + 1)) (unifNode_self a b (by omega))
    (strictMonoOn_unifNode hab (by omega)) (unifNode_interlaced_le hab n)
  rw [uniform_new1_lhs hn, uniform_new1_rhs hn] at hmain
  have hcoef : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  exact le_of_mul_le_mul_left (by linarith) hcoef

/-- If `f` is strictly convex on `[a, b]` with `a < b`, then `A_{n+1} < A_n` for all `n ≥ 1`. -/
theorem upperRiemannAvg_succ_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 1 ≤ n) :
    upperRiemannAvg f a b (n + 1) < upperRiemannAvg f a b n := by
  have hmain := sum_interlaced_lt_left hf (unifNode_zero a b n) (unifNode_self a b (by omega))
    (unifNode_zero a b (n + 1)) (unifNode_self a b (by omega))
    (strictMonoOn_unifNode hab (by omega)) (unifNode_interlaced_le hab n)
    (i₀ := 1) (mem_Icc.mpr ⟨le_rfl, hn⟩) (unifNode_interlaced_strict hab le_rfl hn)
  rw [uniform_new2_lhs, uniform_new2_rhs hn] at hmain
  rw [upperRiemannAvg_succ_expand]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmul : ((b - a) / (n : ℝ)) * (f a + f b + ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i)) <
      ((n : ℝ) + 2) / (n : ℝ) * upperRiemannAvg f a b n := by linarith
  have hmul' := mul_lt_mul_of_pos_left hmul (div_pos hn_pos hn2_pos)
  calc ((b - a) / ((n : ℝ) + 2)) * (f a + f b + ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i))
      = ((n : ℝ) / ((n : ℝ) + 2)) *
          (((b - a) / (n : ℝ)) * (f a + f b + ∑ i ∈ Icc 1 n, f (unifNode a b (n + 1) i))) := by
        field_simp [hn_pos.ne', hn2_pos.ne']
    _ < ((n : ℝ) / ((n : ℝ) + 2)) * (((n : ℝ) + 2) / (n : ℝ) * upperRiemannAvg f a b n) := hmul'
    _ = upperRiemannAvg f a b n := by field_simp [hn_pos.ne', hn2_pos.ne']

/-- If `f` is strictly convex on `[a, b]` with `a < b`, then `B_n < B_{n+1}` for all `n ≥ 2`. -/
theorem lowerRiemannAvg_lt_succ {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConvexOn ℝ (Set.Icc a b) f) {n : ℕ} (hn : 2 ≤ n) :
    lowerRiemannAvg f a b n < lowerRiemannAvg f a b (n + 1) := by
  have hstrict1 : unifNode a b (n + 1) 1 < unifNode a b n 1 ∧
      unifNode a b n 1 < unifNode a b (n + 1) 2 := by
    have h1 := (unifNode_interlaced_strict hab le_rfl (by omega : 1 ≤ n)).2
    have h2 := (unifNode_interlaced_strict hab (by omega : 1 ≤ 2) hn).1
    simpa using And.intro h1 h2
  have hmain := sum_interlaced_lt_right hf (unifNode_zero a b n) (unifNode_self a b (by omega))
    (unifNode_zero a b (n + 1)) (unifNode_self a b (by omega))
    (strictMonoOn_unifNode hab (by omega)) (unifNode_interlaced_le hab n)
    (i₀ := 1) (mem_Icc.mpr ⟨le_rfl, by omega⟩) hstrict1
  rw [uniform_new1_lhs hn, uniform_new1_rhs hn] at hmain
  have hcoef : (0 : ℝ) < ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  exact lt_of_mul_lt_mul_left (by linarith) hcoef.le

/-- Monotonicity of `A_n` over arbitrary indices `1 ≤ m ≤ n`: `A_n ≤ A_m`. -/
theorem upperRiemannAvg_antitone {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    upperRiemannAvg f a b n ≤ upperRiemannAvg f a b m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact (upperRiemannAvg_succ_le hab hf (hm.trans hmk)).trans ih

/-- Monotonicity of `B_n` over arbitrary indices `2 ≤ m ≤ n`: `B_m ≤ B_n`. -/
theorem lowerRiemannAvg_monotone {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Set.Icc a b) f) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    lowerRiemannAvg f a b m ≤ lowerRiemannAvg f a b n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (lowerRiemannAvg_le_succ hab hf (hm.trans hmk))

end MonotonicityAB

end Papers.arxiv_1310_6698
