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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Logarithmic, Identric, and Logarithmic Means

This module defines the binary logarithmic mean $L(a, b)$, the identric mean $I(a, b)$, and the
$p$-logarithmic (Stolarsky) mean $L_p(a, b)$, establishes their basic algebraic, symmetry, and
positivity properties, evaluates the integral formulas for power and logarithmic functions, and
proves the limit characterizations $\lim_{p \to 0} L_p(a, b) = I(a, b)$ and
$\lim_{p \to -1} L_p(a, b) = L(a, b)$.

## Main declarations

* `logarithmicMean`: the binary logarithmic mean $L(a, b) = (a - b) / (\log a - \log b)$ for
  $a \neq b$ and $L(a, a) = a$ on $(0, \infty) \times (0, \infty)$ (zero outside).
* `identricMean`: the identric mean $I(a, b) = e^{-1} (b^b / a^a)^{1/(b - a)}$ for $a \neq b$ and
  $I(a, a) = a$ on $(0, \infty) \times (0, \infty)$ (zero outside).
* `pLogMean`: the $p$-logarithmic mean $L_p(a, b)$, covering $p \notin \{0, -1\}$ via
  $((b^{p+1} - a^{p+1}) / ((p + 1)(b - a)))^{1/p}$ (also valid for $a, b \ge 0$ when $p > -1$,
  $p \neq 0$), $p = 0$ via `identricMean`, and $p = -1$ via `logarithmicMean`.
* `identricMean_eq_exp_integral_log`: integral identity
  $I(a, b) = \exp\left(\frac{1}{b - a} \int_a^b \log t \, dt\right)$ for $0 < a < b$.
* `pLogMean_rpow_eq_integral`: integral identity
  $L_p(a, b)^p = \frac{1}{b - a} \int_a^b t^p \, dt$ for $p \notin \{0, -1\}$ and $0 \le a < b$
  (with $0 < a$ when $p < -1$).
* `tendsto_pLogMean_zero`: $\lim_{p \to 0} L_p(a, b) = I(a, b)$ for $a, b > 0$.
* `tendsto_pLogMean_neg_one`: $\lim_{p \to -1} L_p(a, b) = L(a, b)$ for $a, b > 0$.

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

* Section 3.2, unnumbered mean definitions and limit identities (lines 399--431): `pLogMean`,
  `identricMean`, `logarithmicMean`, `tendsto_pLogMean_zero`, `tendsto_pLogMean_neg_one`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_1310_6698

section LogarithmicMean

/-- The binary **logarithmic mean** of `a` and `b`, defined on `(0, ∞) × (0, ∞)` by
`(a - b) / (log a - log b)` for `a ≠ b` and `a` for `a = b`, and extended by `0` whenever
`a ≤ 0` or `b ≤ 0`. -/
noncomputable def logarithmicMean (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then
    if a = b then a else (a - b) / (log a - log b)
  else 0

/-- Definitional expansion of `logarithmicMean`. -/
theorem logarithmicMean_def (a b : ℝ) :
    logarithmicMean a b =
      if 0 < a ∧ 0 < b then
        if a = b then a else (a - b) / (log a - log b)
      else 0 := by rfl

/-- On the diagonal `a ≥ 0`, `logarithmicMean a a = a`. -/
@[simp, grind =] theorem logarithmicMean_self {a : ℝ} (ha : 0 ≤ a) :
    logarithmicMean a a = a := by
  rw [logarithmicMean_def]
  rcases eq_or_lt_of_le ha with rfl | hpos <;> simp [*]

/-- Outside the positive quadrant on the left, `logarithmicMean a b = 0`. -/
@[simp, grind =] theorem logarithmicMean_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    logarithmicMean a b = 0 := by simp [logarithmicMean_def, not_lt.mpr ha]

/-- Outside the positive quadrant on the right, `logarithmicMean a b = 0`. -/
@[simp, grind =] theorem logarithmicMean_of_nonpos_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    logarithmicMean a b = 0 := by simp [logarithmicMean_def, not_lt.mpr hb]

/-- Off-diagonal formula for `logarithmicMean` on `(0, ∞) × (0, ∞)`. -/
theorem logarithmicMean_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    logarithmicMean a b = (a - b) / (log a - log b) := by simp [logarithmicMean_def, ha, hb, hab]

/-- `logarithmicMean` is symmetric in its two arguments on all of `ℝ × ℝ`. -/
theorem logarithmicMean_comm (a b : ℝ) : logarithmicMean a b = logarithmicMean b a := by
  rw [logarithmicMean_def, logarithmicMean_def]
  by_cases h : 0 < a ∧ 0 < b
  · simp only [h]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      rw [← neg_sub b a, ← neg_sub (log b) (log a), neg_div_neg_eq]
  · have h' : ¬(0 < b ∧ 0 < a) := fun p ↦ h ⟨p.2, p.1⟩
    simp [h, h']

/-- `logarithmicMean a b` is strictly positive whenever `a > 0` and `b > 0`. -/
theorem logarithmicMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logarithmicMean a b := by
  rw [logarithmicMean_def]
  simp only [ha, hb, and_self, ↓reduceIte]
  split_ifs with hab
  · exact ha
  · rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (log_lt_log ha hlt))
    · exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr (log_lt_log hb hlt))

end LogarithmicMean

section IdentricMean

/-- The **identric mean** of positive reals `a` and `b`, defined by
`I(a, b) = e⁻¹ * (b ^ b / a ^ a) ^ (1 / (b - a))` for `a ≠ b` and `I(a, a) = a` when `0 < a` and
`0 < b`, and extended by `0` outside `(0, ∞) × (0, ∞)`. -/
noncomputable def identricMean (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then
    if a = b then a else (exp 1)⁻¹ * (b ^ b / a ^ a) ^ (1 / (b - a))
  else 0

/-- Definitional expansion of `identricMean`. -/
theorem identricMean_def (a b : ℝ) :
    identricMean a b =
      if 0 < a ∧ 0 < b then
        if a = b then a else (exp 1)⁻¹ * (b ^ b / a ^ a) ^ (1 / (b - a))
      else 0 := by rfl

/-- On the diagonal `a ≥ 0`, `identricMean a a = a`. -/
@[simp, grind =] theorem identricMean_self {a : ℝ} (ha : 0 ≤ a) :
    identricMean a a = a := by
  rw [identricMean_def]
  rcases eq_or_lt_of_le ha with rfl | hpos <;> simp [*]

/-- Outside the positive quadrant on the left, `identricMean a b = 0`. -/
@[simp, grind =] theorem identricMean_of_nonpos_left {a : ℝ} (ha : a ≤ 0) (b : ℝ) :
    identricMean a b = 0 := by
  simp [identricMean_def, not_lt.mpr ha]

/-- Outside the positive quadrant on the right, `identricMean a b = 0`. -/
@[simp, grind =] theorem identricMean_of_nonpos_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    identricMean a b = 0 := by
  simp [identricMean_def, not_lt.mpr hb]

/-- Off-diagonal formula for `identricMean` on `(0, ∞) × (0, ∞)`. -/
theorem identricMean_of_pos_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    identricMean a b = (exp 1)⁻¹ * (b ^ b / a ^ a) ^ (1 / (b - a)) := by
  simp [identricMean_def, ha, hb, hab]

/-- Exponential-logarithmic formula for `identricMean` on off-diagonal positive pairs. -/
theorem identricMean_eq_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    identricMean a b = exp ((b * log b - a * log a) / (b - a) - 1) := by
  rw [identricMean_of_pos_ne ha hb hab]
  have haa : 0 < a ^ a := rpow_pos_of_pos ha a
  have hbb : 0 < b ^ b := rpow_pos_of_pos hb b
  rw [rpow_def_of_pos (div_pos hbb haa), log_div hbb.ne' haa.ne', log_rpow hb, log_rpow ha,
    ← exp_neg, ← exp_add]
  congr 1
  ring

/-- `identricMean` is symmetric on all of `ℝ × ℝ`. -/
theorem identricMean_comm (a b : ℝ) : identricMean a b = identricMean b a := by
  by_cases h : 0 < a ∧ 0 < b
  · by_cases hab : a = b
    · subst hab; rfl
    · rw [identricMean_eq_exp h.1 h.2 hab, identricMean_eq_exp h.2 h.1 (Ne.symm hab)]
      congr 1
      have hsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hsub' : a - b ≠ 0 := sub_ne_zero.mpr hab
      field_simp [hsub, hsub']
      ring
  · have h' : ¬(0 < b ∧ 0 < a) := fun p ↦ h ⟨p.2, p.1⟩
    simp [identricMean_def, h, h']

/-- `identricMean a b` is strictly positive for `a, b > 0`. -/
theorem identricMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < identricMean a b := by
  by_cases hab : a = b
  · subst hab; simpa [ha.le] using ha
  · rw [identricMean_eq_exp ha hb hab]; exact exp_pos _

/-- Integral representation of `identricMean`:
`I(a, b) = exp ((b - a)⁻¹ * ∫ t in a..b, log t)` for `0 < a < b`. -/
theorem identricMean_eq_exp_integral_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    identricMean a b = exp ((b - a)⁻¹ * ∫ t in a..b, log t) := by
  have hb : 0 < b := ha.trans hab
  rw [identricMean_eq_exp ha hb hab.ne]
  congr 1
  have hcont : ContinuousOn log (uIcc a b) := by
    refine continuousOn_log.mono ?_
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    exact (ha.trans_le hx.1).ne'
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ t * log t - t) (log x) x := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    have hx0 : x ≠ 0 := (ha.trans_le hx.1).ne'
    have h1 := ((hasDerivAt_id' x).mul (hasDerivAt_log hx0)).sub (hasDerivAt_id' x)
    convert h1 using 1
    rw [one_mul, mul_inv_cancel₀ hx0, add_sub_cancel_right]
  have hint : ∫ t in a..b, log t = (b * log b - b) - (a * log a - a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hba]
  ring

/-- Limit of `I(a, b)` as `a → 0+` equals `b / e` for `b > 0`. -/
theorem tendsto_identricMean_zero_right {b : ℝ} (hb : 0 < b) :
    Tendsto (fun a ↦ identricMean a b) (𝓝[>] 0) (𝓝 (b / exp 1)) := by
  have hev : (fun a ↦ identricMean a b) =ᶠ[𝓝[>] 0]
      fun a ↦ exp ((b * log b - a * log a) / (b - a) - 1) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with a ha
    exact identricMean_eq_exp ha.1 hb ha.2.ne
  rw [tendsto_congr' hev]
  have hmul : Tendsto (fun a : ℝ ↦ a * log a) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun a : ℝ ↦ a * log a) (𝓝 0) (𝓝 0) := by
      simpa using continuous_mul_log.tendsto 0
    exact h.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun a : ℝ ↦ b * log b - a * log a) (𝓝[>] 0) (𝓝 (b * log b - 0)) :=
    tendsto_const_nhds.sub hmul
  have hden : Tendsto (fun a : ℝ ↦ b - a) (𝓝[>] 0) (𝓝 (b - 0)) :=
    tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hdiv : Tendsto (fun a : ℝ ↦ (b * log b - a * log a) / (b - a) - 1) (𝓝[>] 0)
      (𝓝 ((b * log b - 0) / (b - 0) - 1)) :=
    (hnum.div hden (by simpa using hb.ne')).sub tendsto_const_nhds
  have hval : exp ((b * log b - 0) / (b - 0) - 1) = b / exp 1 := by
    rw [sub_zero, sub_zero, mul_div_cancel_left₀ _ hb.ne', exp_sub, exp_log hb]
  have hexp := (continuous_exp.tendsto _).comp hdiv
  rw [hval] at hexp
  exact hexp

end IdentricMean

section PLogMean

/-- The **$p$-logarithmic mean** (Stolarsky mean) `L_p(a, b)`:
- for `p = 0`, `identricMean a b`;
- for `p = -1`, `logarithmicMean a b`;
- for `p ≠ 0`, `p ≠ -1`, and `0 ≤ a, b` (with `0 < a, b` when `p < -1`), equal to `a` when
  `a = b` and `((b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))) ^ (1 / p)` when `a ≠ b`;
- extended by `0` outside its domain. -/
noncomputable def pLogMean (p a b : ℝ) : ℝ :=
  if p = 0 then identricMean a b
  else if p = -1 then logarithmicMean a b
  else if (0 < a ∧ 0 < b) ∨ (-1 < p ∧ 0 ≤ a ∧ 0 ≤ b) then
    if a = b then a
    else ((b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))) ^ (1 / p)
  else 0

/-- Definitional expansion of `pLogMean`. -/
theorem pLogMean_def (p a b : ℝ) :
    pLogMean p a b =
      if p = 0 then identricMean a b
      else if p = -1 then logarithmicMean a b
      else if (0 < a ∧ 0 < b) ∨ (-1 < p ∧ 0 ≤ a ∧ 0 ≤ b) then
        if a = b then a
        else ((b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))) ^ (1 / p)
      else 0 := by rfl

/-- At `p = 0`, `pLogMean 0 a b = identricMean a b`. -/
@[simp, grind =] theorem pLogMean_zero (a b : ℝ) : pLogMean 0 a b = identricMean a b := by
  simp [pLogMean_def]

/-- At `p = -1`, `pLogMean (-1) a b = logarithmicMean a b`. -/
@[simp, grind =] theorem pLogMean_neg_one (a b : ℝ) :
    pLogMean (-1) a b = logarithmicMean a b := by
  rw [pLogMean_def]
  have h : (-1 : ℝ) ≠ 0 := by norm_num
  simp [h]

/-- On the positive diagonal `a > 0`, `pLogMean p a a = a`. -/
@[simp, grind =] theorem pLogMean_self_of_pos (p : ℝ) {a : ℝ} (ha : 0 < a) :
    pLogMean p a a = a := by
  rw [pLogMean_def]
  by_cases h0 : p = 0
  · simp [h0, ha.le]
  by_cases h1 : p = -1
  · simp [h1, ha.le]
  simp [h0, h1, ha]

/-- Off-diagonal formula for `pLogMean` when `p ≠ 0`, `p ≠ -1`, and `0 < a, b`. -/
theorem pLogMean_of_pos_ne {p a b : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    pLogMean p a b = ((b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))) ^ (1 / p) := by
  simp [pLogMean_def, hp0, hp1, ha, hb, hab]

/-- Off-diagonal formula for `pLogMean` when `-1 < p`, `p ≠ 0`, `0 ≤ a`, `0 ≤ b`, `a ≠ b`. -/
theorem pLogMean_of_gt_neg_one_ne {p a b : ℝ} (hp0 : p ≠ 0) (hp1 : -1 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    pLogMean p a b = ((b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))) ^ (1 / p) := by
  have hne : p ≠ -1 := ne_of_gt hp1
  simp [pLogMean_def, hp0, hne, hp1, ha, hb, hab]

/-- `pLogMean p` is symmetric in `a` and `b`. -/
theorem pLogMean_comm (p a b : ℝ) : pLogMean p a b = pLogMean p b a := by
  rw [pLogMean_def, pLogMean_def]
  by_cases hp0 : p = 0
  · simp [hp0, identricMean_comm]
  by_cases hp1 : p = -1
  · simp [hp1, logarithmicMean_comm]
  simp only [hp0, hp1, ↓reduceIte]
  have hcond : ((0 < a ∧ 0 < b) ∨ (-1 < p ∧ 0 ≤ a ∧ 0 ≤ b)) ↔
      ((0 < b ∧ 0 < a) ∨ (-1 < p ∧ 0 ≤ b ∧ 0 ≤ a)) := by tauto
  by_cases hc : (0 < a ∧ 0 < b) ∨ (-1 < p ∧ 0 ≤ a ∧ 0 ≤ b)
  · have hc' : (0 < b ∧ 0 < a) ∨ (-1 < p ∧ 0 ≤ b ∧ 0 ≤ a) := hcond.mp hc
    simp only [hc, hc', ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      congr 1
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hp1' : p + 1 ≠ 0 := by intro h; apply hp1; linarith
      field_simp [hba, hab', hp1']
      ring
  · have hc' : ¬((0 < b ∧ 0 < a) ∨ (-1 < p ∧ 0 ≤ b ∧ 0 ≤ a)) := fun h ↦ hc (hcond.mpr h)
    simp [hc, hc']

/-- Positivity of the divided difference `(b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))`
for `0 < a < b` and `p ≠ -1`. -/
private lemma div_diff_rpow_pos {p a b : ℝ} (hp1 : p ≠ -1) (ha : 0 < a) (hab : a < b) :
    0 < (b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a)) := by
  rcases lt_or_gt_of_ne hp1 with hlt | hgt
  · have hp : p + 1 < 0 := by linarith
    have hnum : b ^ (p + 1) < a ^ (p + 1) := rpow_lt_rpow_of_neg ha hab hp
    exact div_pos_of_neg_of_neg (sub_neg.mpr hnum) (mul_neg_of_neg_of_pos hp (sub_pos.mpr hab))
  · have hp : 0 < p + 1 := by linarith
    have hnum : a ^ (p + 1) < b ^ (p + 1) := rpow_lt_rpow ha.le hab hp
    exact div_pos (sub_pos.mpr hnum) (mul_pos hp (sub_pos.mpr hab))

/-- Positivity of the divided difference when `-1 < p` and `0 ≤ a < b`. -/
private lemma div_diff_rpow_pos_of_gt {p a b : ℝ} (hp1 : -1 < p) (ha : 0 ≤ a) (hab : a < b) :
    0 < (b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a)) := by
  have hp : 0 < p + 1 := by linarith
  have hnum : a ^ (p + 1) < b ^ (p + 1) := rpow_lt_rpow ha hab hp
  exact div_pos (sub_pos.mpr hnum) (mul_pos hp (sub_pos.mpr hab))

/-- Integral evaluation `∫ t in a..b, t ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1)`
for `0 ≤ a < b` when `-1 < p`, or `0 < a < b` when `p ≠ -1`. -/
theorem integral_rpow_eq_div_diff {p a b : ℝ} (hp1 : p ≠ -1)
    (hdom : (0 < a ∧ a < b) ∨ (-1 < p ∧ 0 ≤ a ∧ a < b)) :
    ∫ t in a..b, t ^ p = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  rcases hdom with ⟨ha, hab⟩ | ⟨hp, ha, hab⟩
  · refine _root_.integral_rpow (Or.inr ⟨hp1, ?_⟩)
    intro h0
    rw [uIcc_of_le hab.le] at h0
    linarith [h0.1]
  · exact _root_.integral_rpow (Or.inl hp)

/-- Power-mean integral identity: for `p ≠ 0`, `p ≠ -1`, and either `0 < a < b` or
`-1 < p` with `0 ≤ a < b`,
`L_p(a, b) ^ p = (b - a)⁻¹ * ∫ t in a..b, t ^ p`. -/
theorem pLogMean_rpow_eq_integral {p a b : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1)
    (hdom : (0 < a ∧ a < b) ∨ (-1 < p ∧ 0 ≤ a ∧ a < b)) :
    (pLogMean p a b) ^ p = (b - a)⁻¹ * ∫ t in a..b, t ^ p := by
  have hq_pos : 0 < (b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a)) := by
    rcases hdom with ⟨ha, hab⟩ | ⟨hp, ha, hab⟩
    · exact div_diff_rpow_pos hp1 ha hab
    · exact div_diff_rpow_pos_of_gt hp ha hab
  have hpLog : pLogMean p a b =
      ((b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))) ^ (1 / p) := by
    rcases hdom with ⟨ha, hab⟩ | ⟨hp, ha, hab⟩
    · exact pLogMean_of_pos_ne hp0 hp1 ha (ha.trans hab) hab.ne
    · exact pLogMean_of_gt_neg_one_ne hp0 hp ha (ha.trans hab.le) hab.ne
  rw [hpLog, ← rpow_mul hq_pos.le, one_div_mul_cancel hp0, rpow_one,
    integral_rpow_eq_div_diff hp1 hdom, div_mul_eq_div_div_swap]
  ring

/-- For `p = -1` and `0 < a < b`, `(b - a)⁻¹ * ∫ t in a..b, t⁻¹ = (L(a, b))⁻¹`. -/
theorem logarithmicMean_inv_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (logarithmicMean a b)⁻¹ = (b - a)⁻¹ * ∫ t in a..b, t⁻¹ := by
  have hb : 0 < b := ha.trans hab
  have hnot0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab.le]
    intro h0; linarith [h0.1]
  rw [_root_.integral_inv hnot0, logarithmicMean_of_pos_ne ha hb hab.ne, inv_div]
  have hlog : log (b / a) = -(log a - log b) := by
    rw [log_div hb.ne' ha.ne']; ring
  rw [hlog]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
  field_simp [hba, hab']
  ring

/-- Limit characterization at `p = 0`: for `a, b > 0`, `lim_{p → 0} L_p(a, b) = I(a, b)`. -/
theorem tendsto_pLogMean_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun p ↦ pLogMean p a b) (𝓝[≠] 0) (𝓝 (identricMean a b)) := by
  by_cases hab : a = b
  · subst hab
    rw [identricMean_self ha.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with p
    exact (pLogMean_self_of_pos p ha).symm
  wlog hlt : a < b generalizing a b
  · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
    simpa [pLogMean_comm, identricMean_comm] using this hb ha (Ne.symm hab) hgt
  let q : ℝ → ℝ := fun p ↦ (b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))
  have hq0 : q 0 = 1 := by
    simp only [q, zero_add, rpow_one, one_mul]
    exact div_self (sub_ne_zero.mpr hlt.ne')
  have hq_deriv : HasDerivAt q ((b * log b - a * log a) / (b - a) - 1) 0 := by
    have hnum_b : HasDerivAt (fun p : ℝ ↦ b ^ (p + 1)) (b * log b) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).add_const 1).const_rpow hb
      simpa [zero_add, rpow_one, mul_comm] using h1
    have hnum_a : HasDerivAt (fun p : ℝ ↦ a ^ (p + 1)) (a * log a) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).add_const 1).const_rpow ha
      simpa [zero_add, rpow_one, mul_comm] using h1
    have hnum : HasDerivAt (fun p : ℝ ↦ b ^ (p + 1) - a ^ (p + 1)) (b * log b - a * log a) 0 :=
      hnum_b.sub hnum_a
    have hden : HasDerivAt (fun p : ℝ ↦ (p + 1) * (b - a)) (b - a) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).add_const 1).mul_const (b - a))
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiv := hnum.div hden (by simpa [zero_add] using hba)
    convert hdiv using 1
    simp only [zero_add, rpow_one, one_mul]
    field_simp [hba]
  have hlogq : HasDerivAt (fun p ↦ log (q p)) ((b * log b - a * log a) / (b - a) - 1) 0 := by
    have h := hq_deriv.log (by rw [hq0]; exact one_ne_zero)
    simpa [hq0] using h
  have hslope : Tendsto (fun p ↦ log (q p) / p) (𝓝[≠] 0)
      (𝓝 ((b * log b - a * log a) / (b - a) - 1)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hlogq
    refine h.congr fun p ↦ ?_
    simp [slope_def_field, hq0, log_one]
  have hexp : Tendsto (fun p ↦ exp (log (q p) / p)) (𝓝[≠] 0) (𝓝 (identricMean a b)) := by
    rw [identricMean_eq_exp ha hb hlt.ne]
    exact (continuous_exp.tendsto _).comp hslope
  refine hexp.congr' ?_
  have hmem' : {p : ℝ | -1 < p} ∈ 𝓝 (0 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hmem', self_mem_nhdsWithin] with p hp_gt hp0
  have hp1 : p ≠ -1 := ne_of_gt hp_gt
  have hqpos : 0 < q p := div_diff_rpow_pos hp1 ha hlt
  rw [pLogMean_of_pos_ne hp0 hp1 ha hb hlt.ne, rpow_def_of_pos hqpos, div_eq_mul_inv, one_div]

/-- Limit characterization at `p = -1`: for `a, b > 0`, `lim_{p → -1} L_p(a, b) = L(a, b)`. -/
theorem tendsto_pLogMean_neg_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun p ↦ pLogMean p a b) (𝓝[≠] (-1)) (𝓝 (logarithmicMean a b)) := by
  by_cases hab : a = b
  · subst hab
    rw [logarithmicMean_self ha.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards with p
    exact (pLogMean_self_of_pos p ha).symm
  wlog hlt : a < b generalizing a b
  · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
    simpa [pLogMean_comm, logarithmicMean_comm] using this hb ha (Ne.symm hab) hgt
  let g : ℝ → ℝ := fun p ↦ b ^ (p + 1) - a ^ (p + 1)
  have hg_deriv : HasDerivAt g (log b - log a) (-1) := by
    have hb' : HasDerivAt (fun p : ℝ ↦ b ^ (p + 1)) (log b) (-1) := by
      have h1 := ((hasDerivAt_id (-1 : ℝ)).add_const 1).const_rpow hb
      simpa using h1
    have ha' : HasDerivAt (fun p : ℝ ↦ a ^ (p + 1)) (log a) (-1) := by
      have h1 := ((hasDerivAt_id (-1 : ℝ)).add_const 1).const_rpow ha
      simpa using h1
    exact hb'.sub ha'
  have hg_slope : Tendsto (fun p ↦ (b ^ (p + 1) - a ^ (p + 1)) / (p + 1)) (𝓝[≠] (-1))
      (𝓝 (log b - log a)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hg_deriv
    refine h.congr fun p ↦ ?_
    simp [slope_def_field, g, sub_neg_eq_add]
  have hq_lim : Tendsto (fun p ↦ (b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a)))
      (𝓝[≠] (-1)) (𝓝 ((log b - log a) / (b - a))) := by
    have hdiv := hg_slope.div_const (b - a)
    refine hdiv.congr fun p ↦ ?_
    rw [div_div]
  have hlim_pos : 0 < (log b - log a) / (b - a) :=
    div_pos (sub_pos.mpr (log_lt_log ha hlt)) (sub_pos.mpr hlt)
  have hexp_lim : Tendsto (fun p : ℝ ↦ 1 / p) (𝓝[≠] (-1)) (𝓝 (1 / (-1 : ℝ))) :=
    tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (by norm_num)
  have hrpow : Tendsto
      (fun p ↦ ((b ^ (p + 1) - a ^ (p + 1)) / ((p + 1) * (b - a))) ^ (1 / p))
      (𝓝[≠] (-1)) (𝓝 (((log b - log a) / (b - a)) ^ (1 / (-1 : ℝ)))) :=
    hq_lim.rpow hexp_lim (Or.inl hlim_pos.ne')
  have hval : ((log b - log a) / (b - a)) ^ (1 / (-1 : ℝ)) = logarithmicMean a b := by
    have h1 : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
    rw [h1, rpow_neg_one, inv_div, logarithmicMean_of_pos_ne ha hb hlt.ne]
    have hlog : log a - log b = -(log b - log a) := by ring
    have hsub : a - b = -(b - a) := by ring
    rw [hlog, hsub, neg_div_neg_eq]
  rw [hval] at hrpow
  refine hrpow.congr' ?_
  have hmem : {p : ℝ | p < 0} ∈ 𝓝 (-1 : ℝ) := isOpen_Iio.mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with p hp_lt hp1
  exact (pLogMean_of_pos_ne hp_lt.ne hp1 ha hb hlt.ne).symm

end PLogMean

end Papers.arxiv_1310_6698
