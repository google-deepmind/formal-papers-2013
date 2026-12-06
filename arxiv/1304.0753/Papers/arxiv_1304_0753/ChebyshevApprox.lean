module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacopo D'Aurizio, "A generalization of the Shafer-Fink inequality", arXiv:1304.0753v1 (April 2013;
manuscript dated 02-03-2013), https://arxiv.org/abs/1304.0753. Original paper copyright (c) 2013
Jacopo D'Aurizio, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev Series Expansion and Uniform Approximation of `Real.arctan`

This module formalizes the Chebyshev polynomial expansion of `Real.arctan (m * x)`, the uniform
Chebyshev truncation error bound on `[-1, 1]` and `[0, 1]`, and the global algebraic-argument
lifting bound on `ℝ` from Jacopo D'Aurizio, *A generalization of the Shafer-Fink inequality*
(`arXiv:1304.0753`, `main.tex`).

## Main declarations

* `Papers.arxiv_1304_0753.chebArctanParam`, `Papers.arxiv_1304_0753.chebArctanParam_def`,
  `Papers.arxiv_1304_0753.abs_chebArctanParam_lt_one`,
  `Papers.arxiv_1304_0753.chebArctanParam_mem_Ioo`,
  `Papers.arxiv_1304_0753.chebArctanParam_mem_Icc`,
  `Papers.arxiv_1304_0753.one_sub_chebArctanParam_sq`,
  `Papers.arxiv_1304_0753.two_mul_chebArctanParam_div`,
  `Papers.arxiv_1304_0753.two_mul_arctan_chebArctanParam`: the algebraic half-angle parameter
  `m / (1 + √(1 + m ^ 2))`, its unit-interval bounds, and the angle-bisection identity.
* `Papers.arxiv_1304_0753.chebArctanGenTerm`, `Papers.arxiv_1304_0753.chebArctanGenTerm_def`,
  `Papers.arxiv_1304_0753.chebArctanSum`, `Papers.arxiv_1304_0753.chebArctanSum_def`,
  `Papers.arxiv_1304_0753.chebArctanSum_zero`,
  `Papers.arxiv_1304_0753.chebArctanSum_eq_sum_chebArctanGenTerm`,
  `Papers.arxiv_1304_0753.two_mul_chebArctanSum_chebArctanParam`: general Chebyshev series term and
  truncated Chebyshev approximation sum for `Real.arctan`.
* `Papers.arxiv_1304_0753.hasSum_arctan_mul_chebyshev`,
  `Papers.arxiv_1304_0753.summable_chebArctanGenTerm`,
  `Papers.arxiv_1304_0753.tsum_arctan_mul_chebyshev`,
  `Papers.arxiv_1304_0753.hasSum_arctan_natCast_mul_chebyshev`: exact Chebyshev series expansion of
  `Real.arctan (m * x)` for all `m : ℝ` and `x ∈ [-1, 1]`, together with its `m : ℕ` and
  `x ∈ (-1, 1)` specialization.
* `Papers.arxiv_1304_0753.abs_arctan_sub_chebArctanSum_le_of_mem_Icc`,
  `Papers.arxiv_1304_0753.abs_arctan_sub_chebArctanSum_le`: uniform truncation error bound
  `|Real.arctan x - chebArctanSum n x| ≤ 1 / (1 + √2) ^ (2 * n + 3)` on `[-1, 1]` and `[0, 1]`.
* `Papers.arxiv_1304_0753.abs_arctan_sub_chebArctanLift_le`: global uniform bound
  `|Real.arctan x - 2 * chebArctanSum n (chebArctanParam x)| ≤ 1 / (3 + 2 * √2) ^ n` for all
  `n : ℕ` and `x : ℝ`.

## Source correspondence

* `main.tex` (`arXiv:1304.0753v1`, April 2013):
  * Lines 229–237 (third lemma):
    `Papers.arxiv_1304_0753.chebArctanSum`, `Papers.arxiv_1304_0753.chebArctanGenTerm`,
    `Papers.arxiv_1304_0753.hasSum_arctan_mul_chebyshev`,
    `Papers.arxiv_1304_0753.hasSum_arctan_natCast_mul_chebyshev`,
    `Papers.arxiv_1304_0753.abs_arctan_sub_chebArctanSum_le_of_mem_Icc`,
    `Papers.arxiv_1304_0753.abs_arctan_sub_chebArctanSum_le`.
  * Lines 239–242 (sixth theorem):
    `Papers.arxiv_1304_0753.abs_arctan_sub_chebArctanLift_le`.
-/

public section

namespace Papers.arxiv_1304_0753

/-! ### Algebraic Parameter and Truncated Chebyshev Sum -/

/-- The algebraic half-angle parameter `m / (1 + √(1 + m ^ 2))` appearing in the Chebyshev
expansion of `Real.arctan (m * x)`. -/
@[expose] noncomputable def chebArctanParam (m : ℝ) : ℝ :=
  m / (1 + √(1 + m ^ 2))

theorem chebArctanParam_def (m : ℝ) :
    chebArctanParam m = m / (1 + √(1 + m ^ 2)) :=
  rfl

@[simp, grind =]
theorem chebArctanParam_zero : chebArctanParam 0 = 0 := by
  simp [chebArctanParam_def]

@[simp, grind =]
theorem chebArctanParam_neg (m : ℝ) : chebArctanParam (-m) = -chebArctanParam m := by
  simp [chebArctanParam_def, neg_div]

@[simp]
theorem chebArctanParam_one : chebArctanParam 1 = 1 / (1 + √2) := by
  rw [chebArctanParam_def]
  norm_num

/-- The parameter `chebArctanParam m` always has absolute value strictly less than `1`. -/
theorem abs_chebArctanParam_lt_one (m : ℝ) : |chebArctanParam m| < 1 := by
  have hden : 0 < 1 + √(1 + m ^ 2) := by positivity
  have hm : |m| ≤ √(1 + m ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])
  rw [chebArctanParam_def, abs_div, abs_of_pos hden, div_lt_one hden]
  linarith

/-- For every `m : ℝ`, `chebArctanParam m` lies in the open unit interval `(-1, 1)`. -/
theorem chebArctanParam_mem_Ioo (m : ℝ) : chebArctanParam m ∈ Set.Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (abs_chebArctanParam_lt_one m)

/-- For every `m : ℝ`, `chebArctanParam m` lies in the closed unit interval `[-1, 1]`. -/
theorem chebArctanParam_mem_Icc (m : ℝ) : chebArctanParam m ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (chebArctanParam_mem_Ioo m)

/-- Exact identity `1 - (chebArctanParam m) ^ 2 = 2 / (1 + √(1 + m ^ 2))`. -/
theorem one_sub_chebArctanParam_sq (m : ℝ) :
    1 - chebArctanParam m ^ 2 = 2 / (1 + √(1 + m ^ 2)) := by
  have hs2 : √(1 + m ^ 2) ^ 2 = 1 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 1 + √(1 + m ^ 2) ≠ 0 := by positivity
  rw [chebArctanParam_def]
  field_simp [hden]
  linear_combination hs2

/-- Exact rational reconstruction of `m` from `chebArctanParam m`:
`2 * chebArctanParam m / (1 - chebArctanParam m ^ 2) = m`. -/
theorem two_mul_chebArctanParam_div (m : ℝ) :
    2 * chebArctanParam m / (1 - chebArctanParam m ^ 2) = m := by
  have hden : 1 + √(1 + m ^ 2) ≠ 0 := by positivity
  rw [one_sub_chebArctanParam_sq, chebArctanParam_def]
  field_simp [hden]

/-- Global angle-bisection identity for `Real.arctan`:
`2 * Real.arctan (chebArctanParam m) = Real.arctan m` for every `m : ℝ`. -/
theorem two_mul_arctan_chebArctanParam (m : ℝ) :
    2 * Real.arctan (chebArctanParam m) = Real.arctan m := by
  obtain ⟨hm1, hm2⟩ := chebArctanParam_mem_Ioo m
  rw [Real.two_mul_arctan hm1 hm2, two_mul_chebArctanParam_div]

/-- The `k`-th unscaled Chebyshev series term
`((-1) ^ k / (2 * k + 1)) * (chebArctanParam m) ^ (2 * k + 1) * T_{2 * k + 1}(x)` for
`Real.arctan (m * x) / 2`. -/
@[expose] noncomputable def chebArctanGenTerm (m x : ℝ) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k / (2 * k + 1 : ℝ)) * (chebArctanParam m) ^ (2 * k + 1) *
    (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x

theorem chebArctanGenTerm_def (m x : ℝ) (k : ℕ) :
    chebArctanGenTerm m x k =
      ((-1 : ℝ) ^ k / (2 * k + 1 : ℝ)) * (chebArctanParam m) ^ (2 * k + 1) *
        (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x :=
  rfl

@[simp]
theorem chebArctanGenTerm_zero_left (x : ℝ) (k : ℕ) : chebArctanGenTerm 0 x k = 0 := by
  simp [chebArctanGenTerm_def]

/-- The `n`-th truncated Chebyshev polynomial approximation to `Real.arctan x`:
`2 * ∑ k ∈ Finset.range (n + 1), ((-1) ^ k / ((2 * k + 1) * (1 + √2) ^ (2 * k + 1))) *
T_{2 * k + 1}(x)`. -/
@[expose] noncomputable def chebArctanSum (n : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range (n + 1),
    ((-1 : ℝ) ^ k / (((2 * k + 1 : ℕ) : ℝ) * (1 + √2) ^ (2 * k + 1))) *
      (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x

theorem chebArctanSum_def (n : ℕ) (x : ℝ) :
    chebArctanSum n x =
      2 * ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k / (((2 * k + 1 : ℕ) : ℝ) * (1 + √2) ^ (2 * k + 1))) *
          (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x :=
  rfl

/-- At `n = 0`, `chebArctanSum 0 x` simplifies to `2 / (1 + √2) * x`. -/
@[simp]
theorem chebArctanSum_zero (x : ℝ) : chebArctanSum 0 x = 2 / (1 + √2) * x := by
  simp [chebArctanSum_def]
  ring

/-- Expresses `chebArctanSum n x` as the `(n + 1)`-th partial sum of
`2 * chebArctanGenTerm 1 x k`. -/
theorem chebArctanSum_eq_sum_chebArctanGenTerm (n : ℕ) (x : ℝ) :
    chebArctanSum n x = ∑ k ∈ Finset.range (n + 1), 2 * chebArctanGenTerm 1 x k := by
  rw [chebArctanSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chebArctanGenTerm_def, chebArctanParam_one, one_div, inv_pow,
    show (((2 * k + 1 : ℕ) : ℝ)) = (2 * (k : ℝ) + 1) by push_cast; rfl, div_eq_mul_inv, mul_inv]
  ring

/-- Doubling `chebArctanSum n` evaluated at `chebArctanParam x` yields the lifted Chebyshev sum
approximating `Real.arctan x` on all of `ℝ`. -/
theorem two_mul_chebArctanSum_chebArctanParam (n : ℕ) (x : ℝ) :
    2 * chebArctanSum n (chebArctanParam x) =
      4 * ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k / (((2 * k + 1 : ℕ) : ℝ) * (1 + √2) ^ (2 * k + 1))) *
          (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval (x / (1 + √(1 + x ^ 2))) := by
  rw [chebArctanSum_def, chebArctanParam_def]
  ring

/-! ### Chebyshev Infinite Series Identity -/

private lemma two_mul_complex_arctan_re (w : ℂ) :
    2 * (Complex.arctan w).re = ((1 + w * Complex.I) / (1 - w * Complex.I)).arg := by
  have hmul : (2 : ℂ) * Complex.arctan w =
      -Complex.I * Complex.log ((1 + w * Complex.I) / (1 - w * Complex.I)) := by
    rw [Complex.arctan]
    ring
  have hre : 2 * (Complex.arctan w).re = ((2 : ℂ) * Complex.arctan w).re := by
    simp
  rw [hre, hmul, ← Complex.log_im]
  simp

private lemma complex_cayley_arg_eq_arctan (m θ : ℝ) :
    let α : ℝ := chebArctanParam m
    let w : ℂ := (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ((1 + w * Complex.I) / (1 - w * Complex.I)).arg = Real.arctan (m * Real.cos θ) := by
  intro α w
  have hα : |α| < 1 := abs_chebArctanParam_lt_one m
  have hw_norm : ‖w‖ < 1 := by
    simpa [w, Complex.norm_exp_ofReal_mul_I] using hα
  have hden_ne : 1 - w * Complex.I ≠ 0 := by
    intro h0
    have h1 : w * Complex.I = 1 := (sub_eq_zero.mp h0).symm
    have hnorm1 : ‖w * Complex.I‖ = ‖w‖ := by simp
    rw [h1, norm_one] at hnorm1
    linarith
  have hw_eq : w = (α : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    simp [w, Complex.exp_mul_I]
  have hconj_w :
      starRingEnd ℂ w = (α : ℂ) * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) := by
    rw [hw_eq]
    simp only [map_mul, Complex.conj_ofReal, map_add, Complex.conj_I, mul_neg, sub_eq_add_neg]
  have hprod_eq : (1 + w * Complex.I) * starRingEnd ℂ (1 - w * Complex.I) =
      ((1 - α ^ 2 : ℝ) : ℂ) + ((2 * α * Real.cos θ : ℝ) : ℂ) * Complex.I := by
    have hconj : starRingEnd ℂ (1 - w * Complex.I) = 1 + starRingEnd ℂ w * Complex.I := by
      simp [map_sub, map_mul, Complex.conj_I]
    rw [hconj, hconj_w, hw_eq]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.add_im, Complex.one_im, Complex.mul_im]
      linear_combination -α ^ 2 * Real.cos_sq_add_sin_sq θ
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.sub_re,
        Complex.add_re, Complex.one_re, Complex.mul_re]
      ring
  have hq : (1 + w * Complex.I) / (1 - w * Complex.I) =
      ((Complex.normSq (1 - w * Complex.I))⁻¹ : ℝ) *
        ((1 + w * Complex.I) * starRingEnd ℂ (1 - w * Complex.I)) := by
    rw [div_eq_mul_inv, Complex.inv_def]
    simp [mul_assoc, mul_comm]
  have hnsq_pos : 0 < (Complex.normSq (1 - w * Complex.I))⁻¹ :=
    inv_pos.mpr (Complex.normSq_pos.mpr hden_ne)
  rw [hq, Complex.arg_real_mul _ hnsq_pos, hprod_eq]
  set p : ℂ := ((1 - α ^ 2 : ℝ) : ℂ) + ((2 * α * Real.cos θ : ℝ) : ℂ) * Complex.I
  have hre_pos : 0 < p.re := by
    have hα2 : α ^ 2 < 1 := by nlinarith [sq_abs α, abs_nonneg α]
    have hp_re' : p.re = 1 - α ^ 2 := by
      simp only [p, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    linarith
  have harg : p.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))
  rw [← Real.arctan_tan harg.1 harg.2, Complex.tan_arg]
  have hp_re : p.re = 1 - α ^ 2 := by
    simp only [p, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hp_im : p.im = 2 * α * Real.cos θ := by
    simp only [p, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]
    ring
  rw [hp_re, hp_im, show 2 * α * Real.cos θ / (1 - α ^ 2) =
    (2 * α / (1 - α ^ 2)) * Real.cos θ by ring, two_mul_chebArctanParam_div]

/-- Chebyshev polynomial series expansion of `Real.arctan (m * x)`, valid for all `m : ℝ` and all
`x ∈ [-1, 1]`. -/
theorem hasSum_arctan_mul_chebyshev {m x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ 2 * chebArctanGenTerm m x k) (Real.arctan (m * x)) := by
  set α : ℝ := chebArctanParam m
  set θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  set w : ℂ := (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hα : |α| < 1 := abs_chebArctanParam_lt_one m
  have hw_norm : ‖w‖ < 1 := by
    simpa [w, Complex.norm_exp_ofReal_mul_I] using hα
  have hR := (Complex.hasSum_re (Complex.hasSum_arctan hw_norm)).mul_left 2
  have hsum_eq : 2 * (Complex.arctan w).re = Real.arctan (m * x) := by
    rw [two_mul_complex_arctan_re w, complex_cayley_arg_eq_arctan m θ, hcos]
  have hterm_eq : ∀ k : ℕ,
      2 * (((-1 : ℂ) ^ k * w ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ)).re) =
        2 * chebArctanGenTerm m x k := fun k ↦ by
    congr 1
    have hw_pow : w ^ (2 * k + 1) =
        ((α ^ (2 * k + 1) : ℝ) : ℂ) *
          ((Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) +
            (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I) := by
      rw [show w = (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from rfl, mul_pow,
        ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      have harg : ((2 * k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((((2 * k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hscal :
        ((((-1 : ℝ) ^ k / (2 * k + 1 : ℝ)) * α ^ (2 * k + 1) : ℝ) : ℂ) =
          (-1 : ℂ) ^ k / ((2 * k + 1 : ℕ) : ℂ) * ((α ^ (2 * k + 1) : ℝ) : ℂ) := by
      push_cast
      rfl
    have hcoeff : ((-1 : ℂ) ^ k * w ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ)) =
        ((((-1 : ℝ) ^ k / (2 * k + 1 : ℝ)) * α ^ (2 * k + 1) : ℝ) : ℂ) *
          ((Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) +
            (Real.sin (((2 * k + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I) := by
      rw [hw_pow, hscal]
      ring
    rw [hcoeff, Complex.re_ofReal_mul]
    have hT : (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x =
        Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) := by
      nth_rw 1 [← hcos]
      rw [Polynomial.Chebyshev.T_real_cos]
      simp
    rw [chebArctanGenTerm_def, hT]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  convert hR using 1
  · funext k
    exact (hterm_eq k).symm
  · exact hsum_eq.symm

/-- Summability of the Chebyshev series `2 * chebArctanGenTerm m x k` for all `m : ℝ` and
`x ∈ [-1, 1]`. -/
theorem summable_chebArctanGenTerm (m : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun k : ℕ ↦ 2 * chebArctanGenTerm m x k) :=
  (hasSum_arctan_mul_chebyshev hx).summable

/-- `tsum` form of the Chebyshev polynomial series expansion of `Real.arctan (m * x)` for all
`m : ℝ` and `x ∈ [-1, 1]`. -/
theorem tsum_arctan_mul_chebyshev {m x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∑' k : ℕ, 2 * chebArctanGenTerm m x k) = Real.arctan (m * x) :=
  (hasSum_arctan_mul_chebyshev hx).tsum_eq

/-- **Lemma 3** (`main.tex:229-237`, Chebyshev series expansion): for `m : ℕ` and `x ∈ (-1, 1)`,
`Real.arctan ((m : ℝ) * x) = ∑' k, 2 * chebArctanGenTerm (m : ℝ) x k`. -/
theorem hasSum_arctan_natCast_mul_chebyshev (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ 2 * chebArctanGenTerm (m : ℝ) x k) (Real.arctan ((m : ℝ) * x)) :=
  hasSum_arctan_mul_chebyshev (Set.Ioo_subset_Icc_self hx)

/-! ### Uniform Chebyshev Approximation Bounds on `[-1, 1]`, `[0, 1]`, and `ℝ` -/

private lemma one_sub_inv_one_add_sqrt_two_sq :
    1 - (1 / (1 + √2)) ^ 2 = 2 / (1 + √2) := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : 1 + √2 ≠ 0 := by positivity
  field_simp [hden]
  linear_combination hsq

private lemma one_add_sqrt_two_lt_three : 1 + √2 < 3 := by
  have hsqrt : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma two_le_one_add_sqrt_two_cube : 2 ≤ (1 + √2) ^ 3 := by
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have h2 : 2 ≤ 1 + √2 := by linarith
  have h3 : (2 : ℝ) ^ 3 ≤ (1 + √2) ^ 3 := by gcongr
  linarith

/-- Uniform Chebyshev polynomial approximation bound for `Real.arctan` on `[-1, 1]`:
`|Real.arctan x - chebArctanSum n x| ≤ 1 / (1 + √2) ^ (2 * n + 3)`. -/
theorem abs_arctan_sub_chebArctanSum_le_of_mem_Icc {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |Real.arctan x - chebArctanSum n x| ≤ 1 / (1 + √2) ^ (2 * n + 3) := by
  have hsum1 : HasSum (fun k : ℕ ↦ 2 * chebArctanGenTerm 1 x k) (Real.arctan x) := by
    simpa using hasSum_arctan_mul_chebyshev (m := 1) hx
  have htail :
      HasSum (fun j : ℕ ↦ 2 * chebArctanGenTerm 1 x (j + (n + 1)))
        (Real.arctan x - chebArctanSum n x) := by
    rw [chebArctanSum_eq_sum_chebArctanGenTerm]
    exact (hasSum_nat_add_iff' (n + 1)).mpr hsum1
  have hdiff :
      Real.arctan x - chebArctanSum n x =
        ∑' j : ℕ, 2 * chebArctanGenTerm 1 x (j + (n + 1)) :=
    htail.tsum_eq.symm
  set r : ℝ := 1 / (1 + √2)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    have hsqrt_pos : 0 < √2 := by positivity
    rw [div_lt_one (by positivity)]
    linarith
  have hr2_nonneg : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt_one : r ^ 2 < 1 := by
    nlinarith [sq_nonneg r]
  have hgeom :
      HasSum (fun j : ℕ ↦ (2 / 3 * r ^ (2 * n + 3)) * (r ^ 2) ^ j)
        ((2 / 3 * r ^ (2 * n + 3)) * (1 - r ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one hr2_nonneg hr2_lt_one).mul_left (2 / 3 * r ^ (2 * n + 3))
  have hbound : ∀ j : ℕ,
      ‖2 * chebArctanGenTerm 1 x (j + (n + 1))‖ ≤ (2 / 3 * r ^ (2 * n + 3)) * (r ^ 2) ^ j := by
    intro j
    set k : ℕ := j + (n + 1)
    rw [Real.norm_eq_abs, chebArctanGenTerm_def, chebArctanParam_one]
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx
    have hT_le : |(Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x| ≤ 1 :=
      Polynomial.Chebyshev.abs_eval_T_real_le_one _ hx_abs
    have hden_ge : (3 : ℝ) ≤ (2 * (k : ℝ) + 1) := by
      have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hpow_eq : r ^ (2 * k + 1) = r ^ (2 * n + 3) * (r ^ 2) ^ j := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hinv_le : |(2 * (k : ℝ) + 1)|⁻¹ ≤ (3 : ℝ)⁻¹ := by
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ (by norm_num) hden_ge
    have hterm_abs :
        |2 * (((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * (1 / (1 + √2)) ^ (2 * k + 1) *
            (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x)| =
          2 * |(2 * (k : ℝ) + 1)|⁻¹ * r ^ (2 * k + 1) *
            |(Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x| := by
      rw [show (1 / (1 + √2) : ℝ) = r from rfl, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
        abs_neg, abs_one, one_pow, one_div, abs_pow, abs_of_nonneg hr_nonneg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hterm_abs, hpow_eq]
    calc 2 * |(2 * (k : ℝ) + 1)|⁻¹ * (r ^ (2 * n + 3) * (r ^ 2) ^ j) *
            |(Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval x|
        ≤ 2 * (3 : ℝ)⁻¹ * (r ^ (2 * n + 3) * (r ^ 2) ^ j) * 1 := by
          gcongr
      _ = (2 / 3 * r ^ (2 * n + 3)) * (r ^ 2) ^ j := by ring
  have htsum_le :
      |Real.arctan x - chebArctanSum n x| ≤ (2 / 3 * r ^ (2 * n + 3)) * (1 - r ^ 2)⁻¹ := by
    rw [hdiff, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hgeom hbound
  have hgeom_val : (2 / 3 * r ^ (2 * n + 3)) * (1 - r ^ 2)⁻¹ =
      ((1 + √2) / 3) * r ^ (2 * n + 3) := by
    have h1r2 : 1 - r ^ 2 = 2 / (1 + √2) := one_sub_inv_one_add_sqrt_two_sq
    rw [h1r2, inv_div]
    ring
  have hcoeff_le : (1 + √2) / 3 ≤ 1 := by
    linarith [one_add_sqrt_two_lt_three]
  calc |Real.arctan x - chebArctanSum n x|
      ≤ (2 / 3 * r ^ (2 * n + 3)) * (1 - r ^ 2)⁻¹ := htsum_le
    _ = ((1 + √2) / 3) * r ^ (2 * n + 3) := hgeom_val
    _ ≤ 1 * r ^ (2 * n + 3) := by gcongr
    _ = 1 / (1 + √2) ^ (2 * n + 3) := by simp [r, one_div, inv_pow]

/-- **Lemma 3** (`main.tex:229-237`, uniform Chebyshev polynomial approximation bound on `[0, 1]`):
`|Real.arctan x - chebArctanSum n x| ≤ 1 / (1 + √2) ^ (2 * n + 3)`. -/
theorem abs_arctan_sub_chebArctanSum_le {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arctan x - chebArctanSum n x| ≤ 1 / (1 + √2) ^ (2 * n + 3) :=
  abs_arctan_sub_chebArctanSum_le_of_mem_Icc (Set.Icc_subset_Icc_left (by norm_num) hx)

/-- **Theorem 6** (`main.tex:239-242`, global uniform Chebyshev polynomial approximation bound on
`ℝ`): the absolute difference between `Real.arctan x` and
`4 * ∑ k ∈ Finset.range (n + 1), ((-1) ^ k / ((2 * k + 1) * (1 + √2) ^ (2 * k + 1))) *`
`T_{2 * k + 1}(x / (1 + √(1 + x ^ 2)))` is at most `1 / (3 + 2 * √2) ^ n`. -/
theorem abs_arctan_sub_chebArctanLift_le (n : ℕ) (x : ℝ) :
    |Real.arctan x -
      4 * ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k / (((2 * k + 1 : ℕ) : ℝ) * (1 + √2) ^ (2 * k + 1))) *
          (Polynomial.Chebyshev.T ℝ (2 * k + 1)).eval (x / (1 + √(1 + x ^ 2)))| ≤
      1 / (3 + 2 * √2) ^ n := by
  rw [← two_mul_chebArctanSum_chebArctanParam, ← two_mul_arctan_chebArctanParam x]
  have hdiff :
      |2 * Real.arctan (chebArctanParam x) - 2 * chebArctanSum n (chebArctanParam x)| =
        2 * |Real.arctan (chebArctanParam x) - chebArctanSum n (chebArctanParam x)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hinner :
      |Real.arctan (chebArctanParam x) - chebArctanSum n (chebArctanParam x)| ≤
        1 / (1 + √2) ^ (2 * n + 3) :=
    abs_arctan_sub_chebArctanSum_le_of_mem_Icc (chebArctanParam_mem_Icc x)
  have hsq : (1 + √2) ^ 2 = 3 + 2 * √2 := by
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination h2
  have hpow_fac : (1 + √2) ^ (2 * n + 3) = (1 + √2) ^ 3 * (3 + 2 * √2) ^ n := by
    rw [← hsq, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hpos_den : 0 < (3 + 2 * √2) ^ n := by positivity
  have hpos_cube : 0 < (1 + √2) ^ 3 := by positivity
  calc |2 * Real.arctan (chebArctanParam x) - 2 * chebArctanSum n (chebArctanParam x)|
      = 2 * |Real.arctan (chebArctanParam x) - chebArctanSum n (chebArctanParam x)| := hdiff
    _ ≤ 2 * (1 / (1 + √2) ^ (2 * n + 3)) := by gcongr
    _ = (2 / (1 + √2) ^ 3) * (1 / (3 + 2 * √2) ^ n) := by
        rw [hpow_fac]
        field_simp
    _ ≤ 1 * (1 / (3 + 2 * √2) ^ n) := by
        have hratio : 2 / (1 + √2) ^ 3 ≤ 1 := by
          rw [div_le_one hpos_cube]
          exact two_le_one_add_sqrt_two_cube
        gcongr
    _ = 1 / (3 + 2 * √2) ^ n := one_mul _

end Papers.arxiv_1304_0753
