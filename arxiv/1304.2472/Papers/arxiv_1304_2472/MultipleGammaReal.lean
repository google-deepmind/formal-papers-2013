module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobushige Kurokawa and Hiroyuki Ochiai,
   "Dualities for absolute zeta functions and multiple gamma functions", arXiv:1304.2472 (v1),
   https://arxiv.org/abs/1304.2472v1. Original paper copyright (c) 2013 Nobushige Kurokawa and
   Hiroyuki Ochiai, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_1304_2472.MultipleGamma

import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Multiple Gamma and Multiple Hurwitz Zeta Functions at Negative Real Orders

This module establishes the main results of Section 2 of Kurokawa and Ochiai (`arXiv:1304.2472v1`):

1. **Theorem 1 (negative integer orders `r < 0`)**:
   - Rational finite-product formula for `Γ_{-m}(x)` and `Γ_r(x)`
     (`Complex.multipleGamma_neg_natCast`, `Complex.multipleGamma_ne_zero_of_neg_natCast`,
     `Complex.multipleGamma_of_neg_int`).
   - Triviality of the multiple sine function `S_{-m}(x) = 1` and `S_r(x) = 1` for negative
     integers (`Complex.multipleSine_neg_natCast`, `Complex.multipleSine_of_neg_int`).
   - Boundary evaluations at `r = 0`: `Γ_0(x) = x⁻¹` and `S_0(x) = -1`
     (`Complex.multipleGamma_zero`, `Complex.multipleSine_zero`), showing sharpness of `r < 0`.
2. **Theorem 2 (negative real orders `r < 0`)**:
   - Trivial zeros `ζ_r(m; x) = 0` for every integer `m` with `r < m ≤ 0`
     (`Complex.multipleHurwitzZeta_int_eq_zero_of_re_pos`,
     `Complex.multipleHurwitzZeta_int_eq_zero`).
   - Exponential integral formula `Γ_r(x) = exp(∫_1^∞ (1 - u⁻¹)^(-r) u^(-x - 1) (log u)⁻¹ du)`
     for `r < 0` and `0 < x.re` (`Complex.integrableOn_multipleGamma_log_inv_Ioi_one`,
     `Complex.multipleGamma_eq_exp_integral_of_neg`,
     `Complex.multipleGamma_eq_exp_integral_cpow_neg_one_of_neg`,
     `Complex.multipleGamma_eq_exp_integral_Ioi_zero_of_neg`).
3. **Example 3 (`r = -3` and `r = -m`)**:
   `Complex.multipleHurwitzZeta_neg_three`, `Complex.multipleHurwitzZeta_neg_three_zero`,
   `Complex.multipleHurwitzZeta_neg_three_neg_one`,
   `Complex.multipleHurwitzZeta_neg_three_neg_two`,
   `Complex.multipleHurwitzZeta_neg_three_neg_three`,
   `Complex.multipleHurwitzZeta_neg_natCast_neg_natCast_of_lt`, and
   `Complex.multipleHurwitzZeta_neg_natCast_neg_natCast` (`ζ_{-m}(-m; x) = (-1)^m m!`).
4. **Example 4 (`r = -1/2` and central binomial series)**:
   `Complex.choose_succ_add_neg_half_sub_one`, `Complex.choose_add_neg_half_sub_one`,
   `Complex.multipleHurwitzZeta_neg_half`, `Complex.multipleHurwitzZeta_neg_half_zero`,
   `Complex.hasSum_centralBinom_div_two_mul_sub_one_mul_four_pow`, and
   `Complex.tsum_centralBinom_div_two_mul_sub_one_mul_four_pow`
   (`∑_{n = 1}^∞ C(2n, n) / ((2n - 1) 4^n) = 1`).

## Main declarations

- `Complex.multipleGamma_neg_natCast`, `Complex.multipleGamma_ne_zero_of_neg_natCast`,
  `Complex.multipleGamma_of_neg_int`, `Complex.multipleSine_neg_natCast`,
  `Complex.multipleSine_of_neg_int`, `Complex.multipleGamma_zero`, `Complex.multipleSine_zero`.
- `Complex.multipleHurwitzZeta_int_eq_zero_of_re_pos`, `Complex.multipleHurwitzZeta_int_eq_zero`,
  `Complex.integrableOn_multipleGamma_log_inv_Ioi_one`,
  `Complex.multipleGamma_eq_exp_integral_of_neg`,
  `Complex.multipleGamma_eq_exp_integral_cpow_neg_one_of_neg`,
  `Complex.multipleGamma_eq_exp_integral_Ioi_zero_of_neg`.
- `Complex.multipleHurwitzZeta_neg_three`, `Complex.multipleHurwitzZeta_neg_three_zero`,
  `Complex.multipleHurwitzZeta_neg_three_neg_one`, `Complex.multipleHurwitzZeta_neg_three_neg_two`,
  `Complex.multipleHurwitzZeta_neg_three_neg_three`,
  `Complex.multipleHurwitzZeta_neg_natCast_neg_natCast_of_lt`,
  `Complex.multipleHurwitzZeta_neg_natCast_neg_natCast`.
- `Complex.choose_succ_add_neg_half_sub_one`, `Complex.choose_add_neg_half_sub_one`,
  `Complex.multipleHurwitzZeta_neg_half`, `Complex.multipleHurwitzZeta_neg_half_zero`,
  `Complex.hasSum_centralBinom_div_two_mul_sub_one_mul_four_pow`,
  `Complex.tsum_centralBinom_div_two_mul_sub_one_mul_four_pow`.

## Source correspondence

Corresponds to `arXiv:1304.2472v1`:
- Section 2, Theorem 1 (pp. 5–6, lines 314–359).
- Section 2, Theorem 2 (pp. 6–7, lines 430–443, 474–485).
- Section 2, Example 3 (p. 7, lines 445–456).
- Section 2, Example 4 (p. 7, lines 458–473).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_1304_2472

namespace Complex

open _root_.Complex

private lemma ofReal_choose_add_sub_one' (r : ℝ) (n : ℕ) :
    ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) = Ring.choose (((n : ℕ) : ℂ) + (r : ℂ) - 1) n := by
  have heq := Ring.map_choose Complex.ofRealHom ((n : ℝ) + r - 1) n
  simpa using heq

private lemma ofReal_choose_add_sub_one'' (r : ℝ) (n : ℕ) :
    ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) = Ring.choose (((n : ℝ) : ℂ) + (r : ℂ) - 1) n := by
  have heq := Ring.map_choose Complex.ofRealHom ((n : ℝ) + r - 1) n
  change ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) =
    Ring.choose ((((n : ℝ) + r - 1 : ℝ) : ℂ)) n at heq
  simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one] using heq

private lemma hasDerivAt_cpow_neg_zero {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ z ^ (-w)) (-Complex.log z) 0 := by
  have heq : (fun w : ℂ ↦ z ^ (-w)) = fun w : ℂ ↦ Complex.exp (-Complex.log z * w) := by
    ext w; rw [_root_.Complex.cpow_def_of_ne_zero hz]; ring_nf
  rw [heq]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (-Complex.log z)).cexp

/-! ### Rationality of `Γ_r` and triviality `S_r(x) = 1` for negative integers -/

/-- Explicit finite-product evaluation of `Γ_{-m}(x)` for every `m : ℕ` and `x ∈ ℂ` avoiding the
finite set `{-n | n ≤ m}`:
`Γ_{-m}(x) = ∏ n ∈ range (m + 1), (x + n) ^ ((-1) ^ (n + 1) * m.choose n)`. -/
theorem multipleGamma_neg_natCast {m : ℕ} {x : ℂ} (hx : ∀ n ≤ m, x + (n : ℂ) ≠ 0) :
    multipleGamma (-(m : ℝ)) x =
      ∏ n ∈ Finset.range (m + 1),
        (x + (n : ℂ)) ^ ((-1 : ℤ) ^ (n + 1) * (m.choose n : ℤ)) := by
  let P : Set ℂ := (fun n : ℕ ↦ -(n : ℂ)) '' (Finset.range (m + 1) : Set ℕ)
  have hP_fin : P.Finite := (Finset.finite_toSet _).image _
  let G : ℂ → ℂ := fun z ↦
    ∏ n ∈ Finset.range (m + 1), (z + (n : ℂ)) ^ ((-1 : ℤ) ^ (n + 1) * (m.choose n : ℤ))
  have hz_ne : ∀ z ∈ Set.univ \ P, ∀ n ∈ Finset.range (m + 1), z + (n : ℂ) ≠ 0 := by
    intro z hz n hn hzero
    exact hz.2 ⟨n, hn, (eq_neg_of_add_eq_zero_left hzero).symm⟩
  have hG_anal : AnalyticOnNhd ℂ G (Set.univ \ P) := by
    refine Finset.analyticOnNhd_fun_prod (Finset.range (m + 1)) fun n hn z hz ↦ ?_
    exact (analyticAt_id.add analyticAt_const).zpow (hz_ne z hz n hn)
  have heq : ∀ s : ℂ, 0 < s.re →
      G s = Complex.exp (deriv (fun w ↦ multipleHurwitzZeta (-(m : ℝ)) w s) 0) := by
    intro s hs
    have hs_ne : ∀ n ≤ m, s + (n : ℂ) ≠ 0 := fun n _ hzero ↦ by
      have hre : (s + (n : ℂ)).re = 0 := by rw [hzero, zero_re]
      simp only [add_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hzeta : (fun w ↦ multipleHurwitzZeta (-(m : ℝ)) w s) = fun w ↦
        ∑ n ∈ Finset.range (m + 1), ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * (s + (n : ℂ)) ^ (-w) :=
      funext (multipleHurwitzZeta_neg_natCast hs_ne)
    have hderiv_sum : HasDerivAt (fun w ↦ multipleHurwitzZeta (-(m : ℝ)) w s)
        (∑ n ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ (n + 1) * (m.choose n : ℂ)) * Complex.log (s + (n : ℂ))) 0 := by
      rw [hzeta]
      refine HasDerivAt.fun_sum fun n hn ↦ ?_
      have h1 := (hasDerivAt_cpow_neg_zero
        (hs_ne n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))).const_mul
        ((-1 : ℂ) ^ n * (m.choose n : ℂ))
      refine h1.congr_deriv ?_
      rw [pow_succ]; ring
    rw [hderiv_sum.deriv, Complex.exp_sum]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hsn : s + (n : ℂ) ≠ 0 := hs_ne n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    let k : ℤ := (-1 : ℤ) ^ (n + 1) * (m.choose n : ℤ)
    have hcast : ((-1 : ℂ) ^ (n + 1) * (m.choose n : ℂ)) = (k : ℂ) := by
      dsimp [k]; push_cast; rfl
    rw [hcast, Complex.exp_int_mul, Complex.exp_log hsn]
  have hx_mem : x ∈ Set.univ \ P := by
    refine ⟨mem_univ x, ?_⟩
    rintro ⟨n, hn, rfl⟩
    exact hx n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) (neg_add_cancel (n : ℂ))
  rw [multipleGamma_def]
  exact rhpContinuation_eq_of_analyticOnNhd isRightwardDomain_univ hP_fin hG_anal heq hx_mem

/-- Nonvanishing of `Γ_{-m}(x)` away from `{-n | n ≤ m}`. -/
theorem multipleGamma_ne_zero_of_neg_natCast {m : ℕ} {x : ℂ} (hx : ∀ n ≤ m, x + (n : ℂ) ≠ 0) :
    multipleGamma (-(m : ℝ)) x ≠ 0 := by
  rw [multipleGamma_neg_natCast hx]
  exact Finset.prod_ne_zero_iff.mpr fun n hn ↦
    zpow_ne_zero _ (hx n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))

/-- For any negative integer `r < 0` and `x ∈ ℂ` with `∀ n ≤ (-r).toNat, x + n ≠ 0`,
`Γ_r(x) = ∏_{n = 0}^{-r} (x + n)^{(-1)^{n + 1} \binom{-r}{n}}`. -/
theorem multipleGamma_of_neg_int {r : ℤ} (hr : r < 0) {x : ℂ}
    (hx : ∀ n ≤ (-r).toNat, x + (n : ℂ) ≠ 0) :
    multipleGamma (r : ℝ) x =
      ∏ n ∈ Finset.range ((-r).toNat + 1),
        (x + (n : ℂ)) ^ ((-1 : ℤ) ^ (n + 1) * (((-r).toNat.choose n) : ℤ)) := by
  have hr_eq : (r : ℝ) = -(((-r).toNat : ℕ) : ℝ) := by
    exact_mod_cast (show r = -((-r).toNat : ℤ) by omega)
  rw [hr_eq]
  exact multipleGamma_neg_natCast hx

private lemma sum_neg_one_pow_succ_mul_choose {m : ℕ} (hm : 1 ≤ m) :
    (∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ (n + 1) * (m.choose n : ℤ)) = 0 := by
  have halt : (∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * (m.choose n : ℤ)) = 0 := by
    have hpow := (add_pow (-1 : ℤ) 1 m).symm
    rw [neg_add_cancel, zero_pow (by omega : m ≠ 0)] at hpow
    rw [← hpow]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [mul_comm]
  calc
    (∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ (n + 1) * (m.choose n : ℤ))
      = -(∑ n ∈ Finset.range (m + 1), (-1 : ℤ) ^ n * (m.choose n : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [pow_succ]; ring
    _ = 0 := by rw [halt, neg_zero]

private lemma prod_neg_one_zpow_eq_zpow_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ S, (-1 : ℂ) ^ f i) = (-1 : ℂ) ^ (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- For every positive integer `m ≥ 1` and `x ∈ ℂ` avoiding `{-n | n ≤ m}`, the multiple sine
function of negative integer order `-m` satisfies `S_{-m}(x) = 1`. -/
theorem multipleSine_neg_natCast {m : ℕ} (hm : 1 ≤ m) {x : ℂ}
    (hx : ∀ n ≤ m, x + (n : ℂ) ≠ 0) :
    multipleSine (-(m : ℤ)) x = 1 := by
  let e : ℕ → ℤ := fun n ↦ (-1 : ℤ) ^ (n + 1) * (m.choose n : ℤ)
  have hx_shift : ∀ k ≤ m, ((-(m : ℂ)) - x) + (k : ℂ) ≠ 0 := by
    intro k hk hzero
    have hsub : ((-(m : ℂ)) - x) + (k : ℂ) = -(x + ((m - k : ℕ) : ℂ)) := by
      rw [Nat.cast_sub hk]; ring
    rw [hsub, neg_eq_zero] at hzero
    exact hx (m - k) (Nat.sub_le m k) hzero
  rw [multipleSine_def, Int.cast_neg, Int.cast_natCast, Int.cast_neg, Int.cast_natCast,
    Int.negOnePow_neg, Int.coe_negOnePow_natCast, multipleGamma_neg_natCast hx,
    multipleGamma_neg_natCast hx_shift, ← Finset.prod_inv_distrib]
  have hzpow :
      (∏ n ∈ Finset.range (m + 1), (-(m : ℂ) - x + (n : ℂ)) ^ e n) ^ ((-1 : ℤ) ^ m) =
        ∏ n ∈ Finset.range (m + 1), ((-(m : ℂ) - x + (n : ℂ)) ^ e n) ^ ((-1 : ℤ) ^ m) := by
    rw [Finset.prod_zpow]
  rw [hzpow]
  have hrefl :
      (∏ k ∈ Finset.range (m + 1),
          ((-(m : ℂ) - x + (k : ℂ)) ^ e k) ^ ((-1 : ℤ) ^ m)) =
        ∏ n ∈ Finset.range (m + 1), ((-1 : ℂ) ^ e n * (x + (n : ℂ)) ^ e n) := by
    rw [← Finset.prod_range_reflect (fun k : ℕ ↦ ((-(m : ℂ) - x + (k : ℂ)) ^ e k) ^ ((-1 : ℤ) ^ m))
      (m + 1)]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hle : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub : m + 1 - 1 - n = m - n := by omega
    rw [hsub, ← zpow_mul]
    have hexp_eq : e (m - n) * (-1 : ℤ) ^ m = e n := by
      dsimp only [e]
      rw [Nat.choose_symm hle]
      have hsign : (-1 : ℤ) ^ (m - n + 1) * (-1 : ℤ) ^ m = (-1 : ℤ) ^ (n + 1) := by
        obtain ⟨q, hq⟩ : Even ((m - n + 1) + m + (n + 1)) := ⟨m + 1, by omega⟩
        have h1 : (-1 : ℤ) ^ (m - n + 1) * (-1 : ℤ) ^ m * (-1 : ℤ) ^ (n + 1) = 1 := by
          rw [← pow_add, ← pow_add, hq, ← two_mul, pow_mul]; norm_num
        have hsq : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℤ) ^ (m - n + 1) * (-1 : ℤ) ^ m
            = ((-1 : ℤ) ^ (m - n + 1) * (-1 : ℤ) ^ m * (-1 : ℤ) ^ (n + 1)) *
                (-1 : ℤ) ^ (n + 1) := by rw [mul_assoc, hsq, mul_one]
          _ = (-1 : ℤ) ^ (n + 1) := by rw [h1, one_mul]
      linear_combination (m.choose n : ℤ) * hsign
    have harg : -(m : ℂ) - x + ((m - n : ℕ) : ℂ) = (-1 : ℂ) * (x + (n : ℂ)) := by
      rw [Nat.cast_sub hle]; ring
    rw [hexp_eq, harg, mul_zpow]
  rw [hrefl, Finset.prod_mul_distrib, prod_neg_one_zpow_eq_zpow_sum,
    sum_neg_one_pow_succ_mul_choose hm, zpow_zero, one_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun n hn ↦
    inv_mul_cancel₀ (zpow_ne_zero _ (hx n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))))

/-- For any negative integer `r < 0` and `x ∈ ℂ` avoiding `{-n | n ≤ (-r).toNat}`, the multiple sine
function satisfies `S_r(x) = 1`. -/
theorem multipleSine_of_neg_int {r : ℤ} (hr : r < 0) {x : ℂ}
    (hx : ∀ n ≤ (-r).toNat, x + (n : ℂ) ≠ 0) :
    multipleSine r x = 1 := by
  have hm : 1 ≤ (-r).toNat := by omega
  have hr_eq : r = -((-r).toNat : ℤ) := by omega
  rw [hr_eq]
  exact multipleSine_neg_natCast hm hx

/-- Boundary evaluation `Γ_0(x) = x⁻¹` for `x ≠ 0`. -/
theorem multipleGamma_zero {x : ℂ} (hx : x ≠ 0) : multipleGamma 0 x = x⁻¹ := by
  have h := multipleGamma_neg_natCast (m := 0) (x := x) fun n hn ↦ by
    obtain rfl : n = 0 := by omega
    simpa using hx
  simpa using h

/-- Boundary evaluation `S_0(x) = -1` for `x ≠ 0`, witnessing that `r < 0` in `S_r(x) = 1` cannot be
weakened to `r ≤ 0`. -/
theorem multipleSine_zero {x : ℂ} (hx : x ≠ 0) : multipleSine 0 x = -1 := by
  rw [multipleSine_def]
  simp only [Int.cast_zero, zero_sub, Int.negOnePow_zero, Units.val_one, zpow_one]
  rw [multipleGamma_zero hx, multipleGamma_zero (neg_ne_zero.mpr hx), inv_inv, inv_neg,
    mul_neg, mul_inv_cancel₀ hx]

/-! ### Trivial zeros and integral representation of `Γ_r` for negative real `r < 0` -/

/-- For any real `r`, integer `m` with `r < m ≤ 0`, and `x ∈ ℂ` with `0 < x.re`, `ζ_r(m; x) = 0`. -/
theorem multipleHurwitzZeta_int_eq_zero_of_re_pos {r : ℝ} {m : ℤ} (hrm : r < (m : ℝ))
    (hm : m ≤ 0) {x : ℂ} (hx : 0 < x.re) :
    multipleHurwitzZeta r (m : ℂ) x = 0 := by
  have hw : r < (m : ℂ).re := by simpa using hrm
  rw [multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one hx hw]
  have hm_eq : (m : ℂ) = -(((-m).toNat : ℕ) : ℂ) := by
    exact_mod_cast (show m = -((-m).toNat : ℤ) by omega)
  rw [hm_eq, Complex.Gamma_neg_nat_eq_zero, inv_zero, zero_mul]

/-- For any real `r`, integer `m` with `r < m ≤ 0`, and `x ∈ ℂ` with `∀ n : ℕ, x + n ≠ 0`,
`ζ_r(m; x) = 0`. -/
theorem multipleHurwitzZeta_int_eq_zero {r : ℝ} {m : ℤ} (hrm : r < (m : ℝ))
    (hm : m ≤ 0) {x : ℂ} (hx : ∀ n : ℕ, x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta r (m : ℂ) x = 0 := by
  have hw : r < (m : ℂ).re := by simpa using hrm
  rw [multipleHurwitzZeta_eq_tsum hw hx]
  let k : ℕ := (-m).toNat
  have hmk : -(m : ℂ) = (k : ℂ) := by exact_mod_cast (show -m = (k : ℤ) by omega)
  have hterm : ∀ (z : ℂ) (n : ℕ),
      (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (z + (n : ℂ)) ^ (-(m : ℂ)) =
        ∑ j ∈ Finset.range (k + 1),
          ((Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (k.choose j : ℂ) * (n : ℂ) ^ (k - j)) *
            z ^ j := by
    intro z n
    rw [hmk, cpow_natCast, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_j : ∀ j ∈ Finset.range (k + 1),
      Summable fun n : ℕ ↦
        (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (k.choose j : ℂ) * (n : ℂ) ^ (k - j) := by
    intro j hj
    obtain ⟨C, _, hC⟩ := exists_abs_choose_add_sub_one_le r
    have hsub : ((k - j : ℕ) : ℝ) + r - 1 < -1 := by
      have hr_le : r < -(k : ℝ) := by
        have h : (k : ℝ) = -(m : ℝ) := by exact_mod_cast (show (k : ℤ) = -m by omega)
        linarith
      have hkj : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k j
      linarith
    have hp : Summable fun n : ℕ ↦
        (C * (k.choose j : ℝ)) * (n : ℝ) ^ (r - 1 + ((k - j : ℕ) : ℝ)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_norm_bounded_eventually_nat hp ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnorm_choose : ‖Ring.choose (((n : ℝ) : ℂ) + (r : ℂ) - 1) n‖ =
        |Ring.choose ((n : ℝ) + r - 1) n| := by
      rw [← ofReal_choose_add_sub_one'', Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, hnorm_choose, Complex.norm_natCast, norm_pow,
      Complex.norm_natCast, Real.rpow_add hn_pos, Real.rpow_natCast]
    calc
      |Ring.choose ((n : ℝ) + r - 1) n| * (k.choose j : ℝ) * (n : ℝ) ^ (k - j)
        ≤ (C * (n : ℝ) ^ (r - 1)) * (k.choose j : ℝ) * (n : ℝ) ^ (k - j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC n hn) (Nat.cast_nonneg _)) (by positivity)
      _ = C * (k.choose j : ℝ) * ((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (k - j)) := by ring
  let coeff : ℕ → ℂ := fun j ↦
    ∑' n : ℕ, (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (k.choose j : ℂ) * (n : ℂ) ^ (k - j)
  have heval_poly : ∀ z : ℂ,
      (∑' n : ℕ, (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (z + (n : ℂ)) ^ (-(m : ℂ))) =
        ∑ j ∈ Finset.range (k + 1), coeff j * z ^ j := fun z ↦ by
    simp_rw [hterm z]
    rw [Summable.tsum_finsetSum (fun j hj ↦ (hsum_j j hj).mul_right (z ^ j))]
    exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_right
  have hvanish_pos : ∀ z : ℂ, 0 < z.re →
      (∑ j ∈ Finset.range (k + 1), coeff j * z ^ j) = 0 := fun z hz ↦ by
    have hz_ne : ∀ n : ℕ, z + (n : ℂ) ≠ 0 := fun n hzero ↦ by
      have hre : (z + (n : ℂ)).re = 0 := by rw [hzero, zero_re]
      simp only [add_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [← heval_poly z, ← multipleHurwitzZeta_eq_tsum hw hz_ne]
    exact multipleHurwitzZeta_int_eq_zero_of_re_pos hrm hm hz
  have hP_anal : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ ∑ j ∈ Finset.range (k + 1), coeff j * z ^ j) Set.univ :=
    (Differentiable.fun_sum fun j _ ↦ (differentiable_pow j).const_mul (coeff j)).differentiableOn
      |>.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      (∑ j ∈ Finset.range (k + 1), coeff j * z ^ j) = 0 := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (continuous_ofReal.tendsto 1).comp h1
      · simp only [mem_compl_iff, mem_singleton_iff, ← _root_.Complex.ofReal_one,
          _root_.Complex.ofReal_inj]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently
      (Frequently.of_forall fun n ↦ hvanish_pos _ (by rw [ofReal_re]; positivity))
  rw [heval_poly x]
  exact hP_anal.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
    (mem_univ (1 : ℂ)) hfreq (mem_univ x)

/-- Bochner integrability on `(1, ∞)` of `(1 - u⁻¹)^(-r) u^(-x - 1) (log u)⁻¹` for `r < 0` and
`0 < x.re`. -/
theorem integrableOn_multipleGamma_log_inv_Ioi_one {r : ℝ} (hr : r < 0) {x : ℂ} (hx : 0 < x.re) :
    IntegrableOn
      (fun u : ℝ ↦
        (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-x - 1) * (Real.log u : ℂ)⁻¹)
      (Ioi 1) := by
  have hw : r < (0 : ℂ).re := by simpa using hr
  refine (integrableOn_multipleHurwitz_Ioi_one hx hw).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp only [zero_sub, cpow_neg_one]

private lemma integrable_piecewise_Ioc_Ioi_zero {r : ℝ} (hr : r < 0) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    Integrable
      (Set.piecewise (Ioc 0 1) (fun t : ℝ ↦ max 1 ((2 : ℝ) ^ r) * t ^ (-r))
        (fun t : ℝ ↦ max 1 ((1 - Real.exp (-1)) ^ (-r)) *
          (t ^ ((1 : ℝ) - 1) * Real.exp (-(z₀.re / 2 * t)))))
      (volume.restrict (Ioi 0)) := by
  change IntegrableOn (Set.piecewise (Ioc (0 : ℝ) 1) _ _) (Ioi (0 : ℝ)) volume
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have hb₁ : IntegrableOn (fun t : ℝ ↦ max 1 ((2 : ℝ) ^ r) * t ^ (-r)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    exact hb₁.congr_fun (fun t ht ↦ by simp [Set.piecewise, ht]) measurableSet_Ioc
  · have hb₂ : IntegrableOn (fun t : ℝ ↦ max 1 ((1 - Real.exp (-1)) ^ (-r)) *
        (t ^ ((1 : ℝ) - 1) * Real.exp (-(z₀.re / 2 * t)))) (Ioi 1) :=
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one (half_pos hz₀)).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul _
    refine hb₂.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_le_of_gt ht h.2
    simp [Set.piecewise, hnot]

private lemma one_sub_exp_neg_rpow_le_Ioc' (r : ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    (1 - Real.exp (-t)) ^ (-r) ≤ max 1 ((2 : ℝ) ^ r) * t ^ (-r) := by
  have hlow : t / 2 ≤ 1 - Real.exp (-t) := by
    have hinv : Real.exp (-t) ≤ (t + 1)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (Real.add_one_le_exp t)
    have hrat : t / 2 ≤ 1 - (t + 1)⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have hhigh : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have hpos : 0 < 1 - Real.exp (-t) := by linarith
  rcases le_or_gt 0 (-r) with hnr | hnr
  · exact (Real.rpow_le_rpow hpos.le hhigh hnr).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg ht₀.le _) (le_max_left _ _))
  · calc
      (1 - Real.exp (-t)) ^ (-r) ≤ (t / 2) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos (half_pos ht₀) hlow hnr.le
      _ = (2 : ℝ) ^ r * t ^ (-r) := by
          rw [div_eq_mul_inv, Real.mul_rpow ht₀.le (by norm_num), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      _ ≤ max 1 ((2 : ℝ) ^ r) * t ^ (-r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht₀.le _)

private lemma one_sub_exp_neg_rpow_le_Ioi_one' (r : ℝ) {t : ℝ} (ht : 1 < t) :
    (1 - Real.exp (-t)) ^ (-r) ≤ max 1 ((1 - Real.exp (-1)) ^ (-r)) := by
  have he1 : Real.exp (-t) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  have hlow : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hle_one : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  rcases le_or_gt 0 (-r) with hnr | hnr
  · calc
      (1 - Real.exp (-t)) ^ (-r) ≤ 1 ^ (-r) := Real.rpow_le_rpow (by linarith) hle_one hnr
      _ = 1 := Real.one_rpow _
      _ ≤ max 1 ((1 - Real.exp (-1)) ^ (-r)) := le_max_left _ _
  · exact (Real.rpow_le_rpow_of_nonpos hlow (by linarith) hnr.le).trans (le_max_right _ _)

private lemma differentiableOn_integral_multipleHurwitz_Ioi_zero_zero {r : ℝ} (hr : r < 0) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) * (t : ℂ) ^ (0 - 1 : ℂ))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  let S : Set ℂ := {z : ℂ | z₀.re / 2 < z.re}
  have hS_nhds : S ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz₀_pos)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℂ → ℝ → ℂ := fun z t ↦
    (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) * (t : ℂ) ^ (0 - 1 : ℂ)
  let K' : ℂ → ℝ → ℂ := fun z t ↦
    -(((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))
  let b₁ : ℝ → ℝ := fun t ↦ max 1 ((2 : ℝ) ^ r) * t ^ (-r)
  let K₂ : ℝ := max 1 ((1 - Real.exp (-1)) ^ (-r))
  let b₂ : ℝ → ℝ := fun t ↦ K₂ * (t ^ ((1 : ℝ) - 1) * Real.exp (-(z₀.re / 2 * t)))
  let bound : ℝ → ℝ := Set.piecewise (Ioc 0 1) b₁ b₂
  have hbound_int : Integrable bound μ := integrable_piecewise_Ioc_Ioi_zero hr hz₀_pos
  have hK_meas : ∀ z : ℂ, AEStronglyMeasurable (K z) μ := fun z ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (-r)) (Ioi 0) :=
      ContinuousOn.rpow_const (by fun_prop) fun t (ht : 0 < t) ↦
        Or.inl (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne')
    have h2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (0 - 1 : ℂ)) (Ioi 0) :=
      ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦
        Or.inl (by simpa using ht)
    exact ((continuous_ofReal.comp_continuousOn h1).mul (by fun_prop)).mul h2
  have hK_int : Integrable (K z₀) μ :=
    integrableOn_multipleHurwitz_Ioi_zero hz₀_pos (by simpa using hr)
  have hK'_meas : AEStronglyMeasurable (K' z₀) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (-r)) (Ioi 0) :=
      ContinuousOn.rpow_const (by fun_prop) fun t (ht : 0 < t) ↦
        Or.inl (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne')
    exact (continuous_ofReal.comp_continuousOn h1).neg.mul (by fun_prop)
  have hderiv_le : ∀ᵐ t ∂μ, ∀ z ∈ S, ‖K' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z
      (hz_re : z₀.re / 2 < z.re)
    dsimp only [K']
    have hpos : 0 ≤ (1 - Real.exp (-t)) ^ (-r) :=
      Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) _
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos, norm_exp]
    have hre : (-z * (t : ℂ)).re = -(z.re * t) := by simp
    rw [hre]
    by_cases ht₁ : t ≤ 1
    · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht₁⟩
      simp only [bound, Set.piecewise, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, b₁]
      have hz_pos : 0 < z.re := by linarith
      have hexp_le : Real.exp (-(z.re * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact (mul_le_mul (one_sub_exp_neg_rpow_le_Ioc' r ht ht₁) hexp_le
        (Real.exp_nonneg _) (by positivity)).trans_eq (mul_one _)
    · have ht_gt : 1 < t := not_le.mp ht₁
      have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_le_of_gt ht_gt h.2
      simp only [bound, Set.piecewise, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, b₂,
        sub_self, Real.rpow_zero, one_mul]
      exact mul_le_mul (one_sub_exp_neg_rpow_le_Ioi_one' r ht_gt)
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (by positivity)
  have hderiv : ∀ᵐ t ∂μ, ∀ z ∈ S, HasDerivAt (fun z : ℂ ↦ K z t) (K' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z _
    have ht_ne : (t : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr ht.ne'
    have hlin : HasDerivAt (fun y : ℂ ↦ -y * (t : ℂ)) (-(t : ℂ)) z :=
      (((hasDerivAt_id z).neg).mul_const (t : ℂ)).congr_deriv (by ring)
    have hd := (hlin.cexp.const_mul (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ)).mul_const
      ((t : ℂ) ^ (0 - 1 : ℂ))
    refine hd.congr_deriv ?_
    dsimp only [K']
    rw [zero_sub, cpow_neg_one]
    calc
      (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * (Complex.exp (-z * (t : ℂ)) * -(t : ℂ)) *
          (t : ℂ)⁻¹
        = -(((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) *
            ((t : ℂ) * (t : ℂ)⁻¹) := by ring
      _ = -(((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) := by
          rw [mul_inv_cancel₀ ht_ne, mul_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K') hS_nhds
    (Eventually.of_forall hK_meas) hK_int hK'_meas hderiv_le hbound_int
    hderiv).2.differentiableAt.differentiableWithinAt

private lemma integral_Ioi_zero_sub_one_eq_Ioi_one_log_inv (r : ℝ) (z : ℂ) :
    (∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) *
          (t : ℂ) ^ (0 - 1 : ℂ)) =
      ∫ u : ℝ in Ioi 1,
        (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ)⁻¹ := by
  have hrhs :
      (∫ u : ℝ in Ioi 1,
          (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ)⁻¹) =
        ∫ u : ℝ in Ioi 1,
          (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ) ^ (0 - 1 : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [zero_sub, cpow_neg_one]
  rw [hrhs, integral_mul_cpow_mul_log_cpow_Ioi_one
    (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ)) 0 z]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Real.exp_neg]

/-- Integral representation of `Γ_r(x)` for negative real order `r < 0` and `0 < x.re`:
`Γ_r(x) = exp(∫_1^∞ (1 - u⁻¹)^(-r) u^(-x - 1) (log u)⁻¹ du)`. -/
theorem multipleGamma_eq_exp_integral_of_neg {r : ℝ} (hr : r < 0) {x : ℂ} (hx : 0 < x.re) :
    multipleGamma r x =
      Complex.exp
        (∫ u : ℝ in Ioi 1,
          (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-x - 1) * (Real.log u : ℂ)⁻¹) := by
  let F : ℂ → ℂ → ℂ := fun z w ↦
    ∫ t : ℝ in Ioi 0,
      (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) * (t : ℂ) ^ (w - 1)
  have hderiv_eval : ∀ z : ℂ, 0 < z.re →
      deriv (fun w ↦ multipleHurwitzZeta r w z) 0 =
        ∫ u : ℝ in Ioi 1,
          (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1) * (Real.log u : ℂ)⁻¹ := by
    intro z hz
    have hnhds : {w : ℂ | r < w.re} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hr)
    have hev : (fun w ↦ multipleHurwitzZeta r w z) =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ (Complex.Gamma w)⁻¹ * F z w := by
      filter_upwards [hnhds] with w hw
      exact multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero hz hw
    have hF_cont : ContinuousAt (F z) 0 :=
      (analyticOnNhd_integral_multipleHurwitz_Ioi_zero r hz 0 (by simpa using hr)).continuousAt
    rw [((hasDerivAt_inv_Gamma_mul_zero hF_cont).congr_of_eventuallyEq hev).deriv]
    exact integral_Ioi_zero_sub_one_eq_Ioi_one_log_inv r z
  let G : ℂ → ℂ := fun z ↦ Complex.exp (F z 0)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hG_anal : AnalyticOnNhd ℂ G ({z : ℂ | 0 < z.re} \ ∅) := by
    have hF_diff := differentiableOn_integral_multipleHurwitz_Ioi_zero_zero hr
    have hexp : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := fun z hz ↦
      (differentiableAt_exp.comp z
        ((hF_diff z hz).differentiableAt (hopen.mem_nhds hz))).differentiableWithinAt
    simpa using hexp.analyticOnNhd hopen
  have heq : ∀ z : ℂ, 0 < z.re →
      G z = Complex.exp (deriv (fun w ↦ multipleHurwitzZeta r w z) 0) := fun z hz ↦ by
    rw [hderiv_eval z hz, ← integral_Ioi_zero_sub_one_eq_Ioi_one_log_inv r z]
  rw [multipleGamma_def,
    rhpContinuation_eq_of_analyticOnNhd (M := 0) (isRightwardDomain_re_gt 0) finite_empty hG_anal
      heq ⟨hx, notMem_empty x⟩]
  exact congrArg Complex.exp (integral_Ioi_zero_sub_one_eq_Ioi_one_log_inv r x)

/-- Integral representation of `Γ_r(x)` for negative real order `r < 0` and `0 < x.re` written with
`(Real.log u : ℂ) ^ (-1 : ℂ)`. -/
theorem multipleGamma_eq_exp_integral_cpow_neg_one_of_neg {r : ℝ} (hr : r < 0) {x : ℂ}
    (hx : 0 < x.re) :
    multipleGamma r x =
      Complex.exp
        (∫ u : ℝ in Ioi 1,
          (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-x - 1) * (Real.log u : ℂ) ^ (-1 : ℂ)) := by
  rw [multipleGamma_eq_exp_integral_of_neg hr hx]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (by rw [cpow_neg_one])

/-- `(0, ∞)` integral representation of `Γ_r(x)` for negative real order `r < 0` and `0 < x.re`. -/
theorem multipleGamma_eq_exp_integral_Ioi_zero_of_neg {r : ℝ} (hr : r < 0) {x : ℂ} (hx : 0 < x.re) :
    multipleGamma r x =
      Complex.exp
        (∫ t : ℝ in Ioi 0,
          (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) * (t : ℂ)⁻¹) := by
  rw [multipleGamma_eq_exp_integral_of_neg hr hx,
    ← integral_Ioi_zero_sub_one_eq_Ioi_one_log_inv r x]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [zero_sub, cpow_neg_one]

/-! ### Examples at `r = -3`, `r = -m`, and `r = -1/2` -/

/-- Order `r = -3` specialization:
`ζ_{-3}(w; x) = x^(-w) - 3(x + 1)^(-w) + 3(x + 2)^(-w) - (x + 3)^(-w)`. -/
theorem multipleHurwitzZeta_neg_three {x : ℂ} (hx : ∀ n : ℕ, n ≤ 3 → x + (n : ℂ) ≠ 0) (w : ℂ) :
    multipleHurwitzZeta (-3) w x =
      x ^ (-w) - 3 * (x + 1) ^ (-w) + 3 * (x + 2) ^ (-w) - (x + 3) ^ (-w) := by
  have h := multipleHurwitzZeta_neg_natCast (m := 3) hx w
  norm_num at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; ring

/-- `ζ_{-3}(0; x) = 0` for `∀ n ≤ 3, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_neg_three_zero {x : ℂ} (hx : ∀ n : ℕ, n ≤ 3 → x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-3) 0 x = 0 := by
  rw [multipleHurwitzZeta_neg_three hx 0]; simp

/-- `ζ_{-3}(-1; x) = 0` for `∀ n ≤ 3, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_neg_three_neg_one {x : ℂ} (hx : ∀ n : ℕ, n ≤ 3 → x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-3) (-1) x = 0 := by
  rw [multipleHurwitzZeta_neg_three hx (-1)]; simp only [neg_neg, cpow_one]; ring

/-- `ζ_{-3}(-2; x) = 0` for `∀ n ≤ 3, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_neg_three_neg_two {x : ℂ} (hx : ∀ n : ℕ, n ≤ 3 → x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-3) (-2) x = 0 := by
  rw [multipleHurwitzZeta_neg_three hx (-2)]
  simp only [neg_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; ring

/-- `ζ_{-3}(-3; x) = -6` for `∀ n ≤ 3, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_neg_three_neg_three {x : ℂ} (hx : ∀ n : ℕ, n ≤ 3 → x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-3) (-3) x = -6 := by
  rw [multipleHurwitzZeta_neg_three hx (-3)]
  simp only [neg_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, cpow_natCast]; ring

private lemma one_sub_exp_eq_id_mul_analytic :
    ∃ q : ℂ → ℂ, (∀ t : ℂ, AnalyticAt ℂ q t) ∧ (∀ t : ℂ, 1 - Complex.exp t = t * q t) ∧
      q 0 = -1 := by
  let q : ℂ → ℂ := dslope (fun t : ℂ ↦ 1 - Complex.exp t) 0
  have hdiff : Differentiable ℂ (fun t : ℂ ↦ 1 - Complex.exp t) := by fun_prop
  refine ⟨q, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · have hd : DifferentiableOn ℂ q Set.univ :=
      (differentiableOn_dslope (by simp : (Set.univ : Set ℂ) ∈ 𝓝 (0 : ℂ))).mpr
        hdiff.differentiableOn
    exact (hd.analyticOnNhd isOpen_univ) t (mem_univ t)
  · have h := sub_smul_dslope (fun t : ℂ ↦ 1 - Complex.exp t) 0 t
    simp only [sub_zero, smul_eq_mul, Complex.exp_zero, sub_self] at h
    exact h.symm
  · have hderiv : HasDerivAt (fun t : ℂ ↦ 1 - Complex.exp t) (-1) 0 := by
      simpa using (hasDerivAt_exp 0).const_sub 1
    simp [q, hderiv.deriv]

private lemma iteratedDeriv_one_sub_exp_mul_exp (m k : ℕ) (x : ℂ) :
    iteratedDeriv k (fun t : ℂ ↦ (1 - Complex.exp t) ^ m * Complex.exp (x * t)) 0 =
      ∑ n ∈ Finset.range (m + 1), ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * (x + (n : ℂ)) ^ k := by
  have hG_sum : (fun t : ℂ ↦ (1 - Complex.exp t) ^ m * Complex.exp (x * t)) = fun t : ℂ ↦
      ∑ n ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * Complex.exp ((x + (n : ℂ)) * t) := by
    ext t
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow_neg : (-Complex.exp t) ^ n = (-1 : ℂ) ^ n * Complex.exp t ^ n := by
      rw [← neg_one_mul, mul_pow]
    rw [hpow_neg, one_pow, mul_one, ← Complex.exp_nat_mul]
    calc
      (-1 : ℂ) ^ n * Complex.exp (↑n * t) * ↑(m.choose n) * Complex.exp (x * t)
        = (-1 : ℂ) ^ n * ↑(m.choose n) * (Complex.exp (x * t) * Complex.exp (↑n * t)) := by ring
      _ = (-1 : ℂ) ^ n * ↑(m.choose n) * Complex.exp ((x + ↑n) * t) := by
          rw [← Complex.exp_add]; congr 2; ring
  rw [hG_sum]
  have hterm_diff : ∀ n ∈ Finset.range (m + 1), ContDiffAt ℂ k
      (fun t : ℂ ↦ ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * Complex.exp ((x + (n : ℂ)) * t)) 0 :=
    fun n _ ↦ (by fun_prop : ContDiff ℂ k _).contDiffAt
  have hfn : (fun t : ℂ ↦ ∑ n ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * Complex.exp ((x + (n : ℂ)) * t)) =
      ∑ n ∈ Finset.range (m + 1), fun t : ℂ ↦
        ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * Complex.exp ((x + (n : ℂ)) * t) := by
    ext t; simp
  rw [hfn, iteratedDeriv_sum (I := Finset.range (m + 1)) hterm_diff]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  have hcomp := congrFun (iteratedDeriv_comp_const_mul (contDiff_exp (n := k)) (x + (n : ℂ))) 0
  have hexp0 : iteratedDeriv k Complex.exp 0 = 1 := by
    rw [iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]
  simp only [mul_zero, hexp0, mul_one] at hcomp
  rw [hcomp]

/-- Strict sub-diagonal vanishing `ζ_{-m}(-k; x) = 0` for `k < m` and `∀ n ≤ m, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_neg_natCast_neg_natCast_of_lt {m k : ℕ} (hkm : k < m) {x : ℂ}
    (hx : ∀ n ≤ m, x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-(m : ℝ)) (-(k : ℂ)) x = 0 := by
  rw [multipleHurwitzZeta_neg_natCast hx]
  obtain ⟨q, hq_anal, hq_eq, _⟩ := one_sub_exp_eq_id_mul_analytic
  have hG_fac : ∀ t : ℂ, (1 - Complex.exp t) ^ m * Complex.exp (x * t) =
      (t - 0) ^ (k + (m - k)) * (q t ^ m * Complex.exp (x * t)) := by
    intro t
    rw [Nat.add_sub_of_le hkm.le, sub_zero, hq_eq t, mul_pow]; ring
  obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic
    (fun t ↦ (hq_anal t).pow m |>.mul (by fun_prop)) hG_fac
  have hiter_zero := hR₂ 0
  simp only [sub_zero, zero_pow (by omega : m - k ≠ 0), zero_mul] at hiter_zero
  simp only [neg_neg, cpow_natCast]
  rw [← iteratedDeriv_one_sub_exp_mul_exp m k x, hiter_zero]

/-- Diagonal evaluation `ζ_{-m}(-m; x) = (-1)^m * m!` for every `m : ℕ` and `x ∈ ℂ` with
`∀ n ≤ m, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_neg_natCast_neg_natCast {m : ℕ} {x : ℂ}
    (hx : ∀ n ≤ m, x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-(m : ℝ)) (-(m : ℂ)) x = (-1 : ℂ) ^ m * (m ! : ℂ) := by
  rw [multipleHurwitzZeta_neg_natCast hx]
  obtain ⟨q, hq_anal, hq_eq, hq0⟩ := one_sub_exp_eq_id_mul_analytic
  have hG_fac : ∀ t : ℂ, (1 - Complex.exp t) ^ m * Complex.exp (x * t) =
      (t - 0) ^ (m + 0) * (q t ^ m * Complex.exp (x * t)) := by
    intro t
    rw [add_zero, sub_zero, hq_eq t, mul_pow]; ring
  obtain ⟨R₂, _, hR₂⟩ := iteratedDeriv_mul_pow_sub_of_analytic
    (fun t ↦ (hq_anal t).pow m |>.mul (by fun_prop)) hG_fac
  have hiter_val := hR₂ 0
  simp only [sub_zero, pow_zero, one_mul, add_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hiter_val
  have hq_eval : (q ^ m * fun z : ℂ ↦ Complex.exp (x * z)) 0 = (-1 : ℂ) ^ m := by simp [hq0]
  rw [hq_eval, zero_mul, add_zero] at hiter_val
  simp only [neg_neg, cpow_natCast]
  rw [← iteratedDeriv_one_sub_exp_mul_exp m m x, hiter_val, mul_comm]

private lemma choose_succ_add_sub_one' (r : ℝ) (n : ℕ) :
    Ring.choose (((n + 1 : ℕ) : ℝ) + r - 1) (n + 1) =
      (((n : ℝ) + r) / ((n : ℝ) + 1)) * Ring.choose ((n : ℝ) + r - 1) n := by
  have h := Ring.choose_add_smul_choose ((n : ℝ) + r - 1) n 1
  rw [show Nat.choose (n + 1) 1 = n + 1 by simp, nsmul_eq_mul, Nat.cast_one,
    show (n : ℝ) + r - 1 + 1 = (n : ℝ) + r by ring, Ring.choose_one_right] at h
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((n + 1 : ℕ) : ℝ) + r - 1 = (n : ℝ) + r by push_cast; ring,
    div_mul_eq_mul_div, eq_div_iff hpos]
  push_cast at h
  calc
    Ring.choose ((n : ℝ) + r) (n + 1) * ((n : ℝ) + 1)
      = ((n : ℝ) + 1) * Ring.choose ((n : ℝ) + r) (n + 1) := mul_comm _ _
    _ = ((n : ℝ) + r) * Ring.choose ((n : ℝ) + r - 1) n := h

/-- Explicit binomial formula for `r = -1/2` at `n + 1`:
`Ring.choose ((n + 1) + (-1/2) - 1) (n + 1) =`
`-(C(2(n + 1), n + 1) / ((2(n + 1) - 1) * 4^(n + 1)))`. -/
theorem choose_succ_add_neg_half_sub_one (n : ℕ) :
    Ring.choose (((n + 1 : ℕ) : ℝ) + (-1 / 2 : ℝ) - 1) (n + 1) =
      -(((2 * (n + 1)).choose (n + 1) : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1))) := by
  induction n with
  | zero => norm_num [Ring.choose_one_right]
  | succ k ih =>
    have hstep := choose_succ_add_sub_one' (-1 / 2 : ℝ) (k + 1)
    have hcb : (((k + 1 : ℕ) : ℝ) + 1) * (((2 * (k + 1 + 1)).choose (k + 1 + 1)) : ℝ) =
        2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (((2 * (k + 1)).choose (k + 1)) : ℝ) := by
      have h := Nat.succ_mul_centralBinom_succ (k + 1)
      simp only [Nat.centralBinom_eq_two_mul_choose] at h
      exact_mod_cast h
    have hk1 : (2 * ((k + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hpow : (4 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hk2_pos : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h21_ne : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [hstep, ih, show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      show 2 * (((k + 1 : ℕ) : ℝ) + 1) - 1 = 2 * ((k + 1 : ℕ) : ℝ) + 1 by ring,
      show ((k + 1 : ℕ) : ℝ) + (-1 / 2 : ℝ) = (2 * ((k + 1 : ℕ) : ℝ) - 1) / 2 by ring]
    have hmul1 : (2 * ((k + 1 : ℕ) : ℝ) - 1) / 2 / (((k + 1 : ℕ) : ℝ) + 1) *
        -(((2 * (k + 1)).choose (k + 1) : ℝ) / ((2 * ((k + 1 : ℕ) : ℝ) - 1) * 4 ^ (k + 1))) =
        -(((2 * (k + 1)).choose (k + 1) : ℝ) / (2 * (((k + 1 : ℕ) : ℝ) + 1) * 4 ^ (k + 1))) := by
      field_simp [hk1, hk2_pos, hpow]
    rw [hmul1]
    congr 1
    rw [pow_succ (4 : ℝ) (k + 1), show (4 : ℝ) ^ (k + 1) * 4 = 2 * 2 * 4 ^ (k + 1) by ring]
    field_simp [hk2_pos, hpow, h21_ne]
    linarith

/-- Piecewise formula for `Ring.choose (n + (-1/2) - 1) n` for all `n : ℕ`. -/
theorem choose_add_neg_half_sub_one (n : ℕ) :
    Ring.choose ((n : ℝ) + (-1 / 2 : ℝ) - 1) n =
      if n = 0 then 1 else -(((2 * n).choose n : ℝ) / ((2 * (n : ℝ) - 1) * 4 ^ n)) := by
  cases n with
  | zero => simp
  | succ k => simpa using choose_succ_add_neg_half_sub_one k

/-- Series expansion of `ζ_{-1/2}(w; x)` on `-1/2 < w.re` when `∀ n : ℕ, x + n ≠ 0`:
`ζ_{-1/2}(w; x) = x^(-w) - ∑' n, (C(2(n+1), n+1) / ((2(n+1)-1) 4^(n+1))) * (x+n+1)^(-w)`. -/
theorem multipleHurwitzZeta_neg_half {w x : ℂ} (hw : (-1 / 2 : ℝ) < w.re)
    (hx : ∀ n : ℕ, x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-1 / 2) w x =
      x ^ (-w) -
        ∑' n : ℕ,
          (((2 * (n + 1)).choose (n + 1) : ℂ) /
            ((2 * ((n + 1 : ℕ) : ℂ) - 1) * 4 ^ (n + 1))) *
            (x + ((n + 1 : ℕ) : ℂ)) ^ (-w) := by
  have hsum := summable_multipleHurwitzSeries (r := -1 / 2) x hw
  rw [multipleHurwitzZeta_eq_tsum hw hx, hsum.tsum_eq_zero_add]
  have h0 : Ring.choose ((((0 : ℕ) : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) - 1) 0 *
      (x + ((0 : ℕ) : ℂ)) ^ (-w) = x ^ (-w) := by
    rw [← ofReal_choose_add_sub_one'']; simp
  have htail :
      (∑' n : ℕ,
          (Ring.choose (((n + 1 : ℕ) : ℝ) + (-1 / 2 : ℝ) - 1) (n + 1) : ℂ) *
            (x + ((n + 1 : ℕ) : ℂ)) ^ (-w)) =
        -(∑' n : ℕ,
            (((2 * (n + 1)).choose (n + 1) : ℂ) /
              ((2 * ((n + 1 : ℕ) : ℂ) - 1) * 4 ^ (n + 1))) *
              (x + ((n + 1 : ℕ) : ℂ)) ^ (-w)) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have hcoeff := choose_succ_add_neg_half_sub_one n
    rw [← ofReal_choose_add_sub_one'']
    change ((Ring.choose (((n + 1 : ℕ) : ℝ) + (-1 / 2 : ℝ) - 1) (n + 1) : ℝ) : ℂ) *
        (x + ((n + 1 : ℕ) : ℂ)) ^ (-w) = _
    rw [hcoeff]; push_cast; ring
  rw [h0, htail, ← sub_eq_add_neg]

/-- Evaluation `ζ_{-1/2}(0; x) = 0` for `∀ n : ℕ, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_neg_half_zero {x : ℂ} (hx : ∀ n : ℕ, x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta (-1 / 2) 0 x = 0 := by
  simpa using multipleHurwitzZeta_int_eq_zero (r := -1 / 2) (m := 0) (by norm_num) le_rfl hx

/-- Summability with sum `1`:
`HasSum (fun n : ℕ ↦ C(2(n + 1), n + 1) / ((2(n + 1) - 1) 4^(n + 1))) 1`. -/
theorem hasSum_centralBinom_div_two_mul_sub_one_mul_four_pow :
    HasSum
      (fun n : ℕ ↦
        ((2 * (n + 1)).choose (n + 1) : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1)))
      1 := by
  have hsum_c : Summable fun n : ℕ ↦
      (Ring.choose (((n + 1 : ℕ) : ℝ) + (-1 / 2 : ℝ) - 1) (n + 1) : ℂ) *
        ((1 : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (-(0 : ℂ)) :=
    (summable_multipleHurwitzSeries (r := -1 / 2) (1 : ℂ) (by norm_num)).comp_injective
      Nat.succ_injective
  have hsum_r : Summable fun n : ℕ ↦
      ((2 * (n + 1)).choose (n + 1) : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1)) := by
    have hneg : Summable fun n : ℕ ↦
        -(((2 * (n + 1)).choose (n + 1) : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1))) := by
      have hre := Complex.reCLM.summable hsum_c
      refine hre.congr fun n ↦ ?_
      change (Ring.choose ((((n + 1 : ℕ) : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) - 1) (n + 1) *
          ((1 : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (-(0 : ℂ))).re =
        -(((2 * (n + 1)).choose (n + 1) : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1)))
      rw [neg_zero, cpow_zero, mul_one, ← ofReal_choose_add_sub_one'', ofReal_re,
        choose_succ_add_neg_half_sub_one]
    simpa only [neg_neg] using hneg.neg
  have hx1 : ∀ n : ℕ, (1 : ℂ) + (n : ℂ) ≠ 0 := fun n hzero ↦ by
    have hre := congrArg Complex.re hzero
    simp only [add_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h0 := multipleHurwitzZeta_neg_half (w := 0) (x := 1) (by norm_num) hx1
  rw [multipleHurwitzZeta_neg_half_zero hx1] at h0
  simp only [neg_zero, cpow_zero, mul_one] at h0
  have htsum_c :
      (∑' n : ℕ,
          (((2 * (n + 1)).choose (n + 1) : ℂ) /
            ((2 * ((n + 1 : ℕ) : ℂ) - 1) * 4 ^ (n + 1)))) = 1 :=
    (sub_eq_zero.mp h0.symm).symm
  have htsum_r :
      (∑' n : ℕ, ((2 * (n + 1)).choose (n + 1) : ℝ) /
        ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1))) = 1 := by
    have h := congrArg Complex.re htsum_c
    have hmap := Complex.reCLM.map_tsum (Complex.ofRealCLM.summable hsum_r)
    have hcast :
        (∑' n : ℕ, Complex.ofRealCLM (((2 * (n + 1)).choose (n + 1) : ℝ) /
          ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1)))) =
        ∑' n : ℕ, (((2 * (n + 1)).choose (n + 1) : ℂ) /
          ((2 * ((n + 1 : ℕ) : ℂ) - 1) * 4 ^ (n + 1))) := by
      refine tsum_congr fun n ↦ ?_
      change (((((2 * (n + 1)).choose (n + 1) : ℝ) /
          ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1))) : ℝ) : ℂ) =
        (((2 * (n + 1)).choose (n + 1) : ℂ) / ((2 * ((n + 1 : ℕ) : ℂ) - 1) * 4 ^ (n + 1)))
      push_cast; rfl
    rw [hcast] at hmap
    change Complex.reCLM (∑' n : ℕ, (((2 * (n + 1)).choose (n + 1) : ℂ) /
        ((2 * ((n + 1 : ℕ) : ℂ) - 1) * 4 ^ (n + 1)))) = 1 at h
    rw [hmap] at h
    refine (tsum_congr fun n ↦ ?_).symm.trans h
    change (((((2 * (n + 1)).choose (n + 1) : ℝ) /
        ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1))) : ℝ) : ℂ).re = _
    rw [ofReal_re]
  have hhas := hsum_r.hasSum
  rwa [htsum_r] at hhas

/-- Central binomial series identity
`∑' n : ℕ, C(2(n + 1), n + 1) / ((2(n + 1) - 1) 4^(n + 1)) = 1`. -/
theorem tsum_centralBinom_div_two_mul_sub_one_mul_four_pow :
    (∑' n : ℕ,
        ((2 * (n + 1)).choose (n + 1) : ℝ) / ((2 * ((n + 1 : ℕ) : ℝ) - 1) * 4 ^ (n + 1))) = 1 :=
  hasSum_centralBinom_div_two_mul_sub_one_mul_four_pow.tsum_eq

end Complex

end Papers.arxiv_1304_2472
