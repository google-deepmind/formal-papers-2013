module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacopo D'Aurizio, "A generalization of the Shafer-Fink inequality", arXiv:1304.0753v1 (April 2013;
manuscript dated 02-03-2013), https://arxiv.org/abs/1304.0753. Original paper copyright (c) 2013
Jacopo D'Aurizio, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Shafer--Fink Inequality and Its Quadratic Strengthening (`arXiv:1304.0753`)

Formalization of the Shafer--Fink double inequality and its quadratic (degree-2 cotangent
bisection) strengthening from Jacopo D'Aurizio's preprint *A generalization of the Shafer-Fink
inequality* (`main.tex`, lines 58--120, `arXiv:1304.0753`).

## Main declarations

* `Papers.arxiv_1304_0753.shaferFink_trig_equiv`,
  `Papers.arxiv_1304_0753.div_tan_lt_one_sub_sq_div_three`,
  `Papers.arxiv_1304_0753.shaferFink_trig_ineq`, `Papers.arxiv_1304_0753.shaferFink_ineq`:
  trigonometric equivalence via `x = tan θ`, the auxiliary bound `θ / tan θ < 1 - θ ^ 2 / 3 < ...`,
  and proof of the Shafer--Fink double inequality
  `3 * x / (1 + 2 * √(1 + x ^ 2)) < arctan x < π * x / (1 + 2 * √(1 + x ^ 2))`.
* `Papers.arxiv_1304_0753.hasSum_mul_cot`, `Papers.arxiv_1304_0753.hasSum_mul_cot_of_mem_Ioo`:
  convergent Maclaurin expansion of `1 - x / tan x` on `(-π, π) \ {0}` and `(0, π)` in terms of
  even zeta values `∑' n, (n + 1) ^ (-2 * (k + 1))`.
* `Papers.arxiv_1304_0753.cot_half_eq`, `Papers.arxiv_1304_0753.cot_half_eq_cot`: cotangent
  half-angle identities `1 / tan (x / 2) = 1 / tan x + √(1 + (1 / tan x) ^ 2)` and
  `cot (x / 2) = cot x + √(1 + cot x ^ 2)` on `(0, π)`.
* `Papers.arxiv_1304_0753.deg1Comb`, `Papers.arxiv_1304_0753.deg1Comb_def`,
  `Papers.arxiv_1304_0753.deg1Comb_eq_cot`, `Papers.arxiv_1304_0753.deg1Comb_zero`,
  `Papers.arxiv_1304_0753.deg1Comb_neg`, `Papers.arxiv_1304_0753.deg1Comb_pi_div_two`,
  `Papers.arxiv_1304_0753.strictMonoOn_deg1Comb`, `Papers.arxiv_1304_0753.convexOn_deg1Comb`,
  `Papers.arxiv_1304_0753.deg1Comb_bounds`, `Papers.arxiv_1304_0753.deg1Comb_bounds_Ioc`,
  `Papers.arxiv_1304_0753.shaferFink_ineq_via_cot`:
  degree-1 cotangent combination `g₁`, strict monotonicity and convexity on `(0, π / 2]`, range
  `(1, π / 3)` on `(0, π / 2)`, and the second proof of the Shafer--Fink inequality.
* `Papers.arxiv_1304_0753.deg2Comb`, `Papers.arxiv_1304_0753.deg2Comb_def`,
  `Papers.arxiv_1304_0753.deg2Comb_eq_cot`, `Papers.arxiv_1304_0753.deg2Comb_zero`,
  `Papers.arxiv_1304_0753.deg2Comb_neg`, `Papers.arxiv_1304_0753.deg2Comb_pi_div_two`,
  `Papers.arxiv_1304_0753.strictAntiOn_deg2Comb`, `Papers.arxiv_1304_0753.deg2Comb_bounds`,
  `Papers.arxiv_1304_0753.deg2Comb_bounds_Ioc`,
  `Papers.arxiv_1304_0753.mul_cot_comb_deg2_bounds`:
  degree-2 cotangent combination `g₂`, strict antitonicity on `(0, π / 2]`, and sharp bounds on
  `(0, π / 2)` and `(0, π / 2]`.
* `Papers.arxiv_1304_0753.deg2Denom`, `Papers.arxiv_1304_0753.deg2Denom_def`,
  `Papers.arxiv_1304_0753.deg2Denom_pos`, `Papers.arxiv_1304_0753.deg2Denom_neg`,
  `Papers.arxiv_1304_0753.deg2Kernel`, `Papers.arxiv_1304_0753.deg2Kernel_def`,
  `Papers.arxiv_1304_0753.deg2Kernel_zero`, `Papers.arxiv_1304_0753.deg2Kernel_neg`,
  `Papers.arxiv_1304_0753.deg2Kernel_pos`, `Papers.arxiv_1304_0753.deg2Comb_arctan_eq`,
  `Papers.arxiv_1304_0753.shaferFink_deg2_strengthening_kernel`,
  `Papers.arxiv_1304_0753.shaferFink_deg2_strengthening`: algebraic denominator and kernel of the
  degree-2 strengthening and the double inequality `π (3 + 8 √2) f(x) < arctan x < 45 f(x)` for
  `x > 0`.

## Source correspondence

References `main.tex` (`arXiv:1304.0753v1`, April 2013; manuscript dated `02-03-2013`, lines
58--120):
* Theorem 1 (lines 60--64) & first proof (lines 65--78):
  `shaferFink_trig_equiv`, `div_tan_lt_one_sub_sq_div_three`, `shaferFink_trig_ineq`,
  `shaferFink_ineq`.
* Cotangent series & bisection proof of Theorem 1 (lines 84--94):
  `hasSum_mul_cot`, `hasSum_mul_cot_of_mem_Ioo`, `deg1Comb`, `strictMonoOn_deg1Comb`,
  `convexOn_deg1Comb`, `deg1Comb_bounds`, `cot_half_eq`, `cot_half_eq_cot`,
  `shaferFink_ineq_via_cot`.
* Degree-2 cotangent combination (lines 97--112):
  `deg2Comb`, `deg2Comb_eq_cot`, `strictAntiOn_deg2Comb`, `deg2Comb_bounds`,
  `deg2Comb_bounds_Ioc`, `mul_cot_comb_deg2_bounds`.
* Theorem 2 (lines 114--119):
  `deg2Denom`, `deg2Kernel`, `deg2Comb_arctan_eq`, `shaferFink_deg2_strengthening_kernel`,
  `shaferFink_deg2_strengthening`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_1304_0753

/-! ### Trigonometric proof of the Shafer--Fink inequality -/

/-- Under `x = tan θ` with `θ ∈ (0, π / 2)`, the Shafer--Fink double inequality is equivalent to
`θ (cos θ + 2) - π sin θ < 0 < θ (cos θ + 2) - 3 sin θ`. -/
theorem shaferFink_trig_equiv {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    (3 * Real.tan θ / (1 + 2 * √(1 + Real.tan θ ^ 2)) < θ ∧
      θ < π * Real.tan θ / (1 + 2 * √(1 + Real.tan θ ^ 2))) ↔
      (θ * (Real.cos θ + 2) - π * Real.sin θ < 0 ∧
        0 < θ * (Real.cos θ + 2) - 3 * Real.sin θ) := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsqrt : √(1 + Real.tan θ ^ 2) = 1 / Real.cos θ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos.ne'),
      Real.cos_sq_add_sin_sq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hcos.le]
  have hden : 1 + 2 * √(1 + Real.tan θ ^ 2) = (Real.cos θ + 2) / Real.cos θ := by
    rw [hsqrt]
    field_simp [hcos.ne']
  have hfrac : ∀ K : ℝ,
      K * Real.tan θ / (1 + 2 * √(1 + Real.tan θ ^ 2)) = K * Real.sin θ / (Real.cos θ + 2) := by
    intro K
    rw [hden, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
  have hpos : 0 < Real.cos θ + 2 := by linarith
  rw [hfrac 3, hfrac π, div_lt_iff₀ hpos, lt_div_iff₀ hpos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private lemma sin_sub_mul_cos_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    0 < Real.sin θ - θ * Real.cos θ := by
  let u : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t ∈ interior (Set.Icc 0 π), deriv u t > 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have hdu : HasDerivAt u (t * Real.sin t) t := by
      convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)) using 1
      ring
    rw [hdu.deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_mem_Ioo ht)
  have hmono : StrictMonoOn u (Set.Icc 0 π) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) hderiv
  simpa [u] using hmono (left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1

private lemma three_sub_sq_mul_sin_sub_three_mul_cos_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    0 < (3 - θ ^ 2) * Real.sin θ - 3 * θ * Real.cos θ := by
  let h : ℝ → ℝ := fun t ↦ (3 - t ^ 2) * Real.sin t - 3 * t * Real.cos t
  have hderiv : ∀ t ∈ interior (Set.Icc 0 π), deriv h t > 0 := by
    intro t ht
    rw [interior_Icc] at ht
    have hdh : HasDerivAt h (t * (Real.sin t - t * Real.cos t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (3 - s ^ 2) * Real.sin s)
          (-2 * t * Real.sin t + (3 - t ^ 2) * Real.cos t) t := by
        convert ((hasDerivAt_const t 3).sub ((hasDerivAt_id' t).pow 2)).mul
          (Real.hasDerivAt_sin t) using 1
        dsimp
        ring
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s * Real.cos s)
          (3 * Real.cos t - 3 * t * Real.sin t) t := by
        convert (((hasDerivAt_id' t).const_mul 3).mul (Real.hasDerivAt_cos t)) using 1
        ring
      convert h1.sub h2 using 1
      ring
    rw [hdh.deriv]
    exact mul_pos ht.1 (sin_sub_mul_cos_pos ht)
  have hmono : StrictMonoOn h (Set.Icc 0 π) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) hderiv
  simpa [h] using hmono (left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1

private lemma deriv_fK_pos {K θ : ℝ} (hK : 3 ≤ K) (hθ : θ ∈ Set.Ioo 0 π) :
    0 < (K - θ ^ 2) * Real.sin θ - K * θ * Real.cos θ := by
  have h1 := three_sub_sq_mul_sin_sub_three_mul_cos_pos hθ
  have h2 := sin_sub_mul_cos_pos hθ
  have h3 : 0 ≤ (K - 3) * (Real.sin θ - θ * Real.cos θ) :=
    mul_nonneg (sub_nonneg.mpr hK) h2.le
  linarith

private lemma fK_strictMonoOn {K : ℝ} (hK : 3 ≤ K) :
    StrictMonoOn (fun θ : ℝ ↦ Real.cos θ + 2 - K * Real.sinc θ) (Set.Icc 0 (π / 2)) := by
  let f : ℝ → ℝ := fun θ ↦ Real.cos θ + 2 - K * Real.sinc θ
  have hcont : ContinuousOn f (Set.Icc 0 (π / 2)) :=
    ((Real.continuous_cos.add continuous_const).sub
      (continuous_const.mul Real.continuous_sinc)).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / 2)) hcont fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  have hθpi : θ ∈ Set.Ioo 0 π := ⟨hθ.1, hθ.2.trans (half_lt_self Real.pi_pos)⟩
  have hev : f =ᶠ[𝓝 θ] fun t : ℝ ↦ Real.cos t + 2 - K * (Real.sin t / t) := by
    filter_upwards [eventually_ne_nhds hθ0] with t ht
    simp [f, Real.sinc_of_ne_zero ht]
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cos t + 2 - K * (Real.sin t / t))
      (((K - θ ^ 2) * Real.sin θ - K * θ * Real.cos θ) / θ ^ 2) θ := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin t / t)
        ((θ * Real.cos θ - Real.sin θ) / θ ^ 2) θ := by
      convert (Real.hasDerivAt_sin θ).div (hasDerivAt_id' θ) hθ0 using 1
      ring
    convert ((Real.hasDerivAt_cos θ).add (hasDerivAt_const θ 2)).sub (hdiv.const_mul K) using 1
    field_simp [hθ0]
    ring
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  exact div_pos (deriv_fK_pos hK hθpi) (sq_pos_of_pos hθ.1)

/-- On `(0, π / 2)`, `θ / tan θ < 1 - θ ^ 2 / 3 < 1 - θ ^ 2 / π`. -/
theorem div_tan_lt_one_sub_sq_div_three {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    θ / Real.tan θ < 1 - θ ^ 2 / 3 ∧ 1 - θ ^ 2 / 3 < 1 - θ ^ 2 / π := by
  have hθpi : θ ∈ Set.Ioo 0 π := ⟨hθ.1, hθ.2.trans (half_lt_self Real.pi_pos)⟩
  have hnum := three_sub_sq_mul_sin_sub_three_mul_cos_pos hθpi
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθpi
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have h1 : θ / Real.tan θ < 1 - θ ^ 2 / 3 := by
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, div_lt_iff₀ hsin]
    linarith
  have h2 : 1 - θ ^ 2 / 3 < 1 - θ ^ 2 / π := by
    have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ.1
    have hdiv : θ ^ 2 / π < θ ^ 2 / 3 := div_lt_div_of_pos_left hθ2 zero_lt_three Real.pi_gt_three
    linarith
  exact ⟨h1, h2⟩

/-- Trigonometric form of the Shafer--Fink double inequality on `(0, π / 2)`:
`θ (cos θ + 2) - π sin θ < 0 < θ (cos θ + 2) - 3 sin θ`. -/
theorem shaferFink_trig_ineq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    θ * (Real.cos θ + 2) - π * Real.sin θ < 0 ∧
      0 < θ * (Real.cos θ + 2) - 3 * Real.sin θ := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := left_mem_Icc.mpr Real.pi_div_two_pos.le
  have hmemθ : θ ∈ Set.Icc 0 (π / 2) := ⟨hθ.1.le, hθ.2.le⟩
  have hmempi : π / 2 ∈ Set.Icc 0 (π / 2) := right_mem_Icc.mpr Real.pi_div_two_pos.le
  have h3 := (fK_strictMonoOn (K := 3) le_rfl) hmem0 hmemθ hθ.1
  have hpi := (fK_strictMonoOn (K := π) Real.pi_gt_three.le) hmemθ hmempi hθ.2
  simp only [Real.cos_zero, Real.sinc_zero, mul_one, Real.sinc_of_ne_zero hθ.1.ne',
    Real.sinc_of_ne_zero Real.pi_div_two_pos.ne', Real.cos_pi_div_two, Real.sin_pi_div_two]
    at h3 hpi
  have h3' : 0 < Real.cos θ + 2 - 3 * (Real.sin θ / θ) := by linarith
  have hpi' : Real.cos θ + 2 - π * (Real.sin θ / θ) < 0 := by
    have hzero : 0 + 2 - π * (1 / (π / 2)) = 0 := by
      field_simp [Real.pi_ne_zero]
      ring
    linarith
  have h3'' : 0 < θ * (Real.cos θ + 2 - 3 * (Real.sin θ / θ)) := mul_pos hθ.1 h3'
  have hpi'' : θ * (Real.cos θ + 2 - π * (Real.sin θ / θ)) < 0 := mul_neg_of_pos_of_neg hθ.1 hpi'
  have heq3 :
      θ * (Real.cos θ + 2 - 3 * (Real.sin θ / θ)) = θ * (Real.cos θ + 2) - 3 * Real.sin θ := by
    field_simp [hθ.1.ne']
  have heqpi :
      θ * (Real.cos θ + 2 - π * (Real.sin θ / θ)) = θ * (Real.cos θ + 2) - π * Real.sin θ := by
    field_simp [hθ.1.ne']
  exact ⟨heqpi ▸ hpi'', heq3 ▸ h3''⟩

/-- **Theorem 1** (`main.tex:60-64`, Shafer--Fink double inequality): for every `x > 0`,
`3 x / (1 + 2 √(1 + x ^ 2)) < arctan x < π x / (1 + 2 √(1 + x ^ 2))`. -/
theorem shaferFink_ineq {x : ℝ} (hx : 0 < x) :
    3 * x / (1 + 2 * √(1 + x ^ 2)) < Real.arctan x ∧
      Real.arctan x < π * x / (1 + 2 * √(1 + x ^ 2)) := by
  have hθ : Real.arctan x ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two x⟩
  have h := (shaferFink_trig_equiv hθ).mpr (shaferFink_trig_ineq hθ)
  simpa only [Real.tan_arctan] using h

/-! ### Maclaurin series for `x cot x` and cotangent bisection -/

private lemma summable_inv_nat_add_one_pow_two_mul (k : ℕ) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * (k + 1)))) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 * (k + 1)))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n ↦ by
    push_cast
    rw [one_div]

private lemma summable_cot_double_series {u : ℝ} (hu : |u| < 1) :
    Summable (fun p : ℕ × ℕ ↦ 2 * (u / (p.2 + 1 : ℝ)) ^ (2 * (p.1 + 1))) := by
  let a : ℕ → ℝ := fun k ↦ 2 * (u ^ 2) ^ (k + 1)
  let b : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)
  have hu2 : u ^ 2 < 1 := by
    have : |u| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hu (abs_nonneg u) two_ne_zero
    simpa [sq_abs] using this
  have ha : Summable a :=
    ((summable_geometric_of_lt_one (sq_nonneg u) hu2).comp_injective
      (Nat.succ_injective)).mul_left 2
  have hb : Summable b := by simpa [b] using summable_inv_nat_add_one_pow_two_mul 0
  have hab : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2) := by
    rw [summable_prod_of_nonneg fun p ↦ mul_nonneg (by positivity [a]) (by positivity [b])]
    refine ⟨fun k ↦ hb.mul_left (a k), ?_⟩
    simpa [tsum_mul_left] using ha.mul_right (∑' n : ℕ, b n)
  refine hab.of_nonneg_of_le (fun p ↦ by rw [pow_mul]; positivity) fun p ↦ ?_
  have hn1 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
  have hpow : (1 / ((p.2 : ℝ) + 1) ^ 2) ^ (p.1 + 1) ≤ 1 / ((p.2 : ℝ) + 1) ^ 2 := by
    have h0 : 0 ≤ 1 / ((p.2 : ℝ) + 1) ^ 2 := by positivity
    have h1 : 1 / ((p.2 : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    exact pow_le_of_le_one h0 h1 (Nat.succ_ne_zero p.1)
  have heq : 2 * (u / ((p.2 : ℝ) + 1)) ^ (2 * (p.1 + 1)) =
      a p.1 * (1 / ((p.2 : ℝ) + 1) ^ 2) ^ (p.1 + 1) := by
    simp only [a, div_pow, one_pow, ← pow_mul]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hpow (by positivity [a])

/-- Convergent Maclaurin expansion for `1 - x / tan x` on `(-π, π) \ {0}`:
`1 - x / tan x = ∑_{k=0}^∞ 2 (∑_{n=0}^∞ (n + 1)^(-2(k+1))) / π^(2(k+1)) * x^(2(k+1))`. -/
theorem hasSum_mul_cot {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < π) :
    HasSum (fun k : ℕ ↦
        2 * (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * (k + 1)))) / π ^ (2 * (k + 1)) *
          x ^ (2 * (k + 1)))
      (1 - x / Real.tan x) := by
  let u : ℝ := x / π
  have hu0 : u ≠ 0 := div_ne_zero hx0 Real.pi_ne_zero
  have hu1 : |u| < 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos]
    exact hx
  have hu_compl : (u : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have hnu : (n : ℝ) = u := by exact_mod_cast hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hu0 (by simpa using hnu.symm)
    · have : (1 : ℝ) ≤ |u| := by
        rw [← hnu, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hn0
      linarith
  have hcot_c : HasSum (fun n : ℕ ↦ 1 / ((u : ℂ) - (n + 1)) + 1 / ((u : ℂ) + (n + 1)))
      (π * Complex.cot (π * (u : ℂ)) - 1 / (u : ℂ)) := by
    have hs := (summable_cotTerm hu_compl).hasSum
    rwa [← cot_series_rep' hu_compl] at hs
  have hcot_r : HasSum (fun n : ℕ ↦ (1 : ℝ) / (u - (n + 1)) + 1 / (u + (n + 1)))
      (π * Real.cot x - 1 / u) := by
    have hmap : HasSum (fun n : ℕ ↦ (1 / ((u : ℂ) - (n + 1)) + 1 / ((u : ℂ) + (n + 1))).re)
        (π * Complex.cot (π * (u : ℂ)) - 1 / (u : ℂ)).re :=
      hcot_c.map Complex.reAddGroupHom Complex.continuous_re
    convert hmap using 1
    · ext n
      have heq : (1 : ℂ) / ((u : ℂ) - (n + 1)) + 1 / ((u : ℂ) + (n + 1)) =
          (((1 : ℝ) / (u - (n + 1)) + 1 / (u + (n + 1)) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [heq, Complex.ofReal_re]
    · have hpu : (π : ℂ) * (u : ℂ) = (x : ℂ) := by
        simp only [u]
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [hpu, ← Complex.ofReal_cot, ← Complex.ofReal_one, ← Complex.ofReal_mul,
        ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.ofReal_re]
  have hcot_scaled : HasSum (fun n : ℕ ↦ 2 * u ^ 2 / ((n + 1 : ℝ) ^ 2 - u ^ 2))
      (1 - x / Real.tan x) := by
    have hmul := hcot_r.mul_left (-u)
    convert hmul using 1
    · ext n
      have h1 : u - ((n : ℝ) + 1) ≠ 0 := by linarith [abs_lt.mp hu1, Nat.cast_nonneg (α := ℝ) n]
      have h2 : u + ((n : ℝ) + 1) ≠ 0 := by linarith [abs_lt.mp hu1, Nat.cast_nonneg (α := ℝ) n]
      have h3 : ((n : ℝ) + 1) ^ 2 - u ^ 2 ≠ 0 := by
        nlinarith [abs_lt.mp hu1, Nat.cast_nonneg (α := ℝ) n]
      field_simp [h1, h2, h3]
      ring
    · rw [div_eq_mul_inv, Real.tan_inv_eq_cot]
      have hxu : u * π = x := div_mul_cancel₀ x Real.pi_ne_zero
      symm
      calc -u * (π * Real.cot x - 1 / u) = 1 - u * π * Real.cot x := by
            field_simp [hu0]
            ring
        _ = 1 - x * Real.cot x := by rw [hxu]
  let F : ℕ × ℕ → ℝ := fun p ↦ 2 * (u / (p.2 + 1 : ℝ)) ^ (2 * (p.1 + 1))
  have hF : Summable F := summable_cot_double_series hu1
  have hinner : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ F (k, n)) (2 * u ^ 2 / ((n + 1 : ℝ) ^ 2 - u ^ 2)) := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hr : (u / ((n : ℝ) + 1)) ^ 2 < 1 := by
      have habs : |u / ((n : ℝ) + 1)| < 1 := by
        rw [abs_div, abs_of_pos hnpos]
        exact (div_le_self (abs_nonneg u) hn1).trans_lt hu1
      have : |u / ((n : ℝ) + 1)| ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
      simpa [sq_abs] using this
    have hg := (hasSum_geometric_of_lt_one (sq_nonneg _) hr).mul_left
      (2 * (u / ((n : ℝ) + 1)) ^ 2)
    have hden : ((n : ℝ) + 1) ^ 2 - u ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hu1, hn1]
    have h1r : 1 - (u / ((n : ℝ) + 1)) ^ 2 ≠ 0 := sub_ne_zero.mpr hr.ne'
    convert hg using 1
    · ext k
      simp only [F]
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]
      ring
    · field_simp [hden, h1r]
  have htsum_eq : ∑' p : ℕ × ℕ, F p = 1 - x / Real.tan x := by
    have hswap : HasSum (fun n : ℕ ↦ ∑' k : ℕ, F (k, n)) (∑' p : ℕ × ℕ, F p.swap) :=
      hF.prod_symm.hasSum.prod_fiberwise fun n ↦ (hF.prod_symm.prod_factor n).hasSum
    have hswap' : HasSum (fun n : ℕ ↦ 2 * u ^ 2 / ((n + 1 : ℝ) ^ 2 - u ^ 2))
        (∑' p : ℕ × ℕ, F p.swap) :=
      hswap.congr_fun fun n ↦ (hinner n).tsum_eq.symm
    have heq_sum := hswap'.unique hcot_scaled
    have hprod_comm : ∑' p : ℕ × ℕ, F p.swap = ∑' p : ℕ × ℕ, F p :=
      (Equiv.prodComm ℕ ℕ).tsum_eq F
    exact hprod_comm.symm.trans heq_sum
  have houter : HasSum (fun k : ℕ ↦ ∑' n : ℕ, F (k, n)) (1 - x / Real.tan x) := by
    rw [← htsum_eq]
    exact hF.hasSum.prod_fiberwise fun k ↦ (hF.prod_factor k).hasSum
  refine houter.congr_fun fun k ↦ ?_
  have hfac : ∀ n : ℕ, F (k, n) =
      (2 * x ^ (2 * (k + 1)) / π ^ (2 * (k + 1))) * (1 / ((n + 1 : ℝ) ^ (2 * (k + 1)))) := by
    intro n
    simp only [F, u, div_pow, one_div]
    ring
  simp_rw [hfac, tsum_mul_left]
  ring

/-- Convergent Maclaurin expansion for `1 - x / tan x` on `(0, π)`. -/
theorem hasSum_mul_cot_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum (fun k : ℕ ↦
        2 * (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * (k + 1)))) / π ^ (2 * (k + 1)) *
          x ^ (2 * (k + 1)))
      (1 - x / Real.tan x) :=
  hasSum_mul_cot hx.1.ne' (abs_lt.mpr ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)

/-- Cotangent half-angle bisection identity on `(0, π)`:
`1 / tan (x / 2) = 1 / tan x + √(1 + (1 / tan x) ^ 2)`. -/
theorem cot_half_eq {x : ℝ} (hx0 : 0 < x) (hxpi : x < π) :
    1 / Real.tan (x / 2) = 1 / Real.tan x + √(1 + (1 / Real.tan x) ^ 2) := by
  have hsin_x : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
  have hx2 : x / 2 ∈ Set.Ioo 0 (π / 2) := ⟨half_pos hx0, div_lt_div_of_pos_right hxpi two_pos⟩
  have hsin_h : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx2.1 (hx2.2.trans (half_lt_self Real.pi_pos))
  have hcos_h : 0 < Real.cos (x / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx2.1, Real.pi_pos], hx2.2⟩
  have hcot : ∀ y : ℝ, 1 / Real.tan y = Real.cos y / Real.sin y := fun y ↦ by
    rw [one_div, Real.tan_inv_eq_cot, Real.cot_eq_cos_div_sin]
  rw [hcot (x / 2), hcot x]
  have hsqrt : √(1 + (Real.cos x / Real.sin x) ^ 2) = 1 / Real.sin x := by
    rw [div_pow, one_add_div (pow_ne_zero 2 hsin_x.ne'), Real.sin_sq_add_cos_sq,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hsin_x.le]
  rw [hsqrt]
  have hdouble_sin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    simpa [two_mul] using Real.sin_two_mul (x / 2)
  have hdouble_cos : 1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    rw [two_mul, add_halves] at h
    linarith
  rw [← add_div, add_comm (Real.cos x) 1, hdouble_cos, hdouble_sin]
  field_simp [hsin_h.ne', hcos_h.ne']

/-- Cotangent half-angle bisection identity on `(0, π)` in terms of `Real.cot`:
`cot (x / 2) = cot x + √(1 + cot x ^ 2)`. -/
theorem cot_half_eq_cot {x : ℝ} (hx0 : 0 < x) (hxpi : x < π) :
    Real.cot (x / 2) = Real.cot x + √(1 + Real.cot x ^ 2) := by
  simpa only [one_div, Real.tan_inv_eq_cot] using cot_half_eq hx0 hxpi

/-! ### Degree-1 and degree-2 cotangent combinations -/

/-- Degree-1 cotangent combination `g₁(x) = -(1 / 3) (x / tan x) + (4 / 3) ((x / 2) / tan (x / 2))`.
-/
@[expose] noncomputable def deg1Comb (x : ℝ) : ℝ :=
  (-1 / 3 : ℝ) * (x / Real.tan x) + (4 / 3 : ℝ) * ((x / 2) / Real.tan (x / 2))

/-- Definitional unfolding of `deg1Comb`. -/
theorem deg1Comb_def (x : ℝ) :
    deg1Comb x = (-1 / 3 : ℝ) * (x / Real.tan x) + (4 / 3 : ℝ) * ((x / 2) / Real.tan (x / 2)) :=
  rfl

/-- Cotangent form of `deg1Comb`: `-(1 / 3) * x * cot x + (2 / 3) * x * cot (x / 2)`. -/
theorem deg1Comb_eq_cot (x : ℝ) :
    deg1Comb x = -(1 / 3 : ℝ) * x * Real.cot x + (2 / 3 : ℝ) * x * Real.cot (x / 2) := by
  simp only [deg1Comb_def, div_eq_mul_inv, Real.tan_inv_eq_cot]
  ring

/-- Totalized evaluation `deg1Comb 0 = 0`. -/
@[simp, grind =]
theorem deg1Comb_zero : deg1Comb 0 = 0 := by
  simp [deg1Comb_def]

/-- Evenness `deg1Comb (-x) = deg1Comb x`. -/
@[simp, grind =]
theorem deg1Comb_neg (x : ℝ) : deg1Comb (-x) = deg1Comb x := by
  simp only [deg1Comb_def, neg_div, Real.tan_neg]
  ring

/-- Exact endpoint value `deg1Comb (π / 2) = π / 3`. -/
theorem deg1Comb_pi_div_two : deg1Comb (π / 2) = π / 3 := by
  rw [deg1Comb_eq_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero,
    zero_add, show (π / 2) / 2 = π / 4 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, div_self (by positivity)]
  ring

/-- Degree-2 cotangent combination
`g₂(x) = (1 / 45) (x / tan x - 20 ((x / 2) / tan (x / 2)) + 64 ((x / 4) / tan (x / 4)))`. -/
@[expose] noncomputable def deg2Comb (x : ℝ) : ℝ :=
  (1 / 45 : ℝ) *
    (x / Real.tan x - 20 * ((x / 2) / Real.tan (x / 2)) +
      64 * ((x / 4) / Real.tan (x / 4)))

/-- Definitional unfolding of `deg2Comb`. -/
theorem deg2Comb_def (x : ℝ) :
    deg2Comb x =
      (1 / 45 : ℝ) *
        (x / Real.tan x - 20 * ((x / 2) / Real.tan (x / 2)) +
          64 * ((x / 4) / Real.tan (x / 4))) :=
  rfl

/-- Cotangent form of `deg2Comb`:
`(x / 45) * (cot x - 10 * cot (x / 2) + 16 * cot (x / 4))`. -/
theorem deg2Comb_eq_cot (x : ℝ) :
    deg2Comb x = x / 45 * (Real.cot x - 10 * Real.cot (x / 2) + 16 * Real.cot (x / 4)) := by
  simp only [deg2Comb_def, div_eq_mul_inv, Real.tan_inv_eq_cot]
  ring

/-- Totalized evaluation `deg2Comb 0 = 0`. -/
@[simp, grind =]
theorem deg2Comb_zero : deg2Comb 0 = 0 := by
  simp [deg2Comb_def]

/-- Evenness `deg2Comb (-x) = deg2Comb x`. -/
@[simp, grind =]
theorem deg2Comb_neg (x : ℝ) : deg2Comb (-x) = deg2Comb x := by
  simp only [deg2Comb_def, neg_div, Real.tan_neg]
  ring

/-- Exact endpoint value `deg2Comb (π / 2) = π * (3 + 8 * √2) / 45`. -/
theorem deg2Comb_pi_div_two : deg2Comb (π / 2) = π * (3 + 8 * √2) / 45 := by
  have hcot_pi4 : 1 / Real.tan (π / 4) = 1 := by
    rw [one_div, Real.tan_inv_eq_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, div_self (by positivity)]
  have hcot_pi8 : Real.cot (π / 8) = 1 + √2 := by
    have h := cot_half_eq (x := π / 4) (by positivity) (by linarith [Real.pi_pos])
    rw [show (π / 4) / 2 = π / 8 by ring, hcot_pi4] at h
    rw [← Real.tan_inv_eq_cot, ← one_div, h]
    norm_num
  have hcot_pi2 : Real.cot (π / 2) = 0 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  have hcot_pi4' : Real.cot (π / 4) = 1 := by
    rw [← Real.tan_inv_eq_cot, ← one_div, hcot_pi4]
  rw [deg2Comb_eq_cot, show (π / 2) / 2 = π / 4 by ring, show (π / 2) / 4 = π / 8 by ring,
    hcot_pi2, hcot_pi4', hcot_pi8]
  ring

private lemma hasSum_even_power_series_strictMono
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_pos : ∃ k, 0 < c k)
    {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Ioc 0 (π / 2), HasSum (fun k : ℕ ↦ c k * x ^ (2 * (k + 1))) (g x)) :
    StrictMonoOn g (Set.Ioc 0 (π / 2)) ∧ ∀ x ∈ Set.Ioc 0 (π / 2), 0 < g x := by
  obtain ⟨k₀, hk₀⟩ := hc_pos
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hsx := hg x hx
    have hsy := hg y hy
    rw [← hsx.tsum_eq, ← hsy.tsum_eq]
    refine hsy.summable.tsum_lt_tsum_of_nonneg (i := k₀)
      (fun k ↦ mul_nonneg (hc_nn k) (pow_nonneg hx.1.le _))
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le _) (hc_nn k))
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1.le (by positivity)) hk₀)
  · have hsx := hg x hx
    have hterm : 0 < c k₀ * x ^ (2 * (k₀ + 1)) :=
      mul_pos hk₀ (pow_pos hx.1 (2 * (k₀ + 1)))
    have hle : c k₀ * x ^ (2 * (k₀ + 1)) ≤ g x := by
      rw [← hsx.tsum_eq]
      exact hsx.summable.le_tsum k₀ fun k _ ↦ mul_nonneg (hc_nn k) (pow_nonneg hx.1.le _)
    exact lt_of_lt_of_le hterm hle

private noncomputable def cotSeriesCoeff (k : ℕ) : ℝ :=
  2 * (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * (k + 1)))) / π ^ (2 * (k + 1))

private lemma cotSeriesCoeff_pos (k : ℕ) : 0 < cotSeriesCoeff k := by
  have hs := summable_inv_nat_add_one_pow_two_mul k
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * (k + 1))) := by
    simpa using hs.le_tsum 0 fun n _ ↦ by positivity
  have hpi : 0 < π ^ (2 * (k + 1)) := pow_pos Real.pi_pos _
  exact div_pos (mul_pos two_pos (lt_of_lt_of_le zero_lt_one h1)) hpi

private lemma hasSum_mul_cot_scaled {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ π / 2) {d : ℝ} (hd : 1 ≤ d) :
    HasSum (fun k : ℕ ↦ (cotSeriesCoeff k / d ^ (2 * (k + 1))) * x ^ (2 * (k + 1)))
      (1 - (x / d) / Real.tan (x / d)) := by
  have hd0 : 0 < d := by linarith
  have hxd0 : x / d ≠ 0 := (div_pos hx0 hd0).ne'
  have hxd_abs : |x / d| < π := by
    rw [abs_of_pos (div_pos hx0 hd0)]
    exact (div_le_self hx0.le hd).trans_lt (hxpi.trans_lt (half_lt_self Real.pi_pos))
  refine (hasSum_mul_cot hxd0 hxd_abs).congr_fun fun k ↦ ?_
  simp only [cotSeriesCoeff, div_pow]
  ring

private lemma deg1Comb_sub_one_hasSum {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    HasSum (fun k : ℕ ↦
        ((1 / 3 : ℝ) - (4 / 3 : ℝ) / 4 ^ (k + 1)) * cotSeriesCoeff k * x ^ (2 * (k + 1)))
      (deg1Comb x - 1) := by
  have h1 := (hasSum_mul_cot_scaled hx.1 hx.2 (d := 1) le_rfl).mul_left (1 / 3 : ℝ)
  have h2 := (hasSum_mul_cot_scaled hx.1 hx.2 (d := 2) (by norm_num)).mul_left (4 / 3 : ℝ)
  convert h1.sub h2 using 1
  · ext k
    have h4 : (2 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) := by
      rw [pow_mul]
      norm_num
    rw [one_pow, div_one, h4]
    ring
  · rw [deg1Comb_def, div_one]
    ring

private lemma deg1_coeff_nonneg (k : ℕ) :
    0 ≤ ((1 / 3 : ℝ) - (4 / 3 : ℝ) / 4 ^ (k + 1)) * cotSeriesCoeff k := by
  refine mul_nonneg ?_ (cotSeriesCoeff_pos k).le
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos k)
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  linarith

/-- `deg1Comb` is strictly increasing on `(0, π / 2]`. -/
theorem strictMonoOn_deg1Comb : StrictMonoOn deg1Comb (Set.Ioc 0 (π / 2)) := by
  have hc_pos : ∃ k : ℕ, 0 < ((1 / 3 : ℝ) - (4 / 3 : ℝ) / 4 ^ (k + 1)) * cotSeriesCoeff k :=
    ⟨1, mul_pos (by norm_num) (cotSeriesCoeff_pos 1)⟩
  have hm := (hasSum_even_power_series_strictMono deg1_coeff_nonneg hc_pos
    (g := fun x ↦ deg1Comb x - 1) fun x hx ↦ deg1Comb_sub_one_hasSum hx).1
  intro x hx y hy hxy
  linarith [hm hx hy hxy]

/-- `deg1Comb` is convex on `(0, π / 2]`. -/
theorem convexOn_deg1Comb : ConvexOn ℝ (Set.Ioc 0 (π / 2)) deg1Comb := by
  refine ⟨convex_Ioc 0 (π / 2), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hz : a • x + b • y ∈ Set.Ioc 0 (π / 2) := convex_Ioc 0 (π / 2) hx hy ha hb hab
  have hsx := deg1Comb_sub_one_hasSum hx
  have hsy := deg1Comb_sub_one_hasSum hy
  have hsz := deg1Comb_sub_one_hasSum hz
  have hsum_comb := (hsx.mul_left a).add (hsy.mul_left b)
  have hle : ∑' k : ℕ,
      ((1 / 3 : ℝ) - (4 / 3 : ℝ) / 4 ^ (k + 1)) * cotSeriesCoeff k *
        (a • x + b • y) ^ (2 * (k + 1)) ≤
      ∑' k : ℕ,
        (a * (((1 / 3 : ℝ) - (4 / 3 : ℝ) / 4 ^ (k + 1)) * cotSeriesCoeff k *
          x ^ (2 * (k + 1))) +
          b * (((1 / 3 : ℝ) - (4 / 3 : ℝ) / 4 ^ (k + 1)) * cotSeriesCoeff k *
            y ^ (2 * (k + 1)))) := by
    refine hsz.summable.tsum_le_tsum (fun k ↦ ?_) hsum_comb.summable
    have hpow := (convexOn_pow (2 * (k + 1))).2 (Set.mem_Ici.mpr hx.1.le)
      (Set.mem_Ici.mpr hy.1.le) ha hb hab
    simp only [smul_eq_mul] at hpow ⊢
    have hle' := mul_le_mul_of_nonneg_left hpow (deg1_coeff_nonneg k)
    linarith
  rw [hsz.tsum_eq, hsum_comb.tsum_eq] at hle
  simp only [smul_eq_mul] at hle ⊢
  linarith

/-- On `(0, π / 2)`, `1 < deg1Comb x < π / 3`. -/
theorem deg1Comb_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    1 < deg1Comb x ∧ deg1Comb x < π / 3 := by
  have hc_pos : ∃ k : ℕ, 0 < ((1 / 3 : ℝ) - (4 / 3 : ℝ) / 4 ^ (k + 1)) * cotSeriesCoeff k :=
    ⟨1, mul_pos (by norm_num) (cotSeriesCoeff_pos 1)⟩
  have hpos := (hasSum_even_power_series_strictMono deg1_coeff_nonneg hc_pos
    (g := fun x ↦ deg1Comb x - 1) fun x hx ↦ deg1Comb_sub_one_hasSum hx).2
    x ⟨hx.1, hx.2.le⟩
  have hlt := strictMonoOn_deg1Comb ⟨hx.1, hx.2.le⟩ (right_mem_Ioc.mpr Real.pi_div_two_pos) hx.2
  rw [deg1Comb_pi_div_two] at hlt
  exact ⟨by linarith, hlt⟩

/-- On `(0, π / 2]`, `1 < deg1Comb x ≤ π / 3`. -/
theorem deg1Comb_bounds_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    1 < deg1Comb x ∧ deg1Comb x ≤ π / 3 := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [deg1Comb_pi_div_two]
    exact ⟨by linarith [Real.pi_gt_three], le_rfl⟩
  · have hb := deg1Comb_bounds ⟨hx.1, hlt⟩
    exact ⟨hb.1, hb.2.le⟩

private lemma cot_half_arctan_eq {x : ℝ} (hx : 0 < x) :
    1 / Real.tan (Real.arctan x / 2) = (1 + √(1 + x ^ 2)) / x := by
  have hθ0 : 0 < Real.arctan x := Real.arctan_pos.mpr hx
  have hθpi : Real.arctan x < π := (Real.arctan_lt_pi_div_two x).trans (half_lt_self Real.pi_pos)
  rw [cot_half_eq hθ0 hθpi, Real.tan_arctan]
  have hsq : √(1 + (1 / x) ^ 2) = √(1 + x ^ 2) / x := by
    rw [div_pow, one_pow, one_add_div (pow_ne_zero 2 hx.ne'), add_comm (x ^ 2) 1,
      Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  rw [hsq]
  ring

/-- **Theorem 1** (`main.tex:60-64`, second proof at `main.tex:84-94`): Shafer--Fink double
inequality proved via `deg1Comb_bounds` and `cot_half_eq`. -/
theorem shaferFink_ineq_via_cot {x : ℝ} (hx : 0 < x) :
    3 * x / (1 + 2 * √(1 + x ^ 2)) < Real.arctan x ∧
      Real.arctan x < π * x / (1 + 2 * √(1 + x ^ 2)) := by
  set θ : ℝ := Real.arctan x
  have hθ : θ ∈ Set.Ioo 0 (π / 2) := ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two x⟩
  have hdeg1 : deg1Comb θ = θ * (1 + 2 * √(1 + x ^ 2)) / (3 * x) := by
    rw [deg1Comb_eq_cot, ← Real.tan_inv_eq_cot, ← one_div, ← Real.tan_inv_eq_cot, ← one_div,
      Real.tan_arctan, cot_half_arctan_eq hx]
    field_simp [hx.ne']
    ring
  obtain ⟨hb1, hb2⟩ := deg1Comb_bounds hθ
  rw [hdeg1] at hb1 hb2
  have hden : 0 < 1 + 2 * √(1 + x ^ 2) := by positivity
  have h3x : 0 < 3 * x := by positivity
  have hlow : 3 * x < θ * (1 + 2 * √(1 + x ^ 2)) := by
    rwa [lt_div_iff₀ h3x, one_mul] at hb1
  have hhigh : θ * (1 + 2 * √(1 + x ^ 2)) < π * x := by
    have h2 : θ * (1 + 2 * √(1 + x ^ 2)) / (3 * x) * (3 * x) < (π / 3) * (3 * x) :=
      mul_lt_mul_of_pos_right hb2 h3x
    rw [div_mul_cancel₀ _ h3x.ne'] at h2
    linarith
  exact ⟨(div_lt_iff₀ hden).mpr hlow, (lt_div_iff₀ hden).mpr hhigh⟩

private lemma one_sub_deg2Comb_hasSum {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    HasSum (fun k : ℕ ↦
        ((64 / 45 : ℝ) * (1 / 4 ^ (k + 1) - 1 / 4) * (1 / 4 ^ (k + 1) - 1 / 16)) *
          cotSeriesCoeff k * x ^ (2 * (k + 1)))
      (1 - deg2Comb x) := by
  have h1 := (hasSum_mul_cot_scaled hx.1 hx.2 (d := 1) le_rfl).mul_left (1 / 45 : ℝ)
  have h2 := (hasSum_mul_cot_scaled hx.1 hx.2 (d := 2) (by norm_num)).mul_left (-20 / 45 : ℝ)
  have h4 := (hasSum_mul_cot_scaled hx.1 hx.2 (d := 4) (by norm_num)).mul_left (64 / 45 : ℝ)
  convert (h1.add h2).add h4 using 1
  · ext k
    have hp2 : (2 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) := by rw [pow_mul]; norm_num
    have hp4 : (4 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
      rw [← pow_add, two_mul]
    have h4ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    rw [one_pow, div_one, hp2, hp4]
    field_simp [h4ne]
    ring
  · rw [deg2Comb_def, div_one]
    ring

private lemma deg2_coeff_nonneg (k : ℕ) :
    0 ≤ ((64 / 45 : ℝ) * (1 / 4 ^ (k + 1) - 1 / 4) * (1 / 4 ^ (k + 1) - 1 / 16)) *
      cotSeriesCoeff k := by
  refine mul_nonneg ?_ (cotSeriesCoeff_pos k).le
  rcases Nat.lt_trichotomy k 1 with hk | rfl | hk
  · obtain rfl : k = 0 := by omega
    norm_num
  · norm_num
  · have h64 : (64 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
      have : (4 : ℝ) ^ 3 ≤ (4 : ℝ) ^ (k + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)
      linarith [show (4 : ℝ) ^ 3 = 64 by norm_num]
    have hf1 : 1 / (4 : ℝ) ^ (k + 1) - 1 / 4 < 0 := by
      rw [sub_neg, one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    have hf2 : 1 / (4 : ℝ) ^ (k + 1) - 1 / 16 < 0 := by
      rw [sub_neg, one_div_lt_one_div (by positivity) (by positivity)]
      linarith
    have hprod : 0 < (1 / (4 : ℝ) ^ (k + 1) - 1 / 4) * (1 / (4 : ℝ) ^ (k + 1) - 1 / 16) :=
      mul_pos_of_neg_of_neg hf1 hf2
    nlinarith

/-- `deg2Comb` is strictly decreasing on `(0, π / 2]`. -/
theorem strictAntiOn_deg2Comb : StrictAntiOn deg2Comb (Set.Ioc 0 (π / 2)) := by
  have hc_pos : ∃ k : ℕ,
      0 < ((64 / 45 : ℝ) * (1 / 4 ^ (k + 1) - 1 / 4) * (1 / 4 ^ (k + 1) - 1 / 16)) *
        cotSeriesCoeff k :=
    ⟨2, mul_pos (by norm_num) (cotSeriesCoeff_pos 2)⟩
  have hm := (hasSum_even_power_series_strictMono deg2_coeff_nonneg hc_pos
    (g := fun x ↦ 1 - deg2Comb x) fun x hx ↦ one_sub_deg2Comb_hasSum hx).1
  intro x hx y hy hxy
  linarith [hm hx hy hxy]

/-- On `(0, π / 2)`, `π * (3 + 8 * √2) / 45 < deg2Comb x < 1`. -/
theorem deg2Comb_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    π * (3 + 8 * √2) / 45 < deg2Comb x ∧ deg2Comb x < 1 := by
  have hc_pos : ∃ k : ℕ,
      0 < ((64 / 45 : ℝ) * (1 / 4 ^ (k + 1) - 1 / 4) * (1 / 4 ^ (k + 1) - 1 / 16)) *
        cotSeriesCoeff k :=
    ⟨2, mul_pos (by norm_num) (cotSeriesCoeff_pos 2)⟩
  have hpos := (hasSum_even_power_series_strictMono deg2_coeff_nonneg hc_pos
    (g := fun x ↦ 1 - deg2Comb x) fun x hx ↦ one_sub_deg2Comb_hasSum hx).2
    x ⟨hx.1, hx.2.le⟩
  have hgt := strictAntiOn_deg2Comb ⟨hx.1, hx.2.le⟩ (right_mem_Ioc.mpr Real.pi_div_two_pos) hx.2
  rw [deg2Comb_pi_div_two] at hgt
  exact ⟨hgt, by linarith⟩

/-- On `(0, π / 2]`, `π * (3 + 8 * √2) / 45 ≤ deg2Comb x ≤ 1`. -/
theorem deg2Comb_bounds_Ioc {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    π * (3 + 8 * √2) / 45 ≤ deg2Comb x ∧ deg2Comb x ≤ 1 := by
  have hc_pos : ∃ k : ℕ,
      0 < ((64 / 45 : ℝ) * (1 / 4 ^ (k + 1) - 1 / 4) * (1 / 4 ^ (k + 1) - 1 / 16)) *
        cotSeriesCoeff k :=
    ⟨2, mul_pos (by norm_num) (cotSeriesCoeff_pos 2)⟩
  have hpos := (hasSum_even_power_series_strictMono deg2_coeff_nonneg hc_pos
    (g := fun x ↦ 1 - deg2Comb x) fun x hx ↦ one_sub_deg2Comb_hasSum hx).2 x hx
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [deg2Comb_pi_div_two]
    exact ⟨le_rfl, by linarith [deg2Comb_pi_div_two]⟩
  · have hb := deg2Comb_bounds ⟨hx.1, hlt⟩
    exact ⟨hb.1.le, hb.2.le⟩

/-- On `(0, π / 2]`, `π (3 + 8 √2) ≤ x (cot x - 10 cot (x / 2) + 16 cot (x / 4)) ≤ 45`. -/
theorem mul_cot_comb_deg2_bounds {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    π * (3 + 8 * √2) ≤ x * (Real.cot x - 10 * Real.cot (x / 2) + 16 * Real.cot (x / 4)) ∧
      x * (Real.cot x - 10 * Real.cot (x / 2) + 16 * Real.cot (x / 4)) ≤ 45 := by
  have hb := deg2Comb_bounds_Ioc hx
  rw [deg2Comb_eq_cot] at hb
  have heq : x / 45 * (Real.cot x - 10 * Real.cot (x / 2) + 16 * Real.cot (x / 4)) =
      (x * (Real.cot x - 10 * Real.cot (x / 2) + 16 * Real.cot (x / 4))) / 45 := by
    ring
  rw [heq] at hb
  exact ⟨by linarith, by linarith⟩

/-! ### Quadratic strengthening of the Shafer--Fink inequality -/

/-- Algebraic denominator appearing in the degree-2 strengthening of the Shafer--Fink inequality:
`7 + 6 √(1 + x ^ 2) + 16 √2 √(1 + x ^ 2 + √(1 + x ^ 2))`. -/
@[expose] noncomputable def deg2Denom (x : ℝ) : ℝ :=
  7 + 6 * √(1 + x ^ 2) + 16 * √2 * √(1 + x ^ 2 + √(1 + x ^ 2))

/-- Definitional unfolding of `deg2Denom`. -/
theorem deg2Denom_def (x : ℝ) :
    deg2Denom x = 7 + 6 * √(1 + x ^ 2) + 16 * √2 * √(1 + x ^ 2 + √(1 + x ^ 2)) :=
  rfl

/-- `deg2Denom x` is strictly positive for every `x : ℝ`. -/
theorem deg2Denom_pos (x : ℝ) : 0 < deg2Denom x := by
  rw [deg2Denom_def]
  positivity

/-- Evenness `deg2Denom (-x) = deg2Denom x`. -/
@[simp, grind =]
theorem deg2Denom_neg (x : ℝ) : deg2Denom (-x) = deg2Denom x := by
  simp [deg2Denom_def]

/-- Algebraic kernel `x / deg2Denom x` for the degree-2 strengthening of the Shafer--Fink
inequality. -/
@[expose] noncomputable def deg2Kernel (x : ℝ) : ℝ :=
  x / deg2Denom x

/-- Definitional unfolding of `deg2Kernel`. -/
theorem deg2Kernel_def (x : ℝ) : deg2Kernel x = x / deg2Denom x :=
  rfl

/-- Evaluation `deg2Kernel 0 = 0`. -/
@[simp, grind =]
theorem deg2Kernel_zero : deg2Kernel 0 = 0 := by
  simp [deg2Kernel_def]

/-- Oddness `deg2Kernel (-x) = -deg2Kernel x`. -/
@[simp, grind =]
theorem deg2Kernel_neg (x : ℝ) : deg2Kernel (-x) = -deg2Kernel x := by
  simp [deg2Kernel_def, neg_div]

/-- Positivity `0 < deg2Kernel x` for `0 < x`. -/
theorem deg2Kernel_pos {x : ℝ} (hx : 0 < x) : 0 < deg2Kernel x :=
  div_pos hx (deg2Denom_pos x)

/-- Bridge identity relating `deg2Comb (arctan x)` and `deg2Kernel x` for `x > 0`. -/
theorem deg2Comb_arctan_eq {x : ℝ} (hx : 0 < x) :
    deg2Comb (Real.arctan x) = Real.arctan x / (45 * deg2Kernel x) := by
  set θ : ℝ := Real.arctan x
  have hθ0 : 0 < θ := Real.arctan_pos.mpr hx
  have hθpi : θ < π / 2 := Real.arctan_lt_pi_div_two x
  have htan : Real.tan θ = x := Real.tan_arctan x
  have hcot1 : 1 / Real.tan θ = 1 / x := by rw [htan]
  have hcot2 : 1 / Real.tan (θ / 2) = (1 + √(1 + x ^ 2)) / x := cot_half_arctan_eq hx
  have hcot4 :
      1 / Real.tan (θ / 4) =
        (1 + √(1 + x ^ 2) + √2 * √(1 + x ^ 2 + √(1 + x ^ 2))) / x := by
    have h := cot_half_eq (x := θ / 2) (half_pos hθ0)
      ((div_lt_div_of_pos_right hθpi two_pos).trans (by linarith [Real.pi_pos]))
    rw [show (θ / 2) / 2 = θ / 4 by ring, hcot2] at h
    have hsum_sq :
        1 + ((1 + √(1 + x ^ 2)) / x) ^ 2 =
          2 * (1 + x ^ 2 + √(1 + x ^ 2)) / x ^ 2 := by
      have hsq : (√(1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hx.ne']
      linarith [hsq]
    have hsqrt2 :
        √(1 + ((1 + √(1 + x ^ 2)) / x) ^ 2) =
          √2 * √(1 + x ^ 2 + √(1 + x ^ 2)) / x := by
      rw [hsum_sq, Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hx.le]
    rw [h, hsqrt2]
    ring
  have hcomb : deg2Comb θ = θ * deg2Denom x / (45 * x) := by
    rw [deg2Comb_def, show (θ / 2) / Real.tan (θ / 2) = θ / 2 * (1 / Real.tan (θ / 2)) by ring,
      show (θ / 4) / Real.tan (θ / 4) = θ / 4 * (1 / Real.tan (θ / 4)) by ring,
      show θ / Real.tan θ = θ * (1 / Real.tan θ) by ring,
      hcot1, hcot2, hcot4, deg2Denom_def]
    field_simp [hx.ne']
    ring
  rw [hcomb, deg2Kernel_def]
  have hden : deg2Denom x ≠ 0 := (deg2Denom_pos x).ne'
  field_simp [hx.ne', hden]

/-- Kernel form of the quadratic strengthening of the Shafer--Fink inequality: for every `x > 0`,
`π * (3 + 8 * √2) * deg2Kernel x < arctan x ∧ arctan x < 45 * deg2Kernel x`. -/
theorem shaferFink_deg2_strengthening_kernel {x : ℝ} (hx : 0 < x) :
    π * (3 + 8 * √2) * deg2Kernel x < Real.arctan x ∧
      Real.arctan x < 45 * deg2Kernel x := by
  have hθ : Real.arctan x ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two x⟩
  have hb := deg2Comb_bounds hθ
  rw [deg2Comb_arctan_eq hx] at hb
  have h45 : 0 < 45 * deg2Kernel x := mul_pos (by norm_num) (deg2Kernel_pos hx)
  refine ⟨?_, ?_⟩
  · have h1 : π * (3 + 8 * √2) / 45 * (45 * deg2Kernel x) <
        Real.arctan x / (45 * deg2Kernel x) * (45 * deg2Kernel x) :=
      mul_lt_mul_of_pos_right hb.1 h45
    rw [div_mul_cancel₀ _ h45.ne'] at h1
    linarith
  · have h2 : Real.arctan x / (45 * deg2Kernel x) * (45 * deg2Kernel x) < 1 * (45 * deg2Kernel x) :=
      mul_lt_mul_of_pos_right hb.2 h45
    rw [div_mul_cancel₀ _ h45.ne', one_mul] at h2
    exact h2

/-- **Theorem 2** (`main.tex:114-119`, quadratic strengthening of the Shafer--Fink double
inequality): for every `x > 0`, `π * (3 + 8 * √2) * f x < arctan x < 45 * f x`, where
`f x = x / (7 + 6 * √(1 + x ^ 2) + 16 * √2 * √(1 + x ^ 2 + √(1 + x ^ 2)))`. -/
theorem shaferFink_deg2_strengthening {x : ℝ} (hx : 0 < x) :
    π * (3 + 8 * √2) *
        (x / (7 + 6 * √(1 + x ^ 2) + 16 * √2 * √(1 + x ^ 2 + √(1 + x ^ 2)))) <
      Real.arctan x ∧
      Real.arctan x <
        45 * (x / (7 + 6 * √(1 + x ^ 2) + 16 * √2 * √(1 + x ^ 2 + √(1 + x ^ 2)))) := by
  simpa only [deg2Kernel_def, deg2Denom_def] using shaferFink_deg2_strengthening_kernel hx

end Papers.arxiv_1304_0753
