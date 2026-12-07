module

/- Source paper attribution (adapted work):
George T. Diderrich, "A Weyl Creation Algebra Approach to the Riemann Hypothesis",
arXiv:1302.5033 (v2), https://arxiv.org/abs/1302.5033.
Copyright © 2013 George T. Diderrich.
Licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/;
legal code: https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see Section 5 of CC BY 3.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original author is implied. -/

public import PaperLib.Analysis.Complex.IsolatedSingularity
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_1302_5033.HarmonicCyclicEta

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mellin Integrals, Meromorphic Extensions, and Riemann's Functional Equation Ratio

This module completes the formalization of Theorems 1 and 2 and Section 1.3 of George T.
Diderrich's preprint *A Weyl Creation Algebra Approach to the Riemann Hypothesis*
(`arXiv:1302.5033v2`), building on the polynomials, approximate Dirichlet–Hasse eta functions,
trivial zeros, and partial-fraction decompositions from `HarmonicCyclicEta`.

We prove:
- **Theorem 1**: holomorphicity of $L^*_n(s) = \int_0^\infty \frac{x^{s-1}}{H^*_n(x)}\,dx$ on the
  open strip $0 < \mathrm{Re}(s) < 2n$, the cleared-denominator identity
  $\sin(\pi s / 2) L^*_n(s) = \frac{\pi}{(2n)!} \zeta^{H^*}_n(-s)$ throughout the strip, the
  quotient identity $L^*_n(s) = \frac{\pi}{\sin(\pi s / 2)} \frac{\zeta^{H^*}_n(-s)}{(2n)!}$
  away from even integers, global meromorphicity on $\mathbb{C}$ with removable singularities
  at $s = 2m$ ($1 \le m \le n - 1$), and the special case $n = 1, s = 1$
  ($\int_0^\infty (x^2 + 1)^{-1}\,dx = \pi / 2$).
- **Theorem 2**: holomorphicity of $L_n(s) = \int_0^\infty \frac{x^{s-1}}{H_n(x)}\,dx$ on the
  open strip $0 < \mathrm{Re}(s) < n + 1$, the cleared-denominator identity
  $\sin(\pi s) L_n(s) = \frac{\pi}{n!} \eta_n(1 - s)$, the quotient identity
  $L_n(s) = \frac{\pi}{\sin(\pi s)} \frac{\eta_n(1 - s)}{n!}$ away from integers, global
  meromorphicity on $\mathbb{C}$ with removable singularities at $s = m$ ($1 \le m \le n$),
  the special case $n = 0$ ($L_0(s) = \pi / \sin(\pi s)$ for $0 < \mathrm{Re}(s) < 1$), and
  the pole verification `cyclicMellinMeromorphic_isPoleAt_zero` showing $s = 0$ is a genuine
  simple pole (documenting the index shift in Theorem 2, line 122).
- **Section 1.3**: Riemann's functional equation in ratio form
  $\frac{\zeta(s)}{\zeta(1 - s)} = (2\pi)^{s - 1} \cdot 2 \sin(\frac{\pi s}{2}) \Gamma(1 - s)$.

## Main declarations

- `harmonicMellinIntegral`, `harmonicMellinMeromorphic`, `cyclicMellinIntegral`,
  `cyclicMellinMeromorphic`
- `differentiableOn_harmonicMellinIntegral`, `sin_mul_harmonicMellinIntegral_eq`,
  `harmonicMellinIntegral_eq`, `harmonicMellinIntegral_one_one`,
  `meromorphicOn_harmonicMellinMeromorphic`,
  `harmonicMellinMeromorphic_isRemovableSingularityAt_two_mul`,
  `analyticAt_harmonicMellinMeromorphic_of_sin_ne_zero`
- `differentiableOn_cyclicMellinIntegral`, `sin_mul_cyclicMellinIntegral_eq`,
  `cyclicMellinIntegral_eq`, `cyclicMellinIntegral_zero`,
  `meromorphicOn_cyclicMellinMeromorphic`,
  `cyclicMellinMeromorphic_isRemovableSingularityAt_nat`,
  `cyclicMellinMeromorphic_isPoleAt_zero`,
  `analyticAt_cyclicMellinMeromorphic_of_sin_ne_zero`
- `riemannZeta_div_one_sub_eq`

## Source correspondence (`main.tex`)

- Section 1.2, Theorem 1 (lines 65–87) and Section 2 (lines 159–323):
  `harmonicMellinIntegral`, `harmonicMellinMeromorphic`, `sin_mul_harmonicMellinIntegral_eq`,
  `harmonicMellinIntegral_eq`, `harmonicMellinIntegral_one_one`,
  `meromorphicOn_harmonicMellinMeromorphic`,
  `harmonicMellinMeromorphic_isRemovableSingularityAt_two_mul`.
- Section 1.2, Theorem 2 (lines 103–128) and Section 3 (lines 325–396):
  `cyclicMellinIntegral`, `cyclicMellinMeromorphic`, `sin_mul_cyclicMellinIntegral_eq`,
  `cyclicMellinIntegral_eq`, `cyclicMellinIntegral_zero`,
  `meromorphicOn_cyclicMellinMeromorphic`,
  `cyclicMellinMeromorphic_isRemovableSingularityAt_nat`,
  `cyclicMellinMeromorphic_isPoleAt_zero`.
- Section 1.3 (lines 137–157): `riemannZeta_div_one_sub_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1302_5033

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped BigOperators Nat Topology

/-! ### Mellin integrals $L^*_n(s)$ and $L_n(s)$ and their meromorphic extensions -/

/-- The Mellin integral associated to $H^*_n$:
$$L^*_n(s) = \int_0^\infty \frac{x^{s - 1}}{H^*_n(x)}\,dx.$$ -/
noncomputable def harmonicMellinIntegral (n : ℕ) (s : ℂ) : ℂ :=
  mellin (fun x : ℝ ↦ (harmonicPoly n x)⁻¹) s

/-- Definitional unfolding of `harmonicMellinIntegral`. -/
theorem harmonicMellinIntegral_def (n : ℕ) (s : ℂ) :
    harmonicMellinIntegral n s =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) / harmonicPoly n x := by
  simp only [harmonicMellinIntegral, mellin, smul_eq_mul, div_eq_mul_inv]

/-- The meromorphic closed-form expression for $L^*_n(s)$ on $\mathbb{C}$:
$$s \longmapsto \frac{\pi}{\sin(\pi s / 2)} \frac{\zeta^{H^*}_n(-s)}{(2n)!}.$$ -/
noncomputable def harmonicMellinMeromorphic (n : ℕ) (s : ℂ) : ℂ :=
  ((Real.pi : ℂ) / Complex.sin (s * (Real.pi / 2))) *
    approxHarmonicEta n (-s) * ((2 * n)! : ℂ)⁻¹

/-- Definitional unfolding of `harmonicMellinMeromorphic`. -/
theorem harmonicMellinMeromorphic_def (n : ℕ) (s : ℂ) :
    harmonicMellinMeromorphic n s =
      ((Real.pi : ℂ) / Complex.sin (s * (Real.pi / 2))) *
        approxHarmonicEta n (-s) * ((2 * n)! : ℂ)⁻¹ :=
  rfl

/-- The Mellin integral associated to $H_n$:
$$L_n(s) = \int_0^\infty \frac{x^{s - 1}}{H_n(x)}\,dx.$$ -/
noncomputable def cyclicMellinIntegral (n : ℕ) (s : ℂ) : ℂ :=
  mellin (fun x : ℝ ↦ (cyclicPoly n x)⁻¹) s

/-- Definitional unfolding of `cyclicMellinIntegral`. -/
theorem cyclicMellinIntegral_def (n : ℕ) (s : ℂ) :
    cyclicMellinIntegral n s =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) / cyclicPoly n x := by
  simp only [cyclicMellinIntegral, mellin, smul_eq_mul, div_eq_mul_inv]

/-- The meromorphic closed-form expression for $L_n(s)$ on $\mathbb{C}$:
$$s \longmapsto \frac{\pi}{\sin(\pi s)} \frac{\eta_n(1 - s)}{n!}.$$ -/
noncomputable def cyclicMellinMeromorphic (n : ℕ) (s : ℂ) : ℂ :=
  ((Real.pi : ℂ) / Complex.sin (s * Real.pi)) * hasseLocalEta n (1 - s) * ((n ! : ℂ))⁻¹

/-- Definitional unfolding of `cyclicMellinMeromorphic`. -/
theorem cyclicMellinMeromorphic_def (n : ℕ) (s : ℂ) :
    cyclicMellinMeromorphic n s =
      ((Real.pi : ℂ) / Complex.sin (s * Real.pi)) * hasseLocalEta n (1 - s) * ((n ! : ℂ))⁻¹ :=
  rfl

private lemma isOpen_strip (a b : ℝ) : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma isPreconnected_strip (a b : ℝ) :
    IsPreconnected {z : ℂ | a < z.re ∧ z.re < b} := by
  have hconv : Convex ℝ {z : ℂ | a < z.re ∧ z.re < b} := by
    intro z₁ hz₁ z₂ hz₂ u v hu hv huv
    simp only [Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hz₁ hz₂ ⊢
    constructor
    · have h1 : u * a + v * a = a := by linear_combination a * huv
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_add] at huv; rw [huv]; simpa using hz₂.1
      · rcases eq_or_lt_of_le hv with rfl | hv'
        · simp only [add_zero] at huv; rw [huv]; simpa using hz₁.1
        · nlinarith
    · have h1 : u * b + v * b = b := by linear_combination b * huv
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_add] at huv; rw [huv]; simpa using hz₂.2
      · rcases eq_or_lt_of_le hv with rfl | hv'
        · simp only [add_zero] at huv; rw [huv]; simpa using hz₁.2
        · nlinarith
  exact hconv.isPreconnected

/-- Differentiability of `harmonicMellinIntegral n` on the open vertical strip
$0 < \mathrm{Re}(s) < 2n$. -/
theorem differentiableOn_harmonicMellinIntegral (n : ℕ) :
    DifferentiableOn ℂ (harmonicMellinIntegral n) {s : ℂ | 0 < s.re ∧ s.re < 2 * n} := by
  intro s hs
  refine (mellin_differentiableAt_of_isBigO_rpow (a := (2 * n : ℝ)) (b := 0) ?_ ?_ hs.2 ?_
    hs.1).differentiableWithinAt
  · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    have hcont : Continuous fun t : ℝ ↦ (harmonicPoly n t)⁻¹ := by
      refine Continuous.inv₀ ?_ fun t ↦ ?_
      · simp_rw [harmonicPoly_ofReal, harmonicPolyReal_def]
        exact continuous_ofReal.comp (by fun_prop)
      · rw [harmonicPoly_ofReal]; exact_mod_cast (harmonicPolyReal_pos n t).ne'
    exact hcont.continuousOn
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hH : 0 < harmonicPolyReal n x := harmonicPolyReal_pos n x
    rw [harmonicPoly_ofReal, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul, Real.rpow_neg hx0.le]
    have hrpow : x ^ (2 * (n : ℝ)) = x ^ (2 * n) := by
      have : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hrpow]
    exact inv_anti₀ (pow_pos hx0 (2 * n)) (pow_two_mul_le_harmonicPolyReal n x)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨((n ! : ℝ) ^ 2)⁻¹, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hH : 0 < harmonicPolyReal n x := harmonicPolyReal_pos n x
    have hnf : 0 < (n ! : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2
    rw [harmonicPoly_ofReal, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
      neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact inv_anti₀ hnf (factorial_sq_le_harmonicPolyReal n x)

/-- Differentiability of `cyclicMellinIntegral n` on the open vertical strip
$0 < \mathrm{Re}(s) < n + 1$. -/
theorem differentiableOn_cyclicMellinIntegral (n : ℕ) :
    DifferentiableOn ℂ (cyclicMellinIntegral n) {s : ℂ | 0 < s.re ∧ s.re < n + 1} := by
  intro s hs
  refine (mellin_differentiableAt_of_isBigO_rpow (a := (n + 1 : ℝ)) (b := 0) ?_ ?_ hs.2 ?_
    hs.1).differentiableWithinAt
  · refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    refine ContinuousOn.inv₀ ?_ fun t (ht : 0 < t) ↦ ?_
    · simp_rw [cyclicPoly_ofReal, cyclicPolyReal_def]
      exact (continuous_ofReal.comp (by fun_prop)).continuousOn
    · rw [cyclicPoly_ofReal]; exact_mod_cast (cyclicPolyReal_pos n ht.le).ne'
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hH : 0 < cyclicPolyReal n x := cyclicPolyReal_pos n hx0.le
    rw [cyclicPoly_ofReal, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul, Real.rpow_neg hx0.le]
    have hrpow : x ^ ((n : ℝ) + 1) = x ^ (n + 1) := by
      have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hrpow]
    exact inv_anti₀ (pow_pos hx0 (n + 1)) (pow_succ_le_cyclicPolyReal n hx0.le)
  · rw [Asymptotics.isBigO_iff]
    refine ⟨((n + 1)! : ℝ)⁻¹, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hH : 0 < cyclicPolyReal n x := cyclicPolyReal_pos n hx.le
    have hnf : 0 < ((n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
    rw [cyclicPoly_ofReal, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
      neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact inv_anti₀ hnf (factorial_succ_le_cyclicPolyReal n hx.le)

/-- **Theorem 1 (exact integral identity on the strip $0 < \mathrm{Re}(s) < 2n$)**:
for $n \ge 1$ and $0 < \mathrm{Re}(s) < 2n$,
$$\sin\!\left(\frac{\pi s}{2}\right) L^*_n(s) = \frac{\pi}{(2n)!} \zeta^{H^*}_n(-s).$$
This cleared-denominator identity holds at every point of the strip, including the removable
sine zeros $s = 2m$ ($1 \le m \le n - 1$). -/
theorem sin_mul_harmonicMellinIntegral_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs0 : 0 < s.re) (hs2n : s.re < 2 * n) :
    Complex.sin (s * (Real.pi / 2)) * harmonicMellinIntegral n s =
      (Real.pi : ℂ) * approxHarmonicEta n (-s) * ((2 * n)! : ℂ)⁻¹ := by
  let D : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 2 * n}
  let f : ℂ → ℂ := fun z ↦ Complex.sin (z * (Real.pi / 2)) * harmonicMellinIntegral n z
  let g : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) * approxHarmonicEta n (-z) * ((2 * n)! : ℂ)⁻¹
  have hf_diff : DifferentiableOn ℂ f D :=
    ((Complex.differentiable_sin.comp
      (differentiable_id.mul (differentiable_const _))).differentiableOn).mul
      (differentiableOn_harmonicMellinIntegral n)
  have hg_diff : DifferentiableOn ℂ g D :=
    (((differentiable_const _).mul
      ((differentiable_approxHarmonicEta n).comp differentiable_id.neg)).mul
      (differentiable_const _)).differentiableOn
  have hreal : ∀ σ : ℝ, 0 < σ → σ < 2 → f (σ : ℂ) = g (σ : ℂ) := by
    intro σ hσ0 hσ2
    have hsin_pos : 0 < Real.sin (Real.pi * σ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hL_real : harmonicMellinIntegral n (σ : ℂ) =
        ((∫ x in Ioi (0 : ℝ), x ^ (σ - 1) / harmonicPolyReal n x : ℝ) : ℂ) := by
      rw [harmonicMellinIntegral_def, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [ofReal_div, harmonicPoly_ofReal, ofReal_cpow hx.le, ofReal_sub, ofReal_one]
    have hint_real :
        ∫ x in Ioi (0 : ℝ), x ^ (σ - 1) / harmonicPolyReal n x =
          (Real.pi / Real.sin (Real.pi * σ / 2)) *
            (∑ k ∈ Finset.Icc 1 n,
              (-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ σ) *
            ((2 * n)! : ℝ)⁻¹ := by
      have hrew : ∀ x ∈ Ioi (0 : ℝ),
          x ^ (σ - 1) / harmonicPolyReal n x =
            (2 : ℝ) / ((2 * n)! : ℝ) *
              ∑ k ∈ Finset.Icc 1 n,
                ((-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ 2) *
                  (x ^ (σ - 1) / (x ^ 2 + (k : ℝ) ^ 2)) := by
        intro x _
        rw [div_eq_mul_inv, inv_harmonicPolyReal_eq_sum hn x, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
      have hint_term : ∀ k ∈ Finset.Icc 1 n,
          IntegrableOn (fun x : ℝ ↦
            ((-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ 2) *
              (x ^ (σ - 1) / (x ^ 2 + (k : ℝ) ^ 2))) (Ioi 0) := by
        intro k hk
        have hk0 : (k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        exact (TauCeti.integrableOn_rpow_div_sq_add_sq hσ0 hσ2 hk0).const_mul _
      rw [MeasureTheory.integral_finsetSum _ hint_term]
      have heval :
          ∑ k ∈ Finset.Icc 1 n,
              ∫ x in Ioi (0 : ℝ),
                ((-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ 2) *
                  (x ^ (σ - 1) / (x ^ 2 + (k : ℝ) ^ 2)) =
            (Real.pi / (2 * Real.sin (Real.pi * σ / 2))) *
              ∑ k ∈ Finset.Icc 1 n,
                (-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        rw [integral_const_mul, TauCeti.integral_rpow_div_sq_add_sq hσ0 hσ2 hkpos.ne',
          abs_of_pos hkpos]
        have hpow : (k : ℝ) ^ 2 * (k : ℝ) ^ (σ - 2) = (k : ℝ) ^ σ := by
          rw [← Real.rpow_two (k : ℝ), ← Real.rpow_add hkpos]
          congr 1; ring
        calc ((-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ 2) *
              ((k : ℝ) ^ (σ - 2) * (Real.pi / (2 * Real.sin (Real.pi * σ / 2))))
            = (Real.pi / (2 * Real.sin (Real.pi * σ / 2))) *
                ((-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) *
                  ((k : ℝ) ^ 2 * (k : ℝ) ^ (σ - 2))) := by ring
          _ = _ := by rw [hpow]
      rw [heval]
      field_simp [hsin_pos.ne']
    simp only [f, g]
    rw [hL_real, hint_real]
    have hsin_eq : Complex.sin ((σ : ℂ) * ((Real.pi : ℂ) / 2)) =
        ((Real.sin (Real.pi * σ / 2) : ℝ) : ℂ) := by
      rw [ofReal_sin]; congr 1; push_cast; ring
    have heta_eq : approxHarmonicEta n (-(σ : ℂ)) =
        ((∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [approxHarmonicEta_def, ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [neg_neg, ofReal_mul, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_natCast,
        ofReal_cpow hk0, ofReal_natCast]
    rw [hsin_eq, heta_eq, ← ofReal_mul]
    have hReal_id :
        Real.sin (Real.pi * σ / 2) *
            ((Real.pi / Real.sin (Real.pi * σ / 2)) *
              (∑ k ∈ Finset.Icc 1 n,
                (-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ σ) *
              ((2 * n)! : ℝ)⁻¹) =
          Real.pi *
            (∑ k ∈ Finset.Icc 1 n,
              (-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) * (k : ℝ) ^ σ) *
            ((2 * n)! : ℝ)⁻¹ := by
      field_simp [hsin_pos.ne']
    rw [hReal_id]
    push_cast; rfl
  have h1_mem : (1 : ℂ) ∈ D := by
    simp only [D, Set.mem_ofPred_eq, one_re]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨zero_lt_one, by linarith⟩
  let u : ℕ → ℂ := fun k ↦ ((1 + 1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hu_ne : ∀ k, u k ≠ 1 := by
    intro k hk
    have hre : (1 : ℝ) + 1 / ((k : ℝ) + 2) = 1 := ofReal_injective (by simpa [u] using hk)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hu_lim : Tendsto u atTop (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    exact ((continuous_ofReal.tendsto (1 : ℝ)).comp h1).congr fun _ ↦ rfl
  have hfg : ∀ k, f (u k) = g (u k) := fun k ↦ by
    apply hreal
    · positivity
    · have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
  exact Complex.eqOn_of_tendsto_eq (isOpen_strip 0 (2 * n)) (isPreconnected_strip 0 (2 * n))
    hf_diff hg_diff h1_mem hu_ne hu_lim hfg ⟨hs0, hs2n⟩

/-- **Theorem 1 (integral formula on $0 < \mathrm{Re}(s) < 2n$ away from even integers)**:
for $n \ge 1$ and $0 < \mathrm{Re}(s) < 2n$ with $\sin(\pi s / 2) \neq 0$,
$$L^*_n(s) = \frac{\pi}{\sin(\pi s / 2)} \frac{\zeta^{H^*}_n(-s)}{(2n)!}.$$ -/
theorem harmonicMellinIntegral_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs0 : 0 < s.re) (hs2n : s.re < 2 * n) (hsin : Complex.sin (s * (Real.pi / 2)) ≠ 0) :
    harmonicMellinIntegral n s = harmonicMellinMeromorphic n s := by
  have h := sin_mul_harmonicMellinIntegral_eq hn hs0 hs2n
  rw [harmonicMellinMeromorphic_def]
  have h1 : Complex.sin (s * (Real.pi / 2)) * harmonicMellinIntegral n s =
      Complex.sin (s * (Real.pi / 2)) *
        ((Real.pi : ℂ) / Complex.sin (s * (Real.pi / 2)) *
          approxHarmonicEta n (-s) * ((2 * n)! : ℂ)⁻¹) := by
    rw [h, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hsin]
  exact mul_left_cancel₀ hsin h1

/-- **Theorem 1 (special case $n = 1, s = 1$)**:
$$\int_0^\infty \frac{1}{x^2 + 1}\,dx = \frac{\pi}{2}.$$ -/
theorem harmonicMellinIntegral_one_one :
    harmonicMellinIntegral 1 1 = (Real.pi : ℂ) / 2 := by
  have hsin : Complex.sin ((1 : ℂ) * (Real.pi / 2)) ≠ 0 := by
    rw [one_mul, Complex.sin_pi_div_two]
    exact one_ne_zero
  rw [harmonicMellinIntegral_eq le_rfl (by simp) (by norm_num) hsin,
    harmonicMellinMeromorphic_def, one_mul, Complex.sin_pi_div_two, div_one,
    approxHarmonicEta_one, mul_one]
  norm_num [div_eq_mul_inv]

/-- **Theorem 1 (global meromorphicity)**: $s \mapsto \frac{\pi}{\sin(\pi s/2)}
\frac{\zeta^{H^*}_n(-s)}{(2n)!}$ is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_harmonicMellinMeromorphic (n : ℕ) :
    MeromorphicOn (harmonicMellinMeromorphic n) Set.univ := by
  intro s _
  have hnum : MeromorphicAt
      (fun z : ℂ ↦ (Real.pi : ℂ) * approxHarmonicEta n (-z) * ((2 * n)! : ℂ)⁻¹) s :=
    ((((analyticAt_const (𝕜 := ℂ)).mul
      ((analyticAt_approxHarmonicEta n (-s)).comp analyticAt_id.neg)).mul
      analyticAt_const)).meromorphicAt
  have hden : MeromorphicAt (fun z : ℂ ↦ Complex.sin (z * (Real.pi / 2))) s :=
    ((Complex.differentiable_sin.comp
      (differentiable_id.mul (differentiable_const _))).analyticAt s).meromorphicAt
  have hdiv : MeromorphicAt
      (fun z : ℂ ↦ ((Real.pi : ℂ) * approxHarmonicEta n (-z) * ((2 * n)! : ℂ)⁻¹) /
        Complex.sin (z * (Real.pi / 2))) s :=
    hnum.div hden
  refine hdiv.congr (Eventually.of_forall fun z ↦ ?_)
  rw [harmonicMellinMeromorphic_def]
  ring

/-- **Theorem 1 (pole-free points at $s = 2m$ for $1 \le m \le n - 1$)**:
at every even integer $s = 2m$ with $1 \le m \le n - 1$, `harmonicMellinMeromorphic n` has a
removable singularity (agrees near $2m$ with the holomorphic function
`harmonicMellinIntegral n`). -/
theorem harmonicMellinMeromorphic_isRemovableSingularityAt_two_mul {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) :
    Complex.IsRemovableSingularityAt (harmonicMellinMeromorphic n) ((2 * m : ℕ) : ℂ) := by
  have hn : 1 ≤ n := le_trans hm1 (le_of_lt hmn)
  have hre0 : 0 < ((2 * m : ℕ) : ℂ).re := by
    rw [natCast_re]; exact_mod_cast (by omega : 0 < 2 * m)
  have hre2n : ((2 * m : ℕ) : ℂ).re < 2 * n := by
    rw [natCast_re]; exact_mod_cast (by omega : 2 * m < 2 * n)
  refine ⟨harmonicMellinIntegral n, ?_, ?_⟩
  · exact ((differentiableOn_harmonicMellinIntegral n).analyticOnNhd
      (isOpen_strip 0 (2 * n))) _ ⟨hre0, hre2n⟩
  · have hstrip_mem : {z : ℂ | 0 < z.re ∧ z.re < 2 * n} ∈ 𝓝 (((2 * m : ℕ) : ℂ)) :=
      (isOpen_strip 0 (2 * n)).mem_nhds ⟨hre0, hre2n⟩
    have hsin_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin (z * (Real.pi / 2))) ((2 * m : ℕ) : ℂ) :=
      (Complex.differentiable_sin.comp
        (differentiable_id.mul (differentiable_const _))).analyticAt _
    have hsin_not_ev :
        ¬ (fun z : ℂ ↦ Complex.sin (z * (Real.pi / 2))) =ᶠ[𝓝 ((2 * m : ℕ) : ℂ)] 0 := by
      intro h0
      have hall : ∀ z : ℂ, Complex.sin (z * (Real.pi / 2)) = 0 := by
        have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.sin (z * (Real.pi / 2))) Set.univ :=
          fun z _ ↦ (Complex.differentiable_sin.comp
            (differentiable_id.mul (differentiable_const _))).analyticAt z
        exact fun z ↦ han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ _) h0 (Set.mem_univ z)
      have h1 := hall 1
      rw [one_mul, Complex.sin_pi_div_two] at h1
      exact one_ne_zero h1
    have hsin_ne : ∀ᶠ z in 𝓝[≠] (((2 * m : ℕ) : ℂ)), Complex.sin (z * (Real.pi / 2)) ≠ 0 :=
      (hsin_an.eventually_eq_zero_or_eventually_ne_zero).resolve_left hsin_not_ev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hstrip_mem, hsin_ne] with z hz hzne
    exact (harmonicMellinIntegral_eq hn hz.1 hz.2 hzne).symm

/-- **Theorem 1 (possible poles only at even integers)**: at any complex number $s$ with
$\sin(\pi s / 2) \neq 0$, `harmonicMellinMeromorphic n` is complex analytic at $s$. -/
theorem analyticAt_harmonicMellinMeromorphic_of_sin_ne_zero (n : ℕ) {s : ℂ}
    (hsin : Complex.sin (s * (Real.pi / 2)) ≠ 0) :
    AnalyticAt ℂ (harmonicMellinMeromorphic n) s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin (z * (Real.pi / 2))) s :=
    analyticAt_const.div
      ((Complex.differentiable_sin.comp
        (differentiable_id.mul (differentiable_const _))).analyticAt s) hsin
  exact (h1.mul ((analyticAt_approxHarmonicEta n (-s)).comp analyticAt_id.neg)).mul analyticAt_const

/-- **Theorem 2 (exact integral identity on the strip $0 < \mathrm{Re}(s) < n + 1$)**:
for every $n \in \mathbb{N}$ and $0 < \mathrm{Re}(s) < n + 1$,
$$\sin(\pi s) L_n(s) = \frac{\pi}{n!} \eta_n(1 - s).$$ -/
theorem sin_mul_cyclicMellinIntegral_eq (n : ℕ) {s : ℂ}
    (hs0 : 0 < s.re) (hsn : s.re < n + 1) :
    Complex.sin (s * Real.pi) * cyclicMellinIntegral n s =
      (Real.pi : ℂ) * hasseLocalEta n (1 - s) * ((n ! : ℂ))⁻¹ := by
  let D : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < n + 1}
  let f : ℂ → ℂ := fun z ↦ Complex.sin (z * Real.pi) * cyclicMellinIntegral n z
  let g : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) * hasseLocalEta n (1 - z) * ((n ! : ℂ))⁻¹
  have hf_diff : DifferentiableOn ℂ f D :=
    ((Complex.differentiable_sin.comp
      (differentiable_id.mul (differentiable_const _))).differentiableOn).mul
      (differentiableOn_cyclicMellinIntegral n)
  have hg_diff : DifferentiableOn ℂ g D :=
    (((differentiable_const _).mul
      ((differentiable_hasseLocalEta n).comp (differentiable_id.const_sub 1))).mul
      (differentiable_const _)).differentiableOn
  have hreal : ∀ σ : ℝ, 0 < σ → σ < 1 → f (σ : ℂ) = g (σ : ℂ) := by
    intro σ hσ0 hσ1
    have hsin_pos : 0 < Real.sin (Real.pi * σ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hL_real : cyclicMellinIntegral n (σ : ℂ) =
        ((∫ x in Ioi (0 : ℝ), x ^ (σ - 1) / cyclicPolyReal n x : ℝ) : ℂ) := by
      rw [cyclicMellinIntegral_def, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [ofReal_div, cyclicPoly_ofReal, ofReal_cpow hx.le, ofReal_sub, ofReal_one]
    have hint_real :
        ∫ x in Ioi (0 : ℝ), x ^ (σ - 1) / cyclicPolyReal n x =
          (Real.pi / Real.sin (Real.pi * σ)) *
            (∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (σ - 1)) *
            ((n ! : ℝ))⁻¹ := by
      have hrew : ∀ x ∈ Ioi (0 : ℝ),
          x ^ (σ - 1) / cyclicPolyReal n x =
            ((n ! : ℝ))⁻¹ *
              ∑ k ∈ Finset.range (n + 1),
                ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) * (x ^ (σ - 1) / (x + (k + 1 : ℕ))) := by
        intro x (hx : 0 < x)
        rw [div_eq_mul_inv, inv_cyclicPolyReal_eq_sum n hx.le, mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
      have hint_term : ∀ k ∈ Finset.range (n + 1),
          IntegrableOn (fun x : ℝ ↦
            ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) * (x ^ (σ - 1) / (x + (k + 1 : ℕ)))) (Ioi 0) :=
        fun k _ ↦ (TauCeti.integrableOn_rpow_div_add σ ((k + 1 : ℕ) : ℝ) hσ0 hσ1
          (by positivity)).const_mul _
      rw [MeasureTheory.integral_finsetSum _ hint_term]
      have heval :
          ∑ k ∈ Finset.range (n + 1),
              ∫ x in Ioi (0 : ℝ),
                ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ)) * (x ^ (σ - 1) / (x + (k + 1 : ℕ))) =
            (Real.pi / Real.sin (Real.pi * σ)) *
              ∑ k ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (σ - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul,
          TauCeti.integral_rpow_div_add σ ((k + 1 : ℕ) : ℝ) hσ0 hσ1 (by positivity)]
        ring
      rw [heval]
      ring
    simp only [f, g]
    rw [hL_real, hint_real]
    have hsin_eq : Complex.sin ((σ : ℂ) * (Real.pi : ℂ)) = ((Real.sin (Real.pi * σ) : ℝ) : ℂ) := by
      rw [ofReal_sin]; congr 1; push_cast; ring
    have heta_eq : hasseLocalEta n (1 - (σ : ℂ)) =
        ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (σ - 1) : ℝ) : ℂ) := by
      rw [hasseLocalEta_def, ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
      rw [ofReal_mul, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_natCast,
        ofReal_cpow hk0, ofReal_natCast, ofReal_sub, ofReal_one, neg_sub]
    rw [hsin_eq, heta_eq, ← ofReal_mul]
    have hReal_id :
        Real.sin (Real.pi * σ) *
            ((Real.pi / Real.sin (Real.pi * σ)) *
              (∑ k ∈ Finset.range (n + 1),
                (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (σ - 1)) *
              ((n ! : ℝ))⁻¹) =
          Real.pi *
            (∑ k ∈ Finset.range (n + 1),
              (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (σ - 1)) *
            ((n ! : ℝ))⁻¹ := by
      field_simp [hsin_pos.ne']
    rw [hReal_id]
    push_cast; rfl
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ D := by
    simp only [D, Set.mem_ofPred_eq, ofReal_re]
    exact ⟨by norm_num, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let u : ℕ → ℂ := fun k ↦ ((1 / 2 + 1 / ((k : ℝ) + 4) : ℝ) : ℂ)
  have hu_ne : ∀ k, u k ≠ ((1 / 2 : ℝ) : ℂ) := by
    intro k hk
    have hre : (1 / 2 : ℝ) + 1 / ((k : ℝ) + 4) = 1 / 2 := ofReal_injective hk
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 4) := by positivity
    linarith
  have hu_lim : Tendsto u atTop (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) + 1 / ((k : ℝ) + 4)) atTop (𝓝 ((1 / 2 : ℝ) + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    exact ((continuous_ofReal.tendsto (1 / 2 : ℝ)).comp h1).congr fun _ ↦ rfl
  have hfg : ∀ k, f (u k) = g (u k) := fun k ↦ by
    apply hreal
    · positivity
    · have : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
      linarith
  exact Complex.eqOn_of_tendsto_eq (isOpen_strip 0 (n + 1)) (isPreconnected_strip 0 (n + 1))
    hf_diff hg_diff hhalf_mem hu_ne hu_lim hfg ⟨hs0, hsn⟩

/-- **Theorem 2 (integral formula on $0 < \mathrm{Re}(s) < n + 1$ away from integers)**:
for $n \in \mathbb{N}$ and $0 < \mathrm{Re}(s) < n + 1$ with $\sin(\pi s) \neq 0$,
$$L_n(s) = \frac{\pi}{\sin(\pi s)} \frac{\eta_n(1 - s)}{n!}.$$ -/
theorem cyclicMellinIntegral_eq (n : ℕ) {s : ℂ}
    (hs0 : 0 < s.re) (hsn : s.re < n + 1) (hsin : Complex.sin (s * Real.pi) ≠ 0) :
    cyclicMellinIntegral n s = cyclicMellinMeromorphic n s := by
  have h := sin_mul_cyclicMellinIntegral_eq n hs0 hsn
  rw [cyclicMellinMeromorphic_def]
  have h1 : Complex.sin (s * Real.pi) * cyclicMellinIntegral n s =
      Complex.sin (s * Real.pi) *
        ((Real.pi : ℂ) / Complex.sin (s * Real.pi) * hasseLocalEta n (1 - s) * ((n ! : ℂ))⁻¹) := by
    rw [h, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hsin]
  exact mul_left_cancel₀ hsin h1

/-- **Theorem 2 (special case $n = 0$)**: for $0 < \mathrm{Re}(s) < 1$,
$$L_0(s) = \int_0^\infty \frac{x^{s - 1}}{x + 1}\,dx = \frac{\pi}{\sin(\pi s)}.$$ -/
theorem cyclicMellinIntegral_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    cyclicMellinIntegral 0 s = (Real.pi : ℂ) / Complex.sin (s * Real.pi) := by
  have hsin : Complex.sin (s * Real.pi) ≠ 0 := by
    intro h0
    rw [Complex.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hs_eq : s = k := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hk
    rw [hs_eq, intCast_re] at hs0 hs1
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hs0
    have hk1 : k < 1 := by exact_mod_cast hs1
    omega
  rw [cyclicMellinIntegral_eq 0 hs0 (by simpa using hs1) hsin,
    cyclicMellinMeromorphic_def, hasseLocalEta_zero, Nat.factorial_zero]
  simp

/-- **Theorem 2 (global meromorphicity)**: $s \mapsto \frac{\pi}{\sin(\pi s)}
\frac{\eta_n(1 - s)}{n!}$ is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_cyclicMellinMeromorphic (n : ℕ) :
    MeromorphicOn (cyclicMellinMeromorphic n) Set.univ := by
  intro s _
  have hnum : MeromorphicAt
      (fun z : ℂ ↦ (Real.pi : ℂ) * hasseLocalEta n (1 - z) * ((n ! : ℂ))⁻¹) s :=
    ((((analyticAt_const (𝕜 := ℂ)).mul
      ((analyticAt_hasseLocalEta n (1 - s)).comp (analyticAt_const.sub analyticAt_id))).mul
      analyticAt_const)).meromorphicAt
  have hden : MeromorphicAt (fun z : ℂ ↦ Complex.sin (z * Real.pi)) s :=
    ((Complex.differentiable_sin.comp
      (differentiable_id.mul (differentiable_const _))).analyticAt s).meromorphicAt
  have hdiv : MeromorphicAt
      (fun z : ℂ ↦ ((Real.pi : ℂ) * hasseLocalEta n (1 - z) * ((n ! : ℂ))⁻¹) /
        Complex.sin (z * Real.pi)) s :=
    hnum.div hden
  refine hdiv.congr (Eventually.of_forall fun z ↦ ?_)
  rw [cyclicMellinMeromorphic_def]
  ring

/-- **Theorem 2 (repaired pole-free points at $s = m$ for $1 \le m \le n$)**:
at every positive integer $s = m$ with $1 \le m \le n$, `cyclicMellinMeromorphic n` has a
removable singularity (agrees near $m$ with the holomorphic function
`cyclicMellinIntegral n`). -/
theorem cyclicMellinMeromorphic_isRemovableSingularityAt_nat {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Complex.IsRemovableSingularityAt (cyclicMellinMeromorphic n) (m : ℂ) := by
  have hre0 : 0 < (m : ℂ).re := by rw [natCast_re]; exact_mod_cast hm1
  have hren : (m : ℂ).re < n + 1 := by rw [natCast_re]; exact_mod_cast Nat.lt_succ_of_le hmn
  refine ⟨cyclicMellinIntegral n, ?_, ?_⟩
  · exact ((differentiableOn_cyclicMellinIntegral n).analyticOnNhd
      (isOpen_strip 0 (n + 1))) _ ⟨hre0, hren⟩
  · have hstrip_mem : {z : ℂ | 0 < z.re ∧ z.re < n + 1} ∈ 𝓝 (m : ℂ) :=
      (isOpen_strip 0 (n + 1)).mem_nhds ⟨hre0, hren⟩
    have hsin_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin (z * Real.pi)) (m : ℂ) :=
      (Complex.differentiable_sin.comp
        (differentiable_id.mul (differentiable_const _))).analyticAt _
    have hsin_not_ev : ¬ (fun z : ℂ ↦ Complex.sin (z * Real.pi)) =ᶠ[𝓝 (m : ℂ)] 0 := by
      intro h0
      have hall : ∀ z : ℂ, Complex.sin (z * Real.pi) = 0 := by
        have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.sin (z * Real.pi)) Set.univ :=
          fun z _ ↦ (Complex.differentiable_sin.comp
            (differentiable_id.mul (differentiable_const _))).analyticAt z
        exact fun z ↦ han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ _) h0 (Set.mem_univ z)
      have hhalf := hall (1 / 2)
      rw [show (1 / 2 : ℂ) * Real.pi = Real.pi / 2 by ring, Complex.sin_pi_div_two] at hhalf
      exact one_ne_zero hhalf
    have hsin_ne : ∀ᶠ z in 𝓝[≠] (m : ℂ), Complex.sin (z * Real.pi) ≠ 0 :=
      (hsin_an.eventually_eq_zero_or_eventually_ne_zero).resolve_left hsin_not_ev
    filter_upwards [mem_nhdsWithin_of_mem_nhds hstrip_mem, hsin_ne] with z hz hzne
    exact (cyclicMellinIntegral_eq n hz.1 hz.2 hzne).symm

/-- **Theorem 2 (pole counterexample at $s = 0$)**: for every $n \in \mathbb{N}$,
`cyclicMellinMeromorphic n` has a genuine simple pole (not a removable singularity) at $s = 0$,
refuting the $m = 0$ case of line 122 (`0 ≤ m ≤ n - 1`). -/
theorem cyclicMellinMeromorphic_isPoleAt_zero (n : ℕ) :
    Complex.IsPoleAt (cyclicMellinMeromorphic n) 0 := by
  have hiso : Complex.HasIsolatedSingularityAt (cyclicMellinMeromorphic n) 0 :=
    Complex.hasIsolatedSingularityAt_of_meromorphicAt
      ((meromorphicOn_cyclicMellinMeromorphic n) 0 (Set.mem_univ _))
  rw [Complex.isPoleAt_iff_tendsto_norm_atTop hiso]
  have hderiv_sin : HasDerivAt (fun z : ℂ ↦ Complex.sin (z * Real.pi)) Real.pi 0 := by
    have h := (Complex.hasDerivAt_sin (0 * (Real.pi : ℂ))).comp 0
      ((hasDerivAt_id (0 : ℂ)).mul_const (Real.pi : ℂ))
    simpa [Function.comp_def, Complex.cos_zero] using h
  have hslope : Tendsto (fun z : ℂ ↦ Complex.sin (z * Real.pi) / z) (𝓝[≠] 0) (𝓝 (Real.pi : ℂ)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hderiv_sin
    refine h.congr fun z ↦ ?_
    simp [slope_def_field]
  have hlim_mul :
      Tendsto (fun z : ℂ ↦ z * cyclicMellinMeromorphic n z) (𝓝[≠] 0)
        (𝓝 (hasseLocalEta n 1 * ((n ! : ℂ))⁻¹)) := by
    have h1 : Tendsto (fun z : ℂ ↦ (Real.pi : ℂ) / (Complex.sin (z * Real.pi) / z))
        (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) / (Real.pi : ℂ))) :=
      tendsto_const_nhds.div hslope (ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [div_self (ofReal_ne_zero.mpr Real.pi_ne_zero)] at h1
    have h2 : Tendsto (fun z : ℂ ↦ hasseLocalEta n (1 - z) * ((n ! : ℂ))⁻¹)
        (𝓝[≠] 0) (𝓝 (hasseLocalEta n (1 - 0) * ((n ! : ℂ))⁻¹)) := by
      have hc : Continuous fun z : ℂ ↦ hasseLocalEta n (1 - z) * ((n ! : ℂ))⁻¹ :=
        ((differentiable_hasseLocalEta n).continuous.comp (continuous_const.sub continuous_id)).mul
          continuous_const
      exact (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_zero] at h2
    have hprod := h1.mul h2
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [cyclicMellinMeromorphic_def]
    field_simp [hz]
  have hL_ne : hasseLocalEta n 1 * ((n ! : ℂ))⁻¹ ≠ 0 :=
    mul_ne_zero (hasseLocalEta_one_arg_ne_zero n)
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  have hnorm_mul : Tendsto (fun z : ℂ ↦ ‖z * cyclicMellinMeromorphic n z‖) (𝓝[≠] 0)
      (𝓝 ‖hasseLocalEta n 1 * ((n ! : ℂ))⁻¹‖) := hlim_mul.norm
  have hinv_norm : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (𝓝[≠] 0) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using norm_pos_iff.mpr hz
  have hprod_top : Tendsto (fun z : ℂ ↦ ‖z * cyclicMellinMeromorphic n z‖ * ‖z‖⁻¹)
      (𝓝[≠] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hL_ne) hnorm_mul hinv_norm
  refine hprod_top.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [norm_mul, mul_comm ‖z‖, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), mul_one]

/-- **Theorem 2 (possible poles only at integers)**: at any complex number $s$ with
$\sin(\pi s) \neq 0$, `cyclicMellinMeromorphic n` is complex analytic at $s$. -/
theorem analyticAt_cyclicMellinMeromorphic_of_sin_ne_zero (n : ℕ) {s : ℂ}
    (hsin : Complex.sin (s * Real.pi) ≠ 0) :
    AnalyticAt ℂ (cyclicMellinMeromorphic n) s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) / Complex.sin (z * Real.pi)) s :=
    analyticAt_const.div
      ((Complex.differentiable_sin.comp
        (differentiable_id.mul (differentiable_const _))).analyticAt s) hsin
  exact (h1.mul ((analyticAt_hasseLocalEta n (1 - s)).comp
    (analyticAt_const.sub analyticAt_id))).mul analyticAt_const

/-! ### Section 1.3: Riemann's functional equation ratio -/

/-- **Section 1.3 (Riemann's functional equation in ratio form, line 141)**:
$$\frac{\zeta(s)}{\zeta(1 - s)}
  = (2\pi)^{s - 1} \cdot 2 \sin\!\left(\frac{\pi s}{2}\right) \Gamma(1 - s)$$
whenever $1 - s \notin \{0, -1, -2, \ldots\}$, $s \neq 0$, and $\zeta(1 - s) \neq 0$
(where $\Pi(-s) = \Gamma(1 - s)$ in Gauss's $\Pi$-notation). -/
theorem riemannZeta_div_one_sub_eq {s : ℂ} (hs : ∀ n : ℕ, 1 - s ≠ -(n : ℂ)) (hs0 : s ≠ 0)
    (hzeta : riemannZeta (1 - s) ≠ 0) :
    riemannZeta s / riemannZeta (1 - s) =
      (2 * (Real.pi : ℂ)) ^ (s - 1) * 2 * Complex.sin (Real.pi * s / 2) *
        Complex.Gamma (1 - s) := by
  have h1s_ne1 : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
  have hfe := riemannZeta_one_sub (s := 1 - s) hs h1s_ne1
  rw [sub_sub_cancel] at hfe
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = Complex.sin (Real.pi * s / 2) := by
    rw [show Real.pi * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  have hexp : -(1 - s) = s - 1 := by ring
  rw [hcos, hexp] at hfe
  rw [hfe, mul_div_cancel_right₀ _ hzeta]
  ring

end Papers.arxiv_1302_5033
