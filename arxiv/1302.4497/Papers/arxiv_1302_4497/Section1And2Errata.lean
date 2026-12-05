module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Jimenez, Nelson Vanegas,
   "Calculation of the determinant in the Wheeler-De Witt equation", arXiv:1302.4497,
   https://arxiv.org/abs/1302.4497. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1302_4497.Auxiliary
public import Papers.arxiv_1302_4497.Determinant
public import Papers.arxiv_1302_4497.OneDimZeta
public import Papers.arxiv_1302_4497.Spectrum
public import Papers.arxiv_1302_4497.Zeta4Cos
public import Papers.arxiv_1302_4497.Zeta4Dual
public import Papers.arxiv_1302_4497.ZetaPieces

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 1–2 Explicit Identities, Asymptotics, and Source Discrepancy Counterexamples

Completes the equation-by-equation coverage of Sections 1–3 of Jimenez and Vanegas,
*Calculation of the determinant in the Wheeler-De Witt equation* (`arXiv:1302.4497`),
together with compiling counterexamples and sharp repairs for the Section 1–2 mathematical
discrepancies documented in `README.md#formalization-notes`, under standard Lean axioms.
-/

public section

open Complex Filter Matrix MeasureTheory Topology
open scoped MatrixGroups UpperHalfPlane

namespace Papers.arxiv_1302_4497

/-! ### Explicit Section 1–3 algebraic and asymptotic identities -/

/-- Eq. (2) (`main.tex` L51): quadratic form of `torusMetricMatrix τ` equals
`|dx + τ dy|² / τ₂`. -/
theorem torusMetricMatrix_quadForm (τ : ℍ) (dx dy : ℝ) :
    ![dx, dy] ⬝ᵥ (torusMetricMatrix τ *ᵥ ![dx, dy]) =
      ‖(dx : ℂ) + (dy : ℂ) * (τ : ℂ)‖ ^ 2 / τ.im := by
  rw [torusMetricMatrix_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have him : τ.im ≠ 0 := τ.im_ne_zero
  field_simp
  ring

/-- Repaired Eq. (6) (`main.tex` L74): heat-kernel mode factorization with `exp (-V₀ t)`. -/
theorem exp_neg_torusEigenvalue_mul (τ : ℍ) (V₀ t : ℝ) (m n : ℤ) :
    Real.exp (-torusEigenvalue τ V₀ m n * t) =
      Real.exp (-V₀ * t) *
        Real.exp (-(4 * Real.pi ^ 2 / τ.im) * ‖(n : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 * t) := by
  rw [torusEigenvalue_def, ← Real.exp_add]
  congr 1
  ring

/-- Eq. (7) (`main.tex` L78): conjugate-factorization of `|n - m τ|²`. -/
theorem normSq_sub_mul_eq_conj_mul (τ : ℍ) (m n : ℤ) :
    ((‖(n : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ((n : ℂ) - (m : ℂ) * ((τ.re : ℂ) - Complex.I * (τ.im : ℂ))) *
        ((n : ℂ) - (m : ℂ) * ((τ.re : ℂ) + Complex.I * (τ.im : ℂ))) := by
  rw [← quadFormA_eq_normSq, quadFormA_def]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (m : ℂ) ^ 2 * (τ.im : ℂ) ^ 2 * hI

/-- Eq. (10) (`\label{eq:mizeta}`, `main.tex` L101): `torusEigenvalue` written via the
unit-determinant matrix `omegaMatrix τ`. -/
theorem torusEigenvalue_eq_dotProduct_omegaMatrix (τ : ℍ) (V₀ : ℝ) (m n : ℤ) :
    torusEigenvalue τ V₀ m n =
      4 * Real.pi ^ 2 * (![(n : ℝ), (m : ℝ)] ⬝ᵥ (omegaMatrix τ *ᵥ ![(n : ℝ), (m : ℝ)])) +
        V₀ := by
  rw [torusEigenvalue_eq_quadFormA, quadFormA_eq_dotProduct_omegaPrime, omegaMatrix_def]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Repaired Eq. (12a) (`main.tex` L116): for any `f : ℂ → ℂ` differentiable at `0`,
`lim_{s → 0, s ≠ 0} Γ(s) (f(s) - f(0)) = f'(0)`. -/
theorem tendsto_gamma_mul_sub_zero {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) :
    Tendsto (fun s : ℂ ↦ Complex.Gamma s * (f s - f 0)) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by
  have h1_ne : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG_cont : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (s + 1)) 0 := by
    have hca : ContinuousAt Complex.Gamma ((0 : ℂ) + 1) := by
      simpa using (Complex.analyticAt_Gamma h1_ne).continuousAt
    have hadd : ContinuousAt (fun s : ℂ ↦ s + 1) 0 := by fun_prop
    exact ContinuousAt.comp hca hadd
  have hG_tend : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 1)) (𝓝[≠] 0) (𝓝 1) := by
    have h0 := hG_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa [zero_add, Complex.Gamma_one] using h0
  have hslope : Tendsto (fun s : ℂ ↦ s⁻¹ * (f s - f 0)) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by
    simpa [smul_eq_mul] using hf.hasDerivAt.tendsto_slope_zero
  have hmul : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 1) * (s⁻¹ * (f s - f 0)))
      (𝓝[≠] 0) (𝓝 (1 * deriv f 0)) := hG_tend.mul hslope
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  rw [Complex.Gamma_add_one s hs]
  field_simp [hs]

/-- Eq. (22) 1D (`main.tex` L199): `∑'_{n ≠ 0} f(|n|) = 2 ∑'_{n = 0}^∞ f(n + 1)`. -/
theorem tsum_punctured_int_natAbs {f : ℕ → ℝ} (hf : Summable fun n : ℕ ↦ f (n + 1))
    (hf0 : ∀ n : ℕ, 0 ≤ f (n + 1)) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else f k.natAbs) = 2 * ∑' n : ℕ, f (n + 1) := by
  let g : ℤ → ℝ := fun k ↦ if k = 0 then 0 else f k.natAbs
  have hg_pos : Summable fun n : ℕ ↦ g (n : ℤ) := by
    rw [← summable_nat_add_iff 1]
    refine hf.congr fun n ↦ ?_
    dsimp [g]
    have hne : (n : ℤ) + 1 ≠ 0 := by omega
    have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, habs]
  have hg_sum : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hg_pos, hg_pos.congr fun n ↦ by dsimp [g]; by_cases hn : n = 0 <;> simp [hn]⟩
  have hg_nonneg : ∀ k : ℤ, 0 ≤ g k := fun k ↦ by
    dsimp [g]
    split_ifs with hk
    · exact le_rfl
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hk)
      rw [hm]; exact hf0 m
  have hg_even : ∀ k : ℤ, g (-k) = g k := fun k ↦ by
    dsimp [g]; by_cases hk : k = 0 <;> simp [hk]
  have h_eq : (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else f k.natAbs) =
      fun k : ℤ ↦ if k = 0 then (0 : ℝ) else g k := by
    ext k; by_cases hk : k = 0 <;> simp [g, hk]
  rw [h_eq, tsum_ite_zero_even_real hg_sum hg_nonneg hg_even]
  congr 1

/-- Eq. (22) 2D (`main.tex` L199):
`∑'_{m ≠ 0, n ≠ 0} f(|m|, |n|) = 4 ∑'_{m, n = 0}^∞ f(m + 1, n + 1)`. -/
theorem tsum_punctured_int_prod_natAbs {f : ℕ → ℕ → ℝ}
    (hf : Summable fun p : ℕ × ℕ ↦ f (p.1 + 1) (p.2 + 1))
    (hf0 : ∀ m n : ℕ, 0 ≤ f (m + 1) (n + 1)) :
    (∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then f p.1.natAbs p.2.natAbs else 0) =
      4 * ∑' p : ℕ × ℕ, f (p.1 + 1) (p.2 + 1) := by
  let g : ℤ × ℤ → ℝ := fun p ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then f p.1.natAbs p.2.natAbs else 0
  let e : (Bool × Bool) × (ℕ × ℕ) → ℤ × ℤ := fun ⟨⟨b1, b2⟩, ⟨i, j⟩⟩ ↦
    (if b1 then (i + 1 : ℕ) else -((i + 1 : ℕ) : ℤ),
     if b2 then (j + 1 : ℕ) else -((j + 1 : ℕ) : ℤ))
  have he_inj : Function.Injective e := by
    rintro ⟨⟨a1, a2⟩, ⟨i1, j1⟩⟩ ⟨⟨b1, b2⟩, ⟨i2, j2⟩⟩ h'
    simp only [e, Prod.mk.injEq] at h'
    rcases h' with ⟨hx, hy⟩
    have h1 : a1 = b1 ∧ i1 = i2 := by cases a1 <;> cases b1 <;> simp at hx ⊢ <;> omega
    have h2 : a2 = b2 ∧ j1 = j2 := by cases a2 <;> cases b2 <;> simp at hy ⊢ <;> omega
    rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
  have houtside : ∀ p : ℤ × ℤ, p ∉ Set.range e → g p = 0 := by
    intro p hp
    have hnz : ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0) := fun ⟨hm, hk⟩ ↦ hp
      ⟨((decide (0 < p.1), decide (0 < p.2)),
        ((if 0 < p.1 then (p.1 - 1).toNat else (-p.1 - 1).toNat),
         (if 0 < p.2 then (p.2 - 1).toNat else (-p.2 - 1).toNat))), by
        dsimp only [e]; ext
        · by_cases hm0 : 0 < p.1 <;> simp [hm0]; omega
        · by_cases hk0 : 0 < p.2 <;> simp [hk0]; omega⟩
    simp [g, hnz]
  have hge_eq : ∀ (b : Bool × Bool) (p : ℕ × ℕ), g (e (b, p)) = f (p.1 + 1) (p.2 + 1) := by
    rintro ⟨b1, b2⟩ ⟨i, j⟩
    have h1 : (if b1 then ((i + 1 : ℕ) : ℤ) else -((i + 1 : ℕ) : ℤ)) ≠ 0 := by
      cases b1 <;> omega
    have h2 : (if b2 then ((j + 1 : ℕ) : ℤ) else -((j + 1 : ℕ) : ℤ)) ≠ 0 := by
      cases b2 <;> omega
    dsimp only [g, e]
    rw [ite_eq_left_iff.mpr fun h' ↦ (h' ⟨h1, h2⟩).elim]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      exact congr_arg₂ f (by omega) (by omega)
  have hsupp : Function.support g ⊆ Set.range e := fun p hp ↦ by
    by_contra hp'; exact hp (houtside p hp')
  have hsum_ge : Summable fun x : (Bool × Bool) × (ℕ × ℕ) ↦ g (e x) := by
    rw [summable_prod_of_nonneg fun ⟨b, p⟩ ↦ by rw [hge_eq]; exact hf0 p.1 p.2]
    exact ⟨fun b ↦ hf.congr fun p ↦ (hge_eq b p).symm, Summable.of_finite⟩
  change ∑' p : ℤ × ℤ, g p = _
  rw [← he_inj.tsum_eq hsupp, hsum_ge.tsum_prod]
  simp_rw [hge_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  norm_num

/-- Eq. (25) (`\label{eq:id-asintoticas}`, `main.tex` L225): small-argument asymptotic
`lim_{z → 0⁺} z^ν K_ν(z) = Γ(ν) 2^(ν - 1)` for `0 < ν`. -/
theorem tendsto_rpow_mul_besselK_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun z : ℝ ↦ z ^ ν * Real.besselK ν z) (𝓝[>] 0)
      (𝓝 (Real.Gamma ν * (2 : ℝ) ^ (ν - 1))) := by
  rw [mul_comm (Real.Gamma ν)]
  exact Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν

/-- Integer-order factorial form of Eq. (25) (`\label{eq:id-asintoticas}`, `main.tex` L225):
`lim_{z → 0⁺} z^n K_n(z) = (n - 1)! 2^(n - 1)` for positive integer `n`. -/
theorem tendsto_pow_mul_besselK_nat_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (fun z : ℝ ↦ z ^ n * Real.besselK (n : ℝ) z) (𝓝[>] 0)
      (𝓝 ((Nat.factorial (n - 1) : ℝ) * (2 : ℝ) ^ (n - 1))) := by
  rcases n with _ | k
  · exact (lt_irrefl 0 hn).elim
  have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have h0 := tendsto_rpow_mul_besselK_zero hn_pos
  have hG : Real.Gamma ((k + 1 : ℕ) : ℝ) = (Nat.factorial k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k
  have hpow : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 1) = (2 : ℝ) ^ k := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
  rw [hG, hpow] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (_hz : 0 < z)
  rw [Real.rpow_natCast]

private lemma rpow_quarter_eq_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  norm_num

/-- Eq. (26) (`main.tex` L232): replacing `K_{1/2}(z)` by its `z → 0⁺` leading asymptotic
`√(π / (2 z))` in the `m = 1` summand of Eq. (23) evaluates algebraically to `(2 ‖τ‖ + 6) / n`. -/
theorem smallArg_summand_eq_two_norm_add_six_div (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) {n : ℕ}
    (hn : 0 < n) :
    2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
      (Real.sqrt ‖(τ : ℂ)‖ * V₀ ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ) *
          Real.sqrt (Real.pi / (2 * ((n : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖))) +
        V₀ ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ) *
          Real.sqrt (Real.pi / (2 * ((n : ℝ) * Real.sqrt (V₀ * τ.im)))) +
        2 * (V₀ + 4 * Real.pi ^ 2 * τ.im) ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ) *
          Real.sqrt (Real.pi / (2 * ((n : ℝ) *
            Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * τ.im ^ 2))))) =
      (2 * ‖(τ : ℂ)‖ + 6) / (n : ℝ) := by
  have him : 0 < τ.im := τ.im_pos
  have hnorm : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr (UpperHalfPlane.ne_zero τ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let W : ℝ := V₀ + 4 * Real.pi ^ 2 * τ.im
  have hW : 0 < W := by dsimp [W]; positivity
  have hpi2 : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
  have h1 : 2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
      (Real.sqrt ‖(τ : ℂ)‖ * V₀ ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ) *
        Real.sqrt (Real.pi / (2 * ((n : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)))) =
      2 * ‖(τ : ℂ)‖ / (n : ℝ) := by
    have harg : Real.pi / (2 * ((n : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)) =
        (Real.pi / 2) * (‖(τ : ℂ)‖ / ((n : ℝ) * (Real.sqrt V₀ * Real.sqrt τ.im))) := by
      rw [Real.sqrt_mul hV.le]; field_simp [hnorm.ne', hn_pos.ne']
    rw [rpow_quarter_eq_sqrt_sqrt him.le, rpow_quarter_eq_sqrt_sqrt hV.le, harg,
      Real.sqrt_mul (by positivity), Real.sqrt_div hnorm.le, Real.sqrt_mul hn_pos.le,
      Real.sqrt_mul (Real.sqrt_nonneg _)]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hV)).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr him)).ne']
    rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hnorm.le]
    linear_combination ‖(τ : ℂ)‖ * (n : ℝ) * hpi2
  have h2 : 2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
      (V₀ ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ) *
        Real.sqrt (Real.pi / (2 * ((n : ℝ) * Real.sqrt (V₀ * τ.im))))) =
      2 / (n : ℝ) := by
    have harg : Real.pi / (2 * ((n : ℝ) * Real.sqrt (V₀ * τ.im))) =
        (Real.pi / 2) * (1 / ((n : ℝ) * (Real.sqrt V₀ * Real.sqrt τ.im))) := by
      rw [Real.sqrt_mul hV.le]; ring
    rw [rpow_quarter_eq_sqrt_sqrt him.le, rpow_quarter_eq_sqrt_sqrt hV.le, harg,
      Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul hn_pos.le, Real.sqrt_mul (Real.sqrt_nonneg _)]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hV)).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr him)).ne']
    rw [Real.sq_sqrt hn_pos.le]
    linear_combination (n : ℝ) * hpi2
  have h3 : 2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
      (2 * W ^ (1 / 4 : ℝ) / Real.sqrt (n : ℝ) *
        Real.sqrt (Real.pi /
          (2 * ((n : ℝ) * Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * τ.im ^ 2))))) =
      4 / (n : ℝ) := by
    have hW_eq : V₀ * τ.im + 4 * Real.pi ^ 2 * τ.im ^ 2 = W * τ.im := by dsimp [W]; ring
    have harg : Real.pi / (2 * ((n : ℝ) * Real.sqrt (W * τ.im))) =
        (Real.pi / 2) * (1 / ((n : ℝ) * (Real.sqrt W * Real.sqrt τ.im))) := by
      rw [Real.sqrt_mul hW.le]; ring
    rw [hW_eq, rpow_quarter_eq_sqrt_sqrt him.le, rpow_quarter_eq_sqrt_sqrt hW.le, harg,
      Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul hn_pos.le, Real.sqrt_mul (Real.sqrt_nonneg _)]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hW)).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr him)).ne']
    rw [Real.sq_sqrt hn_pos.le]
    linear_combination 4 * (n : ℝ) * hpi2
  dsimp only [W] at h3
  linarith [show (2 * ‖(τ : ℂ)‖ + 6) / (n : ℝ) =
    2 * ‖(τ : ℂ)‖ / (n : ℝ) + 2 / (n : ℝ) + 4 / (n : ℝ) by ring]

/-- Repaired finite-truncation product formula for Eq. (27) (`main.tex` L237):
`V₀ * exp (-∑_{n ∈ S} (2 ‖τ‖ + 6) / n) = V₀ * ∏_{n ∈ S} exp ((-2 ‖τ‖ - 6) / n)`. -/
theorem smallArg_truncation_exp_eq_prod (τ : ℍ) (V₀ : ℝ) (S : Finset ℕ) :
    V₀ * Real.exp (-∑ n ∈ S, (2 * ‖(τ : ℂ)‖ + 6) / (n : ℝ)) =
      V₀ * ∏ n ∈ S, Real.exp ((-2 * ‖(τ : ℂ)‖ - 6) / (n : ℝ)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  congr 1
  ring

/-! ### Literal source formulas and errata counterexamples -/

/-- Erratum 1 (`main.tex` L74, Eq. (6)): counterexample refuting the printed `+V₀ t` sign
`exp (-l_{mn} t) = exp (+V₀ t) exp (-(4 π² / τ₂) |n - m τ|² t)` on `0 < V₀`, `0 < t`. -/
theorem erratum_eq6_exp_sign_counterexample :
    ∃ (τ : ℍ) (V₀ t : ℝ) (m n : ℤ), 0 < V₀ ∧ 0 < t ∧
      Real.exp (-torusEigenvalue τ V₀ m n * t) ≠
        Real.exp (V₀ * t) *
          Real.exp (-(4 * Real.pi ^ 2 / τ.im) * ‖(n : ℂ) - (m : ℂ) * (τ : ℂ)‖ ^ 2 * t) := by
  refine ⟨UpperHalfPlane.I, 1, 1, 0, 0, zero_lt_one, zero_lt_one, fun h ↦ ?_⟩
  simp only [torusEigenvalue_def, Int.cast_zero, zero_mul, sub_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, mul_one,
    Real.exp_zero] at h
  have hinj := Real.exp_injective h
  norm_num at hinj

/-- Erratum 2 (`main.tex` L108, Eq. (11)): counterexample refuting the printed square
`(n² - m τ₁)² + m² τ₂²` in place of `(n - m τ₁)² + m² τ₂²`. -/
theorem erratum_eq11_quadFormA_sq_counterexample :
    ∃ (τ : ℍ) (m n : ℤ),
      quadFormA τ m n ≠ ((n : ℝ) ^ 2 - (m : ℝ) * τ.re) ^ 2 + (m : ℝ) ^ 2 * τ.im ^ 2 := by
  refine ⟨UpperHalfPlane.I, 0, 2, ?_⟩
  rw [quadFormA_def]
  norm_num

/-- Erratum 3 (`main.tex` L116, Eq. (12a)): for `(τ, V₀) = (i, 1)` (`0 < V₀`),
`Γ(s) ζ(s) + 1/s` has no finite limit as `s → 0` (`s ≠ 0`), refuting
`lim_{s → 0} (Γ(s) ζ(s) + 1/s) = ζ'(0)` on `spectralZetaCont`. -/
theorem erratum_eq12_psi_limit_counterexample :
    ¬ ∃ L : ℂ, Tendsto
      (fun s : ℂ ↦ Complex.Gamma s * spectralZetaCont UpperHalfPlane.I 1 s + s⁻¹)
      (𝓝[≠] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hid : Tendsto (fun s : ℂ ↦ s) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hmul0 : Tendsto
      (fun s : ℂ ↦ s * (Complex.Gamma s * spectralZetaCont UpperHalfPlane.I 1 s + s⁻¹))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_mul] using hid.mul hL
  have h1_ne : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG1 : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 1)) (𝓝[≠] 0) (𝓝 1) := by
    have hca : ContinuousAt Complex.Gamma 1 := (Complex.analyticAt_Gamma h1_ne).continuousAt
    have hadd : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun s : ℂ ↦ s + 1) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    simpa [Function.comp_def, Complex.Gamma_one] using hca.tendsto.comp hadd
  have hZ0 : Tendsto (spectralZetaCont UpperHalfPlane.I 1) (𝓝[≠] 0)
      (𝓝 (-(((1 : ℝ) / (4 * Real.pi) : ℝ) : ℂ))) := by
    have hca := (analyticOnNhd_spectralZetaCont (τ := UpperHalfPlane.I) zero_lt_one 0
      (by norm_num)).continuousAt
    simpa [spectralZetaCont_zero (τ := UpperHalfPlane.I) zero_lt_one] using
      hca.tendsto.mono_left nhdsWithin_le_nhds
  have hres : Tendsto
      (fun s : ℂ ↦ Complex.Gamma (s + 1) * spectralZetaCont UpperHalfPlane.I 1 s + 1)
      (𝓝[≠] 0) (𝓝 (1 * (-(((1 : ℝ) / (4 * Real.pi) : ℝ) : ℂ)) + 1)) :=
    (hG1.mul hZ0).add tendsto_const_nhds
  have hmul_res : Tendsto
      (fun s : ℂ ↦ s * (Complex.Gamma s * spectralZetaCont UpperHalfPlane.I 1 s + s⁻¹))
      (𝓝[≠] 0) (𝓝 (1 * (-(((1 : ℝ) / (4 * Real.pi) : ℝ) : ℂ)) + 1)) := by
    refine hres.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [Complex.Gamma_add_one s hs]
    field_simp [hs]
  have heq := tendsto_nhds_unique hmul0 hmul_res
  have hre := congrArg Complex.re heq
  simp only [Complex.zero_re, one_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.one_re] at hre
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hlt : (1 : ℝ) / (4 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- Erratum 4a (`main.tex` L144, Eq. (15)): counterexample refuting the printed complex square
`4 π τ² / τ₂` in place of `paramAlpha τ = 4 π ‖τ‖² / τ₂`. -/
theorem erratum_eq15_alpha_complex_sq_counterexample :
    ∃ τ : ℍ, 4 * (Real.pi : ℂ) * (τ : ℂ) ^ 2 / (τ.im : ℂ) ≠ (paramAlpha τ : ℂ) := by
  let τ : ℍ := (1 : ℝ) +ᵥ UpperHalfPlane.I
  refine ⟨τ, fun h ↦ ?_⟩
  have him_eq := congrArg Complex.im h
  have hcoe : (τ : ℂ) = 1 + Complex.I := by
    simp [τ, UpperHalfPlane.coe_vadd]
  have htim : τ.im = 1 := by
    simp [τ]
  rw [hcoe, htim, Complex.ofReal_one, div_one, Complex.ofReal_im] at him_eq
  have hsq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
  rw [hsq, show 4 * (Real.pi : ℂ) * (2 * Complex.I) = ((8 * Real.pi : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re, mul_one, zero_mul, add_zero] at him_eq
  linarith [Real.pi_pos]

/-- Literal one-dimensional dual Bessel expression `(Γ(s))⁻¹ * oneDimDualMellin a V₀ s` printed
in Eqs. (17) (`\label{eq:segundo}`) and (19) (`\label{eq:tercero}`), omitting the `m = 0` and
`k = 0` Poisson zero modes. -/
noncomputable def paperOneDimZeta (a V₀ : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ * oneDimDualMellin a V₀ s

/-- Literal `ζ₂` expression printed in Eq. (17) (`\label{eq:segundo}`, `main.tex` L157–158). -/
noncomputable def paperZeta2 (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  paperOneDimZeta (paramAlpha τ) V₀ s

/-- Literal `ζ₃` expression printed in Eq. (19) (`\label{eq:tercero}`, `main.tex` L171–172). -/
noncomputable def paperZeta3 (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  paperOneDimZeta (paramGamma τ) V₀ s

/-- Modified Bessel-`K` series form of `paperOneDimZeta`, matching Eqs. (17) and (19)
verbatim for real `s`. -/
theorem paperOneDimZeta_eq_besselK_tsum {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) (s : ℝ) :
    paperOneDimZeta a V₀ (s : ℂ) =
      (Complex.Gamma (s : ℂ))⁻¹ *
        ((2 / Real.sqrt a * ∑' k : ℤ, if k = 0 then (0 : ℝ) else
          (Real.pi * (k : ℝ) ^ 2 / (a * V₀)) ^ (s / 2 - 1 / 4) *
            Real.besselK (s - 1 / 2)
              (2 * Real.sqrt (Real.pi * (k : ℝ) ^ 2 * V₀ / a)) : ℝ) : ℂ) := by
  rw [paperOneDimZeta, oneDimDualMellin_eq_besselK_tsum ha hV s]

/-- Exact omitted zero-mode discrepancy between `oneDimZeta` and `paperOneDimZeta` on
`1 / 2 < s.re`. -/
theorem oneDimZeta_sub_paperOneDimZeta {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    oneDimZeta a V₀ s - paperOneDimZeta a V₀ s =
      -(V₀ : ℂ) ^ (-s) +
        ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) := by
  rw [oneDimZeta_eq_oneDimZetaCont ha hV hs, oneDimZetaCont_def, paperOneDimZeta]
  ring

private lemma oneDimZeta_ne_paperOneDimZeta_four_pi :
    oneDimZeta (4 * Real.pi) 1 (3 / 2 : ℂ) ≠
      paperOneDimZeta (4 * Real.pi) 1 (3 / 2 : ℂ) := by
  intro heq
  have ha : 0 < 4 * Real.pi := by positivity
  have hs : (1 / 2 : ℝ) < ((3 / 2 : ℂ)).re := by norm_num
  have hdiff := oneDimZeta_sub_paperOneDimZeta ha zero_lt_one hs
  rw [heq, sub_self] at hdiff
  have hG32 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    have h1 := Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)
    have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by ring, Complex.Gamma_one_half_eq, hsqrt] at h1
    exact h1
  have hG1 : Complex.Gamma ((3 / 2 : ℂ) - 1 / 2) = 1 := by
    rw [show (3 / 2 : ℂ) - 1 / 2 = 1 by ring, Complex.Gamma_one]
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at hdiff
  rw [hG32, hG1, mul_one, Real.sqrt_mul zero_le_four,
    show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at hdiff
  have hsq_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsimp : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
      (((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))⁻¹) = ((1 / Real.pi : ℝ) : ℂ) := by
    push_cast
    field_simp [hsq_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    norm_cast
    exact (Real.sq_sqrt Real.pi_pos.le).symm
  rw [hsimp] at hdiff
  have hre := congrArg Complex.re hdiff
  simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.one_re,
    Complex.ofReal_re] at hre
  have hlt : (1 : ℝ) / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.two_le_pi]
  linarith

/-- Erratum 4b (`main.tex` L157–158, Eq. `\label{eq:segundo}`): concrete counterexample on the
convergent half-plane `1 < s.re`, `0 < V₀` refuting `ζ₂(s) = paperZeta2(s)`. -/
theorem erratum_eq17_zetaPiece2_counterexample :
    ∃ (τ : ℍ) (V₀ : ℝ) (s : ℂ), 0 < V₀ ∧ 1 < s.re ∧
      zetaPiece2 τ V₀ s ≠ paperZeta2 τ V₀ s := by
  refine ⟨UpperHalfPlane.I, 1, (3 / 2 : ℂ), zero_lt_one, by norm_num, ?_⟩
  rw [zetaPiece2_eq_oneDimZeta, paperZeta2]
  have hα : paramAlpha UpperHalfPlane.I = 4 * Real.pi := by
    rw [paramAlpha_def]; simp
  rw [hα]
  exact oneDimZeta_ne_paperOneDimZeta_four_pi

/-- Erratum 4c (`main.tex` L171–172, Eq. `\label{eq:tercero}`): concrete counterexample on the
convergent half-plane `1 < s.re`, `0 < V₀` refuting `ζ₃(s) = paperZeta3(s)`. -/
theorem erratum_eq19_zetaPiece3_counterexample :
    ∃ (τ : ℍ) (V₀ : ℝ) (s : ℂ), 0 < V₀ ∧ 1 < s.re ∧
      zetaPiece3 τ V₀ s ≠ paperZeta3 τ V₀ s := by
  refine ⟨UpperHalfPlane.I, 1, (3 / 2 : ℂ), zero_lt_one, by norm_num, ?_⟩
  rw [zetaPiece3_eq_oneDimZeta, paperZeta3]
  have hγ : paramGamma UpperHalfPlane.I = 4 * Real.pi := by
    rw [paramGamma_def]; simp
  rw [hγ]
  exact oneDimZeta_ne_paperOneDimZeta_four_pi

/-- Purely imaginary modulus `i τ₂ ∈ ℍ` retaining only the imaginary part of `τ`. -/
noncomputable def pureImModulus (τ : ℍ) : ℍ :=
  ⟨Complex.I * (τ.im : ℂ), by simp [τ.im_pos]⟩

/-- Literal `ζ₄` expression printed in Eq. (20) (`\label{eq:cuarto}`, `main.tex` L178–179),
which omits both the `cos (2 π n m τ₁)` phase and the `n = 0` / `k = 0` Poisson zero modes. -/
noncomputable def paperZeta4 (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ * zeta4CosMellin (pureImModulus τ) V₀ s

/-- Modified Bessel-`K` double-series identity matching Eq. (20) (`\label{eq:cuarto}`,
`main.tex` L178–179) verbatim for real `s`. -/
theorem paperZeta4_eq_besselK_tsum (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) (s : ℝ) :
    paperZeta4 τ V₀ (s : ℂ) =
      (Complex.Gamma (s : ℂ))⁻¹ *
        ((Real.sqrt (τ.im / Real.pi) * ∑' p : ℤ × ℤ,
          if p.1 ≠ 0 ∧ p.2 ≠ 0 then
            (τ.im * (p.2 : ℝ) ^ 2 / (4 * V₀ + 16 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im)) ^
                (s / 2 - 1 / 4) *
              Real.besselK (s - 1 / 2) (|(p.2 : ℝ)| *
                Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * (p.1 : ℝ) ^ 2 * τ.im ^ 2))
          else 0 : ℝ) : ℂ) := by
  rw [paperZeta4, zeta4CosMellin_eq_besselK_tsum (pureImModulus τ) hV s]
  have hre : (pureImModulus τ).re = 0 := by simp [pureImModulus]
  have him : (pureImModulus τ).im = τ.im := by simp [pureImModulus]
  simp_rw [hre, him, mul_zero, Real.cos_zero, one_mul]

/-- Summed paper spectral zeta expression `ζ₁ + paperZeta2 + paperZeta3 + paperZeta4`. -/
noncomputable def paperSpectralZeta (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  zetaPiece1 V₀ s + paperZeta2 τ V₀ s + paperZeta3 τ V₀ s + paperZeta4 τ V₀ s

private lemma analyticAt_oneDimZetaCont_one {a V₀ : ℝ} (ha : 0 < a) (hV : 0 < V₀) :
    AnalyticAt ℂ (oneDimZetaCont a V₀) 1 := by
  have hfn : oneDimZetaCont a V₀ = fun s : ℂ ↦
      -(V₀ : ℂ) ^ (-s) +
        ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s) *
          ((Complex.Gamma s)⁻¹ * Complex.Gamma (s - 1 / 2)) +
        (Complex.Gamma s)⁻¹ * oneDimDualMellin a V₀ s :=
    funext (oneDimZetaCont_def a V₀)
  rw [hfn]
  have hV_slit : (V₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hV)
  have h1 : AnalyticAt ℂ (fun s : ℂ ↦ -(V₀ : ℂ) ^ (-s)) 1 :=
    (analyticAt_const.cpow analyticAt_id.neg hV_slit).neg
  have h2 : AnalyticAt ℂ (fun s : ℂ ↦
      ((1 / Real.sqrt a : ℝ) : ℂ) * (V₀ : ℂ) ^ ((1 / 2 : ℂ) - s)) 1 :=
    analyticAt_const.mul (analyticAt_const.cpow (analyticAt_const.sub analyticAt_id) hV_slit)
  have hne : ∀ n : ℕ, (1 : ℂ) - 1 / 2 ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGhalf : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2)) 1 :=
    (Complex.analyticAt_Gamma hne).comp (f := fun s : ℂ ↦ s - 1 / 2)
      (analyticAt_id.sub analyticAt_const)
  exact ((h1.add (h2.mul (analyticAt_inv_gamma_mul hGhalf))).add
    (analyticAt_inv_gamma_mul (analyticOnNhd_oneDimDualMellin ha hV 1 trivial)))

private lemma tendsto_sub_one_mul_of_continuousAt {F : ℂ → ℂ} (hF : ContinuousAt F 1) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * F (x : ℂ)) (𝓝[>] 1) (𝓝 0) := by
  have hco : ContinuousAt (fun x : ℝ ↦ (x : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
  have hco_tend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 (1 : ℂ)) := by
    simpa using hco.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hFx : Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[>] 1) (𝓝 (F 1)) := hF.tendsto.comp hco_tend
  have hx0 : Tendsto (fun x : ℝ ↦ (x : ℂ) - 1) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (x : ℂ) - 1) 1 := hco.sub continuousAt_const
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  simpa [zero_mul] using hx0.mul hFx

private lemma tendsto_sub_one_mul_spectralZetaCont_I :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * spectralZetaCont UpperHalfPlane.I 1 (x : ℂ))
      (𝓝[>] 1) (𝓝 (((1 / (4 * Real.pi) : ℝ) : ℂ))) := by
  let τ : ℍ := UpperHalfPlane.I
  have hV : (0 : ℝ) < 1 := zero_lt_one
  let M : ℂ → ℂ := fun s ↦
    (Complex.Gamma s)⁻¹ *
      (oneDimDualMellin (paramGamma τ) 1 s + zeta4DualRemMellin τ 1 s + zeta4CosMellin τ 1 s)
  have hM_cont : ContinuousAt M 1 :=
    (analyticAt_inv_gamma_mul
      (((analyticOnNhd_oneDimDualMellin (paramGamma_pos τ) hV 1 trivial).add
        (analyticOnNhd_zeta4DualRemMellin τ hV 1 trivial)).add
        (analyticOnNhd_zeta4CosMellin τ hV 1 trivial))).continuousAt
  have hM0 := tendsto_sub_one_mul_of_continuousAt hM_cont
  have h_sum := (tendsto_const_nhds (x := (((1 / (4 * Real.pi) : ℝ) : ℂ)))).add hM0
  rw [add_zero] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  have hx_ne : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hx.ne')
  rw [spectralZetaCont_def]
  simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
  dsimp only [M, τ]
  field_simp [hx_ne]

/-- Erratum 4d (`main.tex` L178–179, Eq. `\label{eq:cuarto}`): counterexample on `1 < s.re`,
`0 < V₀` refuting `ζ₄(s) = paperZeta4(s)` (due to the omitted Weyl pole `(4 π (s - 1))⁻¹` at
`s = 1`). -/
theorem erratum_eq20_zetaPiece4_counterexample :
    ∃ (τ : ℍ) (V₀ : ℝ) (s : ℂ), 0 < V₀ ∧ 1 < s.re ∧
      zetaPiece4 τ V₀ s ≠ paperZeta4 τ V₀ s := by
  by_contra h_none
  let τ : ℍ := UpperHalfPlane.I
  have hV : (0 : ℝ) < 1 := zero_lt_one
  have hall : ∀ s : ℂ, 1 < s.re → zetaPiece4 τ 1 s = paperZeta4 τ 1 s := fun s hs ↦
    Classical.not_not.mp fun hne ↦ h_none ⟨τ, 1, s, hV, hs, hne⟩
  have hα : 0 < paramAlpha τ := paramAlpha_pos τ
  have hγ : 0 < paramGamma τ := paramGamma_pos τ
  let R : ℂ → ℂ := fun s ↦
    zetaPiece1 1 s + oneDimZetaCont (paramAlpha τ) 1 s +
      oneDimZetaCont (paramGamma τ) 1 s + paperZeta4 τ 1 s
  have hR_cont : ContinuousAt R 1 := by
    have h1 : ContinuousAt (zetaPiece1 1) 1 := by
      have hfn : zetaPiece1 1 = fun _ : ℂ ↦ (1 : ℂ) := by ext s; simp [zetaPiece1_def]
      rw [hfn]; exact continuousAt_const
    have h2 := (analyticAt_oneDimZetaCont_one hα hV).continuousAt
    have h3 := (analyticAt_oneDimZetaCont_one hγ hV).continuousAt
    have h4 : ContinuousAt (paperZeta4 τ 1) 1 :=
      (analyticAt_inv_gamma_mul
        (analyticOnNhd_zeta4CosMellin (pureImModulus τ) hV 1 trivial)).continuousAt
    exact ((h1.add h2).add h3).add h4
  have h_sub0 := tendsto_sub_one_mul_of_continuousAt hR_cont
  have h_eq_ev : (fun x : ℝ ↦ ((x : ℂ) - 1) * R (x : ℂ)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ ↦ ((x : ℂ) - 1) * spectralZetaCont τ 1 (x : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hs : 1 < ((x : ℂ)).re := by simpa using hx
    have hs2 : 1 / 2 < ((x : ℂ)).re := by linarith
    congr 1
    dsimp only [R]
    rw [← spectralZeta_eq_spectralZetaCont hV hs, spectralZeta_eq_sum_pieces hV hs,
      zetaPiece2_eq_oneDimZeta, zetaPiece3_eq_oneDimZeta,
      oneDimZeta_eq_oneDimZetaCont hα hV hs2, oneDimZeta_eq_oneDimZetaCont hγ hV hs2,
      hall (x : ℂ) hs]
  have heq := tendsto_nhds_unique (h_sub0.congr' h_eq_ev) tendsto_sub_one_mul_spectralZetaCont_I
  have hre := congrArg Complex.re heq
  simp only [Complex.zero_re, Complex.ofReal_re] at hre
  linarith [show 0 < 1 / (4 * Real.pi) by positivity]

/-- Erratum 4e: concrete counterexample on `1 < s.re`, `0 < V₀` refuting
`spectralZeta τ V₀ s = paperSpectralZeta τ V₀ s`. -/
theorem erratum_paperSpectralZeta_counterexample :
    ∃ (τ : ℍ) (V₀ : ℝ) (s : ℂ), 0 < V₀ ∧ 1 < s.re ∧
      spectralZeta τ V₀ s ≠ paperSpectralZeta τ V₀ s := by
  by_contra h_none
  let τ : ℍ := UpperHalfPlane.I
  have hV : (0 : ℝ) < 1 := zero_lt_one
  have hall : ∀ s : ℂ, 1 < s.re → spectralZeta τ 1 s = paperSpectralZeta τ 1 s := fun s hs ↦
    Classical.not_not.mp fun hne ↦ h_none ⟨τ, 1, s, hV, hs, hne⟩
  have hP_cont : ContinuousAt (paperSpectralZeta τ 1) 1 := by
    have h1 : ContinuousAt (zetaPiece1 1) 1 := by
      have hfn : zetaPiece1 1 = fun _ : ℂ ↦ (1 : ℂ) := by ext s; simp [zetaPiece1_def]
      rw [hfn]; exact continuousAt_const
    have h2 : ContinuousAt (paperZeta2 τ 1) 1 :=
      (analyticAt_inv_gamma_mul
        (analyticOnNhd_oneDimDualMellin (paramAlpha_pos τ) hV 1 trivial)).continuousAt
    have h3 : ContinuousAt (paperZeta3 τ 1) 1 :=
      (analyticAt_inv_gamma_mul
        (analyticOnNhd_oneDimDualMellin (paramGamma_pos τ) hV 1 trivial)).continuousAt
    have h4 : ContinuousAt (paperZeta4 τ 1) 1 :=
      (analyticAt_inv_gamma_mul
        (analyticOnNhd_zeta4CosMellin (pureImModulus τ) hV 1 trivial)).continuousAt
    exact ((h1.add h2).add h3).add h4
  have h0 := tendsto_sub_one_mul_of_continuousAt hP_cont
  have h_eq_ev : (fun x : ℝ ↦ ((x : ℂ) - 1) * paperSpectralZeta τ 1 (x : ℂ)) =ᶠ[𝓝[>] 1]
      (fun x : ℝ ↦ ((x : ℂ) - 1) * spectralZetaCont τ 1 (x : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hs : 1 < ((x : ℂ)).re := by simpa using hx
    congr 1
    rw [← spectralZeta_eq_spectralZetaCont hV hs, hall (x : ℂ) hs]
  have heq := tendsto_nhds_unique (h0.congr' h_eq_ev) tendsto_sub_one_mul_spectralZetaCont_I
  have hre := congrArg Complex.re heq
  simp only [Complex.zero_re, Complex.ofReal_re] at hre
  linarith [show 0 < 1 / (4 * Real.pi) by positivity]

end Papers.arxiv_1302_4497
