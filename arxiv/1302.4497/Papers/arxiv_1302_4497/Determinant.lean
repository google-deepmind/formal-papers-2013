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
public import Papers.arxiv_1302_4497.OneDimZeta
public import Papers.arxiv_1302_4497.Spectrum
public import Papers.arxiv_1302_4497.Zeta4Cos
public import Papers.arxiv_1302_4497.Zeta4Dual
public import Papers.arxiv_1302_4497.ZetaPieces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analytic Continuation, Determinant, and Modular Invariance

Section 2 of Jimenez and Vanegas, *Calculation of the determinant in the Wheeler-De Witt equation*:
meromorphic continuation `spectralZetaCont` of the torus spectral zeta function to `ℂ \ {1}`,
agreement with `spectralZeta` on `1 < s.re`, evaluation and derivative at `s = 0` via
`exactPsi`, zeta-regularized determinant `detD0`, and full `SL(2, ℤ)` and `τ ↦ τ + 1` invariance
under standard Lean axioms.
-/

public section

open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane

namespace Papers.arxiv_1302_4497

/-! ### Analytic continuation of the spectral zeta function -/

/-- Meromorphic continuation of `spectralZeta τ V₀` to `ℂ \ {1}`. -/
noncomputable def spectralZetaCont (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) * (s - 1)⁻¹ +
    (Complex.Gamma s)⁻¹ *
      (oneDimDualMellin (paramGamma τ) V₀ s + zeta4DualRemMellin τ V₀ s +
        zeta4CosMellin τ V₀ s)

theorem spectralZetaCont_def (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    spectralZetaCont τ V₀ s =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) * (s - 1)⁻¹ +
        (Complex.Gamma s)⁻¹ *
          (oneDimDualMellin (paramGamma τ) V₀ s + zeta4DualRemMellin τ V₀ s +
            zeta4CosMellin τ V₀ s) := by
  rw [spectralZetaCont]

/-- Analyticity of `spectralZetaCont τ V₀` on `ℂ \ {1}` for `0 < V₀`. -/
theorem analyticOnNhd_spectralZetaCont {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) :
    AnalyticOnNhd ℂ (spectralZetaCont τ V₀) {(1 : ℂ)}ᶜ := by
  have hfn : spectralZetaCont τ V₀ = fun s : ℂ ↦
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) * (s - 1)⁻¹ +
        (Complex.Gamma s)⁻¹ *
          (oneDimDualMellin (paramGamma τ) V₀ s + zeta4DualRemMellin τ V₀ s +
            zeta4CosMellin τ V₀ s) :=
    funext (spectralZetaCont_def τ V₀)
  rw [hfn]
  have hV_slit : (V₀ : ℂ) ∈ slitPlane := Or.inl (by simpa using hV)
  intro s hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (V₀ : ℂ) ^ (1 - z)) s :=
    analyticAt_const.cpow (analyticAt_const.sub analyticAt_id) hV_slit
  have hinv : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) s :=
    (analyticAt_id.sub analyticAt_const).inv hs1
  have hterm1 : AnalyticAt ℂ
      (fun z : ℂ ↦ ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - z) * (z - 1)⁻¹) s :=
    (analyticAt_const.mul hpow).mul hinv
  have hM1 : AnalyticAt ℂ (oneDimDualMellin (paramGamma τ) V₀) s :=
    analyticOnNhd_oneDimDualMellin (paramGamma_pos τ) hV s trivial
  have hM2 : AnalyticAt ℂ (zeta4DualRemMellin τ V₀) s :=
    analyticOnNhd_zeta4DualRemMellin τ hV s trivial
  have hM3 : AnalyticAt ℂ (zeta4CosMellin τ V₀) s :=
    analyticOnNhd_zeta4CosMellin τ hV s trivial
  have hterm2 : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹ *
      (oneDimDualMellin (paramGamma τ) V₀ z + zeta4DualRemMellin τ V₀ z +
        zeta4CosMellin τ V₀ z)) s :=
    analyticAt_inv_gamma_mul ((hM1.add hM2).add hM3)
  exact hterm1.add hterm2

/-- Agreement `spectralZeta τ V₀ s = spectralZetaCont τ V₀ s` on `1 < s.re`. -/
theorem spectralZeta_eq_spectralZetaCont {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ}
    (hs : 1 < s.re) :
    spectralZeta τ V₀ s = spectralZetaCont τ V₀ s := by
  have hs_half : 1 / 2 < s.re := by linarith
  have hsqrt : 1 / Real.sqrt (paramGamma τ) = Real.sqrt (τ.im / (4 * Real.pi)) := by
    rw [paramGamma_def, one_div, ← Real.sqrt_inv, inv_div]
  have h4 : zetaPiece4 τ V₀ s = -zetaPiece2 τ V₀ s +
      ((Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * zeta4ZeroDualKernel τ V₀ t) +
      (Complex.Gamma s)⁻¹ * zeta4CosMellin τ V₀ s := by
    rw [zetaPiece4_eq_mellin_split hV hs, mul_add]
    ring
  rw [spectralZeta_eq_sum_pieces hV hs, zetaPiece1_def, zetaPiece3_eq_oneDimZeta,
    oneDimZeta_eq_oneDimZetaCont (paramGamma_pos τ) hV hs_half, oneDimZetaCont_def,
    h4, zeta4ZeroDual_eq hV hs, hsqrt, spectralZetaCont_def]
  ring

/-! ### Value and derivative at `s = 0`, and regularized determinant -/

/-- Exact value `spectralZetaCont τ V₀ 0 = -V₀ / (4 π)`. -/
theorem spectralZetaCont_zero {τ : ℍ} {V₀ : ℝ} (_hV : 0 < V₀) :
    spectralZetaCont τ V₀ 0 = -((V₀ / (4 * Real.pi) : ℝ) : ℂ) := by
  rw [spectralZetaCont_def]
  simp only [sub_zero, zero_sub, Complex.cpow_one, Complex.Gamma_zero, inv_zero, zero_mul,
    add_zero, inv_neg, inv_one]
  push_cast
  ring

/-- Spectral zeta derivative `ζ'(0) = ψ(τ, V₀)` appearing in `detD0 = exp (-ζ'(0))`. -/
noncomputable def exactPsi (τ : ℍ) (V₀ : ℝ) : ℝ :=
  V₀ * (Real.log V₀ - 1) / (4 * Real.pi) +
    2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
      Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (τ.im * V₀)) +
    2 * ∑' k : ℕ, Real.sqrt (τ.im * V₀) / (Real.pi * ((k + 1 : ℕ) : ℝ)) *
      Real.besselK 1 (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im)) +
    4 * ∑' p : ℕ × ℕ,
      Real.cos (2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * τ.re) /
        ((p.2 + 1 : ℕ) : ℝ) *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))

theorem exactPsi_def (τ : ℍ) (V₀ : ℝ) :
    exactPsi τ V₀ =
      V₀ * (Real.log V₀ - 1) / (4 * Real.pi) +
        2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
          Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (τ.im * V₀)) +
        2 * ∑' k : ℕ, Real.sqrt (τ.im * V₀) / (Real.pi * ((k + 1 : ℕ) : ℝ)) *
          Real.besselK 1 (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ / τ.im)) +
        4 * ∑' p : ℕ × ℕ,
          Real.cos (2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * τ.re) /
            ((p.2 + 1 : ℕ) : ℝ) *
            Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
              Real.sqrt (τ.im * V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2)) := by
  rw [exactPsi]

/-- Complex derivative of `spectralZetaCont τ V₀` at `s = 0` equals `(exactPsi τ V₀ : ℂ)`. -/
theorem hasDerivAt_spectralZetaCont_zero {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) :
    HasDerivAt (spectralZetaCont τ V₀) (exactPsi τ V₀ : ℂ) 0 := by
  have hfn : spectralZetaCont τ V₀ = fun s : ℂ ↦
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) * (s - 1)⁻¹ +
        (Complex.Gamma s)⁻¹ *
          (oneDimDualMellin (paramGamma τ) V₀ s + zeta4DualRemMellin τ V₀ s +
            zeta4CosMellin τ V₀ s) :=
    funext (spectralZetaCont_def τ V₀)
  rw [hfn]
  have hVne : (V₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have hpow : HasDerivAt (fun s : ℂ ↦ ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s))
      (((1 / (4 * Real.pi) : ℝ) : ℂ) *
        ((V₀ : ℂ) ^ (1 - (0 : ℂ)) * Complex.log (V₀ : ℂ) * (-1))) 0 := by
    have hsub : HasDerivAt (fun s : ℂ ↦ (1 : ℂ) - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
    exact (hsub.const_cpow (Or.inl hVne)).const_mul _
  have hinv : HasDerivAt (fun s : ℂ ↦ (s - 1)⁻¹) (-1 / ((0 : ℂ) - 1) ^ 2) 0 :=
    ((hasDerivAt_id (0 : ℂ)).sub_const (1 : ℂ)).inv (by norm_num)
  have hterm1 : HasDerivAt
      (fun s : ℂ ↦ ((1 / (4 * Real.pi) : ℝ) : ℂ) * (V₀ : ℂ) ^ (1 - s) * (s - 1)⁻¹)
      ((V₀ * (Real.log V₀ - 1) / (4 * Real.pi) : ℝ) : ℂ) 0 := by
    refine (hpow.mul hinv).congr_deriv ?_
    rw [← Complex.ofReal_log hV.le]
    simp only [sub_zero, zero_sub, Complex.cpow_one, inv_neg, inv_one, neg_sq]
    push_cast
    ring
  let M : ℂ → ℂ := fun s ↦
    oneDimDualMellin (paramGamma τ) V₀ s + zeta4DualRemMellin τ V₀ s + zeta4CosMellin τ V₀ s
  have hM_diff : DifferentiableAt ℂ M 0 :=
    (((analyticOnNhd_oneDimDualMellin (paramGamma_pos τ) hV 0 trivial).add
      (analyticOnNhd_zeta4DualRemMellin τ hV 0 trivial)).add
      (analyticOnNhd_zeta4CosMellin τ hV 0 trivial)).differentiableAt
  have hterm2 := hasDerivAt_inv_gamma_mul_zero hM_diff
  refine (hterm1.add hterm2).congr_deriv ?_
  have harg : 2 * Real.sqrt (Real.pi * V₀ / paramGamma τ) = Real.sqrt (τ.im * V₀) := by
    have him : 0 < τ.im := τ.im_pos
    rw [paramGamma_def, show Real.pi * V₀ / (4 * Real.pi / τ.im) = (τ.im * V₀) / 4 by
        field_simp [Real.pi_ne_zero],
      Real.sqrt_div (mul_pos him hV).le,
      show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    ring
  have h1 : oneDimDualMellin (paramGamma τ) V₀ 0 =
      ((2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (τ.im * V₀)) : ℝ) : ℂ) := by
    rw [oneDimDualMellin_zero_eq (paramGamma_pos τ) hV]
    congr 2
    refine tsum_congr fun k ↦ ?_
    rw [show -2 * ((k + 1 : ℕ) : ℝ) * Real.sqrt (Real.pi * V₀ / paramGamma τ) =
      -((k + 1 : ℕ) : ℝ) * (2 * Real.sqrt (Real.pi * V₀ / paramGamma τ)) by ring, harg]
  dsimp only [M]
  rw [h1, zeta4DualRemMellin_zero_eq τ hV, zeta4CosMellin_zero_eq τ hV, exactPsi_def]
  push_cast
  ring

/-- Derivative of `spectralZetaCont τ V₀` at `s = 0` equals `(exactPsi τ V₀ : ℂ)`. -/
theorem deriv_spectralZetaCont_zero {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) :
    deriv (spectralZetaCont τ V₀) 0 = (exactPsi τ V₀ : ℂ) :=
  (hasDerivAt_spectralZetaCont_zero hV).deriv

/-- Zeta-regularized determinant `det (-Δ_τ + V₀) = exp (-ζ'(0))`. -/
noncomputable def detD0 (τ : ℍ) (V₀ : ℝ) : ℂ :=
  Complex.exp (-deriv (spectralZetaCont τ V₀) 0)

theorem detD0_def (τ : ℍ) (V₀ : ℝ) :
    detD0 τ V₀ = Complex.exp (-deriv (spectralZetaCont τ V₀) 0) := by
  rw [detD0]

/-- Closed-form expression `detD0 τ V₀ = Complex.exp (-(exactPsi τ V₀ : ℂ))` for `0 < V₀`. -/
theorem detD0_eq_exp_neg_exactPsi {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) :
    detD0 τ V₀ = Complex.exp (-(exactPsi τ V₀ : ℂ)) := by
  rw [detD0_def, deriv_spectralZetaCont_zero hV]

/-! ### Modular invariance of the continuation and regularized determinant -/

private lemma isPreconnected_compl_one : IsPreconnected ({(1 : ℂ)}ᶜ) := by
  let S₁ : Set ℂ := {s : ℂ | 0 < s.im}
  let S₂ : Set ℂ := {s : ℂ | s.im < 0}
  let S₃ : Set ℂ := {s : ℂ | s.re < 1}
  let S₄ : Set ℂ := {s : ℂ | 1 < s.re}
  have hS₁ : IsPreconnected S₁ := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    let m : ℝ := min x.im y.im
    have hm : 0 < m := lt_min hx hy
    have hmx : m ≤ x.im := min_le_left _ _
    have hmy : m ≤ y.im := min_le_right _ _
    nlinarith
  have hS₂ : IsPreconnected S₂ := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    change (a • x + b • y).im < 0
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    let m : ℝ := max x.im y.im
    have hm : m < 0 := max_lt hx hy
    have hmx : x.im ≤ m := le_max_left _ _
    have hmy : y.im ≤ m := le_max_right _ _
    nlinarith
  have hS₃ : IsPreconnected S₃ := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    change (a • x + b • y).re < 1
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    let m : ℝ := max x.re y.re
    have hm : m < 1 := max_lt hx hy
    have hmx : x.re ≤ m := le_max_left _ _
    have hmy : y.re ≤ m := le_max_right _ _
    nlinarith
  have hS₄ : IsPreconnected S₄ := Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
    change 1 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    let m : ℝ := min x.re y.re
    have hm : 1 < m := lt_min hx hy
    have hmx : m ≤ x.re := min_le_left _ _
    have hmy : m ≤ y.re := min_le_right _ _
    nlinarith
  have hcompl : ({(1 : ℂ)}ᶜ : Set ℂ) = ((S₁ ∪ S₃) ∪ S₂) ∪ S₄ := by
    ext s
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
      S₁, S₂, S₃, S₄]
    constructor
    · intro hs
      by_cases hre : s.re = 1
      · have him : s.im ≠ 0 := fun him0 ↦ hs (Complex.ext hre him0)
        rcases lt_or_gt_of_ne him with hlt | hgt
        · exact Or.inl (Or.inr hlt)
        · exact Or.inl (Or.inl (Or.inl hgt))
      · rcases lt_or_gt_of_ne hre with hlt | hgt
        · exact Or.inl (Or.inl (Or.inr hlt))
        · exact Or.inr hgt
    · rintro (((h1 | h3) | h2) | h4) rfl <;> simp at *
  have h13 : IsPreconnected (S₁ ∪ S₃) :=
    hS₁.union' ⟨Complex.I, by simp [S₁], by simp [S₃]⟩ hS₃
  have h132 : IsPreconnected ((S₁ ∪ S₃) ∪ S₂) :=
    h13.union' ⟨-Complex.I, Or.inr (by simp [S₃]), by simp [S₂]⟩ hS₂
  have hfull : IsPreconnected (((S₁ ∪ S₃) ∪ S₂) ∪ S₄) :=
    h132.union' ⟨(2 : ℂ) + Complex.I, Or.inl (Or.inl (by simp [S₁])), by simp [S₄]⟩ hS₄
  rwa [hcompl]

/-- Full `SL(2, ℤ)` modular invariance of `spectralZetaCont τ V₀ s` for `s ≠ 1` and `0 < V₀`. -/
theorem spectralZetaCont_modular_invariant (g : SL(2, ℤ)) (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀)
    {s : ℂ} (hs : s ≠ 1) :
    spectralZetaCont (g • τ) V₀ s = spectralZetaCont τ V₀ s := by
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2_mem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
  have h2_compl : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have hev : spectralZetaCont (g • τ) V₀ =ᶠ[𝓝 (2 : ℂ)] spectralZetaCont τ V₀ := by
    filter_upwards [hU.mem_nhds h2_mem] with z hz
    rw [← spectralZeta_eq_spectralZetaCont hV hz, ← spectralZeta_eq_spectralZetaCont hV hz]
    exact spectralZeta_modular_invariant g τ V₀ z
  have heqOn :=
    (analyticOnNhd_spectralZetaCont (τ := g • τ) hV).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_spectralZetaCont (τ := τ) hV) isPreconnected_compl_one h2_compl hev
  exact heqOn (by simpa using hs)

/-- Full `SL(2, ℤ)` modular invariance of `exactPsi τ V₀` for `0 < V₀`. -/
theorem exactPsi_modular_invariant (g : SL(2, ℤ)) (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    exactPsi (g • τ) V₀ = exactPsi τ V₀ := by
  have hev : spectralZetaCont (g • τ) V₀ =ᶠ[𝓝 (0 : ℂ)] spectralZetaCont τ V₀ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by norm_num : (0 : ℂ) ∈ {(1 : ℂ)}ᶜ)]
      with s hs
    exact spectralZetaCont_modular_invariant g τ hV hs
  have hderiv : deriv (spectralZetaCont (g • τ) V₀) 0 = deriv (spectralZetaCont τ V₀) 0 :=
    hev.deriv_eq
  rw [deriv_spectralZetaCont_zero hV, deriv_spectralZetaCont_zero hV] at hderiv
  exact Complex.ofReal_inj.mp hderiv

/-- Full `SL(2, ℤ)` modular invariance of `detD0 τ V₀` for `0 < V₀`. -/
theorem detD0_modular_invariant (g : SL(2, ℤ)) (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    detD0 (g • τ) V₀ = detD0 τ V₀ := by
  rw [detD0_eq_exp_neg_exactPsi hV, detD0_eq_exp_neg_exactPsi hV,
    exactPsi_modular_invariant g τ hV]

/-- Periodicity `spectralZetaCont ((1 : ℝ) +ᵥ τ) V₀ s = spectralZetaCont τ V₀ s`. -/
theorem spectralZetaCont_add_one (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ} (hs : s ≠ 1) :
    spectralZetaCont ((1 : ℝ) +ᵥ τ) V₀ s = spectralZetaCont τ V₀ s := by
  rw [← UpperHalfPlane.modular_T_smul τ]
  exact spectralZetaCont_modular_invariant ModularGroup.T τ hV hs

/-- Periodicity `exactPsi ((1 : ℝ) +ᵥ τ) V₀ = exactPsi τ V₀` under `τ ↦ τ + 1`. -/
theorem exactPsi_add_one (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    exactPsi ((1 : ℝ) +ᵥ τ) V₀ = exactPsi τ V₀ := by
  rw [← UpperHalfPlane.modular_T_smul τ]
  exact exactPsi_modular_invariant ModularGroup.T τ hV

/-- Periodicity `detD0 ((1 : ℝ) +ᵥ τ) V₀ = detD0 τ V₀` under `τ ↦ τ + 1`. -/
theorem detD0_add_one (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    detD0 ((1 : ℝ) +ᵥ τ) V₀ = detD0 τ V₀ := by
  rw [← UpperHalfPlane.modular_T_smul τ]
  exact detD0_modular_invariant ModularGroup.T τ hV

end Papers.arxiv_1302_4497
