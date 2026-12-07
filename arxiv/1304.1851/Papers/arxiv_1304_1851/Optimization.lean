module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhong, Wenyi Zhang, Martin Haenggi,
   "Managing Interference Correlation Through Random Medium Access", arXiv:1304.1851 (v2),
   https://arxiv.org/abs/1304.1851, DOI: https://doi.org/10.1109/TWC.2013.122313.131613.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_1851.Defs
public import Papers.arxiv_1304_1851.DtsRadial
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Probability.Concentration.Cantelli

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_1304_1851.MeanVariance

/-!
# Optimal MAC Parameters, Optimal SINR Thresholds, and Cantelli Tail Bounds

Formalizes Sections IV, V, and VI-B of Zhong–Zhang–Haenggi (`arXiv:1304.1851v2`), proving
under standard Lean axioms:

- **Section IV-A (FHMA optimal sub-bands)**: continuous relaxation `fhmaMeanDelayCont`, exact
  derivative (Eqs. 33–34), unimodality and unique stationary point on `(1, ∞)`, tight bounds
  `t₀ < x_opt < t₀ + 2` and `⌊t₀⌋ ≤ N_opt ≤ ⌈t₀⌉ + 2` (Theorem 5, Eq. 32), and exact
  parameter regime for `N_opt = 2` (Corollary 1, Eq. 38).
- **Section IV-B (ALOHA optimal transmit probability)**: reduction to FHMA via `p ↦ 1 / p`,
  unimodality on `(0, 1)`, and tight bounds `1 / (A + 2) < p_opt < 1 / A` (Theorem 6, Eq. 39).
- **Section V (Optimal SINR thresholds)**: noise-limited closed form via `Real.lambertW` and
  interference-limited bounds for FHMA (Theorem 7, Eqs. 40–41) and ALOHA (Theorem 8, repaired
  Eq. 47 and Eq. 48), together with an explicit counterexample exhibiting the transposition
  error `W₀(exp(1 / (r₀^α W N₀))) - 1` in the paper's Eq. (47)
  (`counterexample_aloha_opt_threshold_eq31`).
- **Section VI-B (Cantelli tail bounds)**: one-sided tail inequality for local delay (Eq. 49)
  applied to FHMA and ALOHA mean and variance expressions.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_1304_1851

/-! ### 1. Section IV-A: Optimal number of FHMA sub-bands `N_opt` -/

/-- Continuous relaxation of the FHMA mean local delay `D(x)` for `x > 1`. -/
@[expose] public def fhmaMeanDelayCont (x δ A B : ℝ) : ℝ :=
  x * Real.exp (A / ((x - 1) ^ (1 - δ) * x ^ δ) + B / x)

/-- Unapplied definitional equation for `fhmaMeanDelayCont`. -/
public theorem fhmaMeanDelayCont_def (δ A B : ℝ) :
    (fun x ↦ fhmaMeanDelayCont x δ A B) =
      fun x ↦ x * Real.exp (A / ((x - 1) ^ (1 - δ) * x ^ δ) + B / x) :=
  rfl

/-- Pointwise evaluation of `fhmaMeanDelayCont`. -/
@[simp, grind =]
public theorem fhmaMeanDelayCont_apply (x δ A B : ℝ) :
    fhmaMeanDelayCont x δ A B = x * Real.exp (A / ((x - 1) ^ (1 - δ) * x ^ δ) + B / x) :=
  rfl

/-- On natural numbers, `fhmaMeanDelayCont` coincides with `fhmaMeanDelay`. -/
public theorem fhmaMeanDelayCont_natCast (N : ℕ) (δ A B : ℝ) :
    fhmaMeanDelayCont (N : ℝ) δ A B = fhmaMeanDelay N δ A B :=
  rfl

/-- Strict positivity of `fhmaMeanDelayCont x δ A B` for `x > 0`. -/
public theorem fhmaMeanDelayCont_pos {x : ℝ} (hx : 0 < x) (δ A B : ℝ) :
    0 < fhmaMeanDelayCont x δ A B :=
  mul_pos hx (Real.exp_pos _)

/-- Exact derivative of the continuous FHMA mean delay `D(x)` for `1 < x` (Eqs. 33–34). -/
public theorem hasDerivAt_fhmaMeanDelayCont {x : ℝ} (hx : 1 < x) (δ A B : ℝ) :
    HasDerivAt (fun x ↦ fhmaMeanDelayCont x δ A B)
      ((1 - (A * (x / (x - 1)) ^ (1 - δ) * (x - δ) / (x - 1) + B) / x) *
        Real.exp (A / ((x - 1) ^ (1 - δ) * x ^ δ) + B / x)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hp1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (1 - δ))
      (1 * (1 - δ) * (x - 1) ^ (1 - δ - 1)) x :=
    h1.rpow_const (Or.inl hx1.ne')
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ δ) (δ * x ^ (δ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have hden_pos : 0 < (x - 1) ^ (1 - δ) * x ^ δ :=
    mul_pos (Real.rpow_pos_of_pos hx1 _) (Real.rpow_pos_of_pos hx0 _)
  have hden : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (1 - δ) * t ^ δ)
      ((1 * (1 - δ) * (x - 1) ^ (1 - δ - 1)) * x ^ δ +
        (x - 1) ^ (1 - δ) * (δ * x ^ (δ - 1))) x :=
    hp1.mul hp2
  have htermA : HasDerivAt (fun t : ℝ ↦ A / ((t - 1) ^ (1 - δ) * t ^ δ))
      ((-A * ((1 * (1 - δ) * (x - 1) ^ (1 - δ - 1)) * x ^ δ +
        (x - 1) ^ (1 - δ) * (δ * x ^ (δ - 1)))) /
        ((x - 1) ^ (1 - δ) * x ^ δ) ^ 2) x := by
    have hinv := (hden.inv hden_pos.ne').const_mul A
    refine hinv.congr_deriv ?_
    ring
  have htermB : HasDerivAt (fun t : ℝ ↦ B / t) (-B / x ^ 2) x := by
    have hinv := ((hasDerivAt_id x).inv hx0.ne').const_mul B
    refine hinv.congr_deriv ?_
    simp [div_eq_mul_inv]
  have hexp_arg := htermA.add htermB
  have hexp := hexp_arg.exp
  have hprod := (hasDerivAt_id x).mul hexp
  refine hprod.congr_deriv ?_
  have hpow1 : (x - 1) ^ (1 - δ - 1) = (x - 1) ^ (1 - δ) / (x - 1) := by
    rw [Real.rpow_sub hx1, Real.rpow_one]
  have hpow2 : x ^ (δ - 1) = x ^ δ / x := by
    rw [Real.rpow_sub hx0, Real.rpow_one]
  have hpow3 : (x / (x - 1)) ^ (1 - δ) = x ^ (1 - δ) / (x - 1) ^ (1 - δ) :=
    Real.div_rpow hx0.le hx1.le (1 - δ)
  have hpow4 : x ^ (1 - δ) = x / x ^ δ := by
    rw [Real.rpow_sub hx0, Real.rpow_one]
  rw [hpow1, hpow2, hpow3, hpow4]
  have hxp1 : (x - 1) ^ (1 - δ) ≠ 0 := (Real.rpow_pos_of_pos hx1 _).ne'
  have hxp2 : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  set E : ℝ := Real.exp (A / ((x - 1) ^ (1 - δ) * x ^ δ) + B / x)
  change 1 * E + x * (E * _) = _ * E
  field_simp [hx0.ne', hx1.ne', hxp1, hxp2]
  ring

private def fhmaDerivFactor (x δ A B : ℝ) : ℝ :=
  1 - (A * (x / (x - 1)) ^ (1 - δ) * (x - δ) / (x - 1) + B) / x

private lemma continuousOn_fhmaDerivFactor (δ A B : ℝ) :
    ContinuousOn (fun x ↦ fhmaDerivFactor x δ A B) (Ioi 1) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ x / (x - 1)) (Ioi 1) :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const) fun x hx ↦
      (sub_pos.mpr hx).ne'
  have hp : ContinuousOn (fun x : ℝ ↦ (x / (x - 1)) ^ (1 - δ)) (Ioi 1) :=
    h1.rpow_const fun x hx ↦ Or.inl (div_pos (zero_lt_one.trans hx) (sub_pos.mpr hx)).ne'
  have hnum : ContinuousOn
      (fun x : ℝ ↦ A * (x / (x - 1)) ^ (1 - δ) * (x - δ) / (x - 1) + B) (Ioi 1) :=
    (((continuousOn_const.mul hp).mul (continuousOn_id.sub continuousOn_const)).div
      (continuousOn_id.sub continuousOn_const) fun x hx ↦ (sub_pos.mpr hx).ne').add
      continuousOn_const
  exact continuousOn_const.sub (hnum.div continuousOn_id fun x hx ↦ (zero_lt_one.trans hx).ne')

private lemma fhmaDerivFactor_strictMonoOn {δ A B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) :
    StrictMonoOn (fun x ↦ fhmaDerivFactor x δ A B) (Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hy1 : 0 < y - 1 := sub_pos.mpr hy
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hratio_lt : y / (y - 1) < x / (x - 1) := by
    rw [div_lt_div_iff₀ hy1 hx1]
    nlinarith
  have hpow_lt : (y / (y - 1)) ^ (1 - δ) < (x / (x - 1)) ^ (1 - δ) :=
    Real.rpow_lt_rpow (div_nonneg hy0.le hy1.le) hratio_lt (sub_pos.mpr hδ1)
  have hpow_pos : 0 < (y / (y - 1)) ^ (1 - δ) :=
    Real.rpow_pos_of_pos (div_pos hy0 hy1) _
  have hfrac_lt : (y - δ) / (y * (y - 1)) < (x - δ) / (x * (x - 1)) := by
    have hsplit : ∀ t : ℝ, t ≠ 0 → t - 1 ≠ 0 →
        (t - δ) / (t * (t - 1)) = 1 / t + (1 - δ) / (t * (t - 1)) := fun t ht0 ht1 ↦ by
      field_simp [ht0, ht1]
      ring
    rw [hsplit y hy0.ne' hy1.ne', hsplit x hx0.ne' hx1.ne']
    have h1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx0 hxy
    have h2 : (1 - δ) / (y * (y - 1)) < (1 - δ) / (x * (x - 1)) := by
      refine div_lt_div_of_pos_left (sub_pos.mpr hδ1) (mul_pos hx0 hx1) ?_
      nlinarith
    linarith
  have hfrac_pos : 0 < (y - δ) / (y * (y - 1)) :=
    div_pos (by linarith [mem_Ioi.mp hy]) (mul_pos hy0 hy1)
  have hprod_lt : (y / (y - 1)) ^ (1 - δ) * ((y - δ) / (y * (y - 1))) <
      (x / (x - 1)) ^ (1 - δ) * ((x - δ) / (x * (x - 1))) :=
    mul_lt_mul' hpow_lt.le hfrac_lt hfrac_pos.le (Real.rpow_pos_of_pos (div_pos hx0 hx1) _)
  have hBy : B / y ≤ B / x := by
    rcases hB.eq_or_lt with rfl | hB_pos
    · simp
    · exact (div_lt_div_of_pos_left hB_pos hx0 hxy).le
  have hcomb :
      A * ((y / (y - 1)) ^ (1 - δ) * ((y - δ) / (y * (y - 1)))) + B / y <
      A * ((x / (x - 1)) ^ (1 - δ) * ((x - δ) / (x * (x - 1)))) + B / x := by
    rcases hA.eq_or_lt with rfl | hA_pos
    · have hB_pos : 0 < B := by linarith
      simpa using div_lt_div_of_pos_left hB_pos hx0 hxy
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hprod_lt hA_pos) hBy
  have heq : ∀ t : ℝ, t ≠ 0 → t - 1 ≠ 0 →
      fhmaDerivFactor t δ A B =
        1 - (A * ((t / (t - 1)) ^ (1 - δ) * ((t - δ) / (t * (t - 1)))) + B / t) :=
    fun t ht0 ht1 ↦ by
      simp only [fhmaDerivFactor]
      field_simp [ht0, ht1]
  dsimp only
  rw [heq x hx0.ne' hx1.ne', heq y hy0.ne' hy1.ne']
  linarith

private lemma fhmaDerivFactor_neg_near_one {δ A B : ℝ} (hδ1 : δ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ x₁ : ℝ, 1 < x₁ ∧ fhmaDerivFactor x₁ δ A B < 0 := by
  let ε : ℝ := min (1 / 2) (A * (1 - δ) / 4)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (mul_pos hA (sub_pos.mpr hδ1)) (by norm_num))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_A : ε ≤ A * (1 - δ) / 4 := min_le_right _ _
  refine ⟨1 + ε, by linarith, ?_⟩
  have hx1_gt : 1 < 1 + ε := by linarith
  have hx1_lt2 : 1 + ε < 2 := by linarith
  have hpow : 1 ≤ ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) := by
    refine Real.one_le_rpow ?_ (sub_pos.mpr hδ1).le
    rw [one_le_div (by linarith)]
    linarith
  have hnum : 1 - δ < (1 + ε) - δ := by linarith
  have h1 : 2 ≤ A * (1 - δ) / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hnum_lt : A * (1 - δ) <
      A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * ((1 + ε) - δ) := by
    have hmul1 : A * (1 - δ) ≤ A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * (1 - δ) := by
      have : A ≤ A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) := le_mul_of_one_le_right hA.le hpow
      exact mul_le_mul_of_nonneg_right this (sub_pos.mpr hδ1).le
    have hmul2 : A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * (1 - δ) <
        A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * ((1 + ε) - δ) :=
      mul_lt_mul_of_pos_left hnum (mul_pos hA (lt_of_lt_of_le zero_lt_one hpow))
    exact hmul1.trans_lt hmul2
  have hden_lt : (1 + ε) * ((1 + ε) - 1) < 2 * ε := by
    have : (1 + ε) - 1 = ε := by ring
    rw [this]
    nlinarith
  have h2 : A * (1 - δ) / (2 * ε) <
      A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * ((1 + ε) - δ) /
        ((1 + ε) * ((1 + ε) - 1)) := by
    have hstep1 : A * (1 - δ) / (2 * ε) <
        A * (1 - δ) / ((1 + ε) * ((1 + ε) - 1)) :=
      div_lt_div_of_pos_left (mul_pos hA (sub_pos.mpr hδ1)) (by nlinarith) hden_lt
    have hstep2 : A * (1 - δ) / ((1 + ε) * ((1 + ε) - 1)) <
        A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * ((1 + ε) - δ) /
          ((1 + ε) * ((1 + ε) - 1)) :=
      div_lt_div_of_pos_right hnum_lt (by nlinarith)
    exact hstep1.trans hstep2
  have hterm : 2 < A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * ((1 + ε) - δ) /
      ((1 + ε) * ((1 + ε) - 1)) := h1.trans_lt h2
  simp only [fhmaDerivFactor]
  have hBdiv : 0 ≤ B / (1 + ε) := div_nonneg hB (by linarith)
  have hsplit : (A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * ((1 + ε) - δ) / ((1 + ε) - 1) + B) /
      (1 + ε) =
      A * ((1 + ε) / ((1 + ε) - 1)) ^ (1 - δ) * ((1 + ε) - δ) / ((1 + ε) * ((1 + ε) - 1)) +
        B / (1 + ε) := by
    field_simp [(by linarith : (1 + ε) ≠ 0), (by linarith : (1 + ε) - 1 ≠ 0)]
  rw [hsplit]
  linarith

private lemma fhmaDerivFactor_pos_at_add_two {δ A B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 < A) (hB : 0 ≤ B) :
    0 < fhmaDerivFactor (A + B + 2) δ A B := by
  let x : ℝ := A + B + 2
  have hx2 : 2 < x := by dsimp [x]; linarith
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  have hratio : 1 < x / (x - 1) := (one_lt_div hxm1).mpr (by linarith)
  have hpow_lt : (x / (x - 1)) ^ (1 - δ) < x / (x - 1) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hratio (by linarith : 1 - δ < 1)
  have hfrac_lt : (x - δ) / (x - 1) < x / (x - 1) :=
    div_lt_div_of_pos_right (by linarith) hxm1
  have hA_term : A * (x / (x - 1)) ^ (1 - δ) * (x - δ) / (x - 1) <
      A * (x / (x - 1)) ^ 2 := by
    have heq1 : A * (x / (x - 1)) ^ (1 - δ) * (x - δ) / (x - 1) =
        A * ((x / (x - 1)) ^ (1 - δ) * ((x - δ) / (x - 1))) := by ring
    have heq2 : A * (x / (x - 1)) ^ 2 = A * ((x / (x - 1)) * (x / (x - 1))) := by ring
    rw [heq1, heq2]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul'' hpow_lt hfrac_lt (Real.rpow_nonneg (div_nonneg hx0.le hxm1.le) _)
        (div_nonneg (by linarith) hxm1.le)) hA
  have hB_term : B ≤ B * (x / (x - 1)) ^ 2 :=
    le_mul_of_one_le_right hB (one_le_pow₀ hratio.le)
  have hsum : A * (x / (x - 1)) ^ (1 - δ) * (x - δ) / (x - 1) + B <
      (A + B) * (x / (x - 1)) ^ 2 := by
    linarith
  have hAB_eq : A + B = x - 2 := by dsimp [x]; ring
  have hrhs_lt : (A + B) * (x / (x - 1)) ^ 2 < x := by
    rw [hAB_eq, div_pow, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hxm1)]
    nlinarith [hx0]
  have hnum_lt : A * (x / (x - 1)) ^ (1 - δ) * (x - δ) / (x - 1) + B < x := hsum.trans hrhs_lt
  change 0 < fhmaDerivFactor x δ A B
  simp only [fhmaDerivFactor]
  rw [sub_pos, div_lt_one hx0]
  exact hnum_lt

/-- Existence, uniqueness, and unimodality of the stationary point `x_opt > 1` of
`fhmaMeanDelayCont · δ A B` for `0 < δ < 1`, `0 < A`, `0 ≤ B`. -/
public theorem existsUnique_stationary_fhmaMeanDelayCont {δ A B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 < A) (hB : 0 ≤ B) :
    ∃! x_opt : ℝ, 1 < x_opt ∧
      HasDerivAt (fun x ↦ fhmaMeanDelayCont x δ A B) 0 x_opt ∧
      StrictAntiOn (fun x ↦ fhmaMeanDelayCont x δ A B) (Ioc 1 x_opt) ∧
      StrictMonoOn (fun x ↦ fhmaMeanDelayCont x δ A B) (Ici x_opt) := by
  obtain ⟨x₁, hx₁, hf₁⟩ := fhmaDerivFactor_neg_near_one hδ1 hA hB
  have hf₂ := fhmaDerivFactor_pos_at_add_two hδ0 hδ1 hA hB
  have hx₂ : 1 < A + B + 2 := by linarith
  have hAB : 0 < A + B := by linarith
  have hmono := fhmaDerivFactor_strictMonoOn hδ0 hδ1 hA.le hB hAB
  have hx₁₂ : x₁ ≤ A + B + 2 := by
    by_contra! hgt
    have hlt := hmono hx₂ hx₁ hgt
    linarith
  have hcont : ContinuousOn (fun x ↦ fhmaDerivFactor x δ A B) (Icc x₁ (A + B + 2)) :=
    (continuousOn_fhmaDerivFactor δ A B).mono fun x hx ↦ hx₁.trans_le hx.1
  obtain ⟨x_opt, hx_mem, hx_root⟩ :=
    intermediate_value_Icc hx₁₂ hcont ⟨hf₁.le, hf₂.le⟩
  have hx_opt_gt : 1 < x_opt := hx₁.trans_le hx_mem.1
  have hderiv_eq : ∀ {t : ℝ}, 1 < t →
      deriv (fun x ↦ fhmaMeanDelayCont x δ A B) t =
        fhmaDerivFactor t δ A B *
          Real.exp (A / ((t - 1) ^ (1 - δ) * t ^ δ) + B / t) := fun {t} ht ↦
    (hasDerivAt_fhmaMeanDelayCont ht δ A B).deriv
  have hhas_zero : HasDerivAt (fun x ↦ fhmaMeanDelayCont x δ A B) 0 x_opt := by
    convert hasDerivAt_fhmaMeanDelayCont hx_opt_gt δ A B using 1
    change 0 = fhmaDerivFactor x_opt δ A B * _
    dsimp only at hx_root
    rw [hx_root, zero_mul]
  have hcontD : ContinuousOn (fun x ↦ fhmaMeanDelayCont x δ A B) (Ioi 1) :=
    fun t ht ↦ (hasDerivAt_fhmaMeanDelayCont ht δ A B).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun x ↦ fhmaMeanDelayCont x δ A B) (Ioc 1 x_opt) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 1 x_opt)
      (hcontD.mono fun t ht ↦ ht.1) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [hderiv_eq ht.1]
    have hflt : fhmaDerivFactor t δ A B < 0 := by
      rw [← hx_root]
      exact hmono ht.1 hx_opt_gt ht.2
    exact mul_neg_of_neg_of_pos hflt (Real.exp_pos _)
  have hmonoD : StrictMonoOn (fun x ↦ fhmaMeanDelayCont x δ A B) (Ici x_opt) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x_opt)
      (hcontD.mono fun t ht ↦ hx_opt_gt.trans_le ht) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [hderiv_eq (hx_opt_gt.trans ht)]
    have hfgt : 0 < fhmaDerivFactor t δ A B := by
      rw [← hx_root]
      exact hmono hx_opt_gt (hx_opt_gt.trans ht) ht
    exact mul_pos hfgt (Real.exp_pos _)
  refine ⟨x_opt, ⟨hx_opt_gt, hhas_zero, hanti, hmonoD⟩, ?_⟩
  rintro y ⟨hy, hy_deriv, -, -⟩
  have hderiv_y : fhmaDerivFactor y δ A B *
      Real.exp (A / ((y - 1) ^ (1 - δ) * y ^ δ) + B / y) = 0 :=
    (hasDerivAt_fhmaMeanDelayCont hy δ A B).unique hy_deriv
  have hy_root : fhmaDerivFactor y δ A B = 0 :=
    (mul_eq_zero.mp hderiv_y).resolve_right (Real.exp_ne_zero _)
  exact hmono.injOn hy hx_opt_gt (hy_root.trans hx_root.symm)

private lemma fhmaDerivFactor_eq_zero_bounds {δ A B x_opt : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 < A) (hB : 0 ≤ B) (hx : 1 < x_opt) (hroot : fhmaDerivFactor x_opt δ A B = 0) :
    A + B < x_opt ∧ x_opt < A + B + 2 := by
  have hx0 : 0 < x_opt := zero_lt_one.trans hx
  have hxm1 : 0 < x_opt - 1 := sub_pos.mpr hx
  have hratio : 1 < x_opt / (x_opt - 1) := (one_lt_div hxm1).mpr (by linarith)
  have hxopt_eq : x_opt = A * (x_opt / (x_opt - 1)) ^ (1 - δ) * (x_opt - δ) / (x_opt - 1) + B := by
    have hdiv : (A * (x_opt / (x_opt - 1)) ^ (1 - δ) * (x_opt - δ) / (x_opt - 1) + B) /
        x_opt = 1 := by
      have := hroot
      simp only [fhmaDerivFactor] at this
      linarith
    exact ((div_eq_one_iff_eq hx0.ne').mp hdiv).symm
  constructor
  · have hpow_gt : 1 < (x_opt / (x_opt - 1)) ^ (1 - δ) :=
      Real.one_lt_rpow hratio (sub_pos.mpr hδ1)
    have hfrac_gt : 1 < (x_opt - δ) / (x_opt - 1) := by
      rw [one_lt_div hxm1]
      linarith
    have hprod_gt : 1 < (x_opt / (x_opt - 1)) ^ (1 - δ) * ((x_opt - δ) / (x_opt - 1)) :=
      one_lt_mul_of_lt_of_le hpow_gt hfrac_gt.le
    have hA_lt : A < A * (x_opt / (x_opt - 1)) ^ (1 - δ) * (x_opt - δ) / (x_opt - 1) := by
      calc A = A * 1 := (mul_one A).symm
        _ < A * ((x_opt / (x_opt - 1)) ^ (1 - δ) * ((x_opt - δ) / (x_opt - 1))) :=
            mul_lt_mul_of_pos_left hprod_gt hA
        _ = A * (x_opt / (x_opt - 1)) ^ (1 - δ) * (x_opt - δ) / (x_opt - 1) := by ring
    linarith
  · have hpow_lt : (x_opt / (x_opt - 1)) ^ (1 - δ) < x_opt / (x_opt - 1) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hratio (by linarith : 1 - δ < 1)
    have hfrac_lt : (x_opt - δ) / (x_opt - 1) < x_opt / (x_opt - 1) :=
      div_lt_div_of_pos_right (by linarith) hxm1
    have hA_lt : A * (x_opt / (x_opt - 1)) ^ (1 - δ) * (x_opt - δ) / (x_opt - 1) <
        A * (x_opt / (x_opt - 1)) ^ 2 := by
      have heq1 : A * (x_opt / (x_opt - 1)) ^ (1 - δ) * (x_opt - δ) / (x_opt - 1) =
          A * ((x_opt / (x_opt - 1)) ^ (1 - δ) * ((x_opt - δ) / (x_opt - 1))) := by ring
      have heq2 : A * (x_opt / (x_opt - 1)) ^ 2 =
          A * ((x_opt / (x_opt - 1)) * (x_opt / (x_opt - 1))) := by ring
      rw [heq1, heq2]
      exact mul_lt_mul_of_pos_left
        (mul_lt_mul'' hpow_lt hfrac_lt (Real.rpow_nonneg (div_nonneg hx0.le hxm1.le) _)
          (div_nonneg (by linarith) hxm1.le)) hA
    have hB_le : B ≤ B * (x_opt / (x_opt - 1)) ^ 2 :=
      le_mul_of_one_le_right hB (one_le_pow₀ hratio.le)
    have hbound : x_opt < (A + B) * (x_opt / (x_opt - 1)) ^ 2 := by linarith
    have hmul : (x_opt - 1) ^ 2 / x_opt < A + B := by
      rw [div_lt_iff₀ hx0]
      have hbound' : x_opt * (x_opt - 1) ^ 2 < (A + B) * x_opt ^ 2 := by
        calc x_opt * (x_opt - 1) ^ 2 < (A + B) * (x_opt / (x_opt - 1)) ^ 2 * (x_opt - 1) ^ 2 :=
              mul_lt_mul_of_pos_right hbound (sq_pos_of_pos hxm1)
          _ = (A + B) * x_opt ^ 2 := by
              rw [div_pow]
              field_simp [hxm1.ne']
      nlinarith [sq_pos_of_pos hx0]
    have hsplit : (x_opt - 1) ^ 2 / x_opt = x_opt - 2 + 1 / x_opt := by
      field_simp [hx0.ne']
      ring
    have hinv : 0 < 1 / x_opt := one_div_pos.mpr hx0
    linarith

/-- Theorem 5 (continuous form, Eqs. 32, 35–37, `paper.tex:702–761`):
for `0 < δ < 1`, `0 < A`, and `0 ≤ B`, if `1 < x_opt` is a stationary point (or global minimizer on
`(1, ∞)`) of `fhmaMeanDelayCont · δ A B`, then `A + B < x_opt < A + B + 2`. -/
public theorem thm_fhma_opt_subbands_bounds_cont {δ A B x_opt : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 < A) (hB : 0 ≤ B) (hx : 1 < x_opt)
    (hopt : deriv (fun x ↦ fhmaMeanDelayCont x δ A B) x_opt = 0 ∨
      ∀ x : ℝ, 1 < x → fhmaMeanDelayCont x_opt δ A B ≤ fhmaMeanDelayCont x δ A B) :
    A + B < x_opt ∧ x_opt < A + B + 2 := by
  obtain ⟨x₀, ⟨hx₀, hderiv₀, hanti₀, hmono₀⟩, _⟩ :=
    existsUnique_stationary_fhmaMeanDelayCont hδ0 hδ1 hA hB
  have hroot₀ : fhmaDerivFactor x₀ δ A B = 0 := by
    have h := (hasDerivAt_fhmaMeanDelayCont hx₀ δ A B).unique hderiv₀
    exact (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)
  suffices hxeq : x_opt = x₀ by
    subst hxeq
    exact fhmaDerivFactor_eq_zero_bounds hδ0 hδ1 hA hB hx₀ hroot₀
  rcases hopt with hderiv | hmin
  · have hhas : HasDerivAt (fun x ↦ fhmaMeanDelayCont x δ A B) 0 x_opt := by
      rw [← hderiv]
      exact (hasDerivAt_fhmaMeanDelayCont hx δ A B).differentiableAt.hasDerivAt
    have hroot : fhmaDerivFactor x_opt δ A B = 0 := by
      have h := (hasDerivAt_fhmaMeanDelayCont hx δ A B).unique hhas
      exact (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)
    exact (fhmaDerivFactor_strictMonoOn hδ0 hδ1 hA.le hB (by linarith)).injOn hx hx₀
      (hroot.trans hroot₀.symm)
  · rcases lt_trichotomy x_opt x₀ with hlt | heq | hgt
    · have hltD := hanti₀ ⟨hx, hlt.le⟩ ⟨hx₀, le_rfl⟩ hlt
      exact absurd (hmin x₀ hx₀) hltD.not_ge
    · exact heq
    · have hltD := hmono₀ le_rfl hgt.le hgt
      exact absurd (hmin x₀ hx₀) hltD.not_ge

/-- Theorem 5 (integer form, Eq. 32, `paper.tex:702–761`): for `0 < δ < 1`, `0 < A`, `0 ≤ B`,
any integer minimizer `N_opt ≥ 2` of `fhmaMeanDelay N δ A B` over `N ≥ 2` satisfies
`⌊A + B⌋ ≤ N_opt ≤ ⌈A + B⌉ + 2`. -/
public theorem thm_fhma_opt_subbands_bounds {δ A B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 < A) (hB : 0 ≤ B) {N_opt : ℕ} (hN : 2 ≤ N_opt)
    (hmin : ∀ N : ℕ, 2 ≤ N → fhmaMeanDelay N_opt δ A B ≤ fhmaMeanDelay N δ A B) :
    (⌊A + B⌋ : ℤ) ≤ (N_opt : ℤ) ∧ (N_opt : ℤ) ≤ ⌈A + B⌉ + 2 := by
  obtain ⟨x_opt, ⟨hx_opt, hderiv₀, hanti₀, hmono₀⟩, _⟩ :=
    existsUnique_stationary_fhmaMeanDelayCont hδ0 hδ1 hA hB
  have ⟨hx_low, hx_high⟩ := thm_fhma_opt_subbands_bounds_cont hδ0 hδ1 hA hB hx_opt
    (Or.inl hderiv₀.deriv)
  have hAB : 0 < A + B := by linarith
  constructor
  · by_cases hlt2 : x_opt < 2
    · have hfloor_lt : ⌊A + B⌋ < 2 := Int.floor_lt.mpr (by exact_mod_cast hx_low.trans hlt2)
      omega
    · push Not at hlt2
      have hfloor_ge2 : (2 : ℤ) ≤ ⌊x_opt⌋ := Int.le_floor.mpr (by exact_mod_cast hlt2)
      have hfloor_nat : 2 ≤ ⌊x_opt⌋.toNat := by omega
      have hfloor_cast : ((⌊x_opt⌋.toNat : ℕ) : ℝ) = (⌊x_opt⌋ : ℝ) := by
        norm_cast; omega
      have hN_ge : (⌊x_opt⌋ : ℝ) ≤ (N_opt : ℝ) := by
        by_contra! hlt_N
        have hN_lt_x : (N_opt : ℝ) < (⌊x_opt⌋.toNat : ℝ) := by rwa [hfloor_cast]
        have hN1 : (1 : ℝ) < (N_opt : ℝ) := by
          have : (2 : ℝ) ≤ (N_opt : ℝ) := by exact_mod_cast hN
          linarith
        have hfloor_le_x : (⌊x_opt⌋.toNat : ℝ) ≤ x_opt := by
          rw [hfloor_cast]
          exact Int.floor_le x_opt
        have hfloor_gt1 : (1 : ℝ) < (⌊x_opt⌋.toNat : ℝ) := by
          have : (2 : ℝ) ≤ (⌊x_opt⌋.toNat : ℝ) := by exact_mod_cast hfloor_nat
          linarith
        have hstrict := hanti₀ ⟨hN1, hN_lt_x.le.trans hfloor_le_x⟩
          ⟨hfloor_gt1, hfloor_le_x⟩ hN_lt_x
        dsimp only at hstrict
        rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at hstrict
        exact absurd (hmin ⌊x_opt⌋.toNat hfloor_nat) hstrict.not_ge
      have hfl_mono : (⌊A + B⌋ : ℝ) ≤ (⌊x_opt⌋ : ℝ) := by
        exact_mod_cast Int.floor_mono hx_low.le
      exact_mod_cast hfl_mono.trans hN_ge
  · have hceil_x_le : ⌈x_opt⌉ ≤ ⌈A + B⌉ + 2 := by
      refine Int.ceil_le.mpr ?_
      have : A + B ≤ (⌈A + B⌉ : ℝ) := Int.le_ceil (A + B)
      push_cast
      linarith
    have hceil_pos : (2 : ℤ) ≤ ⌈x_opt⌉ := by
      refine Int.le_ceil_iff.mpr ?_
      push_cast
      linarith
    have hceil_nat : 2 ≤ ⌈x_opt⌉.toNat := by omega
    have hceil_cast : ((⌈x_opt⌉.toNat : ℕ) : ℝ) = (⌈x_opt⌉ : ℝ) := by
      norm_cast; omega
    have hN_le : (N_opt : ℝ) ≤ (⌈x_opt⌉ : ℝ) := by
      by_contra! hgt_N
      have hceil_lt_N : (⌈x_opt⌉.toNat : ℝ) < (N_opt : ℝ) := by rwa [hceil_cast]
      have hx_le_ceil : x_opt ≤ (⌈x_opt⌉.toNat : ℝ) := by
        rw [hceil_cast]
        exact Int.le_ceil x_opt
      have hstrict := hmono₀ hx_le_ceil (hx_le_ceil.trans hceil_lt_N.le) hceil_lt_N
      dsimp only at hstrict
      rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at hstrict
      exact absurd (hmin ⌈x_opt⌉.toNat hceil_nat) hstrict.not_ge
    have hN_int_le : (N_opt : ℤ) ≤ ⌈x_opt⌉ := by exact_mod_cast hN_le
    exact hN_int_le.trans hceil_x_le

/-- Existence of an integer minimizer `N_opt ≥ 2` of `fhmaMeanDelay · δ A B` over `N ≥ 2`
for `0 < δ < 1`, `0 < A`, `0 ≤ B`. -/
public theorem exists_fhma_opt_subbands {δ A B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ N_opt : ℕ, 2 ≤ N_opt ∧
      ∀ N : ℕ, 2 ≤ N → fhmaMeanDelay N_opt δ A B ≤ fhmaMeanDelay N δ A B := by
  obtain ⟨x_opt, ⟨hx_opt, _, hanti₀, hmono₀⟩, _⟩ :=
    existsUnique_stationary_fhmaMeanDelayCont hδ0 hδ1 hA hB
  by_cases hlt2 : x_opt < 2
  · refine ⟨2, le_rfl, fun N hN ↦ ?_⟩
    rcases eq_or_lt_of_le hN with rfl | hgt2
    · exact le_rfl
    · have h2_le_N : (2 : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hgt2
      have hst := hmono₀ hlt2.le (hlt2.le.trans h2_le_N.le) h2_le_N
      dsimp only at hst
      change fhmaMeanDelayCont ((2 : ℕ) : ℝ) δ A B < fhmaMeanDelayCont (N : ℝ) δ A B at hst
      rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at hst
      exact hst.le
  · push Not at hlt2
    have hfl_ge2 : (2 : ℤ) ≤ ⌊x_opt⌋ := Int.le_floor.mpr (by exact_mod_cast hlt2)
    let N₁ : ℕ := ⌊x_opt⌋.toNat
    let N₂ : ℕ := N₁ + 1
    have hN₁_ge2 : 2 ≤ N₁ := by omega
    have hN₁_cast : (N₁ : ℝ) = (⌊x_opt⌋ : ℝ) := by norm_cast; omega
    have hN₁_le : (N₁ : ℝ) ≤ x_opt := by rw [hN₁_cast]; exact Int.floor_le x_opt
    have hN₁_gt1 : (1 : ℝ) < (N₁ : ℝ) := by
      have : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_ge2
      linarith
    have hx_lt_N₂ : x_opt < (N₂ : ℝ) := by
      have : (N₂ : ℝ) = (⌊x_opt⌋ : ℝ) + 1 := by simp [N₂, hN₁_cast]
      rw [this]
      exact Int.lt_floor_add_one x_opt
    rcases le_total (fhmaMeanDelay N₁ δ A B) (fhmaMeanDelay N₂ δ A B) with h12 | h21
    · refine ⟨N₁, hN₁_ge2, fun N hN ↦ ?_⟩
      rcases lt_trichotomy N N₁ with hlt | rfl | hgt
      · have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hst := hanti₀ ⟨hN_gt1, (Nat.cast_le.mpr hlt.le).trans hN₁_le⟩
          ⟨hN₁_gt1, hN₁_le⟩ (Nat.cast_lt.mpr hlt)
        dsimp only at hst
        rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at hst
        exact hst.le
      · exact le_rfl
      · have hN₂_le : N₂ ≤ N := hgt
        rcases eq_or_lt_of_le hN₂_le with rfl | hgt2
        · exact h12
        · have hst := hmono₀ hx_lt_N₂.le (hx_lt_N₂.le.trans (Nat.cast_le.mpr hgt2.le))
            (Nat.cast_lt.mpr hgt2)
          dsimp only at hst
          rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at hst
          exact h12.trans hst.le
    · refine ⟨N₂, by omega, fun N hN ↦ ?_⟩
      rcases le_or_gt N N₁ with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact h21
        · have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith
          have hst := hanti₀ ⟨hN_gt1, (Nat.cast_le.mpr hlt.le).trans hN₁_le⟩
            ⟨hN₁_gt1, hN₁_le⟩ (Nat.cast_lt.mpr hlt)
          dsimp only at hst
          rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at hst
          exact h21.trans hst.le
      · have hN₂_le : N₂ ≤ N := hgt
        rcases eq_or_lt_of_le hN₂_le with rfl | hgt2
        · exact le_rfl
        · have hst := hmono₀ hx_lt_N₂.le (hx_lt_N₂.le.trans (Nat.cast_le.mpr hgt2.le))
            (Nat.cast_lt.mpr hgt2)
          dsimp only at hst
          rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at hst
          exact hst.le

/-- Corollary 1 (Eq. 38, `paper.tex:766–776`): for `d ≥ 1`, `d < α`, `0 < lam`, `0 < r₀`,
`0 < θ`, `0 ≤ W`, `0 ≤ N₀`, `D(2) < D(3)` holds iff
`lam < (ln(3/2) - (1/6) θ r₀^α W N₀) / (c_d r₀^d θ^δ C(δ) (2^{-δ} - 2^{δ-1} 3^{-δ}))`,
and in that case `D(2) < D(N)` for every `N ≥ 3` (so `N_opt = 2`). -/
public theorem cor_fhma_opt_subbands_eq_two {d : ℕ} [NeZero d] {lam α r₀ θ W N₀ : ℝ}
    (hlam : 0 < lam) (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 < θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) :
    let δ := pathLossRatio d α
    let A := interferenceConst d lam α r₀ θ
    let B := noiseConst α r₀ θ W N₀
    (fhmaMeanDelay 2 δ A B < fhmaMeanDelay 3 δ A B ↔
      lam < (Real.log (3 / 2) - (1 / 6) * (θ * r₀ ^ α * W * N₀)) /
        (unitBallVolume d * r₀ ^ d * θ ^ δ * sincFactor δ *
          ((2 : ℝ) ^ (-δ) - (2 : ℝ) ^ (δ - 1) * (3 : ℝ) ^ (-δ)))) ∧
    (fhmaMeanDelay 2 δ A B < fhmaMeanDelay 3 δ A B →
      ∀ N : ℕ, 3 ≤ N → fhmaMeanDelay 2 δ A B < fhmaMeanDelay N δ A B) := by
  intro δ A B
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < δ := pathLossRatio_pos d hα
  have hδ1 : δ < 1 := pathLossRatio_lt_one d hdα
  have hA : 0 < A := interferenceConst_pos d hlam hdα hr₀ hθ
  have hB : 0 ≤ B := noiseConst_nonneg hr₀.le hθ.le hW hN₀
  have hc : 0 < unitBallVolume d * r₀ ^ d * θ ^ δ * sincFactor δ := by
    have hv := unitBallVolume_pos d
    have hs := sincFactor_pos hδ0 hδ1
    positivity
  have hpow_diff_pos : 0 < (2 : ℝ) ^ (-δ) - (2 : ℝ) ^ (δ - 1) * (3 : ℝ) ^ (-δ) := by
    have h43 : ((4 / 3 : ℝ) ^ δ) < 2 := by
      have hle : (4 / 3 : ℝ) ^ δ ≤ (4 / 3 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1.le
      linarith [Real.rpow_one (4 / 3 : ℝ)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-δ) := Real.rpow_pos_of_pos (by norm_num) _
    have hsub : (2 : ℝ) ^ (-δ) - (2 : ℝ) ^ (δ - 1) * (3 : ℝ) ^ (-δ) =
        (2 : ℝ) ^ (-δ) * (1 - (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ δ) := by
      have h1 : (2 : ℝ) ^ (δ - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ δ := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]
        ring
      have h2 : (4 / 3 : ℝ) ^ δ = ((2 : ℝ) ^ δ * (2 : ℝ) ^ δ) * (3 : ℝ) ^ (-δ) := by
        rw [show (4 / 3 : ℝ) = (2 * 2) * (3 : ℝ)⁻¹ by norm_num,
          Real.mul_rpow (by norm_num) (by norm_num),
          Real.mul_rpow (by norm_num) (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      have h3 : (2 : ℝ) ^ (-δ) * (2 : ℝ) ^ δ = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      rw [h1, h2]
      calc (2 : ℝ) ^ (-δ) - 1 / 2 * (2 : ℝ) ^ δ * (3 : ℝ) ^ (-δ)
          = (2 : ℝ) ^ (-δ) - 1 / 2 * ((2 : ℝ) ^ (-δ) * (2 : ℝ) ^ δ) * (2 : ℝ) ^ δ *
              (3 : ℝ) ^ (-δ) := by rw [h3]; ring
        _ = (2 : ℝ) ^ (-δ) * (1 - 1 / 2 * ((2 : ℝ) ^ δ * (2 : ℝ) ^ δ * (3 : ℝ) ^ (-δ))) := by
            ring
    rw [hsub]
    exact mul_pos h2pos (by linarith)
  constructor
  · have hD2 : fhmaMeanDelay 2 δ A B =
        2 * Real.exp (A * (2 : ℝ) ^ (-δ) + B / 2) := by
      rw [fhmaMeanDelay_def]
      norm_num
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    have hD3 : fhmaMeanDelay 3 δ A B =
        3 * Real.exp (A * ((2 : ℝ) ^ (δ - 1) * (3 : ℝ) ^ (-δ)) + B / 3) := by
      rw [fhmaMeanDelay_def]
      have heq3 : ((((3 : ℕ) : ℝ) - 1) ^ (1 - δ) * ((3 : ℕ) : ℝ) ^ δ)⁻¹ =
          (2 : ℝ) ^ (δ - 1) * (3 : ℝ) ^ (-δ) := by
        norm_num
        rw [← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
      rw [show (A / ((((3 : ℕ) : ℝ) - 1) ^ (1 - δ) * ((3 : ℕ) : ℝ) ^ δ)) =
          A * ((((3 : ℕ) : ℝ) - 1) ^ (1 - δ) * ((3 : ℕ) : ℝ) ^ δ)⁻¹ by ring, heq3]
      norm_num
    rw [← Real.log_lt_log_iff (fhmaMeanDelay_pos (by norm_num) δ A B)
      (fhmaMeanDelay_pos (by norm_num) δ A B), hD2, hD3,
      Real.log_mul (by norm_num) (Real.exp_ne_zero _),
      Real.log_mul (by norm_num) (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp]
    have hlog32 : Real.log 3 - Real.log 2 = Real.log (3 / 2) :=
      (Real.log_div (by norm_num) (by norm_num)).symm
    have hA_eq : A = lam * (unitBallVolume d * r₀ ^ d * θ ^ δ * sincFactor δ) := by
      dsimp only [A, δ]
      rw [interferenceConst_def]
      ring
    have hmul : lam * (unitBallVolume d * r₀ ^ d * θ ^ δ * sincFactor δ *
        ((2 : ℝ) ^ (-δ) - (2 : ℝ) ^ (δ - 1) * (3 : ℝ) ^ (-δ))) =
        A * (2 : ℝ) ^ (-δ) - A * ((2 : ℝ) ^ (δ - 1) * (3 : ℝ) ^ (-δ)) := by
      rw [hA_eq]; ring
    have hB_eq : B = θ * r₀ ^ α * W * N₀ := rfl
    rw [lt_div_iff₀ (mul_pos hc hpow_diff_pos), hmul, ← hB_eq, ← hlog32]
    constructor <;> intro h <;> linarith
  · intro hlt N hN
    rcases eq_or_lt_of_le hN with rfl | hgt3
    · exact hlt
    · obtain ⟨x_opt, ⟨hx_opt, _, hanti₀, hmono₀⟩, _⟩ :=
        existsUnique_stationary_fhmaMeanDelayCont hδ0 hδ1 hA hB
      have hx_lt3 : x_opt < 3 := by
        by_contra! hle3
        have h32 := hanti₀ ⟨by norm_num, by linarith⟩ ⟨by norm_num, hle3⟩
          (by norm_num : (2 : ℝ) < 3)
        dsimp only at h32
        change fhmaMeanDelayCont ((3 : ℕ) : ℝ) δ A B < fhmaMeanDelayCont ((2 : ℕ) : ℝ) δ A B at h32
        rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at h32
        linarith
      have h3N := hmono₀ hx_lt3.le (hx_lt3.le.trans (Nat.cast_le.mpr hgt3.le))
        (Nat.cast_lt.mpr hgt3)
      dsimp only at h3N
      change fhmaMeanDelayCont ((3 : ℕ) : ℝ) δ A B < fhmaMeanDelayCont (N : ℝ) δ A B at h3N
      rw [fhmaMeanDelayCont_natCast, fhmaMeanDelayCont_natCast] at h3N
      exact hlt.trans h3N

/-! ### 2. Section IV-B: Optimal ALOHA transmit probability `p_opt` -/

private lemma alohaMeanDelay_eq_exp_mul_fhmaMeanDelayCont {p δ A B : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    alohaMeanDelay p δ A B = Real.exp B * fhmaMeanDelayCont (1 / p) δ A 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hdiv : 1 / p - 1 = (1 - p) / p := by field_simp [hp0.ne']
  have hp_sum : p ^ (1 - δ) * p ^ δ = p := by
    rw [← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
  have hrpow : (1 / p - 1) ^ (1 - δ) * (1 / p) ^ δ = (1 - p) ^ (1 - δ) / p := by
    rw [hdiv, Real.div_rpow h1p.le hp0.le (1 - δ), one_div, Real.inv_rpow hp0.le]
    calc (1 - p) ^ (1 - δ) / p ^ (1 - δ) * (p ^ δ)⁻¹
        = (1 - p) ^ (1 - δ) / (p ^ (1 - δ) * p ^ δ) := by ring
      _ = (1 - p) ^ (1 - δ) / p := by rw [hp_sum]
  have hexp_arg : p * A / (1 - p) ^ (1 - δ) = A / ((1 - p) ^ (1 - δ) / p) := by
    field_simp [hp0.ne']
  rw [alohaMeanDelay_def, fhmaMeanDelayCont_apply, zero_div, add_zero, hrpow, Real.exp_add,
    hexp_arg]
  ring

private lemma hasDerivAt_alohaMeanDelay_of_fhma {p δ A B d : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf : HasDerivAt (fun x ↦ fhmaMeanDelayCont x δ A 0) d (1 / p)) :
    HasDerivAt (fun q ↦ alohaMeanDelay q δ A B) (Real.exp B * (d * -(p ^ 2)⁻¹)) p := by
  have hinv : HasDerivAt (fun q : ℝ ↦ 1 / q) (-(p ^ 2)⁻¹) p := by
    simpa only [one_div] using hasDerivAt_inv hp0.ne'
  have hcomp : HasDerivAt (fun q ↦ Real.exp B * fhmaMeanDelayCont (1 / q) δ A 0)
      (Real.exp B * (d * -(p ^ 2)⁻¹)) p :=
    (hf.comp p hinv).const_mul (Real.exp B)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with q hq
  exact alohaMeanDelay_eq_exp_mul_fhmaMeanDelayCont hq.1 hq.2

/-- Theorem 6 (Eq. 39, `paper.tex:796–801`): for `0 < δ < 1`, `0 < A`, and any `B : ℝ`,
`alohaMeanDelay · δ A B` has a unique stationary point / global minimizer `p_opt ∈ (0, 1)`, which
satisfies `1 / (A + 2) < p_opt < 1 / A`. -/
public theorem thm_aloha_opt_prob_bounds {δ A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A)
    (B : ℝ) :
    ∃! p_opt : ℝ, p_opt ∈ Ioo (0 : ℝ) 1 ∧
      HasDerivAt (fun p ↦ alohaMeanDelay p δ A B) 0 p_opt ∧
      StrictAntiOn (fun p ↦ alohaMeanDelay p δ A B) (Ioc 0 p_opt) ∧
      StrictMonoOn (fun p ↦ alohaMeanDelay p δ A B) (Ico p_opt 1) ∧
      (1 / (A + 2) < p_opt ∧ p_opt < 1 / A) := by
  obtain ⟨x_opt, ⟨hx_opt, hderiv_x, hanti_x, hmono_x⟩, _⟩ :=
    existsUnique_stationary_fhmaMeanDelayCont hδ0 hδ1 hA le_rfl
  have hx_bounds := thm_fhma_opt_subbands_bounds_cont hδ0 hδ1 hA le_rfl hx_opt
    (Or.inl hderiv_x.deriv)
  rw [add_zero] at hx_bounds
  have hx_pos : 0 < x_opt := zero_lt_one.trans hx_opt
  let p_opt : ℝ := 1 / x_opt
  have hp_pos : 0 < p_opt := one_div_pos.mpr hx_pos
  have hp_lt1 : p_opt < 1 := (div_lt_one hx_pos).mpr (by linarith)
  have hinv_p : 1 / p_opt = x_opt := one_div_one_div x_opt
  have hderiv_p : HasDerivAt (fun p ↦ alohaMeanDelay p δ A B) 0 p_opt := by
    have h := hasDerivAt_alohaMeanDelay_of_fhma (B := B) hp_pos hp_lt1 (hinv_p.symm ▸ hderiv_x)
    simpa using h
  have hanti_p : StrictAntiOn (fun p ↦ alohaMeanDelay p δ A B) (Ioc 0 p_opt) := by
    intro p hp q hq hpq
    have hp1 : p < 1 := hp.2.trans_lt hp_lt1
    have hq1 : q < 1 := hq.2.trans_lt hp_lt1
    dsimp only
    rw [alohaMeanDelay_eq_exp_mul_fhmaMeanDelayCont hp.1 hp1,
      alohaMeanDelay_eq_exp_mul_fhmaMeanDelayCont hq.1 hq1]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos B)
    have hxq : x_opt ≤ 1 / q := by rw [← hinv_p]; exact one_div_le_one_div_of_le hq.1 hq.2
    have hxp : x_opt ≤ 1 / p := by rw [← hinv_p]; exact one_div_le_one_div_of_le hp.1 hp.2
    exact hmono_x hxq hxp (one_div_lt_one_div_of_lt hp.1 hpq)
  have hmono_p : StrictMonoOn (fun p ↦ alohaMeanDelay p δ A B) (Ico p_opt 1) := by
    intro p hp q hq hpq
    have hp0 : 0 < p := hp_pos.trans_le hp.1
    have hq0 : 0 < q := hp_pos.trans_le hq.1
    dsimp only
    rw [alohaMeanDelay_eq_exp_mul_fhmaMeanDelayCont hp0 hp.2,
      alohaMeanDelay_eq_exp_mul_fhmaMeanDelayCont hq0 hq.2]
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos B)
    have hq_gt1 : 1 < 1 / q := (one_lt_div hq0).mpr hq.2
    have hp_gt1 : 1 < 1 / p := (one_lt_div hp0).mpr hp.2
    have hqx : 1 / q ≤ x_opt := by rw [← hinv_p]; exact one_div_le_one_div_of_le hp_pos hq.1
    have hpx : 1 / p ≤ x_opt := by rw [← hinv_p]; exact one_div_le_one_div_of_le hp_pos hp.1
    exact hanti_x ⟨hq_gt1, hqx⟩ ⟨hp_gt1, hpx⟩ (one_div_lt_one_div_of_lt hp0 hpq)
  have hp_bounds : 1 / (A + 2) < p_opt ∧ p_opt < 1 / A :=
    ⟨one_div_lt_one_div_of_lt hx_pos hx_bounds.2, one_div_lt_one_div_of_lt hA hx_bounds.1⟩
  refine ⟨p_opt, ⟨⟨hp_pos, hp_lt1⟩, hderiv_p, hanti_p, hmono_p, hp_bounds⟩, ?_⟩
  rintro q ⟨hq_mem, hderiv_q, -, -, -⟩
  have hxq_gt1 : 1 < 1 / q := (one_lt_div hq_mem.1).mpr hq_mem.2
  have hex_d := hasDerivAt_fhmaMeanDelayCont hxq_gt1 δ A 0
  have hq_comp := hasDerivAt_alohaMeanDelay_of_fhma (B := B) hq_mem.1 hq_mem.2 hex_d
  have h0 := hq_comp.unique hderiv_q
  have hd0 : (1 - (A * ((1 / q) / ((1 / q) - 1)) ^ (1 - δ) * ((1 / q) - δ) /
      ((1 / q) - 1) + 0) / (1 / q)) *
      Real.exp (A / (((1 / q) - 1) ^ (1 - δ) * (1 / q) ^ δ) + 0 / (1 / q)) = 0 := by
    have hne1 : Real.exp B ≠ 0 := Real.exp_ne_zero B
    have hne2 : -(q ^ 2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (sq_pos_of_pos hq_mem.1).ne')
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne1)).resolve_right hne2
  have hex_0 : HasDerivAt (fun x ↦ fhmaMeanDelayCont x δ A 0) 0 (1 / q) := by
    simpa only [hd0] using hex_d
  have hx_eq : 1 / q = x_opt := by
    by_contra! hne
    have hst := fhmaDerivFactor_strictMonoOn hδ0 hδ1 hA.le le_rfl (by linarith)
    have hroot_q : fhmaDerivFactor (1 / q) δ A 0 = 0 := by
      have h := (hasDerivAt_fhmaMeanDelayCont hxq_gt1 δ A 0).unique hex_0
      exact (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)
    have hroot_x : fhmaDerivFactor x_opt δ A 0 = 0 := by
      have h := (hasDerivAt_fhmaMeanDelayCont hx_opt δ A 0).unique hderiv_x
      exact (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)
    exact hne (hst.injOn hxq_gt1 hx_opt (hroot_q.trans hroot_x.symm))
  exact (one_div_one_div q).symm.trans (by rw [hx_eq])

/-! ### 3. Section V-A: Optimal SINR threshold `θ_opt` for FHMA -/

/-- Normalized FHMA mean local delay `D(N) / log₂(1 + θ)` (Section V). -/
@[expose] public def fhmaNormMeanDelay (N : ℕ) (δ A B θ : ℝ) : ℝ :=
  fhmaMeanDelay N δ A B / spectralEfficiency θ

/-- Unapplied definitional equation for `fhmaNormMeanDelay`. -/
public theorem fhmaNormMeanDelay_def (N : ℕ) (δ A B : ℝ) :
    (fun θ ↦ fhmaNormMeanDelay N δ A B θ) =
      fun θ ↦ fhmaMeanDelay N δ A B / spectralEfficiency θ :=
  rfl

/-- Pointwise evaluation of `fhmaNormMeanDelay`. -/
@[simp, grind =]
public theorem fhmaNormMeanDelay_apply (N : ℕ) (δ A B θ : ℝ) :
    fhmaNormMeanDelay N δ A B θ = fhmaMeanDelay N δ A B / spectralEfficiency θ :=
  rfl

/-- Normalized ALOHA mean local delay `D̃(p) / log₂(1 + θ)` (Section V). -/
@[expose] public def alohaNormMeanDelay (p δ A B θ : ℝ) : ℝ :=
  alohaMeanDelay p δ A B / spectralEfficiency θ

/-- Unapplied definitional equation for `alohaNormMeanDelay`. -/
public theorem alohaNormMeanDelay_def (p δ A B : ℝ) :
    (fun θ ↦ alohaNormMeanDelay p δ A B θ) =
      fun θ ↦ alohaMeanDelay p δ A B / spectralEfficiency θ :=
  rfl

/-- Pointwise evaluation of `alohaNormMeanDelay`. -/
@[simp, grind =]
public theorem alohaNormMeanDelay_apply (p δ A B θ : ℝ) :
    alohaNormMeanDelay p δ A B θ = alohaMeanDelay p δ A B / spectralEfficiency θ :=
  rfl

private lemma noiseLimitedKernel_min {c : ℝ} (hc : 0 < c) :
    let θ_opt := Real.exp (Real.lambertW (1 / c)) - 1
    0 < θ_opt ∧
      ∀ θ : ℝ, 0 < θ → θ ≠ θ_opt →
        Real.exp (c * θ_opt) / Real.log (1 + θ_opt) < Real.exp (c * θ) / Real.log (1 + θ) := by
  intro θ_opt
  have hc_inv : 0 < 1 / c := one_div_pos.mpr hc
  have hW_pos : 0 < Real.lambertW (1 / c) := Real.lambertW_pos hc_inv
  have hθ_opt_pos : 0 < θ_opt := by
    dsimp [θ_opt]
    linarith [Real.one_lt_exp_iff.mpr hW_pos]
  let L : ℝ → ℝ := fun θ ↦ c * θ - Real.log (Real.log (1 + θ))
  have hL_exp : ∀ {θ : ℝ}, 0 < θ →
      Real.exp (c * θ) / Real.log (1 + θ) = Real.exp (L θ) := fun {θ} hθ ↦ by
    have hlog_pos : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
    rw [Real.exp_sub, Real.exp_log hlog_pos]
  have hL_deriv : ∀ {θ : ℝ}, 0 < θ →
      HasDerivAt L (c - 1 / ((1 + θ) * Real.log (1 + θ))) θ := fun {θ} hθ ↦ by
    have h1θ : 0 < 1 + θ := by linarith
    have hlog_pos : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 θ := (hasDerivAt_id θ).const_add 1
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + θ)) θ := hadd.log h1θ.ne'
    have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.log (1 + t)))
        ((1 / (1 + θ)) / Real.log (1 + θ)) θ := hlog1.log hlog_pos.ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) (c * 1) θ := (hasDerivAt_id θ).const_mul c
    convert hlin.sub hlog2 using 1
    field_simp [h1θ.ne', hlog_pos.ne']
  have hL_cont : ContinuousOn L (Ioi 0) := fun t ht ↦
    (hL_deriv ht).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun θ ↦ (1 + θ) * Real.log (1 + θ)
  have hg_mono : StrictMonoOn g (Ioi 0) := by
    intro a ha b hb hab
    have ha0 : 0 < a := mem_Ioi.mp ha
    have hb0 : 0 < b := mem_Ioi.mp hb
    have h1a : 0 < 1 + a := by linarith
    have hloga : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
    have hlogb : Real.log (1 + a) < Real.log (1 + b) := Real.log_lt_log h1a (by linarith)
    exact mul_lt_mul'' (by linarith) hlogb h1a.le hloga.le
  have hg_opt : g θ_opt = 1 / c := by
    dsimp [g, θ_opt]
    have h1 : 1 + (Real.exp (Real.lambertW (1 / c)) - 1) = Real.exp (Real.lambertW (1 / c)) := by
      ring
    rw [h1, Real.log_exp, mul_comm]
    exact Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have hanti : StrictAntiOn L (Ioc 0 θ_opt) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 θ_opt)
      (hL_cont.mono fun t ht ↦ ht.1) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hL_deriv ht.1).deriv]
    have hgt : g t < 1 / c := by rw [← hg_opt]; exact hg_mono ht.1 hθ_opt_pos ht.2
    have hgp : 0 < g t := mul_pos (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1]))
    have hinv : c < 1 / g t := (lt_div_iff₀ hgp).mpr (by
      calc c * g t < c * (1 / c) := mul_lt_mul_of_pos_left hgt hc
        _ = 1 := mul_one_div_cancel hc.ne')
    change c - 1 / g t < 0
    linarith
  have hmono : StrictMonoOn L (Ici θ_opt) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici θ_opt)
      (hL_cont.mono fun t ht ↦ hθ_opt_pos.trans_le ht) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hL_deriv (hθ_opt_pos.trans ht)).deriv]
    have hgt : 1 / c < g t := by rw [← hg_opt]; exact hg_mono hθ_opt_pos (hθ_opt_pos.trans ht) ht
    have hgp : 0 < g t :=
      mul_pos (by linarith [hθ_opt_pos.trans ht]) (Real.log_pos (by linarith [hθ_opt_pos.trans ht]))
    have hinv : 1 / g t < c := (div_lt_iff₀ hgp).mpr (by
      calc 1 = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
        _ < c * g t := mul_lt_mul_of_pos_left hgt hc)
    change 0 < c - 1 / g t
    linarith
  refine ⟨hθ_opt_pos, fun θ hθ hne ↦ ?_⟩
  rw [hL_exp hθ_opt_pos, hL_exp hθ, Real.exp_lt_exp]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hθ, hlt.le⟩ ⟨hθ_opt_pos, le_rfl⟩ hlt
  · exact hmono le_rfl hgt.le hgt

/-- Theorem 7 (noise-limited regime, Eq. 40, `paper.tex:822–828`): for `1 ≤ N`, `0 < r₀`, `0 < W`,
`0 < N₀`, `θ_opt = exp(W₀(N / (r₀^α W N₀))) - 1` satisfies `0 < θ_opt` and uniquely minimizes the
normalized FHMA mean delay `D(N) / log₂(1 + θ)` over `θ ∈ (0, ∞)`. -/
public theorem thm_fhma_opt_threshold_noise_limited {N : ℕ} (hN : 1 ≤ N)
    {δ α r₀ W N₀ : ℝ} (hr₀ : 0 < r₀) (hW : 0 < W) (hN₀ : 0 < N₀) :
    let θ_opt := Real.exp (Real.lambertW ((N : ℝ) / (r₀ ^ α * W * N₀))) - 1
    0 < θ_opt ∧
      ∀ θ : ℝ, 0 < θ → θ ≠ θ_opt →
        fhmaMeanDelay N δ 0 (θ_opt * r₀ ^ α * W * N₀) / spectralEfficiency θ_opt <
          fhmaMeanDelay N δ 0 (θ * r₀ ^ α * W * N₀) / spectralEfficiency θ := by
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : ℝ := r₀ ^ α * W * N₀ / (N : ℝ)
  have hc : 0 < c := by positivity
  have hc_inv : 1 / c = (N : ℝ) / (r₀ ^ α * W * N₀) := by
    dsimp [c]
    field_simp [hNp.ne']
  have hker := noiseLimitedKernel_min hc
  rw [hc_inv] at hker
  refine ⟨hker.1, fun θ hθ hne ↦ ?_⟩
  have hrew : ∀ t : ℝ, fhmaMeanDelay N δ 0 (t * r₀ ^ α * W * N₀) / spectralEfficiency t =
      ((N : ℝ) * Real.log 2) * (Real.exp (c * t) / Real.log (1 + t)) := fun t ↦ by
    rw [fhmaMeanDelay_def, spectralEfficiency_eq_log_div_log_two, zero_div, zero_add,
      div_div_eq_mul_div]
    have hmul : t * r₀ ^ α * W * N₀ / (N : ℝ) = c * t := by dsimp [c]; ring
    rw [hmul]
    ring
  rw [hrew _, hrew _]
  exact mul_lt_mul_of_pos_left (hker.2 θ hθ hne) (mul_pos hNp (Real.log_pos (by norm_num)))

private lemma intfLimitedKernel_min {δ b₁ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hb₁ : 0 < b₁) :
    let b₀ := δ * b₁
    ∃ θ_opt : ℝ, 0 < θ_opt ∧
      HasDerivAt (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) 0 θ_opt ∧
      StrictAntiOn (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) (Ioc 0 θ_opt) ∧
      StrictMonoOn (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) (Ici θ_opt) ∧
      (b₀ ^ (-1 / (δ + 1)) - 1 < θ_opt ∧ θ_opt < b₀ ^ (-1 / δ)) ∧
      (∀ y : ℝ, 0 < y →
        HasDerivAt (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) 0 y → y = θ_opt) := by
  intro b₀
  have hb₀ : 0 < b₀ := mul_pos hδ0 hb₁
  let L : ℝ → ℝ := fun θ ↦ b₁ * θ ^ δ - Real.log (Real.log (1 + θ))
  let l : ℝ → ℝ := fun θ ↦ θ ^ (δ - 1) * (1 + θ) * Real.log (1 + θ)
  have hL_exp : ∀ {θ : ℝ}, 0 < θ →
      Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ) = Real.exp (L θ) := fun {θ} hθ ↦ by
    have hlog_pos : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
    rw [Real.exp_sub, Real.exp_log hlog_pos]
  have hL_deriv : ∀ {θ : ℝ}, 0 < θ →
      HasDerivAt L (b₀ * θ ^ (δ - 1) - 1 / ((1 + θ) * Real.log (1 + θ))) θ := fun {θ} hθ ↦ by
    have h1θ : 0 < 1 + θ := by linarith
    have hlog_pos : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
    have hp : HasDerivAt (fun t : ℝ ↦ b₁ * t ^ δ) (b₁ * (δ * θ ^ (δ - 1))) θ :=
      (Real.hasDerivAt_rpow_const (Or.inl hθ.ne')).const_mul b₁
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 θ := (hasDerivAt_id θ).const_add 1
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + θ)) θ := hadd.log h1θ.ne'
    have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.log (1 + t)))
        ((1 / (1 + θ)) / Real.log (1 + θ)) θ := hlog1.log hlog_pos.ne'
    convert hp.sub hlog2 using 1
    dsimp [b₀]
    field_simp [h1θ.ne', hlog_pos.ne']
  have hl_deriv : ∀ {θ : ℝ}, 0 < θ →
      HasDerivAt l
        (((δ - 1) * θ ^ (δ - 2) + δ * θ ^ (δ - 1)) * Real.log (1 + θ) + θ ^ (δ - 1)) θ := by
    intro θ hθ
    have h1θ : 0 < 1 + θ := by linarith
    have hlog_pos : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
    have hl_eq : (fun t : ℝ ↦ l t) =ᶠ[𝓝 θ]
        fun t ↦ (t ^ (δ - 1) + t ^ δ) * Real.log (1 + t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hθ] with t ht
      dsimp [l]
      have hpow : t ^ (δ - 1) * t = t ^ δ := by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
      calc t ^ (δ - 1) * (1 + t) * Real.log (1 + t)
          = (t ^ (δ - 1) + t ^ (δ - 1) * t) * Real.log (1 + t) := by ring
        _ = (t ^ (δ - 1) + t ^ δ) * Real.log (1 + t) := by rw [hpow]
    have hsum : HasDerivAt (fun t : ℝ ↦ t ^ (δ - 1) + t ^ δ)
        ((δ - 1) * θ ^ (δ - 1 - 1) + δ * θ ^ (δ - 1)) θ :=
      (Real.hasDerivAt_rpow_const (Or.inl hθ.ne')).add
        (Real.hasDerivAt_rpow_const (Or.inl hθ.ne'))
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 θ := (hasDerivAt_id θ).const_add 1
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + θ)) θ := hadd.log h1θ.ne'
    have hprod := (hsum.mul hlog1).congr_of_eventuallyEq hl_eq
    refine hprod.congr_deriv ?_
    have hexp1 : δ - 1 - 1 = δ - 2 := by ring
    have hpow : θ ^ (δ - 1) * θ = θ ^ δ := by
      rw [← Real.rpow_add_one hθ.ne', sub_add_cancel]
    have hfac : (θ ^ (δ - 1) + θ ^ δ) * (1 / (1 + θ)) = θ ^ (δ - 1) := by
      rw [← hpow]
      field_simp [h1θ.ne']
    rw [hexp1, hfac]
  have hl_mono : StrictMonoOn l (Ioi 0) := by
    have hl_cont : ContinuousOn l (Ioi 0) := fun t ht ↦
      (hl_deriv ht).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hl_cont fun θ hθ ↦ ?_
    rw [interior_Ioi] at hθ
    have hθ0 : 0 < θ := mem_Ioi.mp hθ
    rw [(hl_deriv hθ0).deriv]
    have hθ_pow : 0 < θ ^ (δ - 1) := Real.rpow_pos_of_pos hθ0 _
    have hlog_pos : 0 < Real.log (1 + θ) := Real.log_pos (by linarith)
    rcases le_or_gt 0 ((δ - 1) * θ ^ (δ - 2) + δ * θ ^ (δ - 1)) with hnn | hneg
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hnn hlog_pos.le) hθ_pow
    · have hlog_lt : Real.log (1 + θ) < θ := by
        have h := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + θ) (by linarith)
        linarith
      have hmul : ((δ - 1) * θ ^ (δ - 2) + δ * θ ^ (δ - 1)) * θ <
          ((δ - 1) * θ ^ (δ - 2) + δ * θ ^ (δ - 1)) * Real.log (1 + θ) :=
        mul_lt_mul_of_neg_left hlog_lt hneg
      have hpow2 : θ ^ (δ - 2) * θ = θ ^ (δ - 1) := by
        rw [← Real.rpow_add_one hθ0.ne', show δ - 2 + 1 = δ - 1 by ring]
      have hlin : ((δ - 1) * θ ^ (δ - 2) + δ * θ ^ (δ - 1)) * θ + θ ^ (δ - 1) =
          δ * θ ^ (δ - 1) + δ * θ ^ δ := by
        have hpow1 : θ ^ (δ - 1) * θ = θ ^ δ := by
          rw [← Real.rpow_add_one hθ0.ne', sub_add_cancel]
        calc ((δ - 1) * θ ^ (δ - 2) + δ * θ ^ (δ - 1)) * θ + θ ^ (δ - 1)
            = (δ - 1) * (θ ^ (δ - 2) * θ) + δ * (θ ^ (δ - 1) * θ) + θ ^ (δ - 1) := by ring
          _ = (δ - 1) * θ ^ (δ - 1) + δ * θ ^ δ + θ ^ (δ - 1) := by rw [hpow2, hpow1]
          _ = δ * θ ^ (δ - 1) + δ * θ ^ δ := by ring
      have hpos : 0 < δ * θ ^ (δ - 1) + δ * θ ^ δ := by
        have := Real.rpow_pos_of_pos hθ0 δ
        positivity
      linarith
  have hl_low : ∀ {θ : ℝ}, 0 < θ → θ ^ δ < l θ := fun {θ} hθ ↦ by
    have h1θ : 0 < 1 + θ := by linarith
    have hinv_lt : Real.log ((1 + θ)⁻¹) < (1 + θ)⁻¹ - 1 :=
      Real.log_lt_sub_one_of_pos (inv_pos.mpr h1θ) (by
        intro h
        have : 1 + θ = 1 := inv_eq_one.mp h
        linarith)
    rw [Real.log_inv] at hinv_lt
    have hlog_gt : θ / (1 + θ) < Real.log (1 + θ) := by
      have heq : 1 - (1 + θ)⁻¹ = θ / (1 + θ) := by field_simp [h1θ.ne']; ring
      linarith
    have hpow : θ ^ (δ - 1) * θ = θ ^ δ := by
      rw [← Real.rpow_add_one hθ.ne', sub_add_cancel]
    have hfac : θ ^ (δ - 1) * (1 + θ) * (θ / (1 + θ)) = θ ^ δ := by
      rw [← hpow]; field_simp [h1θ.ne']
    calc θ ^ δ = θ ^ (δ - 1) * (1 + θ) * (θ / (1 + θ)) := hfac.symm
      _ < l θ := mul_lt_mul_of_pos_left hlog_gt (mul_pos (Real.rpow_pos_of_pos hθ _) h1θ)
  have hl_high : ∀ {θ : ℝ}, 0 < θ → l θ < θ ^ δ * (1 + θ) := fun {θ} hθ ↦ by
    have h1θ : 0 < 1 + θ := by linarith
    have hlog_lt : Real.log (1 + θ) < θ := by
      have h := Real.log_lt_sub_one_of_pos h1θ (by linarith)
      linarith
    have hpow : θ ^ (δ - 1) * θ = θ ^ δ := by
      rw [← Real.rpow_add_one hθ.ne', sub_add_cancel]
    have hfac : θ ^ (δ - 1) * (1 + θ) * θ = θ ^ δ * (1 + θ) := by
      rw [← hpow]; ring
    calc l θ < θ ^ (δ - 1) * (1 + θ) * θ :=
          mul_lt_mul_of_pos_left hlog_lt (mul_pos (Real.rpow_pos_of_pos hθ _) h1θ)
      _ = θ ^ δ * (1 + θ) := hfac
  let θ₁ : ℝ := min 1 ((1 / (2 * b₀)) ^ (1 / δ)) / 2
  have hθ₁_pos : 0 < θ₁ := by
    dsimp [θ₁]
    exact half_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _))
  have hl_θ₁ : l θ₁ < 1 / b₀ := by
    have hθ₁_lt1 : θ₁ < 1 := by
      have : θ₁ ≤ 1 / 2 := by dsimp [θ₁]; linarith [min_le_left 1 ((1 / (2 * b₀)) ^ (1 / δ))]
      linarith
    have hθ₁_lt_b : θ₁ < (1 / (2 * b₀)) ^ (1 / δ) := by
      have hle : θ₁ ≤ ((1 / (2 * b₀)) ^ (1 / δ)) / 2 := by
        dsimp [θ₁]; linarith [min_le_right 1 ((1 / (2 * b₀)) ^ (1 / δ))]
      have hpos : 0 < (1 / (2 * b₀)) ^ (1 / δ) := Real.rpow_pos_of_pos (by positivity) _
      linarith
    have hpow_lt : θ₁ ^ δ < 1 / (2 * b₀) := by
      have h := Real.rpow_lt_rpow hθ₁_pos.le hθ₁_lt_b hδ0
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at h
    calc l θ₁ < θ₁ ^ δ * (1 + θ₁) := hl_high hθ₁_pos
      _ < (1 / (2 * b₀)) * 2 := mul_lt_mul'' hpow_lt (by linarith) (by positivity) (by linarith)
      _ = 1 / b₀ := by field_simp [hb₀.ne']
  let θ₂ : ℝ := b₀ ^ (-1 / δ)
  have hθ₂_pos : 0 < θ₂ := Real.rpow_pos_of_pos hb₀ _
  have hl_θ₂ : 1 / b₀ < l θ₂ := by
    have hpow_eq : θ₂ ^ δ = 1 / b₀ := by
      dsimp [θ₂]
      rw [← Real.rpow_mul hb₀.le, show (-1 / δ) * δ = -1 by field_simp [hδ0.ne'],
        Real.rpow_neg_one, one_div]
    rw [← hpow_eq]
    exact hl_low hθ₂_pos
  have hθ₁₂ : θ₁ ≤ θ₂ := by
    by_contra! hgt
    have := hl_mono hθ₂_pos hθ₁_pos hgt
    linarith
  have hl_cont : ContinuousOn l (Icc θ₁ θ₂) := fun t ht ↦
    (hl_deriv (hθ₁_pos.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨θ_opt, hθ_mem, hθ_root⟩ :=
    intermediate_value_Icc hθ₁₂ hl_cont ⟨hl_θ₁.le, hl_θ₂.le⟩
  have hθ_opt_pos : 0 < θ_opt := hθ₁_pos.trans_le hθ_mem.1
  have hL_deriv_fac : ∀ {θ : ℝ}, 0 < θ →
      b₀ * θ ^ (δ - 1) - 1 / ((1 + θ) * Real.log (1 + θ)) =
        θ ^ (δ - 1) * (b₀ - 1 / l θ) := fun {θ} hθ ↦ by
    have hpow_ne : θ ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
    dsimp [l]
    field_simp [hpow_ne]
  have hl_pos : ∀ {θ : ℝ}, 0 < θ → 0 < l θ := fun {θ} hθ ↦
    mul_pos (mul_pos (Real.rpow_pos_of_pos hθ _) (by linarith)) (Real.log_pos (by linarith))
  have hL_zero : HasDerivAt L 0 θ_opt := by
    convert hL_deriv hθ_opt_pos using 1
    rw [hL_deriv_fac hθ_opt_pos, hθ_root, one_div_one_div, sub_self, mul_zero]
  have hf_deriv : ∀ {θ : ℝ}, 0 < θ →
      HasDerivAt (fun t ↦ Real.exp (b₁ * t ^ δ) / Real.log (1 + t))
        (Real.exp (L θ) * (θ ^ (δ - 1) * (b₀ - 1 / l θ))) θ := fun {θ} hθ ↦ by
    have hcomp := (hL_deriv hθ).exp.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hθ] with t ht
      exact hL_exp ht)
    convert hcomp using 1
    rw [hL_deriv_fac hθ, mul_comm]
  have hf_zero : HasDerivAt (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) 0 θ_opt := by
    convert hf_deriv hθ_opt_pos using 1
    rw [hθ_root, one_div_one_div, sub_self, mul_zero, mul_zero]
  have hL_cont : ContinuousOn L (Ioi 0) := fun t ht ↦
    (hL_deriv ht).continuousAt.continuousWithinAt
  have hL_anti : StrictAntiOn L (Ioc 0 θ_opt) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 θ_opt)
      (hL_cont.mono fun t ht ↦ ht.1) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hL_deriv ht.1).deriv, hL_deriv_fac ht.1]
    have hlt : l t < 1 / b₀ := by rw [← hθ_root]; exact hl_mono ht.1 hθ_opt_pos ht.2
    have hinv : b₀ < 1 / l t := (lt_div_iff₀ (hl_pos ht.1)).mpr (by
      calc b₀ * l t < b₀ * (1 / b₀) := mul_lt_mul_of_pos_left hlt hb₀
        _ = 1 := mul_one_div_cancel hb₀.ne')
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht.1 _) (by linarith)
  have hL_mono : StrictMonoOn L (Ici θ_opt) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici θ_opt)
      (hL_cont.mono fun t ht ↦ hθ_opt_pos.trans_le ht) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hL_deriv (hθ_opt_pos.trans ht)).deriv, hL_deriv_fac (hθ_opt_pos.trans ht)]
    have hgt : 1 / b₀ < l t := by
      rw [← hθ_root]; exact hl_mono hθ_opt_pos (hθ_opt_pos.trans ht) ht
    have hinv : 1 / l t < b₀ := (div_lt_iff₀ (hl_pos (hθ_opt_pos.trans ht))).mpr (by
      calc 1 = b₀ * (1 / b₀) := (mul_one_div_cancel hb₀.ne').symm
        _ < b₀ * l t := mul_lt_mul_of_pos_left hgt hb₀)
    exact mul_pos (Real.rpow_pos_of_pos (hθ_opt_pos.trans ht) _) (by linarith)
  have hf_anti : StrictAntiOn (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) (Ioc 0 θ_opt) := by
    intro a ha b hb hab
    dsimp only
    rw [hL_exp ha.1, hL_exp hb.1, Real.exp_lt_exp]
    exact hL_anti ha hb hab
  have hf_mono : StrictMonoOn (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) (Ici θ_opt) := by
    intro a ha b hb hab
    dsimp only
    rw [hL_exp (hθ_opt_pos.trans_le ha), hL_exp (hθ_opt_pos.trans_le hb), Real.exp_lt_exp]
    exact hL_mono ha hb hab
  have hbounds : b₀ ^ (-1 / (δ + 1)) - 1 < θ_opt ∧ θ_opt < b₀ ^ (-1 / δ) := by
    constructor
    · have h1 : θ_opt ^ δ < (1 + θ_opt) ^ δ :=
        Real.rpow_lt_rpow hθ_opt_pos.le (by linarith) hδ0
      have h2 : l θ_opt < (1 + θ_opt) ^ (δ + 1) := by
        calc l θ_opt < θ_opt ^ δ * (1 + θ_opt) := hl_high hθ_opt_pos
          _ < (1 + θ_opt) ^ δ * (1 + θ_opt) :=
              mul_lt_mul_of_pos_right h1 (by linarith)
          _ = (1 + θ_opt) ^ (δ + 1) := by
              rw [Real.rpow_add_one (by linarith)]
      rw [hθ_root] at h2
      have h3 : (1 / b₀) ^ (1 / (δ + 1)) < ((1 + θ_opt) ^ (δ + 1)) ^ (1 / (δ + 1)) :=
        Real.rpow_lt_rpow (by positivity) h2 (one_div_pos.mpr (by linarith))
      rw [← Real.rpow_mul (by linarith), mul_one_div_cancel (by linarith), Real.rpow_one,
        one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hb₀.le, neg_one_mul, ← neg_div] at h3
      linarith
    · have h1 : θ_opt ^ δ < 1 / b₀ := by rw [← hθ_root]; exact hl_low hθ_opt_pos
      have h2 : (θ_opt ^ δ) ^ (1 / δ) < (1 / b₀) ^ (1 / δ) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hθ_opt_pos.le _) h1 (one_div_pos.mpr hδ0)
      rw [← Real.rpow_mul hθ_opt_pos.le, mul_one_div_cancel hδ0.ne', Real.rpow_one,
        one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hb₀.le, neg_one_mul, ← neg_div] at h2
      exact h2
  exact ⟨θ_opt, hθ_opt_pos, hf_zero, hf_anti, hf_mono, hbounds, fun y hy_pos hy_zero ↦ by
    have heq0 := (hf_deriv hy_pos).unique hy_zero
    have hy_fac : b₀ - 1 / l y = 0 := by
      have hexp_ne : Real.exp (L y) ≠ 0 := Real.exp_ne_zero _
      have hpow_ne : y ^ (δ - 1) ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hexp_ne)).resolve_left hpow_ne
    have hl_y : l y = 1 / b₀ := by
      have h1 : 1 / l y = b₀ := by linarith
      calc l y = 1 / (1 / l y) := (one_div_one_div _).symm
        _ = 1 / b₀ := by rw [h1]
    exact hl_mono.injOn hy_pos hθ_opt_pos (hl_y.trans hθ_root.symm)⟩

/-- Theorem 7 (interference-limited regime, Eq. 41, `paper.tex:829–834`): for `2 ≤ N`,
`0 < δ < 1`, `0 < lam`, `0 < r₀`, the normalized FHMA mean delay `D(N) / log₂(1 + θ)` has a unique
stationary point / global minimizer `θ_opt > 0` on `(0, ∞)` satisfying
`b₀ ^ (-1 / (δ + 1)) - 1 < θ_opt < b₀ ^ (-1 / δ)`. -/
public theorem thm_fhma_opt_threshold_interference_limited {d N : ℕ} (hN : 2 ≤ N)
    {δ lam r₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam : 0 < lam) (hr₀ : 0 < r₀) :
    let C_A := lam * unitBallVolume d * r₀ ^ d * sincFactor δ
    let b₀ := lam * unitBallVolume d * r₀ ^ d * δ * sincFactor δ *
      ((N : ℝ) - 1) ^ (δ - 1) * (N : ℝ) ^ (-δ)
    ∃! θ_opt : ℝ, 0 < θ_opt ∧
      HasDerivAt (fun θ ↦ fhmaMeanDelay N δ (θ ^ δ * C_A) 0 / spectralEfficiency θ) 0 θ_opt ∧
      StrictAntiOn (fun θ ↦ fhmaMeanDelay N δ (θ ^ δ * C_A) 0 / spectralEfficiency θ)
        (Ioc 0 θ_opt) ∧
      StrictMonoOn (fun θ ↦ fhmaMeanDelay N δ (θ ^ δ * C_A) 0 / spectralEfficiency θ)
        (Ici θ_opt) ∧
      (b₀ ^ (-1 / (δ + 1)) - 1 < θ_opt ∧ θ_opt < b₀ ^ (-1 / δ)) := by
  intro C_A b₀
  have hNp : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let b₁ : ℝ := C_A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ)
  have hC_A : 0 < C_A := by
    have hv := unitBallVolume_pos d
    have hs := sincFactor_pos hδ0 hδ1
    positivity
  have hb₁ : 0 < b₁ := div_pos hC_A
    (mul_pos (Real.rpow_pos_of_pos hNm1 _) (Real.rpow_pos_of_pos hNp _))
  have hb₀_eq : δ * b₁ = b₀ := by
    dsimp [b₁, b₀, C_A]
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hNm1.le, ← Real.rpow_neg hNp.le, neg_sub]
    ring
  have hrew : (fun θ ↦ fhmaMeanDelay N δ (θ ^ δ * C_A) 0 / spectralEfficiency θ) =
      fun θ ↦ ((N : ℝ) * Real.log 2) * (Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) := by
    ext θ
    rw [fhmaMeanDelay_def, spectralEfficiency_eq_log_div_log_two, zero_div, add_zero,
      div_div_eq_mul_div]
    have harg : θ ^ δ * C_A / (((N : ℝ) - 1) ^ (1 - δ) * (N : ℝ) ^ δ) = b₁ * θ ^ δ := by
      dsimp [b₁]; ring
    rw [harg]
    ring
  have hK : 0 < (N : ℝ) * Real.log 2 := mul_pos hNp (Real.log_pos (by norm_num))
  obtain ⟨θ_opt, hθ_pos, hd, hanti, hmono, hbounds, huniq⟩ :=
    intfLimitedKernel_min hδ0 hδ1 hb₁
  rw [hb₀_eq] at hbounds
  refine ⟨θ_opt, ⟨hθ_pos, ?_, ?_, ?_, hbounds⟩, ?_⟩
  · rw [hrew]
    simpa using hd.const_mul ((N : ℝ) * Real.log 2)
  · intro a ha b hb hab
    rw [hrew]
    exact mul_lt_mul_of_pos_left (hanti ha hb hab) hK
  · intro a ha b hb hab
    rw [hrew]
    exact mul_lt_mul_of_pos_left (hmono ha hb hab) hK
  · rintro y ⟨hy_pos, hy_d, -, -, -⟩
    rw [hrew] at hy_d
    have hy_d' : HasDerivAt (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) 0 y := by
      have hmul : HasDerivAt (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ))
          (((N : ℝ) * Real.log 2)⁻¹ * 0) y :=
        (hy_d.const_mul (((N : ℝ) * Real.log 2)⁻¹)).congr_of_eventuallyEq
          (Eventually.of_forall fun θ ↦ by
            field_simp [hNp.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'])
      rwa [mul_zero] at hmul
    exact huniq y hy_pos hy_d'

/-! ### 4. Section V-B: Optimal SINR threshold `θ_opt` for ALOHA and Eq. (47) erratum -/

/-- Theorem 8 (noise-limited regime, repaired Eq. 47, `paper.tex:878–882`): for `0 < p ≤ 1`,
`0 < r₀`, `0 < W`, `0 < N₀`, `θ_opt = exp(W₀(1 / (r₀^α W N₀))) - 1` satisfies `0 < θ_opt` and
uniquely minimizes the normalized ALOHA mean delay `D̃(p) / log₂(1 + θ)` over `θ ∈ (0, ∞)`. -/
public theorem thm_aloha_opt_threshold_noise_limited {p δ α r₀ W N₀ : ℝ}
    (hp0 : 0 < p) (_hp1 : p ≤ 1) (hr₀ : 0 < r₀) (hW : 0 < W) (hN₀ : 0 < N₀) :
    let θ_opt := Real.exp (Real.lambertW (1 / (r₀ ^ α * W * N₀))) - 1
    0 < θ_opt ∧
      ∀ θ : ℝ, 0 < θ → θ ≠ θ_opt →
        alohaMeanDelay p δ 0 (θ_opt * r₀ ^ α * W * N₀) / spectralEfficiency θ_opt <
          alohaMeanDelay p δ 0 (θ * r₀ ^ α * W * N₀) / spectralEfficiency θ := by
  let c : ℝ := r₀ ^ α * W * N₀
  have hc : 0 < c := by positivity
  have hker := noiseLimitedKernel_min hc
  refine ⟨hker.1, fun θ hθ hne ↦ ?_⟩
  have hrew : ∀ t : ℝ, alohaMeanDelay p δ 0 (t * r₀ ^ α * W * N₀) / spectralEfficiency t =
      ((1 / p) * Real.log 2) * (Real.exp (c * t) / Real.log (1 + t)) := fun t ↦ by
    rw [alohaMeanDelay_def, spectralEfficiency_eq_log_div_log_two, mul_zero, zero_div, zero_add,
      div_div_eq_mul_div]
    have hmul : t * r₀ ^ α * W * N₀ = c * t := by dsimp [c]; ring
    rw [hmul]
    ring
  rw [hrew _, hrew _]
  exact mul_lt_mul_of_pos_left (hker.2 θ hθ hne)
    (mul_pos (one_div_pos.mpr hp0) (Real.log_pos (by norm_num)))

/-- Discrepancy counterexample for Section V-B, Theorem 8, Eq. (47): when `r₀ = 1`, `W = 1`,
`N₀ = 1`, `α = 4`, the paper's transposed formula `W₀(exp(1 / (r₀^α W N₀))) - 1` evaluates to
`0` (where `spectralEfficiency 0 = 0`), whereas the true unique minimizer `exp(W₀(1)) - 1` is
strictly positive. -/
public theorem counterexample_aloha_opt_threshold_eq31 {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let r₀ : ℝ := 1
    let W : ℝ := 1
    let N₀ : ℝ := 1
    let α : ℝ := 4
    let θ_paper := Real.lambertW (Real.exp (1 / (r₀ ^ α * W * N₀))) - 1
    let θ_opt := Real.exp (Real.lambertW (1 / (r₀ ^ α * W * N₀))) - 1
    θ_paper = 0 ∧ spectralEfficiency θ_paper = 0 ∧ 0 < θ_opt ∧ θ_paper ≠ θ_opt ∧
      ∀ θ : ℝ, 0 < θ → θ ≠ θ_opt →
        alohaMeanDelay p δ 0 (θ_opt * r₀ ^ α * W * N₀) / spectralEfficiency θ_opt <
          alohaMeanDelay p δ 0 (θ * r₀ ^ α * W * N₀) / spectralEfficiency θ := by
  intro r₀ W N₀ α θ_paper θ_opt
  have hbase : 1 / (r₀ ^ α * W * N₀) = 1 := by
    dsimp [r₀, W, N₀, α]
    norm_num
  have hpaper : θ_paper = 0 := by
    dsimp [θ_paper]
    rw [hbase, Real.lambertW_exp_one, sub_self]
  have hthm := thm_aloha_opt_threshold_noise_limited (δ := δ) hp0 hp1
    (r₀ := r₀) (W := W) (N₀ := N₀) (α := α) zero_lt_one zero_lt_one zero_lt_one
  refine ⟨hpaper, ?_, hthm.1, ?_, hthm.2⟩
  · rw [hpaper, spectralEfficiency_zero]
  · rw [hpaper]
    exact hthm.1.ne

/-- Theorem 8 (interference-limited regime, Eq. 48, `paper.tex:883–888`): for `0 < p < 1`,
`0 < δ < 1`, `0 < lam`, `0 < r₀`, the normalized ALOHA mean delay `D̃(p) / log₂(1 + θ)` has a
unique stationary point / global minimizer `θ_opt > 0` on `(0, ∞)` satisfying
`b₀ ^ (-1 / (δ + 1)) - 1 < θ_opt < b₀ ^ (-1 / δ)`. -/
public theorem thm_aloha_opt_threshold_interference_limited {d : ℕ}
    {p δ lam r₀ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlam : 0 < lam) (hr₀ : 0 < r₀) :
    let C_A := lam * unitBallVolume d * r₀ ^ d * sincFactor δ
    let b₀ := lam * unitBallVolume d * r₀ ^ d * δ * sincFactor δ * p * (1 - p) ^ (δ - 1)
    ∃! θ_opt : ℝ, 0 < θ_opt ∧
      HasDerivAt (fun θ ↦ alohaMeanDelay p δ (θ ^ δ * C_A) 0 / spectralEfficiency θ) 0 θ_opt ∧
      StrictAntiOn (fun θ ↦ alohaMeanDelay p δ (θ ^ δ * C_A) 0 / spectralEfficiency θ)
        (Ioc 0 θ_opt) ∧
      StrictMonoOn (fun θ ↦ alohaMeanDelay p δ (θ ^ δ * C_A) 0 / spectralEfficiency θ)
        (Ici θ_opt) ∧
      (b₀ ^ (-1 / (δ + 1)) - 1 < θ_opt ∧ θ_opt < b₀ ^ (-1 / δ)) := by
  intro C_A b₀
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  let b₁ : ℝ := p * C_A / (1 - p) ^ (1 - δ)
  have hC_A : 0 < C_A := by
    have hv := unitBallVolume_pos d
    have hs := sincFactor_pos hδ0 hδ1
    positivity
  have hb₁ : 0 < b₁ := div_pos (mul_pos hp0 hC_A) (Real.rpow_pos_of_pos h1p _)
  have hb₀_eq : δ * b₁ = b₀ := by
    dsimp [b₁, b₀, C_A]
    rw [div_eq_mul_inv, ← Real.rpow_neg h1p.le, neg_sub]
    ring
  have hrew : (fun θ ↦ alohaMeanDelay p δ (θ ^ δ * C_A) 0 / spectralEfficiency θ) =
      fun θ ↦ ((1 / p) * Real.log 2) * (Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) := by
    ext θ
    rw [alohaMeanDelay_def, spectralEfficiency_eq_log_div_log_two, add_zero, div_div_eq_mul_div]
    have harg : p * (θ ^ δ * C_A) / (1 - p) ^ (1 - δ) = b₁ * θ ^ δ := by
      dsimp [b₁]; ring
    rw [harg]
    ring
  have hK : 0 < (1 / p) * Real.log 2 :=
    mul_pos (one_div_pos.mpr hp0) (Real.log_pos (by norm_num))
  obtain ⟨θ_opt, hθ_pos, hd, hanti, hmono, hbounds, huniq⟩ :=
    intfLimitedKernel_min hδ0 hδ1 hb₁
  rw [hb₀_eq] at hbounds
  refine ⟨θ_opt, ⟨hθ_pos, ?_, ?_, ?_, hbounds⟩, ?_⟩
  · rw [hrew]
    simpa using hd.const_mul ((1 / p) * Real.log 2)
  · intro a ha b hb hab
    rw [hrew]
    exact mul_lt_mul_of_pos_left (hanti ha hb hab) hK
  · intro a ha b hb hab
    rw [hrew]
    exact mul_lt_mul_of_pos_left (hmono ha hb hab) hK
  · rintro y ⟨hy_pos, hy_d, -, -, -⟩
    rw [hrew] at hy_d
    have hy_d' : HasDerivAt (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ)) 0 y := by
      have hmul : HasDerivAt (fun θ ↦ Real.exp (b₁ * θ ^ δ) / Real.log (1 + θ))
          (((1 / p) * Real.log 2)⁻¹ * 0) y :=
        (hy_d.const_mul (((1 / p) * Real.log 2)⁻¹)).congr_of_eventuallyEq
          (Eventually.of_forall fun θ ↦ by
            field_simp [hp0.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'])
      rwa [mul_zero] at hmul
    exact huniq y hy_pos hy_d'

/-! ### 5. Section VI-B: Cantelli tail bound for the local delay (Eq. 49) -/

/-- One-sided Chebyshev (Cantelli) upper-tail bound (Section VI-B, Eq. 49, `paper.tex:920`) for
any square-integrable local delay random variable `X` with mean `D` and variance `V`. -/
public theorem cantelli_local_delay_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {D V T₀ : ℝ} (hD : P[X] = D) (hV : variance X P = V) (hT₀ : D < T₀) :
    P.real {ω | T₀ ≤ X ω} ≤ V / (V + (T₀ - D) ^ 2) := by
  have hset : {ω | T₀ ≤ X ω} = {ω | P[X] + (T₀ - D) ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hD, add_sub_cancel]
  rw [hset, ← hV]
  exact ProbabilityTheory.measureReal_integral_add_le_variance_div hX (sub_pos.mpr hT₀)

/-- Strict-inequality variant `P.real {ω | T₀ < X ω} ≤ V / (V + (T₀ - D) ^ 2)` of Section VI-B,
Eq. (49) (`paper.tex:920`). -/
public theorem cantelli_local_delay_tail_bound_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {D V T₀ : ℝ} (hD : P[X] = D) (hV : variance X P = V) (hT₀ : D < T₀) :
    P.real {ω | T₀ < X ω} ≤ V / (V + (T₀ - D) ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (cantelli_local_delay_tail_bound hX hD hV hT₀)

/-- Cantelli tail bound (Eq. 49) specialized to FHMA mean `fhmaMeanDelay N δ A B` and variance
`fhmaDelayVariance N δ A B`. -/
public theorem fhma_local_delay_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {N : ℕ} {δ A B T₀ : ℝ} (hD : P[X] = fhmaMeanDelay N δ A B)
    (hV : variance X P = fhmaDelayVariance N δ A B) (hT₀ : fhmaMeanDelay N δ A B < T₀) :
    P.real {ω | T₀ ≤ X ω} ≤
      fhmaDelayVariance N δ A B /
        (fhmaDelayVariance N δ A B + (T₀ - fhmaMeanDelay N δ A B) ^ 2) :=
  cantelli_local_delay_tail_bound hX hD hV hT₀

/-- Cantelli tail bound (Eq. 49) specialized to ALOHA mean `alohaMeanDelay p δ A B` and variance
`alohaDelayVariance p δ A B`. -/
public theorem aloha_local_delay_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {p δ A B T₀ : ℝ} (hD : P[X] = alohaMeanDelay p δ A B)
    (hV : variance X P = alohaDelayVariance p δ A B) (hT₀ : alohaMeanDelay p δ A B < T₀) :
    P.real {ω | T₀ ≤ X ω} ≤
      alohaDelayVariance p δ A B /
        (alohaDelayVariance p δ A B + (T₀ - alohaMeanDelay p δ A B) ^ 2) :=
  cantelli_local_delay_tail_bound hX hD hV hT₀

/-- Direct Cantelli tail bound (Section VI-B, Eq. 49, `paper.tex:920`)
on `fhmaLocalDelayMeasure` for `N ≥ 2` and `T₀ > D(N)` (non-strict threshold). -/
public theorem fhmaLocalDelayMeasure_tail_bound {d N : ℕ} [NeZero d] (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ W N₀ T₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W)
    (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d))
    (hT₀ : fhmaMeanDelay N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀) < T₀) :
    let D := fhmaMeanDelay N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    let V := fhmaDelayVariance N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀).real {n : ℕ | T₀ ≤ (n : ℝ)} ≤
      V / (V + (T₀ - D) ^ 2) := by
  have hm := fhma_mean_local_delay hN lam hdα hr₀ hθ hW hN₀ x₀
  have hv := fhma_local_delay_variance hN lam hdα hr₀ hθ hW hN₀ x₀
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀) :=
    (memLp_two_iff_integrable_sq
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable).mpr hv.1
  exact cantelli_local_delay_tail_bound hmem hm.2 hv.2 hT₀

/-- Direct Cantelli tail bound (Section VI-B, Eq. 49, `paper.tex:920`) on `fhmaLocalDelayMeasure`
for `N ≥ 2` and `T₀ > D(N)` (strict inequality `ℙ{X > T₀}`). -/
public theorem fhmaLocalDelayMeasure_tail_bound_gt {d N : ℕ} [NeZero d] (hN : 2 ≤ N) (lam : ℝ≥0)
    {α r₀ θ W N₀ T₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W)
    (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d))
    (hT₀ : fhmaMeanDelay N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀) < T₀) :
    let D := fhmaMeanDelay N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    let V := fhmaDelayVariance N (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀).real {n : ℕ | T₀ < (n : ℝ)} ≤
      V / (V + (T₀ - D) ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hn ↦ hn.le)).trans
    (fhmaLocalDelayMeasure_tail_bound hN lam hdα hr₀ hθ hW hN₀ x₀ hT₀)

/-- Direct Cantelli tail bound (Section VI-B, Eq. 49, `paper.tex:920`) on `alohaLocalDelayMeasure`
for `0 < p < 1` and `T₀ > D̃(p)`. -/
public theorem alohaLocalDelayMeasure_tail_bound {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ W N₀ p T₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W)
    (hN₀ : 0 ≤ N₀) (hp0 : 0 < p) (hp1 : p < 1) (x₀ : EuclideanSpace ℝ (Fin d))
    (hT₀ : alohaMeanDelay p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀) < T₀) :
    let D := alohaMeanDelay p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    let V := alohaDelayVariance p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀).real {n : ℕ | T₀ ≤ (n : ℝ)} ≤
      V / (V + (T₀ - D) ^ 2) := by
  have hm := aloha_mean_local_delay lam hdα hr₀ hθ hW hN₀ hp0 hp1 x₀
  have hv := aloha_local_delay_variance lam hdα hr₀ hθ hW hN₀ hp0 hp1 x₀
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀) :=
    (memLp_two_iff_integrable_sq
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable).mpr hv.1
  exact cantelli_local_delay_tail_bound hmem hm.2 hv.2 hT₀

/-- Direct strict-inequality Cantelli tail bound (Section VI-B, Eq. 49, `paper.tex:920`) on
`alohaLocalDelayMeasure` for `0 < p < 1` and `T₀ > D̃(p)`. -/
public theorem alohaLocalDelayMeasure_tail_bound_gt {d : ℕ} [NeZero d] (lam : ℝ≥0)
    {α r₀ θ W N₀ p T₀ : ℝ} (hdα : (d : ℝ) < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W)
    (hN₀ : 0 ≤ N₀) (hp0 : 0 < p) (hp1 : p < 1) (x₀ : EuclideanSpace ℝ (Fin d))
    (hT₀ : alohaMeanDelay p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀) < T₀) :
    let D := alohaMeanDelay p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    let V := alohaDelayVariance p (pathLossRatio d α) (interferenceConst d lam α r₀ θ)
      (noiseConst α r₀ θ W N₀)
    (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀).real {n : ℕ | T₀ < (n : ℝ)} ≤
      V / (V + (T₀ - D) ^ 2) :=
  (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hn ↦ hn.le)).trans
    (alohaLocalDelayMeasure_tail_bound lam hdα hr₀ hθ hW hN₀ hp0 hp1 x₀ hT₀)

end Papers.arxiv_1304_1851
