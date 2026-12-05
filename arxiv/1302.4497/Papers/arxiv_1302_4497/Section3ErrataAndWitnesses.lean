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

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Section 3 Source Formulas, Headline Errata Counterexamples, and Non-Vacuity Witnesses

Formalizes the Section 3 equations of Jimenez and Vanegas, *Calculation of the determinant in the
Wheeler-De Witt equation* (`arXiv:1302.4497`), proves compiling counterexamples refuting the
printed Section 3 expressions (`paperPsi1`, `paperPsi2`, `paperDetD0`, and the sum-of-exponentials
truncation) against the modular-invariant zeta-regularized determinant `detD0`, and provides joint
premise non-vacuity witnesses (`witness_*`) under standard Lean axioms.
-/

public section

open Complex Filter Matrix MeasureTheory Topology
open scoped MatrixGroups UpperHalfPlane

namespace Papers.arxiv_1302_4497

/-! ### Section 3 headline paper formulas (`paperPsi1`, `paperPsi2`, `paperDetD0`) and errata -/

/-- First Section 3 expression for `Ψ` (`main.tex` L189–195, Eq. (21)), written in folded
`n, m ≥ 1` form before the algebra step to L204. -/
noncomputable def paperPsi1 (τ : ℍ) (V₀ : ℝ) : ℝ :=
  2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
    (∑' k : ℕ, V₀ ^ (1 / 4 : ℝ) / (Real.sqrt ‖(τ : ℂ)‖ * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖) +
     ∑' k : ℕ, V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im)) +
     2 * ∑' p : ℕ × ℕ,
      (V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
        Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
        Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) -
    Real.log V₀

/-- Second Section 3 expression for `Ψ` (`main.tex` L204–207, Eq. (23)), where `√‖τ‖` was placed
in the numerator instead of the denominator of the first series. -/
noncomputable def paperPsi2 (τ : ℍ) (V₀ : ℝ) : ℝ :=
  2 * |τ.im| ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
    (∑' k : ℕ, Real.sqrt ‖(τ : ℂ)‖ * V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖) +
     ∑' k : ℕ, V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im)) +
     2 * ∑' p : ℕ × ℕ,
      (V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
        Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
        Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) -
    Real.log V₀

/-- Headline determinant expression printed in Eq. (24) (`\label{eq:finalwdw}`, `main.tex`
L213–217). -/
noncomputable def paperDetD0 (τ : ℍ) (V₀ : ℝ) : ℂ :=
  ((V₀ * Real.exp
    (-(2 * |τ.im| ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
      (∑' k : ℕ, Real.sqrt ‖(τ : ℂ)‖ * V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
        Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖) +
       ∑' k : ℕ, V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
        Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im)) +
       2 * ∑' p : ℕ × ℕ,
        (V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
          Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
          Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))))) :
    ℝ) : ℂ)

/-- Equivalence `paperDetD0 τ V₀ = exp (-paperPsi2 τ V₀)` for `0 < V₀`. -/
theorem paperDetD0_eq_exp_neg_paperPsi2 (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    paperDetD0 τ V₀ = Complex.exp (-(paperPsi2 τ V₀ : ℂ)) := by
  rw [paperDetD0, paperPsi2, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  congr 1
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hV]

private lemma summable_inv_succ_mul_exp {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) * c) := by
  let r : ℝ := Real.exp (-c)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * c) ≤ r ^ k := by
    rw [show r ^ k = Real.exp ((k : ℝ) * (-c)) by rw [← Real.exp_nat_mul]]
    apply Real.exp_le_exp.mpr
    nlinarith [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hinv).trans hexp

private lemma besselK_half_term_simplify {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) :
    2 * b ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
      (a ^ (1 / 4 : ℝ) / Real.sqrt n * Real.besselK (1 / 2) (n * Real.sqrt (a * b))) =
      2 / n * Real.exp (-n * Real.sqrt (a * b)) := by
  have hz : 0 < n * Real.sqrt (a * b) := by positivity
  rw [Real.besselK_one_half hz]
  have hq : ∀ {x : ℝ}, 0 ≤ x → x ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt x) := fun hx ↦ by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; congr 1; norm_num
  have hpi2 : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
  have hpref : 2 * b ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
      (a ^ (1 / 4 : ℝ) / Real.sqrt n * Real.sqrt (Real.pi / (2 * (n * Real.sqrt (a * b))))) =
      2 / n := by
    have harg : Real.pi / (2 * (n * Real.sqrt (a * b))) =
        (Real.pi / 2) * (1 / (n * (Real.sqrt a * Real.sqrt b))) := by
      rw [Real.sqrt_mul ha.le]; ring
    rw [hq ha.le, hq hb.le, harg, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one,
      Real.sqrt_one, Real.sqrt_mul hn.le, Real.sqrt_mul (Real.sqrt_nonneg _)]
    field_simp [hn.ne', (Real.sqrt_pos.mpr hn).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha)).ne',
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hb)).ne']
    rw [Real.sq_sqrt hn.le]
    linear_combination n * hpi2
  calc 2 * b ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
        (a ^ (1 / 4 : ℝ) / Real.sqrt n *
          (Real.sqrt (Real.pi / (2 * (n * Real.sqrt (a * b)))) *
            Real.exp (-(n * Real.sqrt (a * b)))))
      = (2 * b ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
          (a ^ (1 / 4 : ℝ) / Real.sqrt n *
            Real.sqrt (Real.pi / (2 * (n * Real.sqrt (a * b)))))) *
          Real.exp (-n * Real.sqrt (a * b)) := by
        rw [neg_mul]; ring
    _ = 2 / n * Real.exp (-n * Real.sqrt (a * b)) := by rw [hpref]

/-- Closed-form exponential reduction of `paperPsi2 τ V₀` for `0 < V₀` via
`K_{1/2}(z) = √(π / (2 z)) e^{-z}`. -/
theorem paperPsi2_eq_exp_series (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    paperPsi2 τ V₀ =
      2 * ‖(τ : ℂ)‖ * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)) +
      2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im))) +
      4 * (∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) -
      Real.log V₀ := by
  have him : 0 < τ.im := τ.im_pos
  have hnorm : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr (UpperHalfPlane.ne_zero τ)
  let c := 2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi)
  have h1 : c * (∑' k : ℕ, Real.sqrt ‖(τ : ℂ)‖ * V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)) =
      2 * ‖(τ : ℂ)‖ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖) := by
    simp_rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hb_div : 0 < τ.im / ‖(τ : ℂ)‖ ^ 2 := by positivity
    have hsqrt_div : ((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖ =
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2)) := by
      rw [show V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2) = (V₀ * τ.im) / ‖(τ : ℂ)‖ ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hnorm.le]
      ring
    have hb4 : τ.im ^ (1 / 4 : ℝ) * Real.sqrt ‖(τ : ℂ)‖ =
        ‖(τ : ℂ)‖ * (τ.im / ‖(τ : ℂ)‖ ^ 2) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow him.le (sq_nonneg _), ← Real.rpow_natCast ‖(τ : ℂ)‖ 2,
        ← Real.rpow_mul hnorm.le, show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hnorm).ne']
      rw [Real.sq_sqrt hnorm.le]
    have hkey := besselK_half_term_simplify hV hb_div hk
    dsimp only [c]
    rw [hsqrt_div]
    calc 2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
          (Real.sqrt ‖(τ : ℂ)‖ * V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
            Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2))))
        = ‖(τ : ℂ)‖ * (2 * (τ.im / ‖(τ : ℂ)‖ ^ 2) ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
            (V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
              Real.besselK (1 / 2)
                (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2))))) := by
          linear_combination 2 * Real.sqrt (2 / Real.pi) *
            (V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
              Real.besselK (1 / 2)
                (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2)))) * hb4
      _ = 2 * ‖(τ : ℂ)‖ * (((k + 1 : ℕ) : ℝ)⁻¹ *
            Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)) := by
          rw [hkey, show -((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2)) =
            -(((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2))) by ring, ← hsqrt_div,
            show -(((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖) =
              -((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖ by ring]
          ring
  have h2 : c * (∑' k : ℕ, V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im))) =
      2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im)) := by
    simp_rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp only [c]
    rw [besselK_half_term_simplify hV him hk]; ring
  have h3 : c * (2 * ∑' p : ℕ × ℕ,
      (V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
        Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
        Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) =
      4 * ∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2)) := by
    have hmul2 : c * (2 * ∑' p : ℕ × ℕ,
        (V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
          Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
          Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) =
        ∑' p : ℕ × ℕ, (2 * c) *
          ((V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
            Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
            Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
              Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) := by
      rw [tsum_mul_left]; ring
    rw [hmul2, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hk : 0 < ((p.2 + 1 : ℕ) : ℝ) := by positivity
    let W := V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im
    have hW : 0 < W := by dsimp [W]; positivity
    have hW_eq : V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2 = W * τ.im := by
      dsimp [W]; ring
    have hkey := besselK_half_term_simplify hW him hk
    dsimp only [c] at hkey ⊢
    rw [hW_eq]
    linear_combination 2 * hkey
  rw [paperPsi2, abs_of_pos him]
  dsimp only [c] at h1 h2 h3
  linarith

/-- Closed-form exponential reduction of `paperPsi1 τ V₀` for `0 < V₀` via
`K_{1/2}(z) = √(π / (2 z)) e^{-z}`. -/
theorem paperPsi1_eq_exp_series (τ : ℍ) {V₀ : ℝ} (hV : 0 < V₀) :
    paperPsi1 τ V₀ =
      2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)) +
      2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im))) +
      4 * (∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) -
      Real.log V₀ := by
  have him : 0 < τ.im := τ.im_pos
  have hnorm : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr (UpperHalfPlane.ne_zero τ)
  let c := 2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi)
  have h1 : c * (∑' k : ℕ, V₀ ^ (1 / 4 : ℝ) /
        (Real.sqrt ‖(τ : ℂ)‖ * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)) =
      2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖) := by
    simp_rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hb_div : 0 < τ.im / ‖(τ : ℂ)‖ ^ 2 := by positivity
    have hsqrt_div : ((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖ =
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2)) := by
      rw [show V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2) = (V₀ * τ.im) / ‖(τ : ℂ)‖ ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hnorm.le]
      ring
    have hb4 : τ.im ^ (1 / 4 : ℝ) / Real.sqrt ‖(τ : ℂ)‖ =
        (τ.im / ‖(τ : ℂ)‖ ^ 2) ^ (1 / 4 : ℝ) := by
      rw [Real.div_rpow him.le (sq_nonneg _), ← Real.rpow_natCast ‖(τ : ℂ)‖ 2,
        ← Real.rpow_mul hnorm.le, show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    have hkey := besselK_half_term_simplify hV hb_div hk
    dsimp only [c]
    rw [hsqrt_div]
    calc 2 * τ.im ^ (1 / 4 : ℝ) * Real.sqrt (2 / Real.pi) *
          (V₀ ^ (1 / 4 : ℝ) / (Real.sqrt ‖(τ : ℂ)‖ * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
            Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2))))
        = 2 * (τ.im ^ (1 / 4 : ℝ) / Real.sqrt ‖(τ : ℂ)‖) * Real.sqrt (2 / Real.pi) *
            (V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
              Real.besselK (1 / 2)
                (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2)))) := by ring
      _ = 2 * (((k + 1 : ℕ) : ℝ)⁻¹ *
            Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖)) := by
          rw [hb4, hkey, show -((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2)) =
            -(((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * (τ.im / ‖(τ : ℂ)‖ ^ 2))) by ring, ← hsqrt_div,
            show -(((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖) =
              -((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im) / ‖(τ : ℂ)‖ by ring]
          ring
  have h2 : c * (∑' k : ℕ, V₀ ^ (1 / 4 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) *
      Real.besselK (1 / 2) (((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im))) =
      2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (V₀ * τ.im)) := by
    simp_rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp only [c]
    rw [besselK_half_term_simplify hV him hk]; ring
  have h3 : c * (2 * ∑' p : ℕ × ℕ,
      (V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
        Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
        Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) =
      4 * ∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2)) := by
    have hmul2 : c * (2 * ∑' p : ℕ × ℕ,
        (V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
          Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
          Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) =
        ∑' p : ℕ × ℕ, (2 * c) *
          ((V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im) ^ (1 / 4 : ℝ) /
            Real.sqrt ((p.2 + 1 : ℕ) : ℝ) *
            Real.besselK (1 / 2) (((p.2 + 1 : ℕ) : ℝ) *
              Real.sqrt (V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2))) := by
      rw [tsum_mul_left]; ring
    rw [hmul2, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    have hk : 0 < ((p.2 + 1 : ℕ) : ℝ) := by positivity
    let W := V₀ + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im
    have hW : 0 < W := by dsimp [W]; positivity
    have hW_eq : V₀ * τ.im + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2 = W * τ.im := by
      dsimp [W]; ring
    have hkey := besselK_half_term_simplify hW him hk
    dsimp only [c] at hkey ⊢
    rw [hW_eq]
    linear_combination 2 * hkey
  rw [paperPsi1]
  dsimp only [c] at h1 h2 h3
  linarith

/-- Erratum 5 (`main.tex` L189 vs L204, Eq. (21) vs Eq. (23)): at `τ = 2 i`, `V₀ = 1`,
`paperPsi2 τ 1 ≠ paperPsi1 τ 1` due to inverting `1 / √‖τ‖` into `√‖τ‖`. -/
theorem erratum_eq23_psi_norm_tau_counterexample :
    ∃ (τ : ℍ) (V₀ : ℝ), 0 < V₀ ∧ paperPsi2 τ V₀ ≠ paperPsi1 τ V₀ := by
  let τ : ℍ := ⟨2 * Complex.I, by simp⟩
  refine ⟨τ, 1, zero_lt_one, ?_⟩
  have hnorm : ‖(τ : ℂ)‖ = 2 := by
    change ‖(2 : ℂ) * Complex.I‖ = 2
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have him : τ.im = 2 := by simp [τ]
  have hsub : paperPsi2 τ 1 - paperPsi1 τ 1 =
      2 * (‖(τ : ℂ)‖ - 1) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (1 * τ.im) / ‖(τ : ℂ)‖) := by
    rw [paperPsi2_eq_exp_series τ zero_lt_one, paperPsi1_eq_exp_series τ zero_lt_one]
    ring
  have hc_pos : 0 < Real.sqrt (1 * τ.im) / ‖(τ : ℂ)‖ := by rw [him, hnorm]; positivity
  have hsum : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ *
      Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (1 * τ.im) / ‖(τ : ℂ)‖) := by
    refine (summable_inv_succ_mul_exp hc_pos).congr fun k ↦ ?_
    congr 2; ring
  have htsum_pos : 0 < ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
      Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (1 * τ.im) / ‖(τ : ℂ)‖) :=
    hsum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  intro heq
  rw [heq, sub_self] at hsub
  have hgt : 0 < ‖(τ : ℂ)‖ - 1 := by linarith
  nlinarith

/-- Erratum 6a (`main.tex` L204–217, Eq. `\label{eq:finalwdw}`): `paperPsi2` and `paperDetD0`
violate modular translation invariance `τ ↦ τ + 1` at `τ = i`, `V₀ = 1` (unlike `exactPsi` and
`detD0`). -/
theorem erratum_eq24_paperDetD0_not_add_one_invariant :
    ∃ (τ : ℍ) (V₀ : ℝ), 0 < V₀ ∧
      paperPsi2 ((1 : ℝ) +ᵥ τ) V₀ ≠ paperPsi2 τ V₀ ∧
      paperDetD0 ((1 : ℝ) +ᵥ τ) V₀ ≠ paperDetD0 τ V₀ := by
  let τ₀ : ℍ := UpperHalfPlane.I
  let τ₁ : ℍ := (1 : ℝ) +ᵥ UpperHalfPlane.I
  refine ⟨τ₀, 1, zero_lt_one, ?_⟩
  have him₀ : τ₀.im = 1 := rfl
  have him₁ : τ₁.im = 1 := by simp [τ₁]
  have hnorm₀ : ‖(τ₀ : ℂ)‖ = 1 := by simp [τ₀]
  have hnorm₁ : ‖(τ₁ : ℂ)‖ = Real.sqrt 2 := by
    have hcoe : (τ₁ : ℂ) = 1 + Complex.I := by simp [τ₁, UpperHalfPlane.coe_vadd]
    rw [hcoe, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hgt1 : 1 < ‖(τ₁ : ℂ)‖ := by
    rw [hnorm₁]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hdiff : paperPsi2 τ₁ 1 - paperPsi2 τ₀ 1 =
      2 * ‖(τ₁ : ℂ)‖ * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) / ‖(τ₁ : ℂ)‖)) -
      2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ))) := by
    rw [paperPsi2_eq_exp_series τ₁ zero_lt_one, paperPsi2_eq_exp_series τ₀ zero_lt_one,
      him₀, him₁, hnorm₀]
    simp only [mul_one, Real.sqrt_one, div_one, one_pow]
    ring
  have hs₀ : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ)) := by
    simpa using summable_inv_succ_mul_exp zero_lt_one
  have hs₁ : Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) / ‖(τ₁ : ℂ)‖) := by
    refine (summable_inv_succ_mul_exp (inv_pos.mpr (zero_lt_one.trans hgt1))).congr fun k ↦ ?_
    rw [div_eq_mul_inv]
  have hmono : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ))) ≤
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) / ‖(τ₁ : ℂ)‖) :=
    hs₀.tsum_le_tsum (fun k ↦ by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hk : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiv : ((k + 1 : ℕ) : ℝ) / ‖(τ₁ : ℂ)‖ ≤ ((k + 1 : ℕ) : ℝ) :=
        div_le_self hk hgt1.le
      rw [neg_div]
      linarith) hs₁
  have hpos₁ : 0 < ∑' k : ℕ,
      ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) / ‖(τ₁ : ℂ)‖) :=
    hs₁.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
  have hpsi_lt : paperPsi2 τ₀ 1 < paperPsi2 τ₁ 1 := by
    have hmul : 2 * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ))) <
        2 * ‖(τ₁ : ℂ)‖ * ∑' k : ℕ,
          ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) / ‖(τ₁ : ℂ)‖) := by
      nlinarith
    linarith
  refine ⟨hpsi_lt.ne', fun hdet ↦ ?_⟩
  rw [paperDetD0_eq_exp_neg_paperPsi2 τ₁ zero_lt_one,
    paperDetD0_eq_exp_neg_paperPsi2 τ₀ zero_lt_one,
    ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hdet
  have hre := Real.exp_injective (Complex.ofReal_inj.mp hdet)
  linarith

/-- Erratum 6b (`main.tex` L204–217, Eq. `\label{eq:finalwdw}`): concrete point `τ = i`,
`V₀ = 64 > 0` where `paperPsi2 τ V₀ < 0 < exactPsi τ V₀`, refuting both `paperPsi2 = exactPsi`
and `paperDetD0 = detD0`. -/
theorem erratum_eq24_paperDetD0_ne_detD0 :
    ∃ (τ : ℍ) (V₀ : ℝ), 0 < V₀ ∧
      paperPsi2 τ V₀ < 0 ∧ 0 < exactPsi τ V₀ ∧
      paperPsi2 τ V₀ ≠ exactPsi τ V₀ ∧
      paperDetD0 τ V₀ ≠ detD0 τ V₀ := by
  let τ : ℍ := UpperHalfPlane.I
  have hV : (0 : ℝ) < 64 := by norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp6 : Real.exp 3 ≤ 64 := by
    have h3 : Real.exp 3 = (Real.exp (1 / 2 : ℝ)) ^ (6 : ℕ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h3]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 6).trans (by norm_num)
  have hlog64 : 3 ≤ Real.log 64 := by
    have h := Real.log_le_log (Real.exp_pos 3) hexp6
    rwa [Real.log_exp] at h
  have hexact_pos : 0 < exactPsi τ 64 := by
    rw [exactPsi_def]
    have ht1 : 0 < 64 * (Real.log 64 - 1) / (4 * Real.pi) := by
      have hlog1 : 0 < Real.log 64 - 1 := by linarith
      positivity
    have ht2 : 0 ≤ 2 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((k + 1 : ℕ) : ℝ) * Real.sqrt (τ.im * 64)) :=
      mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
    have ht3 : 0 ≤ 2 * ∑' k : ℕ, Real.sqrt (τ.im * 64) / (Real.pi * ((k + 1 : ℕ) : ℝ)) *
        Real.besselK 1 (((k + 1 : ℕ) : ℝ) * Real.sqrt (64 / τ.im)) :=
      mul_nonneg zero_le_two (tsum_nonneg fun k ↦ by
        have him : 0 < τ.im := τ.im_pos
        have hz : 0 < ((k + 1 : ℕ) : ℝ) * Real.sqrt (64 / τ.im) := by positivity
        exact mul_nonneg (by positivity) (Real.besselK_pos 1 hz).le)
    have ht4 : 0 ≤ 4 * ∑' p : ℕ × ℕ,
        Real.cos (2 * Real.pi * ((p.2 + 1 : ℕ) : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * τ.re) /
          ((p.2 + 1 : ℕ) : ℝ) *
          Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (τ.im * 64 + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 * τ.im ^ 2)) := by
      have hre : τ.re = 0 := rfl
      simp_rw [hre, mul_zero, Real.cos_zero]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
    linarith
  have hpaper_neg : paperPsi2 τ 64 < 0 := by
    rw [paperPsi2_eq_exp_series τ hV]
    have him : τ.im = 1 := rfl
    have hnorm : ‖(τ : ℂ)‖ = 1 := by simp [τ]
    have hsqrt64 : Real.sqrt (64 * (1 : ℝ)) = 8 := by
      rw [mul_one, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [him, hnorm, hsqrt64]
    simp only [mul_one, div_one, one_pow]
    have hexp8 : Real.exp (-8 : ℝ) ≤ 1 / 9 := by
      have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      have hmul : Real.exp (-8 : ℝ) * Real.exp 8 = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-8 : ℝ)]
    have hs1_le : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((k + 1 : ℕ) : ℝ) * 8) ≤ 1 / 8 := by
      let r : ℝ := Real.exp (-8 : ℝ)
      have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hgeom : Summable fun k : ℕ ↦ r * r ^ k :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left r
      have hle := (summable_inv_succ_mul_exp (by norm_num : (0 : ℝ) < 8)).tsum_le_tsum
        (fun k ↦ by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
          have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) * 8) = r * r ^ k := by
            dsimp [r]
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; push_cast; ring
          rw [hexp]
          exact mul_le_of_le_one_left (by positivity) hinv) hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt] at hle
      have hr_bound : r * (1 - r)⁻¹ ≤ 1 / 8 := by
        have h1mr : 8 / 9 ≤ 1 - r := by dsimp [r]; linarith
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        dsimp [r] at *; linarith
      exact hle.trans hr_bound
    have hs2_le : ∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ)⁻¹ *
        Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
          Real.sqrt (64 + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2)) ≤ 9 / 20 := by
      let r₂ : ℝ := Real.exp (-2 : ℝ)
      have hr₂_le : r₂ ≤ 1 / 3 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have hmul : r₂ * Real.exp 2 = 1 := by dsimp [r₂]; rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-2 : ℝ)]
      have hexp4_le : Real.exp (-4 : ℝ) ≤ 1 / 5 := by
        have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
        have hmul : Real.exp (-4 : ℝ) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-4 : ℝ)]
      have hr₂_lt : r₂ < 1 := by linarith
      have hg1 : Summable fun n : ℕ ↦ r₂ ^ n :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hr₂_lt
      have hprod0 : Summable fun p : ℕ × ℕ ↦ r₂ ^ p.1 * r₂ ^ p.2 :=
        hg1.mul_of_nonneg hg1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      have hprod : Summable fun p : ℕ × ℕ ↦ Real.exp (-4 : ℝ) * (r₂ ^ p.1 * r₂ ^ p.2) :=
        hprod0.mul_left _
      have hterm_le : ∀ p : ℕ × ℕ,
          ((p.2 + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (64 + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2)) ≤
          Real.exp (-4 : ℝ) * (r₂ ^ p.1 * r₂ ^ p.2) := fun p ↦ by
        have hn1 : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.2
        have hinv : ((p.2 + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
        have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
        have hsq_lb : 4 + 2 * ((p.1 + 1 : ℕ) : ℝ) ≤
            Real.sqrt (64 + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 + 2 * ((p.1 + 1 : ℕ) : ℝ))]
          refine Real.sqrt_le_sqrt ?_
          have hpi_sq : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
          have hm1 : (1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.1
          have hm_sq : ((p.1 + 1 : ℕ) : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hexp_le : Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (64 + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2)) ≤
            Real.exp (-4 : ℝ) * (r₂ ^ p.1 * r₂ ^ p.2) := by
          dsimp [r₂]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hmul_lb :=
            mul_le_mul_of_nonneg_left hsq_lb (by positivity : 0 ≤ ((p.2 + 1 : ℕ) : ℝ))
          have hp1 : ((p.1 + 1 : ℕ) : ℝ) = (p.1 : ℝ) + 1 := by push_cast; ring
          have hp2 : ((p.2 + 1 : ℕ) : ℝ) = (p.2 : ℝ) + 1 := by push_cast; ring
          nlinarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
        exact (mul_le_of_le_one_left (Real.exp_pos _).le hinv).trans hexp_le
      have hsum_lhs : Summable fun p : ℕ × ℕ ↦ ((p.2 + 1 : ℕ) : ℝ)⁻¹ *
          Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
            Real.sqrt (64 + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2)) :=
        hprod.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
      have hle := hsum_lhs.tsum_le_tsum hterm_le hprod
      have hprod0_eq : ∑' p : ℕ × ℕ, r₂ ^ p.1 * r₂ ^ p.2 = (1 - r₂)⁻¹ * (1 - r₂)⁻¹ := by
        have hg_eq := tsum_geometric_of_lt_one (Real.exp_pos _).le hr₂_lt
        rw [hprod0.tsum_prod, ← hg_eq, ← tsum_mul_right]
        exact tsum_congr fun m ↦ by dsimp only; exact tsum_mul_left
      rw [tsum_mul_left, hprod0_eq] at hle
      have hgeom_le : (1 - r₂)⁻¹ ≤ 3 / 2 := by
        have h1mr : 2 / 3 ≤ 1 - r₂ := by linarith
        have hmul : (1 - r₂) * (1 - r₂)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
        nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 - r₂)]
      have hsq_geom : (1 - r₂)⁻¹ * (1 - r₂)⁻¹ ≤ 9 / 4 := by
        nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 - r₂)]
      calc ∑' p : ℕ × ℕ, ((p.2 + 1 : ℕ) : ℝ)⁻¹ *
            Real.exp (-((p.2 + 1 : ℕ) : ℝ) *
              Real.sqrt (64 + 4 * Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2))
          ≤ Real.exp (-4 : ℝ) * ((1 - r₂)⁻¹ * (1 - r₂)⁻¹) := hle
        _ ≤ (1 / 5) * (9 / 4) :=
            mul_le_mul hexp4_le hsq_geom (by positivity) (by norm_num)
        _ = 9 / 20 := by norm_num
    linarith
  refine ⟨τ, 64, hV, hpaper_neg, hexact_pos, by linarith, fun hdet ↦ ?_⟩
  rw [paperDetD0_eq_exp_neg_paperPsi2 τ hV, detD0_eq_exp_neg_exactPsi hV,
    ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hdet
  have hre := Real.exp_injective (Complex.ofReal_inj.mp hdet)
  linarith

/-- Erratum 7 (`main.tex` L237, Eq. (27)): counterexample refuting the replacement of the
exponential of a sum `V₀ * exp (-∑_{n ∈ S} (2 ‖τ‖ + 6) / n)` by a sum of exponentials
`V₀ * ∑_{n ∈ S} exp ((-2 ‖τ‖ - 6) / n)` on `S = {1, 2}` at `τ = i`, `V₀ = 1`. -/
theorem erratum_eq27_exp_sum_vs_sum_exp_counterexample :
    ∃ (τ : ℍ) (V₀ : ℝ) (S : Finset ℕ), 0 < V₀ ∧ (∀ n ∈ S, 0 < n) ∧
      V₀ * Real.exp (-∑ n ∈ S, (2 * ‖(τ : ℂ)‖ + 6) / (n : ℝ)) ≠
        V₀ * ∑ n ∈ S, Real.exp ((-2 * ‖(τ : ℂ)‖ - 6) / (n : ℝ)) := by
  refine ⟨UpperHalfPlane.I, 1, {1, 2}, zero_lt_one,
    fun n hn ↦ by
      rcases Finset.mem_insert.mp hn with rfl | hn2
      · norm_num
      · rw [Finset.mem_singleton.mp hn2]; norm_num, ?_⟩
  have hnorm : ‖((UpperHalfPlane.I : ℍ) : ℂ)‖ = 1 := by simp
  have hpair : ({1, 2} : Finset ℕ).sum (fun n : ℕ ↦ (2 * (1 : ℝ) + 6) / (n : ℝ)) = 12 := by
    rw [Finset.sum_pair (by norm_num)]; norm_num
  have hpair2 : ({1, 2} : Finset ℕ).sum
      (fun n : ℕ ↦ Real.exp ((-2 * (1 : ℝ) - 6) / (n : ℝ))) =
      Real.exp (-8 : ℝ) + Real.exp (-4 : ℝ) := by
    rw [Finset.sum_pair (by norm_num)]; norm_num
  rw [hnorm, one_mul, one_mul, hpair, hpair2]
  have hlt : Real.exp (-12 : ℝ) < Real.exp (-8 : ℝ) + Real.exp (-4 : ℝ) := by
    have h1 : Real.exp (-12 : ℝ) < Real.exp (-8 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_pos (-4 : ℝ)]
  exact hlt.ne

/-! ### Joint premise non-vacuity witnesses (`witness_*`) -/

/-- Joint non-vacuity witness for `spectralZeta`, `spectralZeta_eq_mellin`,
`spectralZeta_eq_sum_pieces`, and `spectralZeta_eq_spectralZetaCont` on the convergent
half-plane `1 < s.re`, `0 < V₀`. -/
theorem witness_spectralZeta_mellin_and_continuation :
    ∃ (τ : ℍ) (V₀ : ℝ) (s : ℂ),
      0 < V₀ ∧ 1 < s.re ∧
      Summable (fun p : ℤ × ℤ ↦ (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s)) ∧
      spectralZeta τ V₀ s = spectralZetaCont τ V₀ s ∧
      spectralZeta τ V₀ s = (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (heatKernelTheta τ V₀ t : ℂ) ∧
      spectralZeta τ V₀ s ≠ 0 := by
  let τ : ℍ := UpperHalfPlane.I
  have hV : (0 : ℝ) < 1 := zero_lt_one
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  refine ⟨τ, 1, 2, hV, hs, summable_torusEigenvalue_neg_cpow hV hs,
    spectralZeta_eq_spectralZetaCont hV hs, spectralZeta_eq_mellin hV hs, ?_⟩
  intro hz
  have hre := congrArg Complex.re hz
  rw [spectralZeta_def] at hre
  have hsum_c := summable_torusEigenvalue_neg_cpow (τ := τ) hV hs
  have hre_tsum : (∑' p : ℤ × ℤ, (torusEigenvalue τ 1 p.1 p.2 : ℂ) ^ (-(2 : ℂ))).re =
      ∑' p : ℤ × ℤ, (torusEigenvalue τ 1 p.1 p.2) ^ (-2 : ℝ) := by
    change Complex.reCLM (∑' p : ℤ × ℤ, _) = _
    rw [Complex.reCLM.map_tsum hsum_c]
    refine tsum_congr fun p ↦ ?_
    have hp := torusEigenvalue_pos (τ := τ) hV p.1 p.2
    have h2 : (-(2 : ℂ)) = ((-2 : ℝ) : ℂ) := by norm_num
    rw [Complex.reCLM_apply, h2, ← Complex.ofReal_cpow hp.le, Complex.ofReal_re]
  rw [hre_tsum, Complex.zero_re] at hre
  have hsum_r : Summable fun p : ℤ × ℤ ↦ (torusEigenvalue τ 1 p.1 p.2) ^ (-2 : ℝ) := by
    refine hsum_c.norm.congr fun p ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (torusEigenvalue_pos hV p.1 p.2)]
    norm_num
  have hpos : 0 < ∑' p : ℤ × ℤ, (torusEigenvalue τ 1 p.1 p.2) ^ (-2 : ℝ) :=
    hsum_r.tsum_pos
      (fun p ↦ Real.rpow_nonneg (torusEigenvalue_pos hV p.1 p.2).le _)
      (0, 0) (Real.rpow_pos_of_pos (torusEigenvalue_pos hV 0 0) _)
  linarith

/-- Joint non-vacuity witness for `hasDerivAt_spectralZetaCont_zero`, `detD0_eq_exp_neg_exactPsi`,
and `detD0_modular_invariant` at a point `τ ∈ ℍ` moved non-trivially by `g ∈ SL(2, ℤ)`. -/
theorem witness_detD0_and_modular_invariance :
    ∃ (g : SL(2, ℤ)) (τ : ℍ) (V₀ : ℝ),
      0 < V₀ ∧ g • τ ≠ τ ∧
      HasDerivAt (spectralZetaCont τ V₀) (exactPsi τ V₀ : ℂ) 0 ∧
      detD0 τ V₀ = Complex.exp (-(exactPsi τ V₀ : ℂ)) ∧
      detD0 (g • τ) V₀ = detD0 τ V₀ ∧
      detD0 τ V₀ ≠ 0 := by
  let τ : ℍ := UpperHalfPlane.I
  refine ⟨ModularGroup.T, τ, 1, zero_lt_one, ?_,
    hasDerivAt_spectralZetaCont_zero zero_lt_one,
    detD0_eq_exp_neg_exactPsi zero_lt_one,
    detD0_modular_invariant ModularGroup.T τ zero_lt_one,
    by rw [detD0_def]; exact Complex.exp_ne_zero _⟩
  intro hfix
  rw [UpperHalfPlane.modular_T_smul] at hfix
  have hre := congrArg UpperHalfPlane.re hfix
  simp [τ] at hre

end Papers.arxiv_1302_4497
