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

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1304_2472.Continuation

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Multiple Hurwitz Zeta Functions, Multiple Gamma Functions, and Multiple Sine Functions

This module defines the multiple Hurwitz zeta function `ζ_r(w; x)`, multiple gamma function
`Γ_r(x)`, and multiple sine function `S_r(x)` for real orders `r : ℝ` (and integer orders `r : ℤ`
for `S_r`), and establishes the core convergence, finite-sum reduction, and Riemann integral
representations of `arXiv:1304.2472v1` (Sections 1 and 2).

The companion module `Papers.arxiv_1304_2472.MultipleGammaReal` builds on these foundations to
prove rationality of `Γ_r` and `S_r = 1` for negative integers, trivial zeros and the integral
representation of `Γ_r` for negative real `r`, and the explicit examples at `r = -3`, `r = -m`, and
`r = -1/2`.

## Main declarations

- `Complex.multipleHurwitzSeries`, `Complex.multipleHurwitzSeries_def`,
  `Complex.multipleHurwitzZeta`, `Complex.multipleHurwitzZeta_def`,
  `Complex.multipleGamma`, `Complex.multipleGamma_def`,
  `Complex.multipleSine`, `Complex.multipleSine_def`.
- `Complex.choose_add_neg_natCast_sub_one`, `Complex.exists_abs_choose_add_sub_one_le`,
  `Complex.multipleHurwitzSeries_neg_natCast`, `Complex.multipleHurwitzZeta_neg_natCast`,
  `Complex.summable_multipleHurwitzSeries`, `Complex.analyticOnNhd_multipleHurwitzSeries`,
  `Complex.multipleHurwitzZeta_eq_multipleHurwitzSeries`, `Complex.multipleHurwitzZeta_eq_tsum`.
- `Complex.integrableOn_multipleHurwitz_Ioi_zero`,
  `Complex.integrableOn_multipleHurwitz_Ioi_one`,
  `Complex.analyticOnNhd_integral_multipleHurwitz_Ioi_zero`,
  `Complex.analyticOnNhd_integral_multipleHurwitz_Ioi_one`,
  `Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero`,
  `Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one`,
  `Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero_of_max_lt`,
  `Complex.multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one_of_max_lt`,
  `Complex.hasRhpContinuation_multipleHurwitzSeries_of_re_pos`.

## Source correspondence

Corresponds to `arXiv:1304.2472v1`, Section 1 (pp. 2–3, lines 105–136) and Section 2 (pp. 5–6,
lines 291–312).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_1304_2472

namespace Complex

open _root_.Complex

/-! ### Core definitions -/

/-- The Dirichlet series `∑' n : ℕ, (Ring.choose (n + r - 1) n : ℂ) * (x + n) ^ (-w)` defining the
`r`-ple Hurwitz zeta function on `{w : ℂ | r < w.re}`. -/
noncomputable def multipleHurwitzSeries (r : ℝ) (w x : ℂ) : ℂ :=
  ∑' n : ℕ, (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (x + (n : ℂ)) ^ (-w)

theorem multipleHurwitzSeries_def (r : ℝ) (w x : ℂ) :
    multipleHurwitzSeries r w x =
      ∑' n : ℕ, (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (x + (n : ℂ)) ^ (-w) := rfl

/-- The `r`-ple Hurwitz zeta function `ζ_r(w; x)`, defined by right-half-plane analytic
continuation in `w` of `multipleHurwitzSeries r · x`. -/
noncomputable def multipleHurwitzZeta (r : ℝ) (w x : ℂ) : ℂ :=
  rhpContinuation (fun w' ↦ multipleHurwitzSeries r w' x) w

theorem multipleHurwitzZeta_def (r : ℝ) (w x : ℂ) :
    multipleHurwitzZeta r w x = rhpContinuation (fun w' ↦ multipleHurwitzSeries r w' x) w := rfl

/-- The `r`-ple gamma function `Γ_r(x)`, defined by right-half-plane analytic continuation in `x`
of `Complex.exp (deriv (fun w ↦ multipleHurwitzZeta r w x) 0)`. -/
noncomputable def multipleGamma (r : ℝ) (x : ℂ) : ℂ :=
  rhpContinuation (fun x' ↦ Complex.exp (deriv (fun w ↦ multipleHurwitzZeta r w x') 0)) x

theorem multipleGamma_def (r : ℝ) (x : ℂ) :
    multipleGamma r x =
      rhpContinuation (fun x' ↦ Complex.exp (deriv (fun w ↦ multipleHurwitzZeta r w x') 0)) x :=
  rfl

/-- The `r`-ple sine function `S_r(x) = Γ_r(x)⁻¹ * Γ_r(r - x) ^ ((-1) ^ r)` for `r : ℤ`. -/
noncomputable def multipleSine (r : ℤ) (x : ℂ) : ℂ :=
  (multipleGamma (r : ℝ) x)⁻¹ * (multipleGamma (r : ℝ) ((r : ℂ) - x)) ^ (Int.negOnePow r : ℤ)

theorem multipleSine_def (r : ℤ) (x : ℂ) :
    multipleSine r x =
      (multipleGamma (r : ℝ) x)⁻¹ *
        (multipleGamma (r : ℝ) ((r : ℂ) - x)) ^ (Int.negOnePow r : ℤ) := rfl

/-! ### Binomial coefficient recurrences, non-positive integer reduction, and growth bounds -/

private lemma ofReal_choose_add_sub_one (r : ℝ) (n : ℕ) :
    ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) = Ring.choose (((n : ℝ) : ℂ) + (r : ℂ) - 1) n := by
  have heq := Ring.map_choose Complex.ofRealHom ((n : ℝ) + r - 1) n
  change ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) =
    Ring.choose ((((n : ℝ) + r - 1 : ℝ) : ℂ)) n at heq
  simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one] using heq

private lemma norm_ofReal_choose_add_sub_one (r : ℝ) (n : ℕ) :
    ‖((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ)‖ = |Ring.choose ((n : ℝ) + r - 1) n| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- Upper-negation identity at non-positive integer order `r = -(m : ℝ)`:
`Ring.choose (n - m - 1) n = (-1) ^ n * m.choose n` for all `m, n : ℕ`. -/
theorem choose_add_neg_natCast_sub_one (m n : ℕ) :
    Ring.choose ((n : ℝ) + (-(m : ℝ)) - 1) n = (-1 : ℝ) ^ n * (m.choose n : ℝ) := by
  have harg : (n : ℝ) + (-(m : ℝ)) - 1 = -((m : ℝ) - (n : ℝ) + 1) := by ring
  rw [harg, Ring.choose_neg, show (m : ℝ) - (n : ℝ) + 1 + (n : ℝ) - 1 = (m : ℝ) by ring,
    Ring.choose_natCast, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma choose_succ_add_sub_one (r : ℝ) (n : ℕ) :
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

private lemma abs_choose_le_of_one_le {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    |Ring.choose ((n : ℝ) + r - 1) n| ≤ |r| * (n : ℝ) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
    have hfac_eq : (((k + 1 : ℕ) : ℝ) + r) / (((k + 1 : ℕ) : ℝ) + 1) =
        1 + (r - 1) / ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    have hfac_nn : 0 ≤ 1 + (r - 1) / ((k + 1 + 1 : ℕ) : ℝ) := by
      have : 0 ≤ r - 1 := by linarith
      positivity
    have hexp_inv : Real.exp (1 / ((k + 1 + 1 : ℕ) : ℝ)) ≤
        ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      have h1 := Real.add_one_le_exp (-1 / ((k + 1 + 1 : ℕ) : ℝ))
      rw [show -1 / ((k + 1 + 1 : ℕ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) by
        push_cast; field_simp; ring] at h1
      have h2 := inv_anti₀ (div_pos hk1 hk2) h1
      rwa [inv_div, ← Real.exp_neg, neg_div, neg_neg] at h2
    have hfac_le : 1 + (r - 1) / ((k + 1 + 1 : ℕ) : ℝ) ≤
        (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (r - 1) := by
      have h1 : 1 + (r - 1) / ((k + 1 + 1 : ℕ) : ℝ) ≤
          Real.exp ((r - 1) / ((k + 1 + 1 : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp ((r - 1) / ((k + 1 + 1 : ℕ) : ℝ))]
      refine h1.trans ?_
      rw [show (r - 1) / ((k + 1 + 1 : ℕ) : ℝ) = (1 / ((k + 1 + 1 : ℕ) : ℝ)) * (r - 1) by ring,
        Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_nonneg _) hexp_inv (by linarith)
    rw [choose_succ_add_sub_one r (k + 1), hfac_eq, abs_mul, abs_of_nonneg hfac_nn]
    calc
      (1 + (r - 1) / ((k + 1 + 1 : ℕ) : ℝ)) * |Ring.choose (((k + 1 : ℕ) : ℝ) + r - 1) (k + 1)|
        ≤ (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (r - 1) *
            (|r| * ((k + 1 : ℕ) : ℝ) ^ (r - 1)) :=
          mul_le_mul hfac_le (ih (Nat.le_add_left 1 k)) (abs_nonneg _) (by positivity)
      _ = |r| * ((((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ)) ^ (r - 1) := by
          rw [Real.mul_rpow (div_nonneg hk2.le hk1.le) hk1.le]; ring
      _ = |r| * ((k + 1 + 1 : ℕ) : ℝ) ^ (r - 1) := by rw [div_mul_cancel₀ _ hk1.ne']

private lemma abs_choose_mul_rpow_le_of_lt_one {r : ℝ} (hr : r < 1) :
    let N₀ : ℕ := Nat.ceil (1 - r) + 1
    ∀ n : ℕ, N₀ ≤ n →
      |Ring.choose ((n : ℝ) + r - 1) n| * ((n : ℝ) + 1) ^ (1 - r) ≤
        |Ring.choose ((N₀ : ℝ) + r - 1) N₀| * ((N₀ : ℝ) + 1) ^ (1 - r) := by
  intro N₀ n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    set m : ℕ := N₀ + k
    have hs_pos : 0 < 1 - r := by linarith
    have hm_gt : 1 - r < (m : ℝ) + 1 := by
      have hceil : 1 - r ≤ (Nat.ceil (1 - r) : ℝ) := Nat.le_ceil (1 - r)
      have hN₀ : (Nat.ceil (1 - r) : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (show Nat.ceil (1 - r) + 1 ≤ N₀ + k by omega)
      linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have hstep : Ring.choose (((N₀ + (k + 1) : ℕ) : ℝ) + r - 1) (N₀ + (k + 1)) =
        (1 - (1 - r) / ((m : ℝ) + 1)) * Ring.choose ((m : ℝ) + r - 1) m := by
      rw [show N₀ + (k + 1) = m + 1 by omega, choose_succ_add_sub_one r m]
      congr 1; field_simp; ring
    have hfac_pos : 0 < 1 - (1 - r) / ((m : ℝ) + 1) := by rw [sub_pos, div_lt_one hm1]; exact hm_gt
    have hprod_le_one :
        (1 - (1 - r) / ((m : ℝ) + 1)) * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 - r) ≤ 1 := by
      have h1 : 1 - (1 - r) / ((m : ℝ) + 1) ≤ Real.exp (-((1 - r) / ((m : ℝ) + 1))) := by
        linarith [Real.add_one_le_exp (-((1 - r) / ((m : ℝ) + 1)))]
      have h2 : (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 - r) ≤
          Real.exp ((1 - r) / ((m : ℝ) + 1)) := by
        have h3 : ((m : ℝ) + 2) / ((m : ℝ) + 1) ≤ Real.exp (1 / ((m : ℝ) + 1)) := by
          have := Real.add_one_le_exp (1 / ((m : ℝ) + 1))
          rw [show 1 / ((m : ℝ) + 1) + 1 = ((m : ℝ) + 2) / ((m : ℝ) + 1) by
            field_simp; ring] at this
          exact this
        rw [show (1 - r) / ((m : ℝ) + 1) = (1 / ((m : ℝ) + 1)) * (1 - r) by ring, Real.exp_mul]
        exact Real.rpow_le_rpow (div_nonneg hm2.le hm1.le) h3 hs_pos.le
      calc
        _ ≤ Real.exp (-((1 - r) / ((m : ℝ) + 1))) * Real.exp ((1 - r) / ((m : ℝ) + 1)) :=
            mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpow_split : (((N₀ + (k + 1) : ℕ) : ℝ) + 1) ^ (1 - r) =
        (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 - r) * ((m : ℝ) + 1) ^ (1 - r) := by
      have hm_eq : (((N₀ + (k + 1) : ℕ) : ℝ) + 1) =
          (((m : ℝ) + 2) / ((m : ℝ) + 1)) * ((m : ℝ) + 1) := by
        rw [div_mul_cancel₀ _ hm1.ne']; push_cast [m]; ring
      rw [hm_eq, Real.mul_rpow (div_nonneg hm2.le hm1.le) hm1.le]
    rw [hstep, abs_mul, abs_of_pos hfac_pos, hpow_split]
    calc
      _ = ((1 - (1 - r) / ((m : ℝ) + 1)) * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (1 - r)) *
            (|Ring.choose ((m : ℝ) + r - 1) m| * ((m : ℝ) + 1) ^ (1 - r)) := by ring
      _ ≤ 1 * (|Ring.choose ((m : ℝ) + r - 1) m| * ((m : ℝ) + 1) ^ (1 - r)) :=
          mul_le_mul_of_nonneg_right hprod_le_one (by positivity)
      _ ≤ |Ring.choose ((N₀ : ℝ) + r - 1) N₀| * ((N₀ : ℝ) + 1) ^ (1 - r) := by
          rw [one_mul]; exact ih (Nat.le_add_right N₀ k)

/-- Polynomial bound on `Ring.choose (n + r - 1) n`: for every `r : ℝ`, there exists `C > 0` such
that `|Ring.choose (n + r - 1) n| ≤ C * n ^ (r - 1)` for all `n ≥ 1`. -/
theorem exists_abs_choose_add_sub_one_le (r : ℝ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |Ring.choose ((n : ℝ) + r - 1) n| ≤ C * (n : ℝ) ^ (r - 1) := by
  rcases le_or_gt 1 r with hr | hr
  · refine ⟨|r| + 1, by positivity, fun n hn ↦ ?_⟩
    exact (abs_choose_le_of_one_le hr hn).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos (by positivity) _).le)
  · let N₀ : ℕ := Nat.ceil (1 - r) + 1
    let C₀ : ℝ := |Ring.choose ((N₀ : ℝ) + r - 1) N₀| * ((N₀ : ℝ) + 1) ^ (1 - r)
    let C₁ : ℝ := ∑ k ∈ Finset.Ico 1 N₀, |Ring.choose ((k : ℝ) + r - 1) k| / (k : ℝ) ^ (r - 1)
    have hC₀ : 0 ≤ C₀ := by positivity
    have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun k _ ↦
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    refine ⟨C₀ + C₁ + 1, by linarith, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hrpow_pos : 0 < (n : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn_pos _
    rcases lt_or_ge n N₀ with hlt | hge
    · have hle : |Ring.choose ((n : ℝ) + r - 1) n| / (n : ℝ) ^ (r - 1) ≤ C₁ :=
        Finset.single_le_sum
          (f := fun k : ℕ ↦ |Ring.choose ((k : ℝ) + r - 1) k| / (k : ℝ) ^ (r - 1))
          (fun k _ ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
          (Finset.mem_Ico.mpr ⟨hn, hlt⟩)
      exact ((div_le_iff₀ hrpow_pos).mp hle).trans
        (mul_le_mul_of_nonneg_right (by linarith) hrpow_pos.le)
    · have htail := abs_choose_mul_rpow_le_of_lt_one hr n hge
      have hle₁ : |Ring.choose ((n : ℝ) + r - 1) n| ≤ C₀ * (((n : ℝ) + 1) ^ (1 - r))⁻¹ := by
        rwa [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
      have hinv_le : (((n : ℝ) + 1) ^ (1 - r))⁻¹ ≤ (n : ℝ) ^ (r - 1) := by
        rw [← Real.rpow_neg (by positivity), show -(1 - r) = r - 1 by ring]
        exact Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by linarith)
      calc
        |Ring.choose ((n : ℝ) + r - 1) n| ≤ C₀ * (((n : ℝ) + 1) ^ (1 - r))⁻¹ := hle₁
        _ ≤ C₀ * (n : ℝ) ^ (r - 1) := mul_le_mul_of_nonneg_left hinv_le hC₀
        _ ≤ (C₀ + C₁ + 1) * (n : ℝ) ^ (r - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) hrpow_pos.le

/-! ### Finite-sum evaluation at non-positive integers and Dirichlet series on `r < w.re` -/

/-- For non-positive integer order `r = -(m : ℝ)` (`m : ℕ`), `multipleHurwitzSeries` truncates to a
finite alternating binomial sum of length `m + 1` for all `w, x ∈ ℂ`. -/
theorem multipleHurwitzSeries_neg_natCast (m : ℕ) (w x : ℂ) :
    multipleHurwitzSeries (-(m : ℝ)) w x =
      ∑ n ∈ Finset.range (m + 1), ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * (x + (n : ℂ)) ^ (-w) := by
  rw [multipleHurwitzSeries_def, tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show Ring.choose (((n : ℝ) : ℂ) + ((-(m : ℝ) : ℝ) : ℂ) - 1) n =
        ((-1 : ℂ) ^ n * (m.choose n : ℂ)) from by
      rw [← ofReal_choose_add_sub_one (-(m : ℝ)) n, choose_add_neg_natCast_sub_one]; push_cast; rfl]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [show Ring.choose (((n : ℝ) : ℂ) + ((-(m : ℝ) : ℝ) : ℂ) - 1) n = 0 from by
      rw [← ofReal_choose_add_sub_one (-(m : ℝ)) n, choose_add_neg_natCast_sub_one,
        Nat.choose_eq_zero_of_lt (by omega : m < n)]
      simp]
    simp

private lemma differentiable_cpow_neg_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun w : ℂ ↦ z ^ (-w) := by
  have heq : (fun w : ℂ ↦ z ^ (-w)) = fun w : ℂ ↦ Complex.exp (Complex.log z * (-w)) :=
    funext fun w ↦ _root_.Complex.cpow_def_of_ne_zero hz (-w)
  rw [heq]; fun_prop

/-- For non-positive integer order `r = -(m : ℝ)` (`m : ℕ`) and `∀ n ≤ m, x + n ≠ 0`,
`multipleHurwitzZeta (-(m : ℝ)) w x` equals the finite alternating binomial sum for all `w ∈ ℂ`. -/
theorem multipleHurwitzZeta_neg_natCast {m : ℕ} {x : ℂ} (hx : ∀ n ≤ m, x + (n : ℂ) ≠ 0) (w : ℂ) :
    multipleHurwitzZeta (-(m : ℝ)) w x =
      ∑ n ∈ Finset.range (m + 1), ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * (x + (n : ℂ)) ^ (-w) := by
  have hanal : AnalyticOnNhd ℂ (fun w' ↦ multipleHurwitzSeries (-(m : ℝ)) w' x)
      (Set.univ \ ∅) := by
    have hdiff : Differentiable ℂ (fun w' ↦ multipleHurwitzSeries (-(m : ℝ)) w' x) := by
      rw [show (fun w' ↦ multipleHurwitzSeries (-(m : ℝ)) w' x) = fun w' ↦
          ∑ n ∈ Finset.range (m + 1), ((-1 : ℂ) ^ n * (m.choose n : ℂ)) * (x + (n : ℂ)) ^ (-w')
        from funext fun w' ↦ multipleHurwitzSeries_neg_natCast m w' x]
      exact Differentiable.fun_sum fun n hn ↦ (differentiable_cpow_neg_of_ne_zero
        (hx n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))).const_mul _
    exact hdiff.differentiableOn.analyticOnNhd (by simp)
  rw [multipleHurwitzZeta_def,
    rhpContinuation_eq_self_of_analyticOnNhd isRightwardDomain_univ finite_empty hanal
      ⟨mem_univ w, notMem_empty w⟩,
    multipleHurwitzSeries_neg_natCast]

private lemma norm_cpow_neg_le_of_re_le {z w : ℂ} (hz : z ≠ 0) {R M_im : ℝ}
    (hre : |w.re| ≤ R) (him : |w.im| ≤ M_im) :
    ‖z ^ (-w)‖ ≤ (1 + ‖z‖ + ‖z‖⁻¹) ^ R * Real.exp (Real.pi * M_im) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [_root_.Complex.cpow_def_of_ne_zero hz, norm_exp]
  have hre_eq : (Complex.log z * (-w)).re = Real.log ‖z‖ * (-w.re) + z.arg * w.im := by
    simp [mul_re, log_re, log_im]; ring
  rw [hre_eq, Real.exp_add, ← Real.rpow_def_of_pos hz_pos]
  have hbase : 1 ≤ 1 + ‖z‖ + ‖z‖⁻¹ := by
    have : 0 ≤ ‖z‖ := norm_nonneg z
    have : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg z)
    linarith
  have hrpow : ‖z‖ ^ (-w.re) ≤ (1 + ‖z‖ + ‖z‖⁻¹) ^ R := by
    rcases le_or_gt 0 (-w.re) with h0 | h0
    · exact (Real.rpow_le_rpow hz_pos.le (by
          have : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg z); linarith) h0).trans
        (Real.rpow_le_rpow_of_exponent_le hbase ((le_abs_self (-w.re)).trans (by rwa [abs_neg])))
    · rw [show ‖z‖ ^ (-w.re) = (‖z‖⁻¹) ^ w.re by
        rw [Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le]]
      exact (Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg z))
          (by have : 0 ≤ ‖z‖ := norm_nonneg z; linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hbase ((le_abs_self w.re).trans hre))
  have harg : Real.exp (z.arg * w.im) ≤ Real.exp (Real.pi * M_im) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      z.arg * w.im ≤ |z.arg * w.im| := le_abs_self _
      _ = |z.arg| * |w.im| := abs_mul _ _
      _ ≤ Real.pi * M_im := mul_le_mul (abs_arg_le_pi _) him (abs_nonneg _) Real.pi_pos.le
  exact mul_le_mul hrpow harg (Real.exp_nonneg _) (by positivity)

private lemma norm_add_natCast_cpow_neg_le {x w : ℂ} {n : ℕ} (hn : 2 * ‖x‖ + 1 ≤ (n : ℝ)) :
    ‖(x + (n : ℂ)) ^ (-w)‖ ≤
      (2 : ℝ) ^ |w.re| * Real.exp (Real.pi * |w.im|) * (n : ℝ) ^ (-w.re) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have : 0 ≤ ‖x‖ := norm_nonneg x; linarith
  have hlow : (n : ℝ) / 2 ≤ ‖x + (n : ℂ)‖ := by
    have htri : (n : ℝ) - ‖x‖ ≤ ‖(n : ℂ) + x‖ := by
      simpa [Complex.norm_natCast] using norm_sub_norm_le (n : ℂ) (-x)
    rw [add_comm]; linarith
  have hhigh : ‖x + (n : ℂ)‖ ≤ 2 * (n : ℝ) := by
    have htri : ‖x + (n : ℂ)‖ ≤ ‖x‖ + (n : ℝ) := by
      simpa [Complex.norm_natCast] using norm_add_le x (n : ℂ)
    linarith
  have hz_pos : 0 < ‖x + (n : ℂ)‖ := by linarith
  have hz_ne : x + (n : ℂ) ≠ 0 := norm_pos_iff.mp hz_pos
  rw [_root_.Complex.cpow_def_of_ne_zero hz_ne, norm_exp]
  have hre : (Complex.log (x + (n : ℂ)) * (-w)).re =
      Real.log ‖x + (n : ℂ)‖ * (-w.re) + (x + (n : ℂ)).arg * w.im := by
    simp [mul_re, log_re, log_im]; ring
  rw [hre, Real.exp_add, ← Real.rpow_def_of_pos hz_pos]
  have harg : Real.exp ((x + (n : ℂ)).arg * w.im) ≤ Real.exp (Real.pi * |w.im|) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      (x + (n : ℂ)).arg * w.im ≤ |(x + (n : ℂ)).arg * w.im| := le_abs_self _
      _ = |(x + (n : ℂ)).arg| * |w.im| := abs_mul _ _
      _ ≤ Real.pi * |w.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
  have hrpow : ‖x + (n : ℂ)‖ ^ (-w.re) ≤ (2 : ℝ) ^ |w.re| * (n : ℝ) ^ (-w.re) := by
    rcases le_or_gt 0 w.re with hwre | hwre
    · calc
        ‖x + (n : ℂ)‖ ^ (-w.re) ≤ ((n : ℝ) / 2) ^ (-w.re) :=
            Real.rpow_le_rpow_of_nonpos (half_pos hn_pos) hlow (by linarith)
        _ = (2 : ℝ) ^ |w.re| * (n : ℝ) ^ (-w.re) := by
            rw [abs_of_nonneg hwre, div_eq_mul_inv, Real.mul_rpow hn_pos.le (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
    · calc
        ‖x + (n : ℂ)‖ ^ (-w.re) ≤ (2 * (n : ℝ)) ^ (-w.re) :=
            Real.rpow_le_rpow hz_pos.le hhigh (by linarith)
        _ = (2 : ℝ) ^ |w.re| * (n : ℝ) ^ (-w.re) := by
            rw [abs_of_neg hwre, Real.mul_rpow (by norm_num) hn_pos.le]
  calc
    ‖x + (n : ℂ)‖ ^ (-w.re) * Real.exp ((x + (n : ℂ)).arg * w.im)
      ≤ ((2 : ℝ) ^ |w.re| * (n : ℝ) ^ (-w.re)) * Real.exp (Real.pi * |w.im|) :=
        mul_le_mul hrpow harg (Real.exp_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ |w.re| * Real.exp (Real.pi * |w.im|) * (n : ℝ) ^ (-w.re) := by ring

/-- Summability of the Dirichlet series defining `multipleHurwitzSeries r w x` for `r < w.re`. -/
theorem summable_multipleHurwitzSeries {r : ℝ} {w : ℂ} (x : ℂ) (hw : r < w.re) :
    Summable fun n : ℕ ↦ (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (x + (n : ℂ)) ^ (-w) := by
  obtain ⟨C, _, hC⟩ := exists_abs_choose_add_sub_one_le r
  let N₀ : ℕ := max 1 (Nat.ceil (2 * ‖x‖ + 1))
  let K : ℝ := C * ((2 : ℝ) ^ |w.re| * Real.exp (Real.pi * |w.im|))
  have hp : Summable fun n : ℕ ↦ K * (n : ℝ) ^ (r - 1 - w.re) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left K
  refine Summable.of_norm_bounded_eventually_nat hp ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnx : 2 * ‖x‖ + 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
  have hnorm_choose : ‖(Ring.choose ((n : ℝ) + r - 1) n : ℂ)‖ =
      |Ring.choose ((n : ℝ) + r - 1) n| := by
    rw [show (Ring.choose ((n : ℝ) + r - 1) n : ℂ) =
        ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) by simp [ofReal_choose_add_sub_one],
      norm_ofReal_choose_add_sub_one]
  rw [norm_mul, hnorm_choose]
  calc
    |Ring.choose ((n : ℝ) + r - 1) n| * ‖(x + (n : ℂ)) ^ (-w)‖
      ≤ (C * (n : ℝ) ^ (r - 1)) *
          ((2 : ℝ) ^ |w.re| * Real.exp (Real.pi * |w.im|) * (n : ℝ) ^ (-w.re)) :=
        mul_le_mul (hC n hn1) (norm_add_natCast_cpow_neg_le hnx) (norm_nonneg _) (by positivity)
    _ = K * ((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (-w.re)) := by ring
    _ = K * (n : ℝ) ^ (r - 1 - w.re) := by rw [← Real.rpow_add hn_pos]; ring_nf

/-- When `∀ n : ℕ, x + n ≠ 0`, `w ↦ multipleHurwitzSeries r w x` is analytic on the open half-plane
`{w : ℂ | r < w.re}`. -/
theorem analyticOnNhd_multipleHurwitzSeries {r : ℝ} {x : ℂ} (hx : ∀ n : ℕ, x + (n : ℂ) ≠ 0) :
    AnalyticOnNhd ℂ (fun w ↦ multipleHurwitzSeries r w x) {w : ℂ | r < w.re} := by
  have hopen : IsOpen {w : ℂ | r < w.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) hopen
  have hw₀_gt : r < w₀.re := hw₀
  let δ : ℝ := (w₀.re - r) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let V : Set ℂ :=
    {w : ℂ | r + δ < w.re} ∩ ({w : ℂ | |w.re| < |w₀.re| + 1} ∩ {w : ℂ | |w.im| < |w₀.im| + 1})
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_im) continuous_const))
  have hw₀_V : w₀ ∈ V := ⟨by change r + δ < w₀.re; dsimp [δ]; linarith,
    by change |w₀.re| < |w₀.re| + 1; linarith, by change |w₀.im| < |w₀.im| + 1; linarith⟩
  obtain ⟨C, _, hC⟩ := exists_abs_choose_add_sub_one_le r
  let N₀ : ℕ := max 1 (Nat.ceil (2 * ‖x‖ + 1))
  let M_V : ℝ := (2 : ℝ) ^ (|w₀.re| + 1) * Real.exp (Real.pi * (|w₀.im| + 1))
  let u : ℕ → ℝ := fun n ↦
    if n < N₀ then
      |Ring.choose ((n : ℝ) + r - 1) n| *
        ((1 + ‖x + (n : ℂ)‖ + ‖x + (n : ℂ)‖⁻¹) ^ (|w₀.re| + 1) *
          Real.exp (Real.pi * (|w₀.im| + 1)))
    else C * M_V * (n : ℝ) ^ (-1 - δ)
  have hu_sum : Summable u := by
    have htail : Summable fun n : ℕ ↦ C * M_V * (n : ℝ) ^ (-1 - δ) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left (C * M_V)
    refine htail.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    simp [u, not_lt.mpr hn]
  have hterm_diff : ∀ n : ℕ, DifferentiableOn ℂ
      (fun w : ℂ ↦ (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (x + (n : ℂ)) ^ (-w)) V :=
    fun n ↦ ((differentiable_cpow_neg_of_ne_zero (hx n)).const_mul _).differentiableOn
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ V →
      ‖(Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (x + (n : ℂ)) ^ (-w)‖ ≤ u n := by
    intro n w ⟨hw_re, hw_abs_re, hw_abs_im⟩
    have hw_re' : r + δ < w.re := hw_re
    have hw_abs_re' : |w.re| < |w₀.re| + 1 := hw_abs_re
    have hw_abs_im' : |w.im| < |w₀.im| + 1 := hw_abs_im
    have hnorm_choose : ‖(Ring.choose ((n : ℝ) + r - 1) n : ℂ)‖ =
        |Ring.choose ((n : ℝ) + r - 1) n| := by
      rw [show (Ring.choose ((n : ℝ) + r - 1) n : ℂ) =
          ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) by simp [ofReal_choose_add_sub_one],
        norm_ofReal_choose_add_sub_one]
    rw [norm_mul, hnorm_choose]
    by_cases hlt : n < N₀
    · simp only [u, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact mul_le_mul_of_nonneg_left
        (norm_cpow_neg_le_of_re_le (hx n) hw_abs_re'.le hw_abs_im'.le) (abs_nonneg _)
    · simp only [u, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      have hn : N₀ ≤ n := not_lt.mp hlt
      have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hnx : 2 * ‖x‖ + 1 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
      have hM : (2 : ℝ) ^ |w.re| * Real.exp (Real.pi * |w.im|) ≤ M_V :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_abs_re'.le)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_abs_im'.le Real.pi_pos.le))
          (Real.exp_nonneg _) (by positivity)
      calc
        |Ring.choose ((n : ℝ) + r - 1) n| * ‖(x + (n : ℂ)) ^ (-w)‖
          ≤ (C * (n : ℝ) ^ (r - 1)) * (M_V * (n : ℝ) ^ (-w.re)) :=
            mul_le_mul (hC n hn1)
              ((norm_add_natCast_cpow_neg_le hnx).trans
                (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hn_pos.le _)))
              (norm_nonneg _) (by positivity)
        _ = C * M_V * (n : ℝ) ^ (r - 1 - w.re) := by
            rw [show (C * (n : ℝ) ^ (r - 1)) * (M_V * (n : ℝ) ^ (-w.re)) =
              C * M_V * ((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (-w.re)) by ring,
              ← Real.rpow_add hn_pos]; ring_nf
        _ ≤ C * M_V * (n : ℝ) ^ (-1 - δ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith))
              (by positivity)
  have hdiff_V : DifferentiableOn ℂ (fun w : ℂ ↦ multipleHurwitzSeries r w x) V :=
    differentiableOn_tsum_of_summable_norm hu_sum hterm_diff hV_open hbound
  exact (hdiff_V.differentiableAt (hV_open.mem_nhds hw₀_V)).differentiableWithinAt

/-- Agreement of `multipleHurwitzZeta r w x` with `multipleHurwitzSeries r w x` on `r < w.re`
whenever `∀ n : ℕ, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_eq_multipleHurwitzSeries {r : ℝ} {w x : ℂ} (hw : r < w.re)
    (hx : ∀ n : ℕ, x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta r w x = multipleHurwitzSeries r w x := by
  have hanal : AnalyticOnNhd ℂ (fun w' ↦ multipleHurwitzSeries r w' x)
      ({w' : ℂ | r < w'.re} \ ∅) := by
    simpa using analyticOnNhd_multipleHurwitzSeries hx
  exact rhpContinuation_eq_self_of_analyticOnNhd (isRightwardDomain_re_gt r) finite_empty hanal
    ⟨hw, notMem_empty w⟩

/-- Dirichlet series representation of `multipleHurwitzZeta r w x` on `r < w.re` whenever
`∀ n : ℕ, x + n ≠ 0`. -/
theorem multipleHurwitzZeta_eq_tsum {r : ℝ} {w x : ℂ} (hw : r < w.re)
    (hx : ∀ n : ℕ, x + (n : ℂ) ≠ 0) :
    multipleHurwitzZeta r w x =
      ∑' n : ℕ, (Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (x + (n : ℂ)) ^ (-w) :=
  multipleHurwitzZeta_eq_multipleHurwitzSeries hw hx

/-! ### Riemann integral representations on `(0, ∞)` and `(1, ∞)` -/

private lemma one_sub_exp_neg_rpow_le_Ioc (r : ℝ) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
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

private lemma one_sub_exp_neg_rpow_le_Ioi_one (r : ℝ) {t : ℝ} (ht : 1 < t) :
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

private lemma integrableOn_rpow_Ioc_zero_one {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrable_piecewise_Ioc_Ioi {b₁ b₂ : ℝ → ℝ}
    (hb₁ : IntegrableOn b₁ (Ioc 0 1)) (hb₂ : IntegrableOn b₂ (Ioi 1)) :
    Integrable (Set.piecewise (Ioc 0 1) b₁ b₂) (volume.restrict (Ioi 0)) := by
  change IntegrableOn (Set.piecewise (Ioc 0 1) b₁ b₂) (Ioi 0)
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · exact hb₁.congr_fun (fun t ht ↦ by simp [Set.piecewise, ht]) measurableSet_Ioc
  · refine hb₂.congr_fun (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
    have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_le_of_gt ht h.2
    simp [Set.piecewise, hnot]

private lemma aestronglyMeasurable_multipleHurwitz_Ioi_zero (r : ℝ) (w x : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  have h1 : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (-r)) (Ioi 0) :=
    ContinuousOn.rpow_const (by fun_prop) fun t (ht : 0 < t) ↦
      Or.inl (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne')
  have h2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1)) (Ioi 0) :=
    ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦
      Or.inl (by simpa using ht)
  exact ((continuous_ofReal.comp_continuousOn h1).mul (by fun_prop)).mul h2

/-- Bochner integrability on `(0, ∞)` of the Riemann integrand for `ζ_r(w; x)` whenever `0 < x.re`
and `r < w.re`. -/
theorem integrableOn_multipleHurwitz_Ioi_zero {r : ℝ} {w x : ℂ} (hx : 0 < x.re) (hw : r < w.re) :
    IntegrableOn
      (fun t : ℝ ↦
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1))
      (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun t : ℝ ↦ max 1 ((2 : ℝ) ^ r) * t ^ (w.re - r - 1)) (Ioc 0 1) :=
      (integrableOn_rpow_Ioc_zero_one (by linarith)).const_mul _
    refine hdom.mono'
      ((aestronglyMeasurable_multipleHurwitz_Ioi_zero r w x).mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht₀, ht₁⟩
    have hexp_le : Real.exp ((-x * (t : ℂ)).re) ≤ 1 := by
      have hre : (-x * (t : ℂ)).re = -(x.re * t) := by simp
      rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hpos : 0 ≤ (1 - Real.exp (-t)) ^ (-r) :=
      Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_exp,
      norm_cpow_eq_rpow_re_of_pos ht₀, sub_re, one_re]
    calc
      (1 - Real.exp (-t)) ^ (-r) * Real.exp ((-x * (t : ℂ)).re) * t ^ (w.re - 1)
        ≤ (max 1 ((2 : ℝ) ^ r) * t ^ (-r)) * 1 * t ^ (w.re - 1) :=
          mul_le_mul (mul_le_mul (one_sub_exp_neg_rpow_le_Ioc r ht₀ ht₁) hexp_le
            (Real.exp_nonneg _) (by positivity)) le_rfl (Real.rpow_nonneg ht₀.le _) (by positivity)
      _ = max 1 ((2 : ℝ) ^ r) * (t ^ (-r) * t ^ (w.re - 1)) := by ring
      _ = max 1 ((2 : ℝ) ^ r) * t ^ (w.re - r - 1) := by rw [← Real.rpow_add ht₀]; ring_nf
  · let K₂ : ℝ := max 1 ((1 - Real.exp (-1)) ^ (-r))
    let p₂ : ℝ := max w.re 1
    have hdom : IntegrableOn (fun t : ℝ ↦ K₂ * (t ^ (p₂ - 1) * Real.exp (-(x.re * t)))) (Ioi 1) :=
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < p₂) hx).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul K₂
    refine hdom.mono'
      ((aestronglyMeasurable_multipleHurwitz_Ioi_zero r w x).mono_set
        (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hpos : 0 ≤ (1 - Real.exp (-t)) ^ (-r) :=
      Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_exp,
      norm_cpow_eq_rpow_re_of_pos ht₀, sub_re, one_re]
    have hre : (-x * (t : ℂ)).re = -(x.re * t) := by simp
    rw [hre]
    have htpow : t ^ (w.re - 1) ≤ t ^ (p₂ - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht.le (by dsimp [p₂]; linarith [le_max_left w.re 1])
    calc
      (1 - Real.exp (-t)) ^ (-r) * Real.exp (-(x.re * t)) * t ^ (w.re - 1)
        ≤ K₂ * Real.exp (-(x.re * t)) * t ^ (p₂ - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (one_sub_exp_neg_rpow_le_Ioi_one r ht)
            (Real.exp_nonneg _)) htpow (Real.rpow_nonneg ht₀.le _) (by positivity)
      _ = K₂ * (t ^ (p₂ - 1) * Real.exp (-(x.re * t))) := by ring

/-- Bochner integrability on `(1, ∞)` of the logarithmic Riemann integrand for `ζ_r(w; x)` whenever
`0 < x.re` and `r < w.re`. -/
theorem integrableOn_multipleHurwitz_Ioi_one {r : ℝ} {w x : ℂ} (hx : 0 < x.re) (hw : r < w.re) :
    IntegrableOn
      (fun u : ℝ ↦
        (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-x - 1) * (Real.log u : ℂ) ^ (w - 1))
      (Ioi 1) := by
  rw [integrableOn_mul_cpow_mul_log_cpow_Ioi_one_iff (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ))]
  refine (integrableOn_multipleHurwitz_Ioi_zero hx hw).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Real.exp_neg]

/-- For every `r : ℝ` and `0 < x.re`, the `(0, ∞)` Riemann integral factor is holomorphic in `w` on
`{w : ℂ | r < w.re}`. -/
theorem analyticOnNhd_integral_multipleHurwitz_Ioi_zero (r : ℝ) {x : ℂ} (hx : 0 < x.re) :
    AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1))
      {w : ℂ | r < w.re} := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℂ → ℝ → ℂ := fun w t ↦
    (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1)
  have hopen : IsOpen {w : ℂ | r < w.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) hopen
  have hw₀_gt : r < w₀.re := hw₀
  let δ : ℝ := (w₀.re - r) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let S : Set ℂ := {w : ℂ | r + δ < w.re} ∩ {w : ℂ | w.re < w₀.re + 1}
  have hS_nhds : S ∈ 𝓝 w₀ :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).mem_nhds
      ⟨by change r + δ < w₀.re; dsimp [δ]; linarith, by change w₀.re < w₀.re + 1; linarith⟩
  let K' : ℂ → ℝ → ℂ := fun w t ↦ K w t * (Real.log t : ℂ)
  let b₁ : ℝ → ℝ := fun t ↦ max 1 ((2 : ℝ) ^ r) * (δ / 2)⁻¹ * t ^ (δ / 2 - 1)
  let K₂ : ℝ := max 1 ((1 - Real.exp (-1)) ^ (-r))
  let p₂ : ℝ := max (w₀.re + 2) 1
  let b₂ : ℝ → ℝ := fun t ↦ K₂ * (t ^ (p₂ - 1) * Real.exp (-(x.re * t)))
  let bound : ℝ → ℝ := Set.piecewise (Ioc 0 1) b₁ b₂
  have hbound_int : Integrable bound μ :=
    integrable_piecewise_Ioc_Ioi
      ((integrableOn_rpow_Ioc_zero_one (by linarith : -1 < δ / 2 - 1)).const_mul _)
      (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < p₂) hx).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul K₂)
  have hmeas' : AEStronglyMeasurable (K' w₀) μ := by
    refine (aestronglyMeasurable_multipleHurwitz_Ioi_zero r w₀ x).mul ?_
    have hlog_cont : ContinuousOn Real.log (Ioi 0) :=
      Real.continuousOn_log.mono (fun t (ht : 0 < t) ↦ ht.ne' : Ioi (0 : ℝ) ⊆ {0}ᶜ)
    exact (continuous_ofReal.comp_continuousOn hlog_cont).aestronglyMeasurable measurableSet_Ioi
  have hderiv_le : ∀ᵐ t ∂μ, ∀ w ∈ S, ‖K' w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w ⟨hw_lo, hw_hi⟩
    have hw_lo' : r + δ < w.re := hw_lo
    have hw_hi' : w.re < w₀.re + 1 := hw_hi
    dsimp only [K', K]
    have hpos : 0 ≤ (1 - Real.exp (-t)) ^ (-r) :=
      Real.rpow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_exp,
      norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, Complex.norm_real, Real.norm_eq_abs]
    by_cases ht₁ : t ≤ 1
    · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht₁⟩
      simp only [bound, Set.piecewise, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, b₁]
      have hlog_le : |Real.log t| ≤ (δ / 2)⁻¹ * t ^ (-δ / 2) := by
        rw [abs_of_nonpos (Real.log_nonpos ht.le ht₁)]
        have hexp_ge : 1 + (δ / 2) * (-Real.log t) ≤ t ^ (-δ / 2) := by
          rw [Real.rpow_def_of_pos ht, show Real.log t * (-δ / 2) = (δ / 2) * (-Real.log t) by ring]
          linarith [Real.add_one_le_exp ((δ / 2) * (-Real.log t))]
        rw [le_inv_mul_iff₀ (half_pos hδ_pos)]
        linarith
      have hexp_le : Real.exp ((-x * (t : ℂ)).re) ≤ 1 := by
        have hre : (-x * (t : ℂ)).re = -(x.re * t) := by simp
        rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
      have htpow : t ^ (w.re - 1) ≤ t ^ (r + δ - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)
      calc
        (1 - Real.exp (-t)) ^ (-r) * Real.exp ((-x * (t : ℂ)).re) * t ^ (w.re - 1) * |Real.log t|
          ≤ ((max 1 ((2 : ℝ) ^ r) * t ^ (-r)) * 1 * t ^ (r + δ - 1)) *
              ((δ / 2)⁻¹ * t ^ (-δ / 2)) :=
            mul_le_mul (mul_le_mul (mul_le_mul (one_sub_exp_neg_rpow_le_Ioc r ht ht₁) hexp_le
              (Real.exp_nonneg _) (by positivity)) htpow (Real.rpow_nonneg ht.le _) (by positivity))
              hlog_le (abs_nonneg _) (by positivity)
        _ = max 1 ((2 : ℝ) ^ r) * (δ / 2)⁻¹ * (t ^ (-r) * t ^ (r + δ - 1) * t ^ (-δ / 2)) := by
            ring
        _ = max 1 ((2 : ℝ) ^ r) * (δ / 2)⁻¹ * t ^ (δ / 2 - 1) := by
            rw [← Real.rpow_add ht, ← Real.rpow_add ht]; ring_nf
    · have ht_gt : 1 < t := not_le.mp ht₁
      have hnot : t ∉ Ioc (0 : ℝ) 1 := fun h ↦ not_le_of_gt ht_gt h.2
      simp only [bound, Set.piecewise, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, b₂]
      have hre : (-x * (t : ℂ)).re = -(x.re * t) := by simp
      rw [hre]
      have hlog_le : |Real.log t| ≤ t := by
        rw [abs_of_pos (Real.log_pos ht_gt)]; linarith [Real.log_le_sub_one_of_pos ht]
      have htpow : t ^ (w.re - 1) * |Real.log t| ≤ t ^ (p₂ - 1) := by
        calc
          t ^ (w.re - 1) * |Real.log t| ≤ t ^ (w.re - 1) * t ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg ht.le _)
          _ = t ^ w.re := by rw [← Real.rpow_add ht, sub_add_cancel]
          _ ≤ t ^ (p₂ - 1) := Real.rpow_le_rpow_of_exponent_le ht_gt.le (by
              dsimp [p₂]; linarith [le_max_left (w₀.re + 2) 1])
      calc
        (1 - Real.exp (-t)) ^ (-r) * Real.exp (-(x.re * t)) * t ^ (w.re - 1) * |Real.log t|
          = (1 - Real.exp (-t)) ^ (-r) * ((t ^ (w.re - 1) * |Real.log t|) *
              Real.exp (-(x.re * t))) := by ring
        _ ≤ K₂ * (t ^ (p₂ - 1) * Real.exp (-(x.re * t))) :=
            mul_le_mul (one_sub_exp_neg_rpow_le_Ioi_one r ht_gt)
              (mul_le_mul_of_nonneg_right htpow (Real.exp_nonneg _))
              (by positivity) (by positivity)
  have hderiv : ∀ᵐ t ∂μ, ∀ w ∈ S, HasDerivAt (fun w : ℂ ↦ K w t) (K' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w _
    have ht_ne : (t : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr ht.ne'
    have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (_root_.Complex.ofReal_log ht.le).symm
    have hcpow : HasDerivAt (fun y : ℂ ↦ (t : ℂ) ^ (y - 1))
        ((t : ℂ) ^ (w - 1) * (Real.log t : ℂ)) w := by
      have heq : (fun y : ℂ ↦ (t : ℂ) ^ (y - 1)) =
          fun y : ℂ ↦ Complex.exp (Complex.log (t : ℂ) * (y - 1)) :=
        funext fun y ↦ _root_.Complex.cpow_def_of_ne_zero ht_ne (y - 1)
      rw [heq]
      refine ((((hasDerivAt_id w).sub_const (1 : ℂ)).const_mul
        (Complex.log (t : ℂ))).cexp).congr_deriv ?_
      change Complex.exp (Complex.log (t : ℂ) * (w - 1)) * (Complex.log (t : ℂ) * 1) =
        (t : ℂ) ^ (w - 1) * (Real.log t : ℂ)
      rw [← _root_.Complex.cpow_def_of_ne_zero ht_ne (w - 1), hlog, mul_one]
    simpa [K, K', mul_assoc] using
      hcpow.const_mul ((((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K') hS_nhds
    (Eventually.of_forall fun w ↦ aestronglyMeasurable_multipleHurwitz_Ioi_zero r w x)
    (integrableOn_multipleHurwitz_Ioi_zero hx hw₀_gt) hmeas' hderiv_le hbound_int
    hderiv).2.differentiableAt.differentiableWithinAt

/-- For every `r : ℝ` and `0 < x.re`, the `(1, ∞)` logarithmic Riemann integral factor is
holomorphic in `w` on `{w : ℂ | r < w.re}`. -/
theorem analyticOnNhd_integral_multipleHurwitz_Ioi_one (r : ℝ) {x : ℂ} (hx : 0 < x.re) :
    AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ∫ u : ℝ in Ioi 1,
        (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-x - 1) * (Real.log u : ℂ) ^ (w - 1))
      {w : ℂ | r < w.re} := by
  refine (analyticOnNhd_integral_multipleHurwitz_Ioi_zero r hx).congr
    (isOpen_lt continuous_const continuous_re) fun w _ ↦ ?_
  rw [integral_mul_cpow_mul_log_cpow_Ioi_one (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Real.exp_neg]

private lemma hasSum_choose_mul_exp_neg (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ Ring.choose ((n : ℝ) + r - 1) n * Real.exp (-t) ^ n)
      ((1 - Real.exp (-t)) ^ (-r)) := by
  have hy_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hy_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hy_ball : Real.exp (-t) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal hy_pos.le, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hy_lt
  have hfp := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero r).hasSum hy_ball
  rw [zero_add, one_div, ← Real.rpow_neg (by linarith : 0 ≤ 1 - Real.exp (-t)),
    FormalMultilinearSeries.ofScalars_apply_eq'] at hfp
  refine hfp.congr_fun fun n ↦ ?_
  rw [smul_eq_mul, show r + (n : ℝ) - 1 = (n : ℝ) + r - 1 by ring]

private lemma multipleHurwitzSeries_eq_inv_Gamma_mul_integral_Ioi_zero {r : ℝ} {w x : ℂ}
    (hx : 0 < x.re) (hw : max r 0 < w.re) :
    multipleHurwitzSeries r w x =
      (Complex.Gamma w)⁻¹ * ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) *
          (t : ℂ) ^ (w - 1) := by
  rw [max_lt_iff] at hw
  obtain ⟨hwr, hw₀⟩ := hw
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (Ring.choose ((n : ℝ) + r - 1) n : ℂ) *
      ((t : ℂ) ^ (w - 1) * Complex.exp (-(x + (n : ℂ)) * (t : ℂ)))
  have hx_n : ∀ n : ℕ, 0 < (x + (n : ℂ)).re := fun n ↦ by
    simp only [add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    (integrableOn_cpow_mul_exp_neg_mul_Ioi_complex hw₀ (hx_n n)).const_mul _
  have hF_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ ∂μ := by
    have heval : ∀ n : ℕ, ∫ t : ℝ, ‖F n t‖ ∂μ =
        |Ring.choose ((n : ℝ) + r - 1) n| * ((1 / (x.re + (n : ℝ))) ^ w.re * Real.Gamma w.re) := by
      intro n
      have hcongr : (∫ t : ℝ, ‖F n t‖ ∂μ) = ∫ t : ℝ in Ioi 0,
          |Ring.choose ((n : ℝ) + r - 1) n| *
            (t ^ (w.re - 1) * Real.exp (-((x.re + (n : ℝ)) * t))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        dsimp only [F]
        have hnorm_choose : ‖(Ring.choose ((n : ℝ) + r - 1) n : ℂ)‖ =
            |Ring.choose ((n : ℝ) + r - 1) n| := by
          rw [show (Ring.choose ((n : ℝ) + r - 1) n : ℂ) =
              ((Ring.choose ((n : ℝ) + r - 1) n : ℝ) : ℂ) by simp [ofReal_choose_add_sub_one],
            norm_ofReal_choose_add_sub_one]
        rw [norm_mul, hnorm_choose, norm_mul,
          norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_exp]
        have hre : (-(x + (n : ℂ)) * (t : ℂ)).re = -((x.re + (n : ℝ)) * t) := by
          simp; ring
        rw [hre]
      rw [hcongr, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hw₀ (by simpa using hx_n n)]
    simp_rw [heval]
    obtain ⟨C, _, hC⟩ := exists_abs_choose_add_sub_one_le r
    have hΓ_pos : 0 < Real.Gamma w.re := Real.Gamma_pos_of_pos hw₀
    have hp : Summable fun n : ℕ ↦ (C * Real.Gamma w.re) * (n : ℝ) ^ (r - 1 - w.re) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_norm_bounded_eventually_nat hp ?_
    rw [Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv_le : (1 / (x.re + (n : ℝ))) ^ w.re ≤ (n : ℝ) ^ (-w.re) := by
      rw [one_div, Real.inv_rpow (by linarith), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le (by linarith) hw₀.le)
    calc
      |Ring.choose ((n : ℝ) + r - 1) n| * ((1 / (x.re + (n : ℝ))) ^ w.re * Real.Gamma w.re)
        ≤ (C * (n : ℝ) ^ (r - 1)) * ((n : ℝ) ^ (-w.re) * Real.Gamma w.re) :=
          mul_le_mul (hC n hn) (mul_le_mul_of_nonneg_right hinv_le hΓ_pos.le)
            (by positivity) (by positivity)
      _ = (C * Real.Gamma w.re) * ((n : ℝ) ^ (r - 1) * (n : ℝ) ^ (-w.re)) := by ring
      _ = (C * Real.Gamma w.re) * (n : ℝ) ^ (r - 1 - w.re) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' n : ℕ, ∫ t : ℝ, F n t ∂μ) = multipleHurwitzSeries r w x * Complex.Gamma w := by
    have hterm : ∀ n : ℕ, ∫ t : ℝ, F n t ∂μ =
        ((Ring.choose ((n : ℝ) + r - 1) n : ℂ) * (x + (n : ℂ)) ^ (-w)) * Complex.Gamma w := by
      intro n
      dsimp only [F, μ]
      rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi_complex hw₀ (hx_n n), mul_assoc]
    simp_rw [hterm, tsum_mul_right, multipleHurwitzSeries_def]
  have hrhs : (∫ t : ℝ, (∑' n : ℕ, F n t) ∂μ) =
      ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) *
          (t : ℂ) ^ (w - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hsum_real := (Complex.ofRealCLM.hasSum (hasSum_choose_mul_exp_neg r ht)).mul_right
      (Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1))
    refine (hsum_real.congr_fun fun n ↦ ?_).tsum_eq.trans ?_
    · dsimp only [F, ofRealCLM_apply]
      have hexp_pow : Complex.exp (-(t : ℂ)) ^ n * Complex.exp (-x * (t : ℂ)) =
          Complex.exp (-(x + (n : ℂ)) * (t : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; ring
      rw [show ((Ring.choose ((n : ℝ) + r - 1) n * Real.exp (-t) ^ n : ℝ) : ℂ) =
          Ring.choose (((n : ℝ) : ℂ) + (r : ℂ) - 1) n * Complex.exp (-(t : ℂ)) ^ n by
        rw [_root_.Complex.ofReal_mul, _root_.Complex.ofReal_pow, _root_.Complex.ofReal_exp,
          _root_.Complex.ofReal_neg, ofReal_choose_add_sub_one]]
      rw [← hexp_pow]
      ring
    · change (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) *
          (Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1)) =
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w - 1)
      ring
  rw [hlhs, hrhs] at hswap
  have hΓ_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero fun m hzero ↦ by
    have hre := congrArg Complex.re hzero
    simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    multipleHurwitzSeries r w x =
        (Complex.Gamma w)⁻¹ * (multipleHurwitzSeries r w x * Complex.Gamma w) := by
      field_simp [hΓ_ne]
    _ = (Complex.Gamma w)⁻¹ * ∫ t : ℝ in Ioi 0,
          (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) *
            (t : ℂ) ^ (w - 1) := by rw [hswap]

/-- Right-half-plane continuation witness for `multipleHurwitzSeries r · x` on `{w : ℂ | r < w.re}`
via the `(0, ∞)` Riemann integral whenever `0 < x.re`. -/
theorem hasRhpContinuation_multipleHurwitzSeries_of_re_pos (r : ℝ) {w x : ℂ} (hx : 0 < x.re)
    (hw : r < w.re) :
    HasRhpContinuation (fun w' ↦ multipleHurwitzSeries r w' x) w
      ((Complex.Gamma w)⁻¹ * ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) *
          (t : ℂ) ^ (w - 1)) := by
  have hinv_anal :
      AnalyticOnNhd ℂ (fun w' : ℂ ↦ (Complex.Gamma w')⁻¹) ({w' : ℂ | r < w'.re} \ ∅) := by
    have hdiff : Differentiable ℂ (fun w' : ℂ ↦ (Complex.Gamma w')⁻¹) := by
      simpa only [one_div] using Complex.differentiable_one_div_Gamma
    exact hdiff.differentiableOn.analyticOnNhd
      ((isRightwardDomain_re_gt r).isOpen_diff_finite finite_empty)
  have hint_anal : AnalyticOnNhd ℂ
      (fun w' : ℂ ↦ ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) * (t : ℂ) ^ (w' - 1))
      ({w' : ℂ | r < w'.re} \ ∅) := by
    simpa using analyticOnNhd_integral_multipleHurwitz_Ioi_zero r hx
  exact hasRhpContinuation_of_analyticOnNhd (M := max r 0) (isRightwardDomain_re_gt r)
    finite_empty (hinv_anal.mul hint_anal)
    (fun s hs ↦ (multipleHurwitzSeries_eq_inv_Gamma_mul_integral_Ioi_zero hx hs).symm)
    ⟨hw, notMem_empty w⟩

/-- Riemann integral representation of `ζ_r(w; x)` on `(0, ∞)`: valid for every `r : ℝ`,
`0 < x.re`, and `r < w.re` (in particular around `w = 0` when `r < 0`). -/
theorem multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero {r : ℝ} {w x : ℂ} (hx : 0 < x.re)
    (hw : r < w.re) :
    multipleHurwitzZeta r w x =
      (Complex.Gamma w)⁻¹ * ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) *
          (t : ℂ) ^ (w - 1) :=
  (hasRhpContinuation_multipleHurwitzSeries_of_re_pos r hx hw).rhpContinuation_eq

/-- Logarithmic Riemann integral representation of `ζ_r(w; x)` on `(1, ∞)`: valid for every `r : ℝ`,
`0 < x.re`, and `r < w.re` (in particular around `w = 0` when `r < 0`). -/
theorem multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one {r : ℝ} {w x : ℂ} (hx : 0 < x.re)
    (hw : r < w.re) :
    multipleHurwitzZeta r w x =
      (Complex.Gamma w)⁻¹ * ∫ u : ℝ in Ioi 1,
        (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-x - 1) * (Real.log u : ℂ) ^ (w - 1) := by
  rw [multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero hx hw]
  congr 1
  rw [integral_mul_cpow_mul_log_cpow_Ioi_one (fun u : ℝ ↦ (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Real.exp_neg]

/-- Specialization of the `(0, ∞)` Riemann integral representation to `max r 0 < w.re`. -/
theorem multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero_of_max_lt {r : ℝ} {w x : ℂ}
    (hx : 0 < x.re) (hw : max r 0 < w.re) :
    multipleHurwitzZeta r w x =
      (Complex.Gamma w)⁻¹ * ∫ t : ℝ in Ioi 0,
        (((1 - Real.exp (-t)) ^ (-r) : ℝ) : ℂ) * Complex.exp (-x * (t : ℂ)) *
          (t : ℂ) ^ (w - 1) :=
  multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_zero hx ((le_max_left r 0).trans_lt hw)

/-- Specialization of the `(1, ∞)` Riemann integral representation to `max r 0 < w.re`. -/
theorem multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one_of_max_lt {r : ℝ} {w x : ℂ}
    (hx : 0 < x.re) (hw : max r 0 < w.re) :
    multipleHurwitzZeta r w x =
      (Complex.Gamma w)⁻¹ * ∫ u : ℝ in Ioi 1,
        (((1 - u⁻¹) ^ (-r) : ℝ) : ℂ) * (u : ℂ) ^ (-x - 1) * (Real.log u : ℂ) ^ (w - 1) :=
  multipleHurwitzZeta_eq_inv_Gamma_mul_integral_Ioi_one hx ((le_max_left r 0).trans_lt hw)

end Complex

end Papers.arxiv_1304_2472
