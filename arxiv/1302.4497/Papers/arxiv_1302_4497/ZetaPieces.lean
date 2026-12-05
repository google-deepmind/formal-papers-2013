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
public import Papers.arxiv_1302_4497.Spectrum

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Partition of the Spectral Zeta Function and Shared Gaussian Decay Tools

Section 2 of Jimenez and Vanegas, *Calculation of the determinant in the Wheeler-De Witt equation*:
shared lattice-Gaussian summation and decay bounds, four-way partition of `spectralZeta` into
`zetaPiece1`–`zetaPiece4`, Mellin integral and derivative at `s = 0` for `zetaPiece1`, and the
one-dimensional parameters `paramAlpha` and `paramGamma` under standard Lean axioms.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped UpperHalfPlane

namespace Papers.arxiv_1302_4497

/-! ### Shared summation and Gaussian-decay helpers -/

/-- Summability of `k ↦ Real.exp (-c * k^2)` over `ℤ` for `0 < c`. -/
theorem summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2) := by
  refine (summable_exp_neg_pi_mul_add_sq (div_pos hc Real.pi_pos) 0).congr fun k ↦ ?_
  rw [add_zero]; congr 1; field_simp [Real.pi_ne_zero]

/-- Summability of a zeroed-at-one-point function from norm summability. -/
theorem summable_ite_zero_of_norm {ι α : Type*} [NormedAddCommGroup α]
    [CompleteSpace α] {f : ι → α} (hf : Summable fun x ↦ ‖f x‖)
    (b : ι) [DecidablePred (· = b)] :
    Summable fun x : ι ↦ if x = b then (0 : α) else f x :=
  hf.of_norm_bounded fun x ↦ by split_ifs <;> simp

/-- Summability of a nonnegative function zeroed at one point. -/
theorem summable_ite_zero_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : Summable f)
    (hf0 : ∀ x, 0 ≤ f x) (b : ι) [DecidablePred (· = b)] :
    Summable fun x : ι ↦ if x = b then (0 : ℝ) else f x :=
  hf.of_nonneg_of_le (fun x ↦ by split_ifs <;> [exact le_rfl; exact hf0 x])
    fun x ↦ by split_ifs <;> [exact hf0 x; exact le_rfl]

/-- Even punctured `ℤ`-sum reduces to twice the positive `ℕ`-sum. -/
theorem tsum_ite_zero_even_real {f : ℤ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (heven : ∀ k : ℤ, f (-k) = f k) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else f k) =
      2 * ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
  let g : ℤ → ℝ := fun k ↦ if k = 0 then 0 else f k
  have hg : Summable g := summable_ite_zero_of_nonneg hf hf0 0
  have hgeven : Function.Even g := fun k ↦ by
    dsimp [g]
    by_cases hk : k = 0
    · simp [hk]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp [hk, hnk, heven k]
  have h1 : (∑' k : ℤ, g k) = g 0 + 2 * ∑' k : ℕ+, g k := by
    simpa [nsmul_eq_mul] using tsum_int_eq_zero_add_two_mul_tsum_pnat hgeven hg
  have hg0 : g 0 = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hpnat : (∑' k : ℕ+, g k) = ∑' k : ℕ, f ((k + 1 : ℕ) : ℤ) := by
    have hsub := tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ g (k : ℤ))
    refine hsub.trans (tsum_congr fun k ↦ ?_)
    dsimp [g]
    exact ite_eq_right_iff.mpr fun hk ↦ by omega
  change ∑' k : ℤ, g k = _
  rw [h1, hg0, zero_add, hpnat]

/-- Geometric upper bound on `∑'_{k ≠ 0} exp (-c k^2)` when `0 < c₀ ≤ c`. -/
theorem tsum_ite_zero_exp_neg_sq_le {c₀ c : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-c * (k : ℝ) ^ 2)) ≤
      2 / (1 - Real.exp (-c₀)) * Real.exp (-c) := by
  have hc_pos : 0 < c := hc₀.trans_le hc
  have hsum : Summable fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2) := summable_exp_neg_mul_sq hc_pos
  have heven : ∀ k : ℤ, Real.exp (-c * ((-k : ℤ) : ℝ) ^ 2) = Real.exp (-c * (k : ℝ) ^ 2) :=
    fun k ↦ by push_cast; ring_nf
  rw [tsum_ite_zero_even_real hsum (fun _ ↦ (Real.exp_pos _).le) heven]
  have hr : Real.exp (-c₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun k : ℕ ↦ Real.exp (-c) * (Real.exp (-c₀)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  have hnat_sum : Summable fun k : ℕ ↦ Real.exp (-c * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) := by
    have h1 := ((summable_int_iff_summable_nat_and_neg.mp hsum).1)
    exact ((summable_nat_add_iff 1).mpr h1).congr fun k ↦ by push_cast; rfl
  have hnat : (∑' k : ℕ, Real.exp (-c * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) ≤
      Real.exp (-c) * (1 - Real.exp (-c₀))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hr, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hnat_sum hgeom
    have hk : (1 + (k : ℝ)) ≤ (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
      have hk1 : (1 + (k : ℝ)) ≤ (1 + (k : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using hk1
    calc Real.exp (-c * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)
        ≤ Real.exp (-c - c₀ * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h1 : c₀ * (k : ℝ) ≤ c * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)
          nlinarith
      _ = Real.exp (-c) * Real.exp (-(k : ℝ) * c₀) := by rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (-c) * (Real.exp (-c₀)) ^ k := by
          congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
  have hle2 : 2 * ∑' k : ℕ, Real.exp (-c * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) ≤
      2 * (Real.exp (-c) * (1 - Real.exp (-c₀))⁻¹) :=
    mul_le_mul_of_nonneg_left hnat zero_le_two
  linarith [show 2 * (Real.exp (-c) * (1 - Real.exp (-c₀))⁻¹) =
    2 / (1 - Real.exp (-c₀)) * Real.exp (-c) by ring]

/-- Uniform upper bound on `∑' k : ℤ, Real.exp (-Real.pi * a * k^2)` for `0 < a`. -/
theorem tsum_exp_neg_pi_mul_sq_le {a : ℝ} (ha : 0 < a) :
    (∑' k : ℤ, Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) ≤
      1 + 2 / (1 - Real.exp (-Real.pi * a)) := by
  have hpi : 0 < Real.pi * a := mul_pos Real.pi_pos ha
  have hsum : Summable fun k : ℤ ↦ Real.exp (-Real.pi * a * (k : ℝ) ^ 2) :=
    (summable_exp_neg_mul_sq hpi).congr fun k ↦ by congr 1; ring
  rw [hsum.tsum_eq_add_tsum_ite 0]
  have h0 : Real.exp (-Real.pi * a * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  have htail := tsum_ite_zero_exp_neg_sq_le hpi le_rfl
  have hexp : Real.exp (-(Real.pi * a)) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
  have hcongr_tail :
      (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) =
      fun k : ℤ ↦ if k = 0 then (0 : ℝ) else Real.exp (-(Real.pi * a) * (k : ℝ) ^ 2) := by
    ext k; split_ifs <;> [rfl; (congr 1; ring)]
  have htail' : (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) ≤
      2 / (1 - Real.exp (-(Real.pi * a))) * Real.exp (-(Real.pi * a)) := by
    rw [hcongr_tail]; exact htail
  calc Real.exp (-Real.pi * a * ((0 : ℤ) : ℝ) ^ 2) +
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * a * (k : ℝ) ^ 2))
      ≤ 1 + 2 / (1 - Real.exp (-(Real.pi * a))) * Real.exp (-(Real.pi * a)) := by
        rw [h0]; exact add_le_add le_rfl htail'
    _ ≤ 1 + 2 / (1 - Real.exp (-Real.pi * a)) := by
        have hmul : 2 / (1 - Real.exp (-(Real.pi * a))) * Real.exp (-(Real.pi * a)) ≤
            2 / (1 - Real.exp (-(Real.pi * a))) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        simpa [neg_mul] using
          (by linarith [hmul] :
            1 + 2 / (1 - Real.exp (-(Real.pi * a))) * Real.exp (-(Real.pi * a)) ≤
              1 + 2 / (1 - Real.exp (-(Real.pi * a))))

/-- Absorb a `t⁻¹` factor into `Real.exp (-c / t)` by halving `c` for `0 < c, t`. -/
theorem inv_t_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    t⁻¹ * Real.exp (-c / t) ≤ (2 / c) * Real.exp (-(c / 2) / t) := by
  have hu : c / (2 * t) ≤ Real.exp (c / (2 * t)) := by
    linarith [Real.add_one_le_exp (c / (2 * t))]
  have hle : t⁻¹ ≤ (2 / c) * Real.exp (c / (2 * t)) := by
    calc t⁻¹ = (2 / c) * (c / (2 * t)) := by field_simp [hc.ne', ht.ne']
      _ ≤ (2 / c) * Real.exp (c / (2 * t)) := mul_le_mul_of_nonneg_left hu (by positivity)
  calc t⁻¹ * Real.exp (-c / t)
      ≤ ((2 / c) * Real.exp (c / (2 * t))) * Real.exp (-c / t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (2 / c) * Real.exp (-(c / 2) / t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Small-`t` exponential decay on `(0, 1]` of the punctured 1D dual theta factor. -/
theorem one_div_sqrt_mul_tsum_exp_le_Ioc {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      1 / Real.sqrt (a * t) *
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) ≤
          C * Real.exp (-(Real.pi / (2 * a)) / t) := by
  have hc0 : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have h1m : 0 < 1 - Real.exp (-(Real.pi / a)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨1 / Real.sqrt a * (2 / (1 - Real.exp (-(Real.pi / a)))) * (2 / (Real.pi / a)),
    by positivity, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hsum := tsum_ite_zero_exp_neg_sq_le hc0 (div_le_div_of_nonneg_left Real.pi_pos.le
    (mul_pos ha ht0) (mul_le_of_le_one_right ha.le ht1))
  have hsum' : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
      Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) ≤
      2 / (1 - Real.exp (-(Real.pi / a))) * Real.exp (-(Real.pi / a) / t) := by
    have hcongr1 : (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else
        Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) =
        fun k : ℤ ↦ if k = 0 then (0 : ℝ) else
          Real.exp (-(Real.pi / (a * t)) * (k : ℝ) ^ 2) := by
      ext k; split_ifs <;> [rfl; (congr 1; ring)]
    rw [hcongr1]
    exact hsum.trans_eq (by congr 2; ring)
  have hsqrt_t : t ≤ Real.sqrt t := by
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_right ht0.le ht1)
  have hinv_sqrt : 1 / Real.sqrt (a * t) ≤ 1 / Real.sqrt a * t⁻¹ := by
    rw [Real.sqrt_mul ha.le, one_div, mul_inv, one_div]
    exact mul_le_mul_of_nonneg_left
      (by simpa [one_div] using one_div_le_one_div_of_le ht0 hsqrt_t) (by positivity)
  have hexp_t := inv_t_mul_exp_neg_le hc0 ht0
  calc 1 / Real.sqrt (a * t) *
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)))
      ≤ (1 / Real.sqrt a * t⁻¹) *
          (2 / (1 - Real.exp (-(Real.pi / a))) * Real.exp (-(Real.pi / a) / t)) :=
        mul_le_mul hinv_sqrt hsum'
          (tsum_nonneg fun k ↦ by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
          (by positivity)
    _ = 1 / Real.sqrt a * (2 / (1 - Real.exp (-(Real.pi / a)))) *
          (t⁻¹ * Real.exp (-(Real.pi / a) / t)) := by ring
    _ ≤ 1 / Real.sqrt a * (2 / (1 - Real.exp (-(Real.pi / a)))) *
          ((2 / (Real.pi / a)) * Real.exp (-(Real.pi / a / 2) / t)) :=
        mul_le_mul_of_nonneg_left hexp_t (by positivity)
    _ = 1 / Real.sqrt a * (2 / (1 - Real.exp (-(Real.pi / a)))) * (2 / (Real.pi / a)) *
          Real.exp (-(Real.pi / (2 * a)) / t) := by
        rw [show Real.pi / a / 2 = Real.pi / (2 * a) by ring]; ring

/-- Uniform bound on `(1, ∞)` of the punctured 1D dual theta factor. -/
theorem one_div_sqrt_mul_tsum_exp_le_Ioi {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 1 < t) :
    1 / Real.sqrt (a * t) *
      (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) ≤
        1 + 2 / (1 - Real.exp (-Real.pi * a)) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hat : 0 < a * t := mul_pos ha ht0
  have hsum_k : Summable fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) := by
    refine (summable_exp_neg_mul_sq (div_pos Real.pi_pos hat)).congr fun k ↦ ?_
    congr 1; ring
  have hle_full : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
      Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) ≤
      ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) :=
    (summable_ite_zero_of_nonneg hsum_k (fun _ ↦ (Real.exp_pos _).le) 0).tsum_le_tsum
      (fun k ↦ by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsum_k
  have hps := tsum_exp_neg_pi_mul_add_sq hat 0
  simp only [add_zero, mul_zero, Real.cos_zero, one_mul] at hps
  have hle_m : 1 / Real.sqrt (a * t) *
      (∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t))) =
      ∑' m : ℤ, Real.exp (-Real.pi * (a * t) * (m : ℝ) ^ 2) := by
    rw [hps]
  have hsum_at : Summable fun m : ℤ ↦ Real.exp (-Real.pi * (a * t) * (m : ℝ) ^ 2) :=
    (summable_exp_neg_mul_sq (mul_pos Real.pi_pos hat)).congr fun m ↦ by congr 1; ring
  have hsum_a : Summable fun m : ℤ ↦ Real.exp (-Real.pi * a * (m : ℝ) ^ 2) :=
    (summable_exp_neg_mul_sq (mul_pos Real.pi_pos ha)).congr fun m ↦ by congr 1; ring
  have hmono : (∑' m : ℤ, Real.exp (-Real.pi * (a * t) * (m : ℝ) ^ 2)) ≤
      ∑' m : ℤ, Real.exp (-Real.pi * a * (m : ℝ) ^ 2) :=
    hsum_at.tsum_le_tsum (fun m ↦ by
      apply Real.exp_le_exp.mpr
      have h1 : a ≤ a * t := le_mul_of_one_le_right ha.le ht.le
      have h2 : Real.pi * (m : ℝ) ^ 2 * a ≤ Real.pi * (m : ℝ) ^ 2 * (a * t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith) hsum_a
  calc 1 / Real.sqrt (a * t) *
        (∑' k : ℤ, if k = 0 then (0 : ℝ) else Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)))
      ≤ 1 / Real.sqrt (a * t) * ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 / (a * t)) :=
        mul_le_mul_of_nonneg_left hle_full (by positivity)
    _ = ∑' m : ℤ, Real.exp (-Real.pi * (a * t) * (m : ℝ) ^ 2) := hle_m
    _ ≤ ∑' m : ℤ, Real.exp (-Real.pi * a * (m : ℝ) ^ 2) := hmono
    _ ≤ 1 + 2 / (1 - Real.exp (-Real.pi * a)) := tsum_exp_neg_pi_mul_sq_le ha

/-! ### Four-way partition of `spectralZeta` and Piece 1 -/

/-- The `(m, n) = (0, 0)` contribution `ζ₁(s) = V₀ ^ (-s)` to `spectralZeta`. -/
noncomputable def zetaPiece1 (V₀ : ℝ) (s : ℂ) : ℂ :=
  (V₀ : ℂ) ^ (-s)

theorem zetaPiece1_def (V₀ : ℝ) (s : ℂ) :
    zetaPiece1 V₀ s = (V₀ : ℂ) ^ (-s) := by
  rw [zetaPiece1]

/-- The `n = 0, m ≠ 0` contribution `ζ₂(s) = ∑'_{m ≠ 0} l_{m,0}^{-s}` to `spectralZeta`. -/
noncomputable def zetaPiece2 (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  ∑' m : ℤ, if m = 0 then (0 : ℂ) else (torusEigenvalue τ V₀ m 0 : ℂ) ^ (-s)

theorem zetaPiece2_def (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    zetaPiece2 τ V₀ s =
      ∑' m : ℤ, if m = 0 then (0 : ℂ) else (torusEigenvalue τ V₀ m 0 : ℂ) ^ (-s) := by
  rw [zetaPiece2]

/-- The `m = 0, n ≠ 0` contribution `ζ₃(s) = ∑'_{n ≠ 0} l_{0,n}^{-s}` to `spectralZeta`. -/
noncomputable def zetaPiece3 (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℤ, if n = 0 then (0 : ℂ) else (torusEigenvalue τ V₀ 0 n : ℂ) ^ (-s)

theorem zetaPiece3_def (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    zetaPiece3 τ V₀ s =
      ∑' n : ℤ, if n = 0 then (0 : ℂ) else (torusEigenvalue τ V₀ 0 n : ℂ) ^ (-s) := by
  rw [zetaPiece3]

/-- The `m ≠ 0, n ≠ 0` contribution `ζ₄(s) = ∑'_{m, n ≠ 0} l_{m,n}^{-s}` to `spectralZeta`. -/
noncomputable def zetaPiece4 (τ : ℍ) (V₀ : ℝ) (s : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, if p.1 ≠ 0 ∧ p.2 ≠ 0 then (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s) else 0

theorem zetaPiece4_def (τ : ℍ) (V₀ : ℝ) (s : ℂ) :
    zetaPiece4 τ V₀ s =
      ∑' p : ℤ × ℤ,
        if p.1 ≠ 0 ∧ p.2 ≠ 0 then (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s) else 0 := by
  rw [zetaPiece4]

/-- Partition of `spectralZeta` into the four index regions `(0,0)`, `(m≠0,0)`, `(0,n≠0)`, and
`(m≠0, n≠0)` for `0 < V₀` and `1 < s.re`. -/
theorem spectralZeta_eq_sum_pieces {τ : ℍ} {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ} (hs : 1 < s.re) :
    spectralZeta τ V₀ s =
      zetaPiece1 V₀ s + zetaPiece2 τ V₀ s + zetaPiece3 τ V₀ s + zetaPiece4 τ V₀ s := by
  let f : ℤ × ℤ → ℂ := fun p ↦ (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s)
  have hf : Summable f := summable_torusEigenvalue_neg_cpow hV hs
  let f1 : ℤ × ℤ → ℂ := fun p ↦ if p.1 = 0 ∧ p.2 = 0 then f p else 0
  let f2 : ℤ × ℤ → ℂ := fun p ↦ if p.1 ≠ 0 ∧ p.2 = 0 then f p else 0
  let f3 : ℤ × ℤ → ℂ := fun p ↦ if p.1 = 0 ∧ p.2 ≠ 0 then f p else 0
  let f4 : ℤ × ℤ → ℂ := fun p ↦ if p.1 ≠ 0 ∧ p.2 ≠ 0 then f p else 0
  have hsum_of : ∀ P : ℤ × ℤ → Prop, ∀ [DecidablePred P],
      Summable fun p : ℤ × ℤ ↦ if P p then f p else 0 := fun P _ ↦
    hf.norm.of_norm_bounded fun p ↦ by split_ifs <;> simp
  have hf_eq : f = fun p ↦ f1 p + f2 p + f3 p + f4 p := by
    ext p; dsimp [f1, f2, f3, f4]; by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;> simp [h1, h2]
  have h1 : (∑' p : ℤ × ℤ, f1 p) = zetaPiece1 V₀ s := by
    have h00 : f (0, 0) = zetaPiece1 V₀ s := by
      simp [f, zetaPiece1_def, torusEigenvalue_def]
    rw [← h00, tsum_eq_single ((0 : ℤ), (0 : ℤ))]
    · simp [f1]
    · intro p hp; dsimp [f1]
      exact ite_eq_right_iff.mpr fun ⟨h1', h2'⟩ ↦ (hp (Prod.ext h1' h2')).elim
  have h2 : (∑' p : ℤ × ℤ, f2 p) = zetaPiece2 τ V₀ s := by
    rw [(hsum_of _).tsum_prod, zetaPiece2_def]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0
    · simp [hm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), tsum_eq_single (0 : ℤ)]
      · simp [hm, f]
      · intro n hn; dsimp [f2]; simp [hm, hn]
  have h3 : (∑' p : ℤ × ℤ, f3 p) = zetaPiece3 τ V₀ s := by
    let f3' : ℤ → ℤ → ℂ := fun m n ↦ f3 (m, n)
    have hf3' : Summable (Function.uncurry f3') := hsum_of _
    have hprod : (∑' p : ℤ × ℤ, f3 p) = ∑' m : ℤ, ∑' n : ℤ, f3' m n :=
      hf3'.tsum_prod
    rw [hprod, ← hf3'.tsum_comm, zetaPiece3_def]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [f3', f3, hn]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), tsum_eq_single (0 : ℤ)]
      · simp [f3', f3, hn, f]
      · intro m hm; dsimp [f3', f3]; simp [hm, hn]
  rw [spectralZeta_def, show (fun p : ℤ × ℤ ↦ (torusEigenvalue τ V₀ p.1 p.2 : ℂ) ^ (-s)) = f
    from rfl, hf_eq,
    ((((hsum_of _).add (hsum_of _)).add (hsum_of _)).tsum_add (hsum_of _)),
    (((hsum_of _).add (hsum_of _)).tsum_add (hsum_of _)),
    ((hsum_of _).tsum_add (hsum_of _)), h1, h2, h3, zetaPiece4_def]

/-- Mellin integral representation of `zetaPiece1 V₀ s` for `0 < V₀` and `0 < s.re`. -/
theorem zetaPiece1_eq_mellin {V₀ : ℝ} (hV : 0 < V₀) {s : ℂ} (hs : 0 < s.re) :
    zetaPiece1 V₀ s = (Complex.Gamma s)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-V₀ * t) : ℂ) := by
  have hm := mellin_comp_mul_left (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s hV
  have hG : mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s = Complex.Gamma s := by
    rw [mellin, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; simp [smul_eq_mul, mul_comm]
  rw [hG, smul_eq_mul] at hm
  have hI : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (Real.exp (-V₀ * t) : ℂ)) =
      (V₀ : ℂ) ^ (-s) * Complex.Gamma s := by
    simpa [mellin, smul_eq_mul, neg_mul] using hm
  have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [hI, mul_comm ((V₀ : ℂ) ^ (-s)), ← mul_assoc, inv_mul_cancel₀ hGne, one_mul, zetaPiece1_def]

/-- Complex derivative of `zetaPiece1 V₀` at `s = 0` equals `-(Real.log V₀ : ℂ)`. -/
theorem hasDerivAt_zetaPiece1_zero {V₀ : ℝ} (hV : 0 < V₀) :
    HasDerivAt (zetaPiece1 V₀) (-(Real.log V₀ : ℂ)) 0 := by
  have hd : HasDerivAt (fun s : ℂ ↦ (V₀ : ℂ) ^ (-s))
      ((V₀ : ℂ) ^ (-(0 : ℂ)) * Complex.log (V₀ : ℂ) * (-1)) 0 :=
    (hasDerivAt_neg 0).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hV.ne'))
  have hfn : zetaPiece1 V₀ = fun s : ℂ ↦ (V₀ : ℂ) ^ (-s) := funext (zetaPiece1_def V₀)
  rw [hfn]
  refine hd.congr_deriv ?_
  rw [neg_zero, Complex.cpow_zero, one_mul, mul_neg_one, Complex.ofReal_log hV.le]

/-! ### One-dimensional parameters -/

/-- Parameter `α = 4 π ‖τ‖² / τ₂` appearing in `zetaPiece2`. -/
noncomputable def paramAlpha (τ : ℍ) : ℝ :=
  4 * Real.pi * ‖(τ : ℂ)‖ ^ 2 / τ.im

theorem paramAlpha_def (τ : ℍ) :
    paramAlpha τ = 4 * Real.pi * ‖(τ : ℂ)‖ ^ 2 / τ.im := by
  rw [paramAlpha]

theorem paramAlpha_pos (τ : ℍ) : 0 < paramAlpha τ := by
  rw [paramAlpha_def]
  have him : 0 < τ.im := τ.im_pos
  have hnorm : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  positivity

/-- Parameter `γ = 4 π / τ₂` appearing in `zetaPiece3` and the `n`-Poisson transform. -/
noncomputable def paramGamma (τ : ℍ) : ℝ :=
  4 * Real.pi / τ.im

theorem paramGamma_def (τ : ℍ) : paramGamma τ = 4 * Real.pi / τ.im := by
  rw [paramGamma]

theorem paramGamma_pos (τ : ℍ) : 0 < paramGamma τ := by
  rw [paramGamma_def]; have him : 0 < τ.im := τ.im_pos; positivity

end Papers.arxiv_1302_4497
