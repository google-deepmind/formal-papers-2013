module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Boros and Eszter Gselmann, "Hyers--Ulam stability of derivations and linear functions",
arXiv:1307.0638v1 (2013-07-02; DOI: 10.1007/s00010-010-0026-1),
https://arxiv.org/abs/1307.0638v1.
Original paper copyright (c) 2013 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1307_0638.AdditiveInequalities

import PaperLib.Analysis.Real.CauchyFunctional
import PaperLib.Topology.EMetricSpace.ScalingContraction

/-!
# Section 3 Hyers–Ulam Stability of Derivations and Linear Functions (`arxiv-1307.0638`)

This module formalizes Section 3 of Boros and Gselmann, *Hyers--Ulam stability of derivations and
linear functions* (`arXiv:1307.0638`):

1. *Hyers' stability theorem (`\label{T3.1}`)* (`Real.hyers_additivity_stability`): specialized to
   `ℝ → ℝ` from `WeightedFunctionSpace.exists_addMonoidHom_hyers`.
2. *Main stability theorem for derivations and linear functions (`\label{T3.2}`)*
   (`Real.hyers_ulam_stability_derivation_and_linear`): any function `f : ℝ → ℝ` satisfying the
   approximate additivity inequality `|f (x + y) - f x - f y| ≤ ε₁` (`\label{Eq3.1}`) and the
   approximate power-relation inequality `|f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ ε₂` on
   `ℝ \ {0}` (`\label{Eq3.2}`) lies within uniform distance `ε₁` of `F x + lam * x` for a
   `ℚ`-derivation `F : Derivation ℚ ℝ ℝ` satisfying `((n : ℝ) - κ * (m : ℝ)) * F x = 0` and a real
   constant `lam : ℝ` (`\label{Eq3.3}`). (The redundant hypothesis `0 ≤ ε₂` follows from the
   power inequality at `x = 1` and is omitted.)
3. *Linear-function stability corollary* (`Real.hyers_ulam_stability_linear`): when
   `(n : ℝ) - κ * (m : ℝ) ≠ 0`, `F = 0` and `f` lies within uniform distance `ε₁` of `x ↦ lam * x`.
4. *Non-vacuity and separation witnesses*:
   - `Real.exists_hyersUlam_derivation_witness`: a non-additive function
     `f x = D x + (3 * (1 + x ^ 2))⁻¹` built from a nonzero `ℚ`-derivation `D ≠ 0` satisfying all
     hypotheses of `Real.hyers_ulam_stability_derivation_and_linear`
     (`n = 2, m = 1, κ = 2, ε₁ = 1, ε₂ = 2`) that cannot be uniformly approximated within `1` by any
     linear map `x ↦ lam * x`.
   - `Real.exists_hyersUlam_linear_witness`: a non-additive function
     `f x = 5 * x + (3 * (1 + x ^ 2))⁻¹` satisfying all hypotheses of
     `Real.hyers_ulam_stability_linear` (`n = 2, m = 1, κ = 1, ε₁ = 1, ε₂ = 2`) with unique
     linear approximation slope `lam = 5`.

## Main declarations

- `Papers.arxiv_1307_0638.hyers_additivity_stability`: Theorem 3.1.
- `Papers.arxiv_1307_0638.hyers_ulam_stability_derivation_and_linear`: Theorem 3.2.
- `Papers.arxiv_1307_0638.hyers_ulam_stability_linear`: linear-stability specialization when
  `(n : ℝ) - κ * m ≠ 0`.
- `Papers.arxiv_1307_0638.exists_hyersUlam_derivation_witness`,
  `Papers.arxiv_1307_0638.exists_hyersUlam_linear_witness`: non-additive witnesses separating the
  derivation and linear regimes.

## Source correspondence

- `main.tex` (Section 3):
  - Theorem 3.1: `Papers.arxiv_1307_0638.hyers_additivity_stability`.
  - Theorem 3.2: `Papers.arxiv_1307_0638.hyers_ulam_stability_derivation_and_linear`.
  - Linear-function remark (lines 730–731): `Papers.arxiv_1307_0638.hyers_ulam_stability_linear`.
-/

@[expose] public section

namespace Papers.arxiv_1307_0638

open Real

section StabilityTheorems

/-- **Hyers' Stability Theorem (1941).** If `ε ≥ 0` and `f : ℝ → ℝ` satisfies
`|f (x + y) - f x - f y| ≤ ε` for all `x, y : ℝ`, then there exists an additive function
`a : ℝ →+ ℝ` such that `|f x - a x| ≤ ε` for all `x : ℝ`. -/
theorem hyers_additivity_stability {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε) :
    ∃ a : ℝ →+ ℝ, ∀ x : ℝ, |f x - a x| ≤ ε := by
  obtain ⟨a, _, ha, _⟩ := WeightedFunctionSpace.exists_addMonoidHom_hyers (V := ℝ) (X := ℝ) hε
    (f := f) (fun x y ↦ by rw [Real.norm_eq_abs, sub_add_eq_sub_sub]; exact hf x y)
  exact ⟨a, fun x ↦ by simpa only [Real.norm_eq_abs] using ha x⟩

/-- **Hyers–Ulam Stability of Derivations and Linear Functions.** Let `ε₁ ≥ 0`, `ε₂, κ : ℝ`, and
`n, m ∈ ℤ \ {0}` with `n ≠ m`. Suppose `f : ℝ → ℝ` satisfies `|f (x + y) - f x - f y| ≤ ε₁`
for all `x, y : ℝ` and `|f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ ε₂` for all `x ≠ 0`. Then
there exist a `ℚ`-derivation `F : Derivation ℚ ℝ ℝ` and a real constant `lam : ℝ` such that
`((n : ℝ) - κ * (m : ℝ)) * F x = 0` and `|f x - (F x + lam * x)| ≤ ε₁` for all `x : ℝ`. -/
theorem hyers_ulam_stability_derivation_and_linear {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) {κ : ℝ} {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) (hnm : n ≠ m) {f : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε₁)
    (hpow : ∀ x : ℝ, x ≠ 0 → |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ ε₂) :
    ∃ F : Derivation ℚ ℝ ℝ, ∃ lam : ℝ,
      (∀ x : ℝ, ((n : ℝ) - κ * (m : ℝ)) * F x = 0) ∧
      ∀ x : ℝ, |f x - (F x + lam * x)| ≤ ε₁ := by
  obtain ⟨a, ha⟩ := hyers_additivity_stability hε₁ hadd
  let K : ℝ := (1 + |κ| * (2 : ℝ) ^ (n - m).natAbs) * ε₁ + ε₂
  have hI_bd : ∀ x ∈ Set.Ioo (1 : ℝ) 2, x ≠ 0 →
      |a (x ^ n) - κ * x ^ (n - m) * a (x ^ m)| ≤ K := by
    intro x hx hx0
    have htri : |a (x ^ n) - κ * x ^ (n - m) * a (x ^ m)| ≤
        |a (x ^ n) - f (x ^ n)| + |κ * x ^ (n - m)| * |a (x ^ m) - f (x ^ m)| +
          |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| := by
      have hid : a (x ^ n) - κ * x ^ (n - m) * a (x ^ m) =
          (a (x ^ n) - f (x ^ n)) - κ * x ^ (n - m) * (a (x ^ m) - f (x ^ m)) +
            (f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)) := by ring
      rw [hid]
      calc |(a (x ^ n) - f (x ^ n)) - κ * x ^ (n - m) * (a (x ^ m) - f (x ^ m)) +
              (f (x ^ n) - κ * x ^ (n - m) * f (x ^ m))|
          ≤ |(a (x ^ n) - f (x ^ n)) - κ * x ^ (n - m) * (a (x ^ m) - f (x ^ m))| +
              |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| := abs_add_le _ _
        _ ≤ (|a (x ^ n) - f (x ^ n)| + |κ * x ^ (n - m) * (a (x ^ m) - f (x ^ m))|) +
              |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = |a (x ^ n) - f (x ^ n)| + |κ * x ^ (n - m)| * |a (x ^ m) - f (x ^ m)| +
              |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| := by rw [abs_mul]
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_pow_le : |x ^ (n - m)| ≤ (2 : ℝ) ^ (n - m).natAbs := by
      rw [abs_of_pos (zpow_pos hx_pos _)]
      rcases le_or_gt 0 (n - m) with hnm_pos | hnm_neg
      · have h1 := pow_le_pow_left₀ hx_pos.le hx.2.le (n - m).natAbs
        have hnat : ((n - m).natAbs : ℤ) = n - m := Int.natAbs_of_nonneg hnm_pos
        rwa [← zpow_natCast x, hnat] at h1
      · have hle1 : x ^ (n - m) ≤ 1 := zpow_le_one_of_nonpos₀ hx.1.le hnm_neg.le
        exact hle1.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have ha_n : |a (x ^ n) - f (x ^ n)| ≤ ε₁ := by rw [abs_sub_comm]; exact ha (x ^ n)
    have ha_m : |a (x ^ m) - f (x ^ m)| ≤ ε₁ := by rw [abs_sub_comm]; exact ha (x ^ m)
    have hpow_x := hpow x hx0
    calc |a (x ^ n) - κ * x ^ (n - m) * a (x ^ m)|
        ≤ |a (x ^ n) - f (x ^ n)| + |κ * x ^ (n - m)| * |a (x ^ m) - f (x ^ m)| +
            |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| := htri
      _ ≤ ε₁ + (|κ| * (2 : ℝ) ^ (n - m).natAbs) * ε₁ + ε₂ := by
          refine add_le_add (add_le_add ha_n ?_) hpow_x
          rw [abs_mul]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hx_pow_le (abs_nonneg κ)) ha_m
            (abs_nonneg _) (by positivity)
      _ = K := by dsimp [K]; ring
  obtain ⟨F, hrel, haF⟩ := exists_derivation_of_abs_pow_sub_mul_le_on_interval hn hm hnm
    ⟨1, 2, by norm_num, Set.Subset.rfl⟩ hI_bd
  refine ⟨F, a 1, hrel, fun x ↦ ?_⟩
  simpa only [← haF x] using ha x

/-- **Hyers–Ulam Stability of Linear Functions.** Let `ε₁ ≥ 0`, `ε₂, κ : ℝ`, and
`n, m ∈ ℤ \ {0}` with `n ≠ m` and `(n : ℝ) - κ * (m : ℝ) ≠ 0`. Suppose `f : ℝ → ℝ` satisfies
`|f (x + y) - f x - f y| ≤ ε₁` for all `x, y : ℝ` and
`|f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ ε₂` for all `x ≠ 0`. Then there exists `lam : ℝ`
such that `|f x - lam * x| ≤ ε₁` for all `x : ℝ`. -/
theorem hyers_ulam_stability_linear {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) {κ : ℝ} {n m : ℤ} (hn : n ≠ 0)
    (hm : m ≠ 0) (hnm : n ≠ m) (hcoeff : (n : ℝ) - κ * (m : ℝ) ≠ 0) {f : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, |f (x + y) - f x - f y| ≤ ε₁)
    (hpow : ∀ x : ℝ, x ≠ 0 → |f (x ^ n) - κ * x ^ (n - m) * f (x ^ m)| ≤ ε₂) :
    ∃ lam : ℝ, ∀ x : ℝ, |f x - lam * x| ≤ ε₁ := by
  obtain ⟨F, lam, hrel, hbd⟩ :=
    hyers_ulam_stability_derivation_and_linear hε₁ hn hm hnm hadd hpow
  refine ⟨lam, fun x ↦ ?_⟩
  have hFx0 : F x = 0 := (mul_eq_zero.mp (hrel x)).resolve_left hcoeff
  simpa only [hFx0, zero_add] using hbd x

end StabilityTheorems

section StabilityWitnesses

private lemma abs_sub_add_inv_one_add_sq_le (x y : ℝ) :
    |(3 * (1 + (x + y) ^ 2))⁻¹ - (3 * (1 + x ^ 2))⁻¹ - (3 * (1 + y ^ 2))⁻¹| ≤ 1 := by
  have hbound : ∀ t : ℝ, 0 ≤ (3 * (1 + t ^ 2))⁻¹ ∧ (3 * (1 + t ^ 2))⁻¹ ≤ 1 / 3 := fun t ↦ by
    have hden : (3 : ℝ) ≤ 3 * (1 + t ^ 2) := by nlinarith [sq_nonneg t]
    have hpos : 0 < 3 * (1 + t ^ 2) := by linarith
    refine ⟨(inv_nonneg.mpr hpos.le), ?_⟩
    rw [one_div]
    exact inv_anti₀ (by norm_num) hden
  have h1 := hbound (x + y)
  have h2 := hbound x
  have h3 := hbound y
  rw [abs_le]
  constructor <;> linarith

/-- **Derivation-Regime Non-Vacuity and Separation Witness.** There exists a genuinely
non-additive function `f : ℝ → ℝ` (constructed from a nonzero `ℚ`-derivation `D ≠ 0` plus a
smooth bounded perturbation) satisfying all hypotheses of
`Real.hyers_ulam_stability_derivation_and_linear` with `n = 2, m = 1, κ = 2, ε₁ = 1, ε₂ = 2`,
such that no linear map `x ↦ lam * x` approximates `f` within uniform distance `1`. -/
theorem exists_hyersUlam_derivation_witness :
    ∃ f : ℝ → ℝ, (∃ x y : ℝ, f (x + y) ≠ f x + f y) ∧
      (∀ x y : ℝ, |f (x + y) - f x - f y| ≤ 1) ∧
      (∀ x : ℝ, x ≠ 0 →
        |f (x ^ (2 : ℤ)) - 2 * x ^ ((2 : ℤ) - (1 : ℤ)) * f (x ^ (1 : ℤ))| ≤ 2) ∧
      ∀ lam : ℝ, ∃ x : ℝ, 1 < |f x - lam * x| := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero
  let f : ℝ → ℝ := fun x ↦ D x + (3 * (1 + x ^ 2))⁻¹
  refine ⟨f, ⟨0, 0, ?_⟩, ?_, ?_, ?_⟩
  · simp [f]
  · intro x y
    have hid : f (x + y) - f x - f y =
        (3 * (1 + (x + y) ^ 2))⁻¹ - (3 * (1 + x ^ 2))⁻¹ - (3 * (1 + y ^ 2))⁻¹ := by
      dsimp [f]
      rw [map_add]
      ring
    rw [hid]
    exact abs_sub_add_inv_one_add_sq_le x y
  · intro x hx
    have hDx2 : D (x ^ 2) = 2 * x * D x := by
      simpa using D.map_zpow_real hx 2
    have hid : f (x ^ (2 : ℤ)) - 2 * x ^ ((2 : ℤ) - (1 : ℤ)) * f (x ^ (1 : ℤ)) =
        (3 * (1 + x ^ 4))⁻¹ - 2 * x * (3 * (1 + x ^ 2))⁻¹ := by
      dsimp [f]
      rw [zpow_one, show x ^ (2 : ℤ) = x ^ 2 by norm_cast, hDx2]
      ring
    have h1 : |(3 * (1 + x ^ 4))⁻¹| ≤ 1 / 3 := by
      have hpos : 0 < 3 * (1 + x ^ 4) := by positivity
      rw [abs_of_pos (inv_pos.mpr hpos), one_div]
      exact inv_anti₀ (by norm_num) (by linarith [pow_nonneg (sq_nonneg x) 2])
    have h2 : |2 * x * (3 * (1 + x ^ 2))⁻¹| ≤ 1 / 3 := by
      have hpos : 0 < 3 * (1 + x ^ 2) := by positivity
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_inv_le_iff₀ hpos, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg (1 - |x|), sq_abs x]
    rw [hid]
    calc |(3 * (1 + x ^ 4))⁻¹ - 2 * x * (3 * (1 + x ^ 2))⁻¹|
        ≤ |(3 * (1 + x ^ 4))⁻¹| + |2 * x * (3 * (1 + x ^ 2))⁻¹| := abs_sub _ _
      _ ≤ 1 / 3 + 1 / 3 := add_le_add h1 h2
      _ ≤ 2 := by norm_num
  · intro lam
    let ψ : ℝ →+ ℝ :=
      ⟨⟨fun x ↦ D x - lam * x, by simp⟩, fun x y ↦ by dsimp; rw [map_add]; ring⟩
    have hnot_unbdd : ¬ ∀ x ∈ Set.Ioo (0 : ℝ) 1, ψ x ≤ 2 := by
      intro hbdd
      have hlin := eq_mul_one_of_bddAbove_Ioo (f := ψ) zero_lt_one hbdd
      apply hD
      ext x
      have hx := hlin x
      simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, D.map_one_eq_zero, zero_sub,
        neg_mul] at hx
      change D x = 0
      linarith
    push Not at hnot_unbdd
    obtain ⟨x, _, hx_gt⟩ := hnot_unbdd
    refine ⟨x, ?_⟩
    have hpos : 0 ≤ (3 * (1 + x ^ 2))⁻¹ := inv_nonneg.mpr (by positivity)
    have hfx_gt : 1 < f x - lam * x := by
      have : f x - lam * x = ψ x + (3 * (1 + x ^ 2))⁻¹ := by dsimp [f, ψ]; ring
      linarith
    exact hfx_gt.trans_le (le_abs_self _)

/-- **Linear-Regime Non-Vacuity Witness.** There exists a genuinely non-additive function
`f : ℝ → ℝ` satisfying all hypotheses of `Real.hyers_ulam_stability_linear` with
`n = 2, m = 1, κ = 1, ε₁ = 1, ε₂ = 2`, whose unique linear approximation within uniform distance `1`
is `x ↦ 5 * x`. -/
theorem exists_hyersUlam_linear_witness :
    ∃ f : ℝ → ℝ, (∃ x y : ℝ, f (x + y) ≠ f x + f y) ∧
      (∀ x y : ℝ, |f (x + y) - f x - f y| ≤ 1) ∧
      (∀ x : ℝ, x ≠ 0 →
        |f (x ^ (2 : ℤ)) - 1 * x ^ ((2 : ℤ) - (1 : ℤ)) * f (x ^ (1 : ℤ))| ≤ 2) ∧
      (∀ x : ℝ, |f x - 5 * x| ≤ 1) ∧
      ∀ lam : ℝ, (∀ x : ℝ, |f x - lam * x| ≤ 1) → lam = 5 := by
  let f : ℝ → ℝ := fun x ↦ 5 * x + (3 * (1 + x ^ 2))⁻¹
  refine ⟨f, ⟨0, 0, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [f]
  · intro x y
    have hid : f (x + y) - f x - f y =
        (3 * (1 + (x + y) ^ 2))⁻¹ - (3 * (1 + x ^ 2))⁻¹ - (3 * (1 + y ^ 2))⁻¹ := by
      dsimp [f]; ring
    rw [hid]
    exact abs_sub_add_inv_one_add_sq_le x y
  · intro x _
    have hid : f (x ^ (2 : ℤ)) - 1 * x ^ ((2 : ℤ) - (1 : ℤ)) * f (x ^ (1 : ℤ)) =
        (3 * (1 + x ^ 4))⁻¹ - x * (3 * (1 + x ^ 2))⁻¹ := by
      dsimp [f]
      rw [zpow_one, show x ^ (2 : ℤ) = x ^ 2 by norm_cast]
      ring
    have h1 : |(3 * (1 + x ^ 4))⁻¹| ≤ 1 / 3 := by
      have hpos : 0 < 3 * (1 + x ^ 4) := by positivity
      rw [abs_of_pos (inv_pos.mpr hpos), one_div]
      exact inv_anti₀ (by norm_num) (by linarith [pow_nonneg (sq_nonneg x) 2])
    have h2 : |x * (3 * (1 + x ^ 2))⁻¹| ≤ 1 / 3 := by
      have hpos : 0 < 3 * (1 + x ^ 2) := by positivity
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), mul_inv_le_iff₀ hpos]
      nlinarith [sq_nonneg (1 - |x|), sq_abs x]
    rw [hid]
    calc |(3 * (1 + x ^ 4))⁻¹ - x * (3 * (1 + x ^ 2))⁻¹|
        ≤ |(3 * (1 + x ^ 4))⁻¹| + |x * (3 * (1 + x ^ 2))⁻¹| := abs_sub _ _
      _ ≤ 1 / 3 + 1 / 3 := add_le_add h1 h2
      _ ≤ 2 := by norm_num
  · intro x
    have hpos : 0 < 3 * (1 + x ^ 2) := by positivity
    have hle : (3 * (1 + x ^ 2))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
    rw [show f x - 5 * x = (3 * (1 + x ^ 2))⁻¹ by dsimp [f]; ring,
      abs_of_pos (inv_pos.mpr hpos)]
    exact hle
  · intro lam hbd
    by_contra hne
    let N : ℝ := 3 / |5 - lam|
    have hbdN := hbd N
    have hdiff : |5 * N - lam * N| ≤ 1 + 1 := by
      have h1 : f N - lam * N - (f N - 5 * N) = 5 * N - lam * N := by ring
      have h2 : |f N - 5 * N| ≤ 1 := by
        have hpos : 0 < 3 * (1 + N ^ 2) := by positivity
        rw [show f N - 5 * N = (3 * (1 + N ^ 2))⁻¹ by dsimp [f]; ring,
          abs_of_pos (inv_pos.mpr hpos)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg N])
      calc |5 * N - lam * N|
          = |(f N - lam * N) - (f N - 5 * N)| := by rw [h1]
        _ ≤ |f N - lam * N| + |f N - 5 * N| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hbdN h2
    have h5lam : |5 - lam| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hval : |5 * N - lam * N| = 3 := by
      rw [show 5 * N - lam * N = (5 - lam) * N by ring, abs_mul]
      dsimp [N]
      rw [abs_of_pos (div_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))),
        mul_div_cancel₀ _ h5lam]
    linarith

end StabilityWitnesses

end Papers.arxiv_1307_0638
