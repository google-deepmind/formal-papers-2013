module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo B. Kish, "Enhanced secure key
   exchange systems based on the Johnson-noise scheme", arXiv:1302.3901,
   https://arxiv.org/abs/1302.3901, DOI: https://doi.org/10.2478/mms-2013-0017. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KLJN Circuit Algebra, Power Balance, and Instantaneous Degeneracy

This module formalizes the deterministic circuit equations, Johnson-noise spectral formulas,
linear-superposition power balance, iKLJN reduced-channel algebra, and Section 3 instantaneous
degeneracy results from Laszlo B. Kish, *"Enhanced secure key exchange systems based on the
Johnson-noise scheme"* (`arXiv:1302.3901`).

## Main definitions

* `johnsonVoltageSpectrum`: Johnson-noise voltage power density spectrum `4 k T_eff R` (Eq. (1)).
* `channelVoltageSpectrum`, `channelCurrentSpectrum`: ideal channel voltage and current power
  density spectra (Eqs. (2)–(3), (7)–(8)).
* `superpositionVoltageSpectrum`, `transferredPower`: single-source voltage spectrum and power
  transferred from one resistor's generator to the other (Eqs. (4)–(6b)).
* `channelCurrent`, `channelVoltage`: instantaneous Kirchhoff-loop current and voltage
  (Eqs. (10)–(11)).
* `reducedCurrent`, `reducedVoltage`: Bob's iKLJN reduced-channel current and voltage under a
  hypothesized resistance ratio `αHat` (Eqs. (12)–(15)).

## Main results

* `kirchhoff_loop_iff`: uniqueness and characterization of the Kirchhoff loop solution.
* `superpositionVoltageSpectrum_add`: recovery of Eq. (2) by summing Eqs. (4) and (5).
* `transferredPower_comm`, `eq6_literal_rhs_counterexample`: repaired Eqs. (6a)–(6b) with the
  bandwidth factor `Δf`, Second Law zero net power flow, and a concrete counterexample to the
  `Δf`-omitted literal RHS.
* `channelVoltageMeanSq_strict_order`, `channelCurrentMeanSq_strict_order`: strict separation
  of the `LL`, `LH`/`HL`, and `HH` mean-square levels (Eqs. (2), (3), (7), (8)).
* `reducedCurrent_hyp1`, `reducedVoltage_hyp1`, `reducedCurrent_hyp2`, `reducedVoltage_hyp2`:
  exact algebraic identities for Hypothesis-1 and Hypothesis-2 (Eqs. (12)–(15)).
* `reducedVoltage_div_reducedCurrent_hyp1`, `reducedVoltage_div_reducedCurrent_hyp2`,
  `eq20_eq21_literal_counterexample`: repaired Eqs. (20)–(21) (`-R_B` rather than `-1 / R_B`),
  concrete counterexample to the literal reciprocal, and Section 3 instantaneous degeneracy
  (`instantaneous_resistor_degeneracy`, `no_instantaneous_resistance_estimator`).
-/

public section

namespace Papers.arxiv_1302_3901

section SpectralFormulas

/-- Johnson-noise voltage power density spectrum `S_{u,R}(f) = 4 k T_eff R` of a resistor `R` at
effective temperature `T_eff` (Eq. (1), `paper.md:52`). -/
@[expose, nolint defsWithUnderscore] def johnsonVoltageSpectrum (k T_eff R : ℝ) : ℝ :=
  4 * k * T_eff * R

/-- Mean-square Johnson voltage `⟨U_R²⟩ = 4 k T_eff R Δf` across noise bandwidth `Δf`
(Eq. (1), `paper.md:52`). -/
@[expose, nolint defsWithUnderscore] def johnsonVoltageVariance (k T_eff R Δf : ℝ) : ℝ :=
  johnsonVoltageSpectrum k T_eff R * Δf

/-- Power density spectrum `S_{u,ch}(f) = 4 k T_eff (R_A R_B / (R_A + R_B))` of the ideal KLJN
channel voltage (Eq. (2), `paper.md:59`). -/
@[expose, nolint defsWithUnderscore] noncomputable def channelVoltageSpectrum
    (k T_eff R_A R_B : ℝ) : ℝ :=
  4 * k * T_eff * (R_A * R_B / (R_A + R_B))

/-- Mean-square channel voltage `⟨U_ch²⟩ = Δf * S_{u,ch}(f)` (Eq. (2), `paper.md:59`). -/
@[expose, nolint defsWithUnderscore] noncomputable def channelVoltageMeanSq
    (k T_eff Δf R_A R_B : ℝ) : ℝ :=
  Δf * channelVoltageSpectrum k T_eff R_A R_B

/-- Power density spectrum `S_{i,ch}(f) = 4 k T_eff / (R_A + R_B)` of the ideal KLJN channel
current (Eq. (3), `paper.md:65`). -/
@[expose, nolint defsWithUnderscore] noncomputable def channelCurrentSpectrum
    (k T_eff R_A R_B : ℝ) : ℝ :=
  4 * k * T_eff / (R_A + R_B)

/-- Mean-square channel current `⟨I_ch²⟩ = Δf * S_{i,ch}(f)` (Eq. (3), `paper.md:65`). -/
@[expose, nolint defsWithUnderscore] noncomputable def channelCurrentMeanSq
    (k T_eff Δf R_A R_B : ℝ) : ℝ :=
  Δf * channelCurrentSpectrum k T_eff R_A R_B

/-- Single-source channel voltage power density spectrum
`S_{src,u,ch}(f) = 4 k T_eff R_src (R_load / (R_src + R_load))²` when only the noise generator of
`R_src` is active (Eqs. (4) and (5), `paper.md:71, 77`). -/
@[expose, nolint defsWithUnderscore] noncomputable def superpositionVoltageSpectrum
    (k T_eff R_src R_load : ℝ) : ℝ :=
  4 * k * T_eff * R_src * (R_load / (R_src + R_load)) ^ 2

/-- Power `P_{src → load} = S_{src,u,ch}(f) Δf / R_load` dissipated in `R_load` by the noise
generator of `R_src` across bandwidth `Δf` (Eqs. (6a) and (6b), `paper.md:83, 89`). -/
@[expose, nolint defsWithUnderscore] noncomputable def transferredPower
    (k T_eff Δf R_src R_load : ℝ) : ℝ :=
  superpositionVoltageSpectrum k T_eff R_src R_load * Δf / R_load

/-- Positivity of the Johnson voltage variance for positive physical parameters. -/
theorem johnsonVoltageVariance_pos {k T_eff R Δf : ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hR : 0 < R) (hΔ : 0 < Δf) :
    0 < johnsonVoltageVariance k T_eff R Δf := by
  unfold johnsonVoltageVariance johnsonVoltageSpectrum
  positivity

/-- Nonnegativity of the Johnson voltage variance for nonnegative physical parameters. -/
theorem johnsonVoltageVariance_nonneg {k T_eff R Δf : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hR : 0 ≤ R) (hΔ : 0 ≤ Δf) :
    0 ≤ johnsonVoltageVariance k T_eff R Δf := by
  unfold johnsonVoltageVariance johnsonVoltageSpectrum
  positivity

/-- The channel voltage spectrum is symmetric under swapping `R_A` and `R_B` (Eq. (2)). -/
theorem channelVoltageSpectrum_comm (k T_eff R_A R_B : ℝ) :
    channelVoltageSpectrum k T_eff R_A R_B = channelVoltageSpectrum k T_eff R_B R_A := by
  unfold channelVoltageSpectrum
  ring

/-- The channel voltage mean-square is symmetric under swapping `R_A` and `R_B` (Eq. (2)). -/
theorem channelVoltageMeanSq_comm (k T_eff Δf R_A R_B : ℝ) :
    channelVoltageMeanSq k T_eff Δf R_A R_B = channelVoltageMeanSq k T_eff Δf R_B R_A := by
  unfold channelVoltageMeanSq
  rw [channelVoltageSpectrum_comm]

/-- The channel current spectrum is symmetric under swapping `R_A` and `R_B` (Eq. (3)). -/
theorem channelCurrentSpectrum_comm (k T_eff R_A R_B : ℝ) :
    channelCurrentSpectrum k T_eff R_A R_B = channelCurrentSpectrum k T_eff R_B R_A := by
  unfold channelCurrentSpectrum
  rw [add_comm]

/-- The channel current mean-square is symmetric under swapping `R_A` and `R_B` (Eq. (3)). -/
theorem channelCurrentMeanSq_comm (k T_eff Δf R_A R_B : ℝ) :
    channelCurrentMeanSq k T_eff Δf R_A R_B = channelCurrentMeanSq k T_eff Δf R_B R_A := by
  unfold channelCurrentMeanSq
  rw [channelCurrentSpectrum_comm]

/-- Linear superposition: summing the single-source channel voltage spectra from Eqs. (4) and (5)
recovers the full channel voltage spectrum of Eq. (2) (`paper.md:68–79`). -/
theorem superpositionVoltageSpectrum_add (k T_eff R_L R_H : ℝ) (hsum : R_L + R_H ≠ 0) :
    superpositionVoltageSpectrum k T_eff R_L R_H +
        superpositionVoltageSpectrum k T_eff R_H R_L =
      channelVoltageSpectrum k T_eff R_L R_H := by
  unfold superpositionVoltageSpectrum channelVoltageSpectrum
  have hsum' : R_H + R_L ≠ 0 := by rwa [add_comm]
  field_simp [hsum, hsum']
  ring

/-- Closed form for the transferred power `P_{src → load}` (repaired Eqs. (6a)–(6b), restoring
the bandwidth factor `Δf` omitted on the RHS of `paper.md:83, 89`). -/
theorem transferredPower_eq (k T_eff Δf R_src R_load : ℝ) (hload : R_load ≠ 0) :
    transferredPower k T_eff Δf R_src R_load =
      4 * k * T_eff * (R_src * R_load / (R_src + R_load) ^ 2) * Δf := by
  unfold transferredPower superpositionVoltageSpectrum
  by_cases hsum : R_src + R_load = 0
  · simp [hsum]
  · field_simp [hload, hsum]

/-- Second Law of Thermodynamics power balance: `P_{L → H} = P_{H → L}` (`paper.md:80–93`). -/
theorem transferredPower_comm (k T_eff Δf R_L R_H : ℝ) (hL : R_L ≠ 0) (hH : R_H ≠ 0) :
    transferredPower k T_eff Δf R_L R_H = transferredPower k T_eff Δf R_H R_L := by
  rw [transferredPower_eq k T_eff Δf R_L R_H hH, transferredPower_eq k T_eff Δf R_H R_L hL]
  ring

/-- Zero net power flow between Alice and Bob in thermal equilibrium (`paper.md:80–93`). -/
theorem transferredPower_net_eq_zero (k T_eff Δf R_L R_H : ℝ) (hL : R_L ≠ 0) (hH : R_H ≠ 0) :
    transferredPower k T_eff Δf R_L R_H - transferredPower k T_eff Δf R_H R_L = 0 := by
  rw [transferredPower_comm k T_eff Δf R_L R_H hL hH, sub_self]

/-- Counterexample showing that the literal right-hand sides of Eqs. (6a) and (6b) in
`paper.md:83, 89` omit the bandwidth factor `Δf`: for `k = 1`, `T_eff = 1`, `Δf = 2`, `R_L = 1`,
and `R_H = 2`, the defining expression `S_{L,u,ch} Δf / R_H` equals `16 / 9`, whereas the
`Δf`-omitted RHS equals `8 / 9`. -/
theorem eq6_literal_rhs_counterexample :
    ∃ k T_eff Δf R_L R_H : ℝ,
      0 < k ∧ 0 < T_eff ∧ 0 < Δf ∧ 0 < R_L ∧ R_L < R_H ∧
      transferredPower k T_eff Δf R_L R_H ≠
        4 * k * T_eff * (R_L * R_H / (R_L + R_H) ^ 2) ∧
      transferredPower k T_eff Δf R_H R_L ≠
        4 * k * T_eff * (R_L * R_H / (R_L + R_H) ^ 2) := by
  refine ⟨1, 1, 2, 1, 2, by positivity, by positivity, by positivity, by positivity, by linarith,
    ?_, ?_⟩
  · unfold transferredPower superpositionVoltageSpectrum
    norm_num
  · unfold transferredPower superpositionVoltageSpectrum
    norm_num

/-- Diagonal (`LL` or `HH`) channel voltage mean-square `4 k T_eff (R / 2) Δf`
(Eqs. (7) and (8), `paper.md:98, 104`). -/
theorem channelVoltageMeanSq_diag (k T_eff Δf R : ℝ) (hR : R ≠ 0) :
    channelVoltageMeanSq k T_eff Δf R R = 4 * k * T_eff * (R / 2) * Δf := by
  unfold channelVoltageMeanSq channelVoltageSpectrum
  field_simp [hR]
  ring

/-- Diagonal (`LL` or `HH`) channel current mean-square `(2 k T_eff / R) Δf`
(Eqs. (7) and (8), `paper.md:98, 104`). -/
theorem channelCurrentMeanSq_diag (k T_eff Δf R : ℝ) (hR : R ≠ 0) :
    channelCurrentMeanSq k T_eff Δf R R = 2 * k * T_eff / R * Δf := by
  unfold channelCurrentMeanSq channelCurrentSpectrum
  field_simp [hR]
  ring

/-- For fixed positive `R_B`, the channel voltage spectrum is strictly increasing in `R_A > 0`. -/
theorem channelVoltageSpectrum_lt_of_lt_left {k T_eff R₁ R₂ R_B : ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hR₁ : 0 < R₁) (hB : 0 < R_B) (hlt : R₁ < R₂) :
    channelVoltageSpectrum k T_eff R₁ R_B < channelVoltageSpectrum k T_eff R₂ R_B := by
  unfold channelVoltageSpectrum
  have hR₂ : 0 < R₂ := lt_trans hR₁ hlt
  have h1 : 0 < R₁ + R_B := by linarith
  have h2 : 0 < R₂ + R_B := by linarith
  have hfrac : R₁ * R_B / (R₁ + R_B) < R₂ * R_B / (R₂ + R_B) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [sq_pos_of_pos hB]
  have hc : 0 < 4 * k * T_eff := by positivity
  exact mul_lt_mul_of_pos_left hfrac hc

/-- For fixed positive `R_B`, the channel current spectrum is strictly decreasing in `R_A > 0`. -/
theorem channelCurrentSpectrum_lt_of_lt_left {k T_eff R₁ R₂ R_B : ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hR₁ : 0 < R₁) (hB : 0 < R_B) (hlt : R₁ < R₂) :
    channelCurrentSpectrum k T_eff R₂ R_B < channelCurrentSpectrum k T_eff R₁ R_B := by
  unfold channelCurrentSpectrum
  have h1 : 0 < R₁ + R_B := by linarith
  have h2 : 0 < R₂ + R_B := by linarith
  have hc : 0 < 4 * k * T_eff := by positivity
  exact div_lt_div_of_pos_left hc h1 (by linarith)

/-- Strict separation of the `LL`, `LH`/`HL`, and `HH` mean-square channel voltage levels when
`0 < R_L < R_H` (`paper.md:107`, Eqs. (2), (7), (8)). -/
theorem channelVoltageMeanSq_strict_order {k T_eff Δf R_L R_H : ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf) (hL : 0 < R_L) (hlt : R_L < R_H) :
    channelVoltageMeanSq k T_eff Δf R_L R_L < channelVoltageMeanSq k T_eff Δf R_L R_H ∧
      channelVoltageMeanSq k T_eff Δf R_L R_H < channelVoltageMeanSq k T_eff Δf R_H R_H := by
  unfold channelVoltageMeanSq
  have hH : 0 < R_H := lt_trans hL hlt
  refine ⟨mul_lt_mul_of_pos_left ?_ hΔ, mul_lt_mul_of_pos_left ?_ hΔ⟩
  · rw [channelVoltageSpectrum_comm k T_eff R_L R_H]
    exact channelVoltageSpectrum_lt_of_lt_left hk hT hL hL hlt
  · exact channelVoltageSpectrum_lt_of_lt_left hk hT hL hH hlt

/-- Strict separation of the `HH`, `LH`/`HL`, and `LL` mean-square channel current levels when
`0 < R_L < R_H` (`paper.md:107`, Eqs. (3), (7), (8)). -/
theorem channelCurrentMeanSq_strict_order {k T_eff Δf R_L R_H : ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf) (hL : 0 < R_L) (hlt : R_L < R_H) :
    channelCurrentMeanSq k T_eff Δf R_H R_H < channelCurrentMeanSq k T_eff Δf R_L R_H ∧
      channelCurrentMeanSq k T_eff Δf R_L R_H < channelCurrentMeanSq k T_eff Δf R_L R_L := by
  unfold channelCurrentMeanSq
  have hH : 0 < R_H := lt_trans hL hlt
  refine ⟨mul_lt_mul_of_pos_left ?_ hΔ, mul_lt_mul_of_pos_left ?_ hΔ⟩
  · exact channelCurrentSpectrum_lt_of_lt_left hk hT hL hH hlt
  · rw [channelCurrentSpectrum_comm k T_eff R_L R_H]
    exact channelCurrentSpectrum_lt_of_lt_left hk hT hL hL hlt

/-- Nonnegativity of `channelVoltageMeanSq` for nonnegative physical parameters and positive
resistances. -/
theorem channelVoltageMeanSq_nonneg {k T_eff Δf R_A R_B : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hA : 0 < R_A) (hB : 0 < R_B) :
    0 ≤ channelVoltageMeanSq k T_eff Δf R_A R_B := by
  unfold channelVoltageMeanSq channelVoltageSpectrum
  positivity

/-- Explicit algebraic formula for `channelVoltageMeanSq` (Eq. (2), `paper.md:59`). -/
theorem channelVoltageMeanSq_formula (k T_eff Δf R_A R_B : ℝ) :
    channelVoltageMeanSq k T_eff Δf R_A R_B =
      Δf * (4 * k * T_eff * (R_A * R_B / (R_A + R_B))) := rfl

/-- Explicit algebraic formula for `channelCurrentMeanSq` (Eq. (3), `paper.md:65`). -/
theorem channelCurrentMeanSq_formula (k T_eff Δf R_A R_B : ℝ) :
    channelCurrentMeanSq k T_eff Δf R_A R_B = Δf * (4 * k * T_eff / (R_A + R_B)) := rfl

/-- Variance combination identity recovering `channelVoltageMeanSq` from the two resistors'
Johnson voltage variances (Eq. (2)). -/
theorem channelVoltageMeanSq_eq_variance_comb {k T_eff Δf R_A R_B : ℝ} (hsum : R_A + R_B ≠ 0) :
    (R_B / (R_A + R_B)) ^ 2 * johnsonVoltageVariance k T_eff R_A Δf +
        (R_A / (R_A + R_B)) ^ 2 * johnsonVoltageVariance k T_eff R_B Δf =
      channelVoltageMeanSq k T_eff Δf R_A R_B := by
  unfold johnsonVoltageVariance johnsonVoltageSpectrum channelVoltageMeanSq channelVoltageSpectrum
  field_simp [hsum]
  ring

/-- Variance combination identity recovering `channelCurrentMeanSq` from the two resistors'
Johnson voltage variances (Eq. (3)). -/
theorem channelCurrentMeanSq_eq_variance_comb {k T_eff Δf R_A R_B : ℝ} (hsum : R_A + R_B ≠ 0) :
    (1 / (R_A + R_B)) ^ 2 * johnsonVoltageVariance k T_eff R_A Δf +
        (1 / (R_A + R_B)) ^ 2 * johnsonVoltageVariance k T_eff R_B Δf =
      channelCurrentMeanSq k T_eff Δf R_A R_B := by
  unfold johnsonVoltageVariance johnsonVoltageSpectrum channelCurrentMeanSq channelCurrentSpectrum
  field_simp [hsum]

/-- Single-source variance identity recovering `superpositionVoltageSpectrum * Δf`
(Eqs. (4)–(5)). -/
theorem superposition_variance_eq (k T_eff Δf R_src R_load : ℝ) :
    (R_load / (R_src + R_load)) ^ 2 * johnsonVoltageVariance k T_eff R_src Δf =
      superpositionVoltageSpectrum k T_eff R_src R_load * Δf := by
  unfold johnsonVoltageVariance johnsonVoltageSpectrum superpositionVoltageSpectrum
  ring

/-- Cancellation of the voltage-current cross-variance combination under Johnson-noise scaling
(`paper.md:93`). -/
theorem channel_cross_variance_cancel (k T_eff Δf R_A R_B : ℝ) :
    (-R_B / (R_A + R_B) ^ 2) * johnsonVoltageVariance k T_eff R_A Δf +
        (R_A / (R_A + R_B) ^ 2) * johnsonVoltageVariance k T_eff R_B Δf = 0 := by
  unfold johnsonVoltageVariance johnsonVoltageSpectrum
  ring

end SpectralFormulas

section KirchhoffAndIKLJN

/-- Instantaneous channel current `I_c = (U_B - U_A) / (R_A + R_B)` from Kirchhoff's Loop Law
(Eq. (10), `paper.md:144`). -/
@[expose, nolint defsWithUnderscore] noncomputable def channelCurrent
    (R_A R_B uA uB : ℝ) : ℝ :=
  (uB - uA) / (R_A + R_B)

/-- Instantaneous channel voltage `U_c = (R_B U_A + R_A U_B) / (R_A + R_B)` from Kirchhoff's Loop
Law (Eq. (11), `paper.md:145`). -/
@[expose, nolint defsWithUnderscore] noncomputable def channelVoltage
    (R_A R_B uA uB : ℝ) : ℝ :=
  (R_B * uA + R_A * uB) / (R_A + R_B)

/-- Bob's reduced-channel current `I_c*(αHat) = I_c - U_B / (R_B (1 + αHat))` formed by subtracting
his hypothesized own current contribution when assuming `R_A = αHat R_B`
(Eqs. (12) and (14), `paper.md:155, 165`). -/
@[expose, nolint defsWithUnderscore] noncomputable def reducedCurrent
    (R_B αHat iC uB : ℝ) : ℝ :=
  iC - uB / (R_B * (1 + αHat))

/-- Bob's reduced-channel voltage `U_c*(αHat) = U_c - αHat U_B / (1 + αHat)` formed by subtracting
his hypothesized own voltage contribution when assuming `R_A = αHat R_B`
(Eqs. (13) and (15), `paper.md:156, 166`). -/
@[expose, nolint defsWithUnderscore] noncomputable def reducedVoltage
    (αHat uC uB : ℝ) : ℝ :=
  uC - αHat * uB / (1 + αHat)

/-- Linear combination form of `channelVoltage`. -/
theorem channelVoltage_eq_linear_comb (R_A R_B uA uB : ℝ) :
    channelVoltage R_A R_B uA uB =
      (R_B / (R_A + R_B)) * uA + (R_A / (R_A + R_B)) * uB := by
  unfold channelVoltage
  ring

/-- Linear combination form of `channelCurrent`. -/
theorem channelCurrent_eq_linear_comb (R_A R_B uA uB : ℝ) :
    channelCurrent R_A R_B uA uB =
      (-(1 / (R_A + R_B))) * uA + (1 / (R_A + R_B)) * uB := by
  unfold channelCurrent
  ring

/-- Channel voltage with only Alice's source active (`uB = 0`, Eqs. (4)–(5)). -/
theorem channelVoltage_zero_right (R_src R_load uSrc : ℝ) :
    channelVoltage R_src R_load uSrc 0 = (R_load / (R_src + R_load)) * uSrc := by
  unfold channelVoltage
  ring

/-- Quadratic expansion of `channelVoltage ^ 2`. -/
theorem channelVoltage_sq_expansion (R_A R_B uA uB : ℝ) :
    channelVoltage R_A R_B uA uB ^ 2 =
      (R_B / (R_A + R_B)) ^ 2 * uA ^ 2 +
        (2 * (R_B / (R_A + R_B)) * (R_A / (R_A + R_B))) * (uA * uB) +
        (R_A / (R_A + R_B)) ^ 2 * uB ^ 2 := by
  unfold channelVoltage
  ring

/-- Quadratic expansion of `channelCurrent ^ 2`. -/
theorem channelCurrent_sq_expansion (R_A R_B uA uB : ℝ) :
    channelCurrent R_A R_B uA uB ^ 2 =
      (1 / (R_A + R_B)) ^ 2 * uA ^ 2 +
        (-2 * (1 / (R_A + R_B)) ^ 2) * (uA * uB) +
        (1 / (R_A + R_B)) ^ 2 * uB ^ 2 := by
  unfold channelCurrent
  ring

/-- Bilinear expansion of `channelVoltage * channelCurrent`. -/
theorem channelVoltage_mul_channelCurrent_expansion {R_A R_B : ℝ} (hsum : R_A + R_B ≠ 0)
    (uA uB : ℝ) :
    channelVoltage R_A R_B uA uB * channelCurrent R_A R_B uA uB =
      (-R_B / (R_A + R_B) ^ 2) * uA ^ 2 +
        ((R_B - R_A) / (R_A + R_B) ^ 2) * (uA * uB) +
        (R_A / (R_A + R_B) ^ 2) * uB ^ 2 := by
  unfold channelVoltage channelCurrent
  field_simp [hsum]
  ring

/-- Kirchhoff's Loop Law uniquely determines the channel current and voltage whenever
`R_A + R_B ≠ 0` (`paper.md:141–147`). -/
theorem kirchhoff_loop_iff {R_A R_B uA uB i u : ℝ} (hsum : R_A + R_B ≠ 0) :
    (uB - R_B * i = u ∧ uA + R_A * i = u) ↔
      i = channelCurrent R_A R_B uA uB ∧ u = channelVoltage R_A R_B uA uB := by
  unfold channelCurrent channelVoltage
  constructor
  · rintro ⟨hB, hA⟩
    have hi : i = (uB - uA) / (R_A + R_B) := by
      rw [eq_div_iff hsum]
      linarith
    refine ⟨hi, ?_⟩
    rw [← hA, hi]
    field_simp [hsum]
    ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> (field_simp [hsum]; ring)

/-- Swapping Alice and Bob preserves the channel voltage. -/
theorem channelVoltage_swap (R_A R_B uA uB : ℝ) :
    channelVoltage R_B R_A uB uA = channelVoltage R_A R_B uA uB := by
  unfold channelVoltage
  ring

/-- Swapping Alice and Bob negates the directed channel current. -/
theorem channelCurrent_swap (R_A R_B uA uB : ℝ) :
    channelCurrent R_B R_A uB uA = -channelCurrent R_A R_B uA uB := by
  unfold channelCurrent
  ring

/-- Bob's terminal Kirchhoff invariant `U_c + R_B I_c = U_B`, independent of `R_A` and `U_A`. -/
theorem kirchhoff_bob_invariant {R_A R_B : ℝ} (hsum : R_A + R_B ≠ 0) (uA uB : ℝ) :
    channelVoltage R_A R_B uA uB + R_B * channelCurrent R_A R_B uA uB = uB := by
  unfold channelVoltage channelCurrent
  field_simp [hsum]
  ring

/-- Alice's terminal Kirchhoff invariant `U_c - R_A I_c = U_A`, independent of `R_B` and `U_B`. -/
theorem kirchhoff_alice_invariant {R_A R_B : ℝ} (hsum : R_A + R_B ≠ 0) (uA uB : ℝ) :
    channelVoltage R_A R_B uA uB - R_A * channelCurrent R_A R_B uA uB = uA := by
  unfold channelVoltage channelCurrent
  field_simp [hsum]
  ring

/-- Eq. (10): channel current under `R_A = α R_B` (`paper.md:136, 144`). -/
theorem channelCurrent_of_ratio (R_B α uA uB : ℝ) :
    channelCurrent (α * R_B) R_B uA uB = (uB - uA) / (R_B * (1 + α)) := by
  unfold channelCurrent
  ring

/-- Eq. (11): channel voltage under `R_A = α R_B` (`paper.md:136, 145`). -/
theorem channelVoltage_of_ratio {R_B : ℝ} (hB : R_B ≠ 0) (α uA uB : ℝ) :
    channelVoltage (α * R_B) R_B uA uB = (uA + α * uB) / (1 + α) := by
  unfold channelVoltage
  have hden : α * R_B + R_B = R_B * (1 + α) := by ring
  rw [hden]
  by_cases h1 : 1 + α = 0
  · simp [h1]
  · field_simp [hB, h1]

/-- Decomposition of Bob's reduced-channel current for an arbitrary guessed ratio `αHat`:
the Alice component `-U_A / (R_B (1 + α))` plus a Bob leakage term proportional to `αHat - α`. -/
theorem reducedCurrent_general {R_B α αHat : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0) (uA uB : ℝ) :
    reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B uA uB) uB =
      -uA / (R_B * (1 + α)) + uB * (αHat - α) / (R_B * (1 + α) * (1 + αHat)) := by
  unfold reducedCurrent
  rw [channelCurrent_of_ratio]
  field_simp [hB, hα, hαHat]
  ring

/-- Decomposition of Bob's reduced-channel voltage for an arbitrary guessed ratio `αHat`:
the Alice component `U_A / (1 + α)` plus a Bob leakage term proportional to `α - αHat`. -/
theorem reducedVoltage_general {R_B α αHat : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0) (uA uB : ℝ) :
    reducedVoltage αHat (channelVoltage (α * R_B) R_B uA uB) uB =
      uA / (1 + α) + uB * (α - αHat) / ((1 + α) * (1 + αHat)) := by
  unfold reducedVoltage
  rw [channelVoltage_of_ratio hB]
  field_simp [hα, hαHat]
  ring

/-- Eq. (12): Bob's reduced-channel current under Hypothesis-1 (`R_A = R_B`, i.e., `αHat = 1`,
`paper.md:155`). -/
theorem reducedCurrent_hyp1 {R_B α : ℝ} (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (uA uB : ℝ) :
    reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B uA uB) uB =
      -(1 / R_B) * ((2 * uA - uB * (1 - α)) / (2 * (1 + α))) := by
  rw [reducedCurrent_general hB hα (by norm_num)]
  field_simp [hB, hα]
  ring

/-- Eq. (13): Bob's reduced-channel voltage under Hypothesis-1 (`R_A = R_B`, i.e., `αHat = 1`,
`paper.md:156`). -/
theorem reducedVoltage_hyp1 {R_B α : ℝ} (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (uA uB : ℝ) :
    reducedVoltage 1 (channelVoltage (α * R_B) R_B uA uB) uB =
      (2 * uA - uB * (1 - α)) / (2 * (1 + α)) := by
  rw [reducedVoltage_general hB hα (by norm_num)]
  field_simp [hα]
  ring

/-- Eq. (14): Bob's reduced-channel current under Hypothesis-2 (`R_A = α R_B`, i.e., `αHat = α`,
`paper.md:165`). -/
theorem reducedCurrent_hyp2 {R_B α : ℝ} (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (uA uB : ℝ) :
    reducedCurrent R_B α (channelCurrent (α * R_B) R_B uA uB) uB =
      -uA / (R_B * (1 + α)) := by
  rw [reducedCurrent_general hB hα hα]
  simp

/-- Eq. (15): Bob's reduced-channel voltage under Hypothesis-2 (`R_A = α R_B`, i.e., `αHat = α`,
`paper.md:166`). -/
theorem reducedVoltage_hyp2 {R_B α : ℝ} (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (uA uB : ℝ) :
    reducedVoltage α (channelVoltage (α * R_B) R_B uA uB) uB = uA / (1 + α) := by
  rw [reducedVoltage_general hB hα hα]
  simp

/-- Section 3 universal Ohm-law identity: for every candidate ratio `αHat ≠ -1`, Bob's reduced
voltage and reduced current satisfy `U_c*(αHat) = -R_B * I_c*(αHat)`. -/
theorem reducedVoltage_eq_neg_mul_reducedCurrent {R_B α αHat : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0) (uA uB : ℝ) :
    reducedVoltage αHat (channelVoltage (α * R_B) R_B uA uB) uB =
      -R_B * reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B uA uB) uB := by
  rw [reducedVoltage_general hB hα hαHat, reducedCurrent_general hB hα hαHat]
  field_simp [hB, hα, hαHat]
  ring

/-- General Section 3 ratio identity: whenever the reduced current is nonzero, the
voltage-to-current ratio equals `-R_B` regardless of the hypothesized ratio `αHat`. -/
theorem reducedVoltage_div_reducedCurrent_eq_neg_res {R_B α αHat uA uB : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0)
    (hi : reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B uA uB) uB ≠ 0) :
    reducedVoltage αHat (channelVoltage (α * R_B) R_B uA uB) uB /
        reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B uA uB) uB =
      -R_B := by
  rw [reducedVoltage_eq_neg_mul_reducedCurrent hB hα hαHat, mul_div_cancel_right₀ _ hi]

/-- Conductance form of the Section 3 ratio identity: `I_c*(αHat) / U_c*(αHat) = -(1 / R_B)`
whenever the reduced voltage is nonzero. -/
theorem reducedCurrent_div_reducedVoltage_eq_neg_inv {R_B α αHat uA uB : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0) (hαHat : 1 + αHat ≠ 0)
    (hu : reducedVoltage αHat (channelVoltage (α * R_B) R_B uA uB) uB ≠ 0) :
    reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B uA uB) uB /
        reducedVoltage αHat (channelVoltage (α * R_B) R_B uA uB) uB =
      -(1 / R_B) := by
  have hrel := reducedVoltage_eq_neg_mul_reducedCurrent (uA := uA) (uB := uB) hB hα hαHat
  rw [div_eq_iff hu]
  have : -(1 / R_B) * (-R_B * reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B uA uB) uB) =
      reducedCurrent R_B αHat (channelCurrent (α * R_B) R_B uA uB) uB := by
    field_simp [hB]
  rw [hrel, this]

/-- Repaired Eq. (20) (`paper.md:197`): under Hypothesis-1, `U_{c,1}* / I_{c,1}* = -R_B`. -/
theorem reducedVoltage_div_reducedCurrent_hyp1 {R_B α uA uB : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0)
    (hi : reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B uA uB) uB ≠ 0) :
    reducedVoltage 1 (channelVoltage (α * R_B) R_B uA uB) uB /
        reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B uA uB) uB =
      -R_B :=
  reducedVoltage_div_reducedCurrent_eq_neg_res hB hα (by norm_num) hi

/-- Repaired Eq. (21) (`paper.md:207`): under Hypothesis-2, `U_{c,2}* / I_{c,2}* = -R_B`. -/
theorem reducedVoltage_div_reducedCurrent_hyp2 {R_B α uA uB : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0)
    (hi : reducedCurrent R_B α (channelCurrent (α * R_B) R_B uA uB) uB ≠ 0) :
    reducedVoltage α (channelVoltage (α * R_B) R_B uA uB) uB /
        reducedCurrent R_B α (channelCurrent (α * R_B) R_B uA uB) uB =
      -R_B :=
  reducedVoltage_div_reducedCurrent_eq_neg_res hB hα hα hi

/-- Both Hypothesis-1 and Hypothesis-2 yield the identical Ohm-law ratio `-R_B`, establishing
Section 3's conclusion that instantaneous reduced-component ratios cannot distinguish the correct
hypothesis (`paper.md:194–210`). -/
theorem reduced_ratio_hyp1_eq_hyp2 {R_B α uA uB : ℝ}
    (hB : R_B ≠ 0) (hα : 1 + α ≠ 0)
    (hi1 : reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B uA uB) uB ≠ 0)
    (hi2 : reducedCurrent R_B α (channelCurrent (α * R_B) R_B uA uB) uB ≠ 0) :
    reducedVoltage 1 (channelVoltage (α * R_B) R_B uA uB) uB /
        reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B uA uB) uB =
      reducedVoltage α (channelVoltage (α * R_B) R_B uA uB) uB /
        reducedCurrent R_B α (channelCurrent (α * R_B) R_B uA uB) uB := by
  rw [reducedVoltage_div_reducedCurrent_hyp1 hB hα hi1,
    reducedVoltage_div_reducedCurrent_hyp2 hB hα hi2]

/-- Counterexample showing that the literal equations (20) and (21) in `paper.md:197, 207`
(`U_{c,k}* / I_{c,k}* = -1 / R_B`) invert `R_B`: for `R_B = 2`, `α = 3`, `uA = 1`, `uB = 0`, both
reduced ratios equal `-2 = -R_B`, not `-1 / 2 = -(1 / R_B)`. -/
theorem eq20_eq21_literal_counterexample :
    ∃ R_B α uA uB : ℝ,
      0 < R_B ∧ 0 < α ∧ α ≠ 1 ∧
      reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B uA uB) uB ≠ 0 ∧
      reducedCurrent R_B α (channelCurrent (α * R_B) R_B uA uB) uB ≠ 0 ∧
      reducedVoltage 1 (channelVoltage (α * R_B) R_B uA uB) uB /
          reducedCurrent R_B 1 (channelCurrent (α * R_B) R_B uA uB) uB ≠
        -(1 / R_B) ∧
      reducedVoltage α (channelVoltage (α * R_B) R_B uA uB) uB /
          reducedCurrent R_B α (channelCurrent (α * R_B) R_B uA uB) uB ≠
        -(1 / R_B) := by
  refine ⟨2, 3, 1, 0, by positivity, by positivity, by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold reducedCurrent channelCurrent
    norm_num
  · unfold reducedCurrent channelCurrent
    norm_num
  · unfold reducedVoltage reducedCurrent channelVoltage channelCurrent
    norm_num
  · unfold reducedVoltage reducedCurrent channelVoltage channelCurrent
    norm_num

/-- Section 3 instantaneous algebraic degeneracy (`paper.md:210`): given any positive resistances
`R_A, R_B` and instantaneous voltages `uA, uB`, every alternative candidate resistance `R_A' > 0`
admits a unique instantaneous voltage `uA'` producing the exact same channel voltage and current. -/
theorem instantaneous_resistor_degeneracy {R_A R_B R_A' : ℝ}
    (hA : 0 < R_A) (hB : 0 < R_B) (hA' : 0 < R_A') (uA uB : ℝ) :
    ∃! uA' : ℝ,
      channelVoltage R_A' R_B uA' uB = channelVoltage R_A R_B uA uB ∧
      channelCurrent R_A' R_B uA' uB = channelCurrent R_A R_B uA uB := by
  have hsum : R_A + R_B ≠ 0 := by linarith
  have hsum' : R_A' + R_B ≠ 0 := by linarith
  let uC := channelVoltage R_A R_B uA uB
  let iC := channelCurrent R_A R_B uA uB
  refine ⟨uC - R_A' * iC, ?_, ?_⟩
  · have hinv : uC + R_B * iC = uB := kirchhoff_bob_invariant hsum uA uB
    have hloop : (uB - R_B * iC = uC ∧ (uC - R_A' * iC) + R_A' * iC = uC) := by
      constructor <;> linarith
    have hsol := (kirchhoff_loop_iff (R_A := R_A') (R_B := R_B) hsum').mp hloop
    exact ⟨hsol.2.symm, hsol.1.symm⟩
  · rintro uA' ⟨hU, hI⟩
    have hinv' := kirchhoff_alice_invariant hsum' uA' uB
    rw [hU, hI] at hinv'
    exact hinv'.symm

/-- Impossibility of instantaneous resistance deduction (`paper.md:210`): no deterministic function
of `(R_B, uB, U_c, I_c)` can recover `R_A` across all positive resistances and voltages. -/
theorem no_instantaneous_resistance_estimator :
    ¬ ∃ f : ℝ → ℝ → ℝ → ℝ → ℝ,
      ∀ R_A R_B uA uB : ℝ, 0 < R_A → 0 < R_B →
        f R_B uB (channelVoltage R_A R_B uA uB) (channelCurrent R_A R_B uA uB) = R_A := by
  rintro ⟨f, hf⟩
  obtain ⟨uA', ⟨hU, hI⟩, _⟩ :=
    instantaneous_resistor_degeneracy (R_A := 1) (R_B := 1) (R_A' := 2)
      (by positivity) (by positivity) (by positivity) 0 0
  have h1 := hf 1 1 0 0 (by positivity) (by positivity)
  have h2 := hf 2 1 uA' 0 (by positivity) (by positivity)
  rw [hU, hI] at h2
  linarith

end KirchhoffAndIKLJN

end Papers.arxiv_1302_3901
