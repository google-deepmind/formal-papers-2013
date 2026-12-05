module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Gonzalez, Laszlo B. Kish, Robert S.
   Balog, Prasad Enjeti, "Information theoretically secure, enhanced Johnson noise based key
   distribution over the smart grid with switched filters", arXiv:1303.3262,
   https://arxiv.org/abs/1303.3262, DOI: https://doi.org/10.1371/journal.pone.0070206. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.KeyExchange
public import Mathlib.Basic.Real.Basic

import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Idealized KLJN Single-Loop Key Exchange and Information-Theoretic Security

Formalizes Section 1.1 (Equation (1)) of Gonzalez–Kish–Balog–Enjeti
(`arXiv:1303.3262`): the idealized Kirchhoff-Law-Johnson-(like)-Noise (KLJN) single-loop key
exchange scheme, Johnson noise mean-square voltage and current formulas, loop resistance recovery
by Alice and Bob, passive-eavesdropper indistinguishability on opposite-resistor configurations,
unconditional information-theoretic secrecy of the exchanged key bits, and the `1 / 2` probability
of a secure bit-exchange event under independent uniform resistor selection.

## Main definitions

- `Papers.arxiv_1303_3262.KLJNParams`: physical parameters `(R_L, R_H, k, T_eff, B_kljn)` with
  positivity and distinctness (`0 < R_L < R_H`).
- `Papers.arxiv_1303_3262.KLJNParams.meanSqVoltage`,
  `Papers.arxiv_1303_3262.KLJNParams.meanSqCurrent`: Johnson noise formulas of Equation (1).
- `Papers.arxiv_1303_3262.KLJNParams.parallelResistance`,
  `Papers.arxiv_1303_3262.KLJNParams.seriesResistance`,
  `Papers.arxiv_1303_3262.KLJNParams.channelMeasurement`: loop resistance and observable channel
  mean-square voltage/current measurements.
- `Papers.arxiv_1303_3262.KLJNParams.secureBitChannel`,
  `Papers.arxiv_1303_3262.KLJNParams.kljnKeyExchange`: probabilistic single-bit observation
  channel and `n`-bit `Cslib.Crypto.KeyExchange` protocol.
- `Papers.arxiv_1303_3262.KLJNParams.kljnBitOTP`: one-time-pad encryption scheme built from an
  exchanged uniform KLJN bit.

## Main results

- `Papers.arxiv_1303_3262.KLJNParams.loopResistance_of_meanSqVoltage`,
  `Papers.arxiv_1303_3262.KLJNParams.loopResistance_of_meanSqCurrent`: exact recovery of
  `R_loop` from either Equation (1) measurement.
- `Papers.arxiv_1303_3262.KLJNParams.channelMeasurement_eq_iff`: unordered-pair
  characterization yielding Alice/Bob partner-bit recovery and Eve's `(R_L, R_H) / (R_H, R_L)`
  indistinguishability.
- `Papers.arxiv_1303_3262.KLJNParams.kljn_information_theoretic_secrecy`: Eve's posterior
  distribution over the exchanged bit equals the prior (`Cslib.Probability.PMF.posteriorDist`).
- `Papers.arxiv_1303_3262.KLJNParams.kljnKeyExchange_correct`,
  `Papers.arxiv_1303_3262.KLJNParams.kljnKeyExchange_realView_eq_idealView`: correctness and
  exact real-vs-ideal view identity for `n`-bit KLJN key exchange.
- `Papers.arxiv_1303_3262.secureBitEvent_prob`: independent uniform resistor choices yield a
  secure bit exchange (`bA ≠ bB`) with probability `1 / 2`.
-/

public section

namespace Papers.arxiv_1303_3262

open Cslib.Crypto Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF
open scoped ENNReal

/-- Physical parameters of an idealized single-loop KLJN key exchange link
(`arXiv:1303.3262`, Section 1.1, Eq. (1)). -/
@[ext]
structure KLJNParams where
  /-- Low resistor value `R_L` representing bit `0` (`false`). -/
  rL : ℝ
  /-- High resistor value `R_H` representing bit `1` (`true`). -/
  rH : ℝ
  /-- Boltzmann's constant `k`. -/
  boltzmann : ℝ
  /-- Publicly known effective noise temperature `T_eff`. -/
  teff : ℝ
  /-- KLJN noise bandwidth `B_kljn`. -/
  bandwidth : ℝ
  /-- The low resistor is strictly positive. -/
  rL_pos : 0 < rL
  /-- The high resistor strictly exceeds the low resistor (`R_L < R_H`). -/
  rL_lt_rH : rL < rH
  /-- Boltzmann's constant is strictly positive. -/
  boltzmann_pos : 0 < boltzmann
  /-- The effective noise temperature is strictly positive. -/
  teff_pos : 0 < teff
  /-- The KLJN noise bandwidth is strictly positive. -/
  bandwidth_pos : 0 < bandwidth

namespace KLJNParams

variable (p : KLJNParams)

/-- The high resistor `R_H` is strictly positive. -/
theorem rH_pos : 0 < p.rH := lt_trans p.rL_pos p.rL_lt_rH

/-- Common Johnson noise prefactor `4 k T_eff B_kljn` in Equation (1). -/
def noisePrefactor : ℝ := 4 * p.boltzmann * p.teff * p.bandwidth

/-- The Johnson noise prefactor `4 k T_eff B_kljn` is strictly positive. -/
theorem noisePrefactor_pos : 0 < p.noisePrefactor := by
  unfold noisePrefactor
  have hk := p.boltzmann_pos
  have ht := p.teff_pos
  have hb := p.bandwidth_pos
  positivity

/-- Resistor selected by a party for bit `b` (`false ↦ R_L`, `true ↦ R_H`). -/
def resistor (b : Bool) : ℝ := if b then p.rH else p.rL

@[simp]
theorem resistor_false : p.resistor false = p.rL := by rfl

@[simp]
theorem resistor_true : p.resistor true = p.rH := by rfl

/-- Every selected resistor is strictly positive. -/
theorem resistor_pos (b : Bool) : 0 < p.resistor b := by
  cases b
  · exact p.rL_pos
  · exact p.rH_pos

/-- Distinct bit choices select distinct resistor values. -/
theorem resistor_injective : Function.Injective p.resistor := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exact False.elim (ne_of_lt p.rL_lt_rH h)
  · exact False.elim (ne_of_gt p.rL_lt_rH h)
  · rfl

/-- Mean-square channel noise voltage `⟨U_ch²(t)⟩ = 4 k T_eff R_loop B_kljn`
(`arXiv:1303.3262`, Section 1.1, Eq. (1)). -/
def meanSqVoltage (rLoop : ℝ) : ℝ := 4 * p.boltzmann * p.teff * rLoop * p.bandwidth

/-- Mean-square channel noise current `⟨I_ch²(t)⟩ = 4 k T_eff B_kljn / R_loop`
(`arXiv:1303.3262`, Section 1.1, Eq. (1)). -/
noncomputable def meanSqCurrent (rLoop : ℝ) : ℝ :=
  4 * p.boltzmann * p.teff * p.bandwidth / rLoop

/-- Expresses `meanSqVoltage` in terms of `noisePrefactor`. -/
theorem meanSqVoltage_eq_noisePrefactor_mul (rLoop : ℝ) :
    p.meanSqVoltage rLoop = p.noisePrefactor * rLoop := by
  unfold meanSqVoltage noisePrefactor
  ring

/-- Expresses `meanSqCurrent` in terms of `noisePrefactor`. -/
theorem meanSqCurrent_eq_noisePrefactor_div (rLoop : ℝ) :
    p.meanSqCurrent rLoop = p.noisePrefactor / rLoop := by rfl

/-- Mean-square channel noise voltage is strictly positive for positive loop resistance. -/
theorem meanSqVoltage_pos {rLoop : ℝ} (hr : 0 < rLoop) : 0 < p.meanSqVoltage rLoop := by
  rw [p.meanSqVoltage_eq_noisePrefactor_mul]
  exact mul_pos p.noisePrefactor_pos hr

/-- Mean-square channel noise current is strictly positive for positive loop resistance. -/
theorem meanSqCurrent_pos {rLoop : ℝ} (hr : 0 < rLoop) : 0 < p.meanSqCurrent rLoop := by
  rw [p.meanSqCurrent_eq_noisePrefactor_div]
  exact div_pos p.noisePrefactor_pos hr

/-- Exact recovery of `R_loop` from the mean-square channel voltage (Eq. (1)). -/
theorem loopResistance_of_meanSqVoltage (rLoop : ℝ) :
    p.meanSqVoltage rLoop / p.noisePrefactor = rLoop := by
  rw [p.meanSqVoltage_eq_noisePrefactor_mul]
  exact mul_div_cancel_left₀ rLoop (ne_of_gt p.noisePrefactor_pos)

/-- Exact recovery of `R_loop` from the mean-square channel current for `R_loop > 0` (Eq. (1)). -/
theorem loopResistance_of_meanSqCurrent {rLoop : ℝ} (hr : 0 < rLoop) :
    p.noisePrefactor / p.meanSqCurrent rLoop = rLoop := by
  rw [p.meanSqCurrent_eq_noisePrefactor_div]
  have hpre : p.noisePrefactor ≠ 0 := ne_of_gt p.noisePrefactor_pos
  have hr0 : rLoop ≠ 0 := ne_of_gt hr
  field_simp

/-- Product relation `⟨U_ch²⟩ · ⟨I_ch²⟩ = (4 k T_eff B_kljn)²` for a shared `R_loop > 0`. -/
theorem meanSqVoltage_mul_meanSqCurrent {rLoop : ℝ} (hr : 0 < rLoop) :
    p.meanSqVoltage rLoop * p.meanSqCurrent rLoop = p.noisePrefactor ^ 2 := by
  rw [p.meanSqVoltage_eq_noisePrefactor_mul, p.meanSqCurrent_eq_noisePrefactor_div]
  have hr0 : rLoop ≠ 0 := ne_of_gt hr
  field_simp

/-- Ratio relation `⟨U_ch²⟩ / ⟨I_ch²⟩ = R_loop²` for a shared `R_loop > 0`. -/
theorem meanSqVoltage_div_meanSqCurrent {rLoop : ℝ} (hr : 0 < rLoop) :
    p.meanSqVoltage rLoop / p.meanSqCurrent rLoop = rLoop ^ 2 := by
  rw [p.meanSqVoltage_eq_noisePrefactor_mul, p.meanSqCurrent_eq_noisePrefactor_div]
  have hpre : p.noisePrefactor ≠ 0 := ne_of_gt p.noisePrefactor_pos
  have hr0 : rLoop ≠ 0 := ne_of_gt hr
  field_simp

/-- The mean-square channel voltage determines `R_loop` uniquely. -/
theorem meanSqVoltage_injective : Function.Injective p.meanSqVoltage := by
  intro r₁ r₂ h
  have h' := congrArg (· / p.noisePrefactor) h
  simpa only [p.loopResistance_of_meanSqVoltage] using h'

/-- The mean-square channel current determines positive `R_loop` uniquely. -/
theorem eq_of_meanSqCurrent_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : p.meanSqCurrent r₁ = p.meanSqCurrent r₂) : r₁ = r₂ := by
  have h' := congrArg (p.noisePrefactor / ·) h
  simpa only [p.loopResistance_of_meanSqCurrent hr₁, p.loopResistance_of_meanSqCurrent hr₂] using h'

/-- Parallel loop resistance `R_A R_B / (R_A + R_B)` governing wire voltage noise. -/
noncomputable def parallelResistance (bA bB : Bool) : ℝ :=
  (p.resistor bA * p.resistor bB) / (p.resistor bA + p.resistor bB)

/-- Series loop resistance `R_A + R_B` governing wire current noise. -/
def seriesResistance (bA bB : Bool) : ℝ := p.resistor bA + p.resistor bB

/-- Parallel loop resistance is strictly positive. -/
theorem parallelResistance_pos (bA bB : Bool) : 0 < p.parallelResistance bA bB := by
  unfold parallelResistance
  exact div_pos (mul_pos (p.resistor_pos bA) (p.resistor_pos bB))
    (add_pos (p.resistor_pos bA) (p.resistor_pos bB))

/-- Series loop resistance is strictly positive. -/
theorem seriesResistance_pos (bA bB : Bool) : 0 < p.seriesResistance bA bB :=
  add_pos (p.resistor_pos bA) (p.resistor_pos bB)

/-- Parallel loop resistance is symmetric in Alice's and Bob's resistor choices. -/
theorem parallelResistance_comm (bA bB : Bool) :
    p.parallelResistance bA bB = p.parallelResistance bB bA := by
  unfold parallelResistance
  ring

/-- Series loop resistance is symmetric in Alice's and Bob's resistor choices. -/
theorem seriesResistance_comm (bA bB : Bool) :
    p.seriesResistance bA bB = p.seriesResistance bB bA := by
  unfold seriesResistance
  ring

/-- Strict ordering of the three parallel resistance levels:
`R_L ∥ R_L < R_L ∥ R_H < R_H ∥ R_H`. -/
theorem parallelResistance_strict_levels :
    p.parallelResistance false false < p.parallelResistance false true ∧
      p.parallelResistance false true < p.parallelResistance true true := by
  unfold parallelResistance
  simp only [resistor_false, resistor_true]
  have hL : 0 < p.rL := p.rL_pos
  have hH : 0 < p.rH := p.rH_pos
  have hLH : p.rL < p.rH := p.rL_lt_rH
  constructor
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hdiff : 0 < p.rL * p.rL * (p.rH - p.rL) := mul_pos (mul_pos hL hL) (sub_pos.mpr hLH)
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hdiff : 0 < p.rH * p.rH * (p.rH - p.rL) := mul_pos (mul_pos hH hH) (sub_pos.mpr hLH)
    linarith

/-- Strict ordering of the three series resistance levels:
`R_L + R_L < R_L + R_H < R_H + R_H`. -/
theorem seriesResistance_strict_levels :
    p.seriesResistance false false < p.seriesResistance false true ∧
      p.seriesResistance false true < p.seriesResistance true true := by
  unfold seriesResistance
  simp only [resistor_false, resistor_true]
  have hLH : p.rL < p.rH := p.rL_lt_rH
  constructor <;> linarith

/-- Two bit pairs produce the same parallel loop resistance iff they are equal or swapped. -/
theorem parallelResistance_eq_iff (bA bB bA' bB' : Bool) :
    p.parallelResistance bA bB = p.parallelResistance bA' bB' ↔
      (bA = bA' ∧ bB = bB') ∨ (bA = bB' ∧ bB = bA') := by
  have ⟨h1, h2⟩ := p.parallelResistance_strict_levels
  have hcomm := p.parallelResistance_comm false true
  cases bA <;> cases bB <;> cases bA' <;> cases bB' <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, or_self,
      or_true, true_or, iff_true, iff_false]
  all_goals first | exact hcomm | exact hcomm.symm | linarith

/-- Two bit pairs produce the same series loop resistance iff they are equal or swapped. -/
theorem seriesResistance_eq_iff (bA bB bA' bB' : Bool) :
    p.seriesResistance bA bB = p.seriesResistance bA' bB' ↔
      (bA = bA' ∧ bB = bB') ∨ (bA = bB' ∧ bB = bA') := by
  have ⟨h1, h2⟩ := p.seriesResistance_strict_levels
  have hcomm := p.seriesResistance_comm false true
  cases bA <;> cases bB <;> cases bA' <;> cases bB' <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, or_self,
      or_true, true_or, iff_true, iff_false]
  all_goals first | exact hcomm | exact hcomm.symm | linarith

/-- Observable KLJN channel measurement `(⟨U_ch²⟩, ⟨I_ch²⟩)` produced by Alice's bit `bA` and
Bob's bit `bB`, using the parallel loop resistance for channel voltage noise and the series loop
resistance for channel current noise. -/
noncomputable def channelMeasurement (bA bB : Bool) : ℝ × ℝ :=
  (p.meanSqVoltage (p.parallelResistance bA bB), p.meanSqCurrent (p.seriesResistance bA bB))

/-- The channel measurement is symmetric in `(bA, bB)`. -/
theorem channelMeasurement_comm (bA bB : Bool) :
    p.channelMeasurement bA bB = p.channelMeasurement bB bA := by
  unfold channelMeasurement
  rw [p.parallelResistance_comm, p.seriesResistance_comm]

/-- Indistinguishability of the two secure bit-exchange states `R_L | R_H` and `R_H | R_L`
(`arXiv:1303.3262`, Section 1.1). -/
theorem channelMeasurement_secure_indist :
    p.channelMeasurement false true = p.channelMeasurement true false :=
  p.channelMeasurement_comm false true

/-- Two resistor pairs yield the same channel measurement iff they are equal or swapped. -/
theorem channelMeasurement_eq_iff (bA bB bA' bB' : Bool) :
    p.channelMeasurement bA bB = p.channelMeasurement bA' bB' ↔
      (bA = bA' ∧ bB = bB') ∨ (bA = bB' ∧ bB = bA') := by
  constructor
  · intro h
    have hv : p.meanSqVoltage (p.parallelResistance bA bB) =
        p.meanSqVoltage (p.parallelResistance bA' bB') := congrArg Prod.fst h
    exact (p.parallelResistance_eq_iff bA bB bA' bB').mp (p.meanSqVoltage_injective hv)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact p.channelMeasurement_comm bA bB

/-- Public detectability of secure bit-exchange events: the measurement equals the secure level
`channelMeasurement false true` iff Alice and Bob chose opposite resistors (`bA ≠ bB`). -/
theorem channelMeasurement_eq_secure_iff (bA bB : Bool) :
    p.channelMeasurement bA bB = p.channelMeasurement false true ↔ bA ≠ bB := by
  rw [p.channelMeasurement_eq_iff]
  cases bA <;> cases bB <;> decide

/-- Alice's key recovery (`arXiv:1303.3262`, Section 1.1): knowing her own resistor choice `bA`
and the
channel measurement uniquely determines Bob's choice `bB`. -/
theorem alice_recovers_bob_bit (bA bB bB' : Bool)
    (h : p.channelMeasurement bA bB = p.channelMeasurement bA bB') : bB = bB' := by
  rcases (p.channelMeasurement_eq_iff bA bB bA bB').mp h with ⟨_, hb⟩ | ⟨h1, h2⟩
  · exact hb
  · exact h2.trans h1

/-- Bob's key recovery (`arXiv:1303.3262`, Section 1.1): knowing his own resistor choice `bB`
and the
channel measurement uniquely determines Alice's choice `bA`. -/
theorem bob_recovers_alice_bit (bA bA' bB : Bool)
    (h : p.channelMeasurement bA bB = p.channelMeasurement bA' bB) : bA = bA' := by
  rw [p.channelMeasurement_comm bA bB, p.channelMeasurement_comm bA' bB] at h
  exact p.alice_recovers_bob_bit bB bA bA' h

/-- Single-measurement recovery from channel voltage noise alone (Eq. (1)). -/
theorem alice_recovers_bob_of_voltage (bA bB bB' : Bool)
    (h : p.meanSqVoltage (p.parallelResistance bA bB) =
      p.meanSqVoltage (p.parallelResistance bA bB')) : bB = bB' := by
  rcases (p.parallelResistance_eq_iff bA bB bA bB').mp (p.meanSqVoltage_injective h) with
    ⟨_, hb⟩ | ⟨h1, h2⟩
  · exact hb
  · exact h2.trans h1

/-- Single-measurement recovery from channel current noise alone (Eq. (1)). -/
theorem alice_recovers_bob_of_current (bA bB bB' : Bool)
    (h : p.meanSqCurrent (p.seriesResistance bA bB) =
      p.meanSqCurrent (p.seriesResistance bA bB')) : bB = bB' := by
  have hs := p.eq_of_meanSqCurrent_eq (p.seriesResistance_pos bA bB)
    (p.seriesResistance_pos bA bB') h
  rcases (p.seriesResistance_eq_iff bA bB bA bB').mp hs with ⟨_, hb⟩ | ⟨h1, h2⟩
  · exact hb
  · exact h2.trans h1

/-- Channel distribution observed by a passive eavesdropper on a secure bit-exchange event
encoding secret bit `k` (`Alice = k`, `Bob = !k`). -/
noncomputable def secureBitChannel (k : Bool) : PMF (ℝ × ℝ) :=
  PMF.pure (p.channelMeasurement k (!k))

/-- Eve's channel observation distribution is independent of the secret bit `k`. -/
theorem secureBitChannel_indist (k₀ k₁ : Bool) :
    p.secureBitChannel k₀ = p.secureBitChannel k₁ := by
  unfold secureBitChannel
  cases k₀ <;> cases k₁
  · rfl
  · exact congrArg PMF.pure p.channelMeasurement_secure_indist
  · exact congrArg PMF.pure p.channelMeasurement_secure_indist.symm
  · rfl

/-- Unconditional information-theoretic secrecy of a single KLJN secure bit exchange
(`arXiv:1303.3262`, Section 1.1): for any prior distribution on the exchanged bit, Eve's posterior
distribution given her channel measurement equals the prior. -/
theorem kljn_information_theoretic_secrecy (prior : PMF Bool) (obs : ℝ × ℝ)
    (hobs : obs ∈ (prior.bind p.secureBitChannel).support) :
    posteriorDist prior p.secureBitChannel obs hobs = prior :=
  posteriorDist_eq_prior_of_outputIndist prior p.secureBitChannel p.secureBitChannel_indist obs hobs

/-- Uniform distribution over `n`-bit keys represented as `List Bool`. -/
noncomputable def uniformBits (n : ℕ) : PMF (List Bool) :=
  (uniformOfFintype (Fin n → Bool)).map List.ofFn

/-- Idealized `n`-bit KLJN key exchange protocol packaged as a `Cslib.Crypto.KeyExchange`, where
each of the `n` secure bit-exchange events uses opposite resistors `(k_i, !k_i)` and produces
transcript `channelMeasurement (k_i) (!k_i)`. -/
noncomputable def kljnKeyExchange : KeyExchange (List (ℝ × ℝ)) (fun _ ↦ List Bool) where
  execute n := (uniformOfFintype (Fin n → Bool)).map fun k ↦
    { transcript := List.ofFn fun i ↦ p.channelMeasurement (k i) (!(k i))
      aliceKey := List.ofFn k
      bobKey := List.ofFn fun i ↦ !(!(k i)) }

/-- Correctness of the `n`-bit KLJN key exchange protocol: Alice and Bob always agree on the
exchanged `n`-bit key (`Bob` negates his own bit on each opposite-resistor event). -/
theorem kljnKeyExchange_correct : p.kljnKeyExchange.Correct := by
  intro n outcome hout
  simp only [kljnKeyExchange, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨k, _, rfl⟩
  simp only [Bool.not_not]

/-- Constant secure-exchange transcript of length `n`. -/
noncomputable def secureTranscript (n : ℕ) : List (ℝ × ℝ) :=
  List.replicate n (p.channelMeasurement false true)

/-- Every `n`-bit secure exchange produces the identical transcript `secureTranscript n`,
independent of the secret key `k`. -/
theorem transcript_eq_secureTranscript {n : ℕ} (k : Fin n → Bool) :
    (List.ofFn fun i ↦ p.channelMeasurement (k i) (!(k i))) = p.secureTranscript n := by
  unfold secureTranscript
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_replicate]
    cases hki : k ⟨i, by simpa using h₁⟩
    · rfl
    · exact p.channelMeasurement_secure_indist.symm

/-- Exact real-vs-ideal view identity for `n`-bit KLJN key exchange: the joint distribution of
Eve's transcript and Alice's real key equals the joint distribution of the transcript paired with
an independent fresh uniform `n`-bit key (`0` eavesdropper advantage, unconditional security). -/
theorem kljnKeyExchange_realView_eq_idealView (n : ℕ) :
    KeyExchange.realView (p.kljnKeyExchange.execute n) =
      KeyExchange.idealView (fun _ ↦ uniformBits n) (p.kljnKeyExchange.execute n) := by
  let mkView : List Bool → KeyExchange.View (List (ℝ × ℝ)) (fun _ ↦ List Bool) :=
    fun key ↦ ⟨p.secureTranscript n, key⟩
  have htr : ∀ k : Fin n → Bool,
      (List.ofFn fun i ↦ p.channelMeasurement (k i) (!(k i))) = p.secureTranscript n :=
    fun k ↦ p.transcript_eq_secureTranscript k
  have hreal :
      KeyExchange.realView (p.kljnKeyExchange.execute n) =
        (uniformOfFintype (Fin n → Bool)).bind (fun k ↦ PMF.pure (mkView (List.ofFn k))) := by
    change ((uniformOfFintype (Fin n → Bool)).map _).bind _ = _
    rw [PMF.bind_map]
    congr 1
    funext k
    change PMF.pure ⟨List.ofFn fun i ↦ p.channelMeasurement (k i) (!(k i)), List.ofFn k⟩ =
      PMF.pure (mkView (List.ofFn k))
    rw [htr k]
  have hideal :
      KeyExchange.idealView (fun _ ↦ uniformBits n) (p.kljnKeyExchange.execute n) =
        (uniformOfFintype (Fin n → Bool)).bind (fun k ↦ PMF.pure (mkView (List.ofFn k))) := by
    change ((uniformOfFintype (Fin n → Bool)).map _).bind _ = _
    rw [PMF.bind_map]
    have hconst : ∀ k : Fin n → Bool,
        (((uniformOfFintype (Fin n → Bool)).map List.ofFn).bind fun key ↦
          PMF.pure (⟨List.ofFn fun i ↦ p.channelMeasurement (k i) (!(k i)), key⟩ :
            KeyExchange.View (List (ℝ × ℝ)) (fun _ ↦ List Bool))) =
        (uniformOfFintype (Fin n → Bool)).bind (fun k' ↦ PMF.pure (mkView (List.ofFn k'))) := by
      intro k
      rw [PMF.bind_map]
      congr 1
      funext k'
      change PMF.pure ⟨List.ofFn fun i ↦ p.channelMeasurement (k i) (!(k i)), List.ofFn k'⟩ =
        PMF.pure (mkView (List.ofFn k'))
      rw [htr k]
    calc
      (uniformOfFintype (Fin n → Bool)).bind (fun k ↦
          ((uniformOfFintype (Fin n → Bool)).map List.ofFn).bind fun key ↦
            PMF.pure (⟨List.ofFn fun i ↦ p.channelMeasurement (k i) (!(k i)), key⟩ :
              KeyExchange.View (List (ℝ × ℝ)) (fun _ ↦ List Bool)))
          = (uniformOfFintype (Fin n → Bool)).bind (fun _ ↦
              (uniformOfFintype (Fin n → Bool)).bind
                (fun k' ↦ PMF.pure (mkView (List.ofFn k')))) := by
            congr 1
            funext k
            exact hconst k
      _ = (uniformOfFintype (Fin n → Bool)).bind (fun k' ↦ PMF.pure (mkView (List.ofFn k'))) :=
            PMF.bind_const _ _
  exact hreal.trans hideal.symm

/-- One-time-pad bit encryption scheme keyed by a uniform KLJN exchanged bit. -/
noncomputable def kljnBitOTP : EncScheme Bool Bool Bool :=
  EncScheme.ofPure (uniformOfFintype Bool) xor xor (fun k m ↦ by cases k <;> cases m <;> rfl)

/-- Perfect secrecy of one-time-pad encryption using a uniform KLJN exchanged bit. -/
theorem kljnBitOTP_perfectlySecret : kljnBitOTP.PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro m₀ m₁
  have hdist : ∀ m : Bool, kljnBitOTP.ciphertextDist m = uniformOfFintype Bool := by
    intro m
    change (uniformOfFintype Bool).map (fun k ↦ xor k m) = uniformOfFintype Bool
    exact uniformOfFintype_map_equiv
      { toFun := fun k ↦ xor k m
        invFun := fun k ↦ xor k m
        left_inv := fun k ↦ by cases k <;> cases m <;> rfl
        right_inv := fun k ↦ by cases k <;> cases m <;> rfl }
  rw [hdist m₀, hdist m₁]

end KLJNParams

/-- Probability of a secure bit-exchange event (`bA ≠ bB`) when Alice and Bob independently select
`R_L` or `R_H` uniformly at random (`arXiv:1303.3262`, Section 2.2: `100 τ_kljn` per clock cycle
gives an
average of `200 τ_kljn` per bit exchange). -/
theorem secureBitEvent_prob :
    ((uniformOfFintype (Bool × Bool)).toOuterMeasure { x : Bool × Bool | x.1 ≠ x.2 }) =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.toOuterMeasure_apply]
  have hset : ({ x : Bool × Bool | x.1 ≠ x.2 } : Set (Bool × Bool)) =
      {(false, true), (true, false)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  rw [hset, tsum_fintype]
  simp only [Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
    uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool]
  have hsum :
      (∑ x : Bool × Bool,
        if x = (false, true) ∨ x = (true, false) then ((2 * 2 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹) := by
    rw [Fintype.sum_prod_type]
    simp
  rw [hsum]
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl h2) (Or.inl h2top)]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel h2 h2top, one_mul]

/-- Concrete physical KLJN parameter witness matching Section 1.1 and Section 2.2
(`R_L = 1 kΩ`, `R_H = 10 kΩ`, `k = 1.380649 × 10⁻²³ J/K`, `T_eff = 10⁹ K`, `B_kljn = 10 kHz`). -/
noncomputable def canonicalKLJNParams : KLJNParams where
  rL := 1000
  rH := 10000
  boltzmann := 1380649 / (10 : ℝ) ^ 29
  teff := (10 : ℝ) ^ 9
  bandwidth := 10000
  rL_pos := by norm_num
  rL_lt_rH := by norm_num
  boltzmann_pos := by norm_num
  teff_pos := by norm_num
  bandwidth_pos := by norm_num

/-- Non-degenerate joint witness confirming `canonicalKLJNParams` satisfies the physical condition
`T_eff ≥ 10⁹ K`, positive voltage/current noise, and unconditional secrecy. -/
theorem canonicalKLJNParams_witness :
    (10 : ℝ) ^ 9 ≤ canonicalKLJNParams.teff ∧
      0 < canonicalKLJNParams.meanSqVoltage (canonicalKLJNParams.parallelResistance false true) ∧
      0 < canonicalKLJNParams.meanSqCurrent (canonicalKLJNParams.seriesResistance false true) ∧
      canonicalKLJNParams.channelMeasurement false true =
        canonicalKLJNParams.channelMeasurement true false := by
  refine ⟨le_rfl, canonicalKLJNParams.meanSqVoltage_pos
      (canonicalKLJNParams.parallelResistance_pos false true),
    canonicalKLJNParams.meanSqCurrent_pos
      (canonicalKLJNParams.seriesResistance_pos false true),
    canonicalKLJNParams.channelMeasurement_secure_indist⟩

end Papers.arxiv_1303_3262
