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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Probability.MutualInformation
public import Papers.arxiv_1302_3901.GaussianSecurity

import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended KLJN Protocols: MKLJN, KKLJN, KMKLJN, iMKLJN, iKKLJN, iKMKLJN, and Table 1

This module formalizes the seven extended KLJN key exchange protocols and Table 1 from
Laszlo B. Kish, *"Enhanced secure key exchange systems based on the Johnson-noise scheme"*
(`arXiv:1302.3901`, Sections 4–7 and Section 9 / Table 1).

## Main definitions

* `IsAntisymmetricTruthTable`, `IsNeighborFlippingTruthTable`, `checkerboardTruthTable`:
  MKLJN resistor-pair truth table specifications and canonical checkerboard construction
  (Section 4, `paper.md:214`).
* `kkljnBit`, `kkljnBitMaskScheme`, `kkljnMaskedJoint`: KKLJN time-dependent bit-interpretation
  masking, instantiated both as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` and as a
  joint PMF with arbitrary finite channel leakage (Section 5, `paper.md:220–223`).
* `kmkljnTruthTable`: keyed-multiple truth table combining MKLJN and KKLJN (Section 6).
* `ProtocolVariant`: the eight KLJN variants compared in Table 1 (`paper.md:258–267`).

## Main results

* `checkerboardTruthTable_antisymmetric`, `checkerboardTruthTable_neighborFlipping`:
  every `n`-resistor checkerboard table reverses bit interpretation under both party swap and
  single-step neighboring resistor mis-estimation (Section 4).
* `mkljn_higher_resistor_insufficient`: for `n ≥ 3`, knowing which side holds the larger
  resistor does not determine the exchanged bit (`paper.md:216`).
* `mkljn_bob_identifies_alice_voltageSpectrum`, `mkljn_passive_security_pair`,
  `mkljn_secure_pairs_card`: Alice/Bob spectral identifiability, passive Gaussian security on
  every off-diagonal pair, and the `n(n - 1)` count of ordered secure configurations.
* `kkljnBitMaskScheme_perfectlySecret`, `kkljnBitVecScheme_perfectlySecret`,
  `kkljn_mutualInfo_eq_zero_of_uniform_key`, `kkljn_pilingUp_advantage`,
  `kkljn_ideal_security_of_revealed_key`: KKLJN perfect secrecy via `Cslib`, vanishing mutual
  information via `CslibFrontier`, non-ideal piling-up security-growing inequality, and ideal
  KLJN fallback when the former key is compromised (`paper.md:223`).
* `kmkljnTruthTable_antisymmetric`, `kmkljnTruthTable_neighborFlipping`,
  `kmkljn_passive_security_pair`, `kmkljn_mutualInfo_eq_zero_of_uniform_key`: KMKLJN synergy
  (Section 6).
* `imkljn_covariance_eq_zero_iff`, `imkljn_indepFun_iff`: exact multi-resistor iMKLJN /
  iKMKLJN independence identification (Section 7).
* `protocolVariant_loopsToCompute_eq_securePairs`: exact match with Table 1 (`paper.md:258–267`).
-/

public section

namespace Papers.arxiv_1302_3901

open MeasureTheory ProbabilityTheory InformationTheory
open Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability.PMF
open scoped ENNReal ProbabilityTheory

section MKLJN

/-- An MKLJN truth table is antisymmetric on secure pairs: swapping `[R_i, R_j]` with
`[R_j, R_i]` inverts the bit interpretation (`paper.md:214`). -/
@[expose, nolint defsWithUnderscore] def IsAntisymmetricTruthTable
    {n : ℕ} (T : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → T i j = !T j i

/-- An MKLJN truth table is neighbor-flipping: mis-estimating one party's resistor by one adjacent
index reverses the bit interpretation whenever both pairs are off-diagonal (`paper.md:214`). -/
@[expose, nolint defsWithUnderscore] def IsNeighborFlippingTruthTable
    {n : ℕ} (T : Fin n → Fin n → Bool) : Prop :=
  (∀ (i j : Fin n) (h : i.val + 1 < n),
      i ≠ j → (⟨i.val + 1, h⟩ : Fin n) ≠ j → T ⟨i.val + 1, h⟩ j = !T i j) ∧
    (∀ (i j : Fin n) (h : j.val + 1 < n),
      i ≠ j → i ≠ (⟨j.val + 1, h⟩ : Fin n) → T i ⟨j.val + 1, h⟩ = !T i j)

/-- Canonical checkerboard truth table on `n` ordered resistors `{R_1 < ... < R_n}`:
for `i < j`, assigns the parity `(i + j) % 2 = 1`; for `j < i`, assigns its negation
`(i + j) % 2 = 0` (`paper.md:214`). -/
@[expose, nolint defsWithUnderscore] def checkerboardTruthTable (n : ℕ) (i j : Fin n) : Bool :=
  if i < j then decide ((i.val + j.val) % 2 = 1) else decide ((i.val + j.val) % 2 = 0)

private lemma decide_mod_two_flip (k : ℕ) :
    decide (k % 2 = 1) = !decide (k % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private lemma decide_add_one_mod_two_eq_one (k : ℕ) :
    decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]

private lemma decide_add_one_mod_two_eq_zero (k : ℕ) :
    decide ((k + 1) % 2 = 0) = !decide (k % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]

/-- The canonical checkerboard truth table is antisymmetric on every secure pair `i ≠ j`. -/
theorem checkerboardTruthTable_antisymmetric (n : ℕ) :
    IsAntisymmetricTruthTable (checkerboardTruthTable n) := by
  intro i j hij
  unfold checkerboardTruthTable
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hnot : ¬ j < i := not_lt.mpr hlt.le
    simp only [hlt, hnot, ↓reduceIte, add_comm i.val j.val]
    exact decide_mod_two_flip (j.val + i.val)
  · have hnot : ¬ i < j := not_lt.mpr hgt.le
    simp only [hgt, hnot, ↓reduceIte, add_comm i.val j.val]
    rw [decide_mod_two_flip (j.val + i.val), Bool.not_not]

/-- The canonical checkerboard truth table reverses bit interpretation under every single-step
neighboring resistor mis-estimation (`paper.md:214`). -/
theorem checkerboardTruthTable_neighborFlipping (n : ℕ) :
    IsNeighborFlippingTruthTable (checkerboardTruthTable n) := by
  constructor
  · intro i j h hij hsucc
    unfold checkerboardTruthTable
    have hne1 : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
    have hne2 : i.val + 1 ≠ j.val := fun heq ↦ hsucc (Fin.ext heq)
    have hsum : i.val + 1 + j.val = (i.val + j.val) + 1 := by omega
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hlt' : (⟨i.val + 1, h⟩ : Fin n) < j := by
        change i.val + 1 < j.val
        omega
      have hlt_fin : i < j := hlt
      simp only [hlt', hlt_fin, ↓reduceIte, hsum]
      exact decide_add_one_mod_two_eq_one (i.val + j.val)
    · have hnot1 : ¬ i < j := not_lt.mpr (Nat.le_of_lt hgt)
      have hnot2 : ¬ (⟨i.val + 1, h⟩ : Fin n) < j := by
        change ¬ (i.val + 1 < j.val)
        omega
      simp only [hnot1, hnot2, ↓reduceIte, hsum]
      exact decide_add_one_mod_two_eq_zero (i.val + j.val)
  · intro i j h hij hsucc
    unfold checkerboardTruthTable
    have hne1 : i.val ≠ j.val := fun heq ↦ hij (Fin.ext heq)
    have hne2 : i.val ≠ j.val + 1 := fun heq ↦ hsucc (Fin.ext heq)
    have hsum : i.val + (j.val + 1) = (i.val + j.val) + 1 := by omega
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hlt' : i < (⟨j.val + 1, h⟩ : Fin n) := by
        change i.val < j.val + 1
        omega
      have hlt_fin : i < j := hlt
      simp only [hlt', hlt_fin, ↓reduceIte, hsum]
      exact decide_add_one_mod_two_eq_one (i.val + j.val)
    · have hnot1 : ¬ i < j := not_lt.mpr (Nat.le_of_lt hgt)
      have hnot2 : ¬ i < (⟨j.val + 1, h⟩ : Fin n) := by
        change ¬ (i.val < j.val + 1)
        omega
      simp only [hnot1, hnot2, ↓reduceIte, hsum]
      exact decide_add_one_mod_two_eq_zero (i.val + j.val)

/-- At `n = 2`, the checkerboard truth table reduces to standard KLJN
(`LH ↦ true`, `HL ↦ false`). -/
theorem checkerboardTruthTable_two :
    checkerboardTruthTable 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = true ∧
      checkerboardTruthTable 2 ⟨1, by decide⟩ ⟨0, by decide⟩ = false := by
  decide

/-- Section 4 security enhancement (`paper.md:216`): for `n ≥ 3` strictly increasing resistors,
knowing only which end holds the higher resistance (`R_A < R_B`) does not determine the bit. -/
theorem mkljn_higher_resistor_insufficient {n : ℕ} (hn : 3 ≤ n) {R : Fin n → ℝ}
    (hR : StrictMono R) :
    ∃ i₁ j₁ i₂ j₂ : Fin n,
      R i₁ < R j₁ ∧ R i₂ < R j₂ ∧
        checkerboardTruthTable n i₁ j₁ ≠ checkerboardTruthTable n i₂ j₂ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ < i₁ := Fin.mk_lt_mk.mpr (by omega)
  have h02 : i₀ < i₂ := Fin.mk_lt_mk.mpr (by omega)
  refine ⟨i₀, i₁, i₀, i₂, hR h01, hR h02, ?_⟩
  unfold checkerboardTruthTable
  simp [h01, h02, i₀, i₁, i₂]

/-- In MKLJN, Bob (knowing his own resistor `R j`) uniquely identifies Alice's resistor `R i`
from the channel voltage spectrum because the map `i ↦ S_{u,ch}(R i, R j)` is strictly increasing
(hence injective) (`paper.md:216`). -/
theorem mkljn_bob_identifies_alice_voltageSpectrum {n : ℕ} {k T_eff : ℝ} {R : Fin n → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hR_pos : ∀ i, 0 < R i) (hR : StrictMono R) (j : Fin n) :
    StrictMono (fun i ↦ channelVoltageSpectrum k T_eff (R i) (R j)) :=
  fun i₁ _ hlt ↦ channelVoltageSpectrum_lt_of_lt_left hk hT (hR_pos i₁) (hR_pos j) (hR hlt)

/-- In MKLJN, Bob uniquely identifies Alice's resistor from the channel current spectrum because
the map `i ↦ S_{i,ch}(R i, R j)` is strictly decreasing (hence injective). -/
theorem mkljn_bob_identifies_alice_currentSpectrum {n : ℕ} {k T_eff : ℝ} {R : Fin n → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hR_pos : ∀ i, 0 < R i) (hR : StrictMono R) (j : Fin n) :
    StrictAnti (fun i ↦ channelCurrentSpectrum k T_eff (R i) (R j)) :=
  fun i₁ _ hlt ↦ channelCurrentSpectrum_lt_of_lt_left hk hT (hR_pos i₁) (hR_pos j) (hR hlt)

/-- Ideal MKLJN passive security (`paper.md:216`): for every off-diagonal pair `i ≠ j` and any
antisymmetric truth table `T`, swapping `(R i, R j)` with `(R j, R i)` inverts the secret bit
while leaving the joint Gaussian channel law identical (`klDiv = 0`). -/
theorem mkljn_passive_security_pair {n : ℕ} {k T_eff Δf : ℝ} {R : Fin n → ℝ}
    {T : Fin n → Fin n → Bool}
    (hk : 0 ≤ k) (hT_eff : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hR_pos : ∀ i, 0 < R i)
    (hanti : IsAntisymmetricTruthTable T) {i j : Fin n} (hij : i ≠ j) :
    T i j ≠ T j i ∧
      kljnChannelLaw k T_eff Δf (R i) (R j) = kljnChannelLaw k T_eff Δf (R j) (R i) ∧
      klDiv (kljnChannelLaw k T_eff Δf (R i) (R j))
        (kljnChannelLaw k T_eff Δf (R j) (R i)) = 0 := by
  refine ⟨?_, kljnChannelLaw_comm hk hT_eff hΔ (hR_pos i) (hR_pos j),
    klDiv_kljnChannelLaw_swap hk hT_eff hΔ (hR_pos i) (hR_pos j)⟩
  rw [hanti i j hij]
  cases T j i <;> decide

/-- The number of ordered secure resistor pairs `(i, j)` (`i ≠ j`) in an `n`-resistor MKLJN
system is `n * (n - 1)` (Table 1, `paper.md:262`). -/
theorem mkljn_secure_pairs_card (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card = n * (n - 1) := by
  have hpart : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).card +
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)).card = n * n := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2))
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)) := by
      rw [Finset.disjoint_filter]
      intro p _ hne heq
      exact hne heq
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) ∪
        Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em (p.1 = p.2)).symm
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)).card = n := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  rw [hdiag] at hpart
  cases n with
  | zero => simp at hpart ⊢
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

end MKLJN

section KKLJN

/-- KKLJN bit-interpretation rule at step `i`: XOR-masking the physical bit `physBit` with the
secret truth-table key bit `keyBit` derived from a formerly shared key (`paper.md:220–221`). -/
@[expose, nolint defsWithUnderscore] def kkljnBit (keyBit physBit : Bool) : Bool :=
  xor keyBit physBit

/-- KKLJN time-dependent 2-resistor truth table selected by `keyBit` (`paper.md:221`). -/
@[expose, nolint defsWithUnderscore] def kkljnTruthTable (keyBit : Bool) (i j : Fin 2) : Bool :=
  xor keyBit (checkerboardTruthTable 2 i j)

/-- Every KKLJN truth table assigns opposite bit values to `LH` and `HL` (`paper.md:221`). -/
theorem kkljnTruthTable_antisymmetric (keyBit : Bool) :
    IsAntisymmetricTruthTable (kkljnTruthTable keyBit) := by
  intro i j hij
  unfold kkljnTruthTable
  rw [checkerboardTruthTable_antisymmetric 2 i j hij]
  cases keyBit <;> cases checkerboardTruthTable 2 j i <;> decide

/-- The KKLJN single-bit truth-table masking scheme as a `Cslib` information-theoretic private-key
encryption scheme over `Bool` (`paper.md:220–223`). -/
@[expose, nolint defsWithUnderscore] noncomputable def kkljnBitMaskScheme :
    EncScheme Bool Bool Bool :=
  EncScheme.ofPure (uniformOfFintype Bool) xor xor fun k m ↦ by
    cases k <;> cases m <;> rfl

/-- The KKLJN bit-masking scheme is perfectly secret in the sense of `Cslib`
(`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`). -/
theorem kkljnBitMaskScheme_perfectlySecret : kkljnBitMaskScheme.PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  have hdist : ∀ m : Bool, kkljnBitMaskScheme.ciphertextDist m = uniformOfFintype Bool := by
    intro m
    let e : Bool ≃ Bool :=
      { toFun := fun k ↦ xor k m
        invFun := fun k ↦ xor k m
        left_inv := fun k ↦ by cases k <;> cases m <;> rfl
        right_inv := fun k ↦ by cases k <;> cases m <;> rfl }
    change (uniformOfFintype Bool).bind (PMF.pure ∘ ⇑e) = uniformOfFintype Bool
    rw [PMF.bind_pure_comp, uniformOfFintype_map_equiv]
  intro m₀ m₁
  rw [hdist m₀, hdist m₁]

/-- 1-bit `BitVec` KKLJN masking coincides with the `Cslib` one-time pad `otp 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kkljnBitVecScheme :
    EncScheme (BitVec 1) (BitVec 1) (BitVec 1) :=
  otp 1

/-- Perfect secrecy of `kkljnBitVecScheme`, recalled directly from `Cslib`. -/
theorem kkljnBitVecScheme_perfectlySecret : kkljnBitVecScheme.PerfectlySecret :=
  otp_perfectlySecret 1

/-- Joint distribution of `(derivedKeyBit, eveObservation)` when Alice and Bob apply an
independent uniform prior key bit `k` to an arbitrary (possibly non-ideal, leaky) physical
channel joint distribution `channelJoint : PMF (Bool × O)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kkljnMaskedJoint
    {O : Type*} (channelJoint : PMF (Bool × O)) :
    PMF (Bool × O) :=
  (uniformOfFintype Bool).bind fun k ↦ channelJoint.map fun p ↦ (xor k p.1, p.2)

private lemma kkljnMaskedJoint_apply {O : Type*} (channelJoint : PMF (Bool × O))
    (b : Bool) (o : O) :
    kkljnMaskedJoint channelJoint (b, o) =
      (2 : ℝ≥0∞)⁻¹ * (channelJoint.map Prod.snd) o := by
  classical
  unfold kkljnMaskedJoint
  rw [PMF.bind_apply, tsum_bool]
  simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  have hmap : ∀ k : Bool,
      (channelJoint.map fun p : Bool × O ↦ (xor k p.1, p.2)) (b, o) =
        channelJoint (xor k b, o) := by
    intro k
    rw [PMF.map_apply, tsum_eq_single (xor k b, o)]
    · have hk : xor k (xor k b) = b := by cases k <;> cases b <;> rfl
      simp [hk]
    · rintro ⟨x, y⟩ hne
      have hne' : (b, o) ≠ (xor k x, y) := by
        intro heq
        apply hne
        rcases Prod.mk.inj heq with ⟨hb, hy⟩
        subst hy
        have hx : x = xor k b := by
          subst hb
          cases k <;> cases x <;> rfl
        rw [hx]
      simp [hne']
  rw [hmap false, hmap true, ← mul_add]
  congr 1
  rw [PMF.map_apply, tsum_prod']
  have hinner : ∀ x : Bool, (∑' y : O, if o = y then channelJoint (x, y) else 0) =
      channelJoint (x, o) := by
    intro x
    rw [tsum_eq_single o]
    · simp
    · intro y hy
      simp [hy.symm]
  simp_rw [hinner]
  rw [tsum_bool]
  cases b <;> simp [add_comm]

/-- Zero mutual information under KKLJN masking (`CslibFrontier.Probability.MutualInformation`):
even if the physical channel leaks arbitrarily to Eve (`channelJoint`), masking with an
independent uniform prior key bit forces `I(derivedBit ; eveObs) = 0` (`paper.md:223`). -/
theorem kkljn_mutualInfo_eq_zero_of_uniform_key {O : Type*} [Finite O]
    (channelJoint : PMF (Bool × O)) :
    mutualInfo (kkljnMaskedJoint channelJoint) = 0 := by
  classical
  rw [mutualInfo_eq_zero_iff]
  have hfst : (kkljnMaskedJoint channelJoint).map Prod.fst = uniformOfFintype Bool := by
    ext b
    rw [PMF.map_apply, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_prod',
      tsum_eq_single b]
    · simp only [↓reduceIte]
      simp_rw [kkljnMaskedJoint_apply]
      rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · intro x hx
      simp [hx.symm]
  have hsnd : (kkljnMaskedJoint channelJoint).map Prod.snd = channelJoint.map Prod.snd := by
    ext o
    rw [PMF.map_apply, tsum_prod']
    have hinner : ∀ b : Bool,
        (∑' y : O, if o = y then kkljnMaskedJoint channelJoint (b, y) else 0) =
          kkljnMaskedJoint channelJoint (b, o) := by
      intro b
      rw [tsum_eq_single o]
      · simp
      · intro y hy
        simp [hy.symm]
    simp_rw [hinner, kkljnMaskedJoint_apply]
    rw [tsum_bool, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  ext ⟨b, o⟩
  rw [hfst, hsnd, kkljnMaskedJoint_apply, PMF.bind_apply, tsum_eq_single b]
  · simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    congr 1
    rw [PMF.map_apply (f := fun x : O ↦ (b, x)), tsum_eq_single o]
    · simp
    · intro y hy
      simp [hy.symm]
  · intro b' hb'
    rw [PMF.map_apply (f := fun x : O ↦ (b', x)), mul_eq_zero]
    right
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    have hne : (b, o) ≠ (b', y) := fun h ↦ hb' (Prod.mk.inj h).1.symm
    simp [hne]

/-- Piling-up security-growing property of KKLJN (`paper.md:223`): when Eve's independent guessing
probabilities for the former key and the physical channel are `1/2 + εK` and `1/2 + εC`
(`0 ≤ εK, εC ≤ 1/2`), her combined guessing probability on `xor k physBit` is `1/2 + 2 εK εC`,
which is nonnegative, never worse than standard KLJN (`≤ 1/2 + εC`), strictly improves whenever
`εK < 1/2` and `0 < εC`, and falls back to `1/2 + εC` when the former key is compromised
(`εK = 1/2`). -/
theorem kkljn_pilingUp_advantage {εK εC : ℝ}
    (hK0 : 0 ≤ εK) (hK1 : εK ≤ 1 / 2) (hC0 : 0 ≤ εC) :
    ((1 / 2 + εK) * (1 / 2 + εC) + (1 - (1 / 2 + εK)) * (1 - (1 / 2 + εC)) =
        1 / 2 + 2 * εK * εC) ∧
      0 ≤ 2 * εK * εC ∧
      2 * εK * εC ≤ εC ∧
      (εK < 1 / 2 → 0 < εC → 2 * εK * εC < εC) ∧
      2 * (1 / 2 : ℝ) * εC = εC := by
  refine ⟨by ring, by positivity, by nlinarith, fun hKlt hCpos ↦ by nlinarith, by ring⟩

/-- Ideal KKLJN fallback security (`paper.md:223`): even if Eve knows the exact former key bit
`keyBit`, the ideal Gaussian channel laws for `(R_L, R_H)` and `(R_H, R_L)` are identical
(`klDiv = 0`) while yielding opposite derived bits. -/
theorem kkljn_ideal_security_of_revealed_key {k T_eff Δf R_L R_H : ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hL : 0 < R_L) (hH : 0 < R_H) (keyBit : Bool) :
    kkljnBit keyBit true ≠ kkljnBit keyBit false ∧
      kljnChannelLaw k T_eff Δf R_L R_H = kljnChannelLaw k T_eff Δf R_H R_L ∧
      klDiv (kljnChannelLaw k T_eff Δf R_L R_H) (kljnChannelLaw k T_eff Δf R_H R_L) = 0 := by
  refine ⟨by cases keyBit <;> decide,
    kljnChannelLaw_comm hk hT hΔ hL hH,
    klDiv_kljnChannelLaw_swap hk hT hΔ hL hH⟩

end KKLJN

section KMKLJNAndIntelligentCombinations

/-- KMKLJN keyed-multiple truth table on `n` resistors selected by a former-key bit `keyBit`
(Section 6, `paper.md:227`). -/
@[expose, nolint defsWithUnderscore] def kmkljnTruthTable
    (n : ℕ) (keyBit : Bool) (i j : Fin n) : Bool :=
  xor keyBit (checkerboardTruthTable n i j)

/-- Every KMKLJN truth table preserves antisymmetry on all off-diagonal pairs. -/
theorem kmkljnTruthTable_antisymmetric (n : ℕ) (keyBit : Bool) :
    IsAntisymmetricTruthTable (kmkljnTruthTable n keyBit) := by
  intro i j hij
  unfold kmkljnTruthTable
  rw [checkerboardTruthTable_antisymmetric n i j hij]
  cases keyBit <;> cases checkerboardTruthTable n j i <;> decide

/-- Every KMKLJN truth table preserves the MKLJN neighbor-flipping property. -/
theorem kmkljnTruthTable_neighborFlipping (n : ℕ) (keyBit : Bool) :
    IsNeighborFlippingTruthTable (kmkljnTruthTable n keyBit) := by
  have hnf := checkerboardTruthTable_neighborFlipping n
  constructor
  · intro i j h hij hsucc
    unfold kmkljnTruthTable
    rw [hnf.1 i j h hij hsucc]
    cases keyBit <;> cases checkerboardTruthTable n i j <;> decide
  · intro i j h hij hsucc
    unfold kmkljnTruthTable
    rw [hnf.2 i j h hij hsucc]
    cases keyBit <;> cases checkerboardTruthTable n i j <;> decide

/-- KMKLJN passive security even when the key bit is revealed: every off-diagonal pair has
identical channel law to its swap (`klDiv = 0`) and opposite bit interpretation (`paper.md:227`). -/
theorem kmkljn_passive_security_pair {n : ℕ} {k T_eff Δf : ℝ} {R : Fin n → ℝ}
    (hk : 0 ≤ k) (hT : 0 ≤ T_eff) (hΔ : 0 ≤ Δf) (hR_pos : ∀ i, 0 < R i)
    (keyBit : Bool) {i j : Fin n} (hij : i ≠ j) :
    kmkljnTruthTable n keyBit i j ≠ kmkljnTruthTable n keyBit j i ∧
      kljnChannelLaw k T_eff Δf (R i) (R j) = kljnChannelLaw k T_eff Δf (R j) (R i) ∧
      klDiv (kljnChannelLaw k T_eff Δf (R i) (R j))
        (kljnChannelLaw k T_eff Δf (R j) (R i)) = 0 :=
  mkljn_passive_security_pair hk hT hΔ hR_pos (kmkljnTruthTable_antisymmetric n keyBit) hij

/-- KMKLJN mutual-information security: masking the physical MKLJN checkerboard bit with an
independent uniform key bit yields zero mutual information with any finite channel observation. -/
theorem kmkljn_mutualInfo_eq_zero_of_uniform_key {n : ℕ} {O : Type*} [Finite O]
    (physJoint : PMF ((Fin n × Fin n) × O)) :
    mutualInfo (kkljnMaskedJoint
      (physJoint.map fun x ↦ (checkerboardTruthTable n x.1.1 x.1.2, x.2))) = 0 :=
  kkljn_mutualInfo_eq_zero_of_uniform_key _

/-- iMKLJN / iKMKLJN multi-resistor covariance identification (Section 7, `paper.md:231`):
when Alice uses `R i₀` and Bob uses `R j` from a strictly increasing positive resistor set
`R : Fin n → ℝ`, Bob's reduced-voltage covariance under candidate index `i` vanishes if and only
if `i = i₀`. -/
theorem imkljn_covariance_eq_zero_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {k T_eff Δf : ℝ} {R : Fin n → ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hR_pos : ∀ i, 0 < R i) (hR_mono : StrictMono R) (i₀ j i : Fin n)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (R i₀)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf (R j)) P)
    (hind : IndepFun U_A U_B P) :
    cov[U_B, fun ω ↦ reducedVoltage (R i / R j)
        (channelVoltage (R i₀) (R j) (U_A ω) (U_B ω)) (U_B ω); P] = 0 ↔
      i = i₀ := by
  have hRj : 0 < R j := hR_pos j
  have hα : 0 < R i₀ / R j := div_pos (hR_pos i₀) hRj
  have hαHat : 0 < R i / R j := div_pos (hR_pos i) hRj
  have hmul : R i₀ / R j * R j = R i₀ := div_mul_cancel₀ (R i₀) hRj.ne'
  rw [← hmul] at hA ⊢
  rw [covariance_uB_reducedVoltage_eq_zero_iff hk hT hΔ hRj hα hαHat hA hB hind,
    div_left_inj₀ hRj.ne']
  exact hR_mono.injective.eq_iff

/-- iMKLJN / iKMKLJN multi-resistor independence identification (Section 7, `paper.md:231`):
Bob's reduced voltage `U_c*(R i / R j)` is statistically independent of his own noise `U_B`
if and only if `i = i₀`. -/
theorem imkljn_indepFun_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {k T_eff Δf : ℝ} {R : Fin n → ℝ} {U_A U_B : Ω → ℝ}
    (hk : 0 < k) (hT : 0 < T_eff) (hΔ : 0 < Δf)
    (hR_pos : ∀ i, 0 < R i) (hR_mono : StrictMono R) (i₀ j i : Fin n)
    (hA : HasLaw U_A (kljnNoiseLaw k T_eff Δf (R i₀)) P)
    (hB : HasLaw U_B (kljnNoiseLaw k T_eff Δf (R j)) P)
    (hind : IndepFun U_A U_B P) :
    IndepFun U_B (fun ω ↦ reducedVoltage (R i / R j)
        (channelVoltage (R i₀) (R j) (U_A ω) (U_B ω)) (U_B ω)) P ↔
      i = i₀ := by
  have hRj : 0 < R j := hR_pos j
  have hα : 0 < R i₀ / R j := div_pos (hR_pos i₀) hRj
  have hαHat : 0 < R i / R j := div_pos (hR_pos i) hRj
  have hmul : R i₀ / R j * R j = R i₀ := div_mul_cancel₀ (R i₀) hRj.ne'
  rw [← hmul] at hA ⊢
  rw [indepFun_uB_reducedVoltage_iff hk hT hΔ hRj hα hαHat hA hB hind,
    div_left_inj₀ hRj.ne']
  exact hR_mono.injective.eq_iff

/-- The eight KLJN protocol variants compared in Table 1 (`paper.md:258–267`): the standard KLJN
scheme together with the seven enhanced variants (`iKLJN`, `MKLJN`, `KKLJN`, `KMKLJN`, `iMKLJN`,
`iKKLJN`, `iKMKLJN`). -/
inductive ProtocolVariant : Type
  /-- Standard 2-resistor KLJN protocol. -/
  | kljn
  /-- Intelligent 2-resistor KLJN protocol (Section 2). -/
  | ikljn
  /-- Multiple-resistor KLJN protocol with `n > 2` resistors (Section 4). -/
  | mkljn
  /-- Keyed 2-resistor KLJN protocol (Section 5). -/
  | kkljn
  /-- Keyed-multiple KLJN protocol (Section 6). -/
  | kmkljn
  /-- Intelligent-multiple KLJN protocol (Section 7). -/
  | imkljn
  /-- Intelligent-keyed KLJN protocol (Section 7). -/
  | ikkljn
  /-- Intelligent-keyed-multiple KLJN protocol (Section 7). -/
  | ikmkljn

/-- `DecidableEq` instance for `ProtocolVariant`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqProtocolVariant : DecidableEq ProtocolVariant := fun a b ↦ by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h ↦ by cases h)

/-- `Repr` instance for `ProtocolVariant`. -/
@[nolint defsWithUnderscore]
instance instReprProtocolVariant : Repr ProtocolVariant where
  reprPrec v _ :=
    match v with
    | .kljn => "Papers.arxiv_1302_3901.ProtocolVariant.kljn"
    | .ikljn => "Papers.arxiv_1302_3901.ProtocolVariant.ikljn"
    | .mkljn => "Papers.arxiv_1302_3901.ProtocolVariant.mkljn"
    | .kkljn => "Papers.arxiv_1302_3901.ProtocolVariant.kkljn"
    | .kmkljn => "Papers.arxiv_1302_3901.ProtocolVariant.kmkljn"
    | .imkljn => "Papers.arxiv_1302_3901.ProtocolVariant.imkljn"
    | .ikkljn => "Papers.arxiv_1302_3901.ProtocolVariant.ikkljn"
    | .ikmkljn => "Papers.arxiv_1302_3901.ProtocolVariant.ikmkljn"

/-- Whether a protocol variant uses the intelligent reduced-channel-noise estimator. -/
@[expose, nolint defsWithUnderscore] def ProtocolVariant.usesIntelligent : ProtocolVariant → Bool
  | .kljn | .mkljn | .kkljn | .kmkljn => false
  | .ikljn | .imkljn | .ikkljn | .ikmkljn => true

/-- Whether a protocol variant uses a multiple-resistor bank (`n > 2`). -/
@[expose, nolint defsWithUnderscore] def ProtocolVariant.usesMultiple : ProtocolVariant → Bool
  | .kljn | .ikljn | .kkljn | .ikkljn => false
  | .mkljn | .kmkljn | .imkljn | .ikmkljn => true

/-- Whether a protocol variant uses a keyed time-dependent truth table. -/
@[expose, nolint defsWithUnderscore] def ProtocolVariant.usesKeyed : ProtocolVariant → Bool
  | .kljn | .ikljn | .mkljn | .imkljn => false
  | .kkljn | .kmkljn | .ikkljn | .ikmkljn => true

/-- Number of resistors per party in Table 1 (`2` for non-multiple variants, `n` for multiple
variants; `paper.md:261`). -/
@[expose, nolint defsWithUnderscore] def ProtocolVariant.resistorCount
    (n : ℕ) (v : ProtocolVariant) : ℕ :=
  if v.usesMultiple then n else 2

/-- Number of loops to compute in Table 1 (`none` for non-intelligent variants, `some 2` for
`iKLJN`/`iKKLJN`, and `some (n * (n - 1))` for `iMKLJN`/`iKMKLJN`; `paper.md:262`). -/
@[expose, nolint defsWithUnderscore] def ProtocolVariant.loopsToCompute
    (n : ℕ) (v : ProtocolVariant) : Option ℕ :=
  if v.usesIntelligent then
    some (v.resistorCount n * (v.resistorCount n - 1))
  else
    none

/-- Table 1 loop-count verification (`paper.md:262`): for every intelligent variant `v`,
`v.loopsToCompute n` equals the exact cardinality of ordered secure resistor pairs
`{(i, j) | i ≠ j}` over `Fin (v.resistorCount n)` (giving `2` for `iKLJN`/`iKKLJN` and
`n * (n - 1)` for `iMKLJN`/`iKMKLJN`). -/
theorem protocolVariant_loopsToCompute_eq_securePairs (n : ℕ) (v : ProtocolVariant)
    (hv : v.usesIntelligent = true) :
    v.loopsToCompute n =
      some (Finset.univ.filter
        (fun p : Fin (v.resistorCount n) × Fin (v.resistorCount n) ↦ p.1 ≠ p.2)).card := by
  unfold ProtocolVariant.loopsToCompute
  simp only [hv, ↓reduceIte]
  rw [mkljn_secure_pairs_card]

/-- Table 1 explicit values for all eight variants (`paper.md:258–267`). -/
theorem protocolVariant_table1 (n : ℕ) :
    ProtocolVariant.kljn.loopsToCompute n = none ∧
      ProtocolVariant.ikljn.loopsToCompute n = some 2 ∧
      ProtocolVariant.mkljn.loopsToCompute n = none ∧
      ProtocolVariant.kkljn.loopsToCompute n = none ∧
      ProtocolVariant.kmkljn.loopsToCompute n = none ∧
      ProtocolVariant.imkljn.loopsToCompute n = some (n * (n - 1)) ∧
      ProtocolVariant.ikkljn.loopsToCompute n = some 2 ∧
      ProtocolVariant.ikmkljn.loopsToCompute n = some (n * (n - 1)) := by
  simp [ProtocolVariant.loopsToCompute, ProtocolVariant.usesIntelligent,
    ProtocolVariant.resistorCount, ProtocolVariant.usesMultiple]

/-- Unconditional non-vacuity witness for the MKLJN/iMKLJN/KMKLJN protocols with `n = 3`
distinct positive resistors `{1, 2, 3}` and verified antisymmetric neighbor-flipping tables. -/
theorem extendedProtocols_nonvacuity_witness :
    ∃ (R : Fin 3 → ℝ),
      (∀ i, 0 < R i) ∧ StrictMono R ∧
      IsAntisymmetricTruthTable (checkerboardTruthTable 3) ∧
      IsNeighborFlippingTruthTable (checkerboardTruthTable 3) ∧
      IsAntisymmetricTruthTable (kmkljnTruthTable 3 true) ∧
      IsNeighborFlippingTruthTable (kmkljnTruthTable 3 true) := by
  let R : Fin 3 → ℝ := fun i ↦ (i.val : ℝ) + 1
  refine ⟨R, fun i ↦ by positivity, ?_, checkerboardTruthTable_antisymmetric 3,
    checkerboardTruthTable_neighborFlipping 3,
    kmkljnTruthTable_antisymmetric 3 true,
    kmkljnTruthTable_neighborFlipping 3 true⟩
  intro a b hlt
  change (a.val : ℝ) + 1 < (b.val : ℝ) + 1
  have hcast : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hlt
  linarith

end KMKLJNAndIntelligentCombinations

end Papers.arxiv_1302_3901
