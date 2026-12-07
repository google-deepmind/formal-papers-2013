module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Yutong Chen, Dustin G.
   Mixon, "Phase retrieval from power spectra of masked signals", arXiv:1303.4458 (v2),
   https://arxiv.org/abs/1303.4458. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_1303_4458.Defs

/-!
# Additive-Combinatorial Fourier Bias and Probabilistic Concentration Bounds

This module formalizes the symmetric mask-set Fourier bias inequality (`Eq. (4)`), the
Bernoulli collision and cardinality concentration bound (`Lemma 6`), the random-subset Fourier
bias concentration bound (`Lemma 7`), and the two-component complex Bernstein/Chernoff
concentration inequality (`Lemma 8`) from Section 3 of Bandeira, Chen, and Mixon
(`arXiv:1303.4458v2`).

## Main declarations

- `symmetricMaskSet`, `zero_notMem_symmetricMaskSet`, `neg_mem_symmetricMaskSet`,
  `card_symmetricMaskSet_eq_two_mul`, `fourierBias_symmetricMaskSet_le_two_mul`: symmetric
  zero-free set $A = (B \cup (-B)) \setminus \{0\}$ and the Fourier bias bound
  $\|A\|_u \le 2 \|B\|_u$ (`Eq. (4)` / `\label{eq.bound on fourier bias}`).
- `noCollisions_prob_bound`: simultaneous high-probability bound for $B \cap (-B) = \emptyset$,
  $0 \notin B$, and $\frac{1}{2} c \log M \le |B| \le \frac{3}{2} c \log M$ (`Lemma 6` /
  `\label{lemma.no collisions}`).
- `fourierBias_le_three_mul_sqrt_prob_bound`: high-probability bound
  $\|B\|_u \le 3 \sqrt{c} \frac{\log M}{M}$ (`Lemma 7` / `\label{lemma.small fourier bias}`).
- `complex_bernstein_chernoff_bound`: complex Chernoff/Bernstein concentration bound for sums
  of independent centered-bounded complex random variables (`Lemma 8` /
  `\label{lemma.chernoff bound}`).

## Source correspondence

From `FourierMasks.tex` (`arXiv:1303.4458v2`, Section 3):
- `Eq. (4)` (`\label{eq.bound on fourier bias}`, lines 291–301): `symmetricMaskSet`,
  `card_symmetricMaskSet_eq_two_mul`, `fourierBias_symmetricMaskSet_le_two_mul`.
- `Lemma 6` (`\label{lemma.no collisions}`, lines 253–289): `noCollisions_prob_bound`.
- `Lemma 7` (`\label{lemma.small fourier bias}`, lines 304–308, 341–423):
  `fourierBias_le_three_mul_sqrt_prob_bound`.
- `Lemma 8` (`\label{lemma.chernoff bound}`, lines 312–339):
  `complex_bernstein_chernoff_bound`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ProbabilityTheory ENNReal

namespace Papers.arxiv_1303_4458

/-! ### 1. Symmetric Mask Set and Fourier Bias Bound (`Eq. (4)`) -/

section SymmetricMaskSet

/-- The symmetric zero-free set $A = (B \cup (-B)) \setminus \{0\} \subseteq \mathbb{Z}_M$
constructed from a subset $B \subseteq \mathbb{Z}_M$ (`Section 3`). -/
def symmetricMaskSet {M : ℕ} [DecidableEq (ZMod M)] (B : Finset (ZMod M)) : Finset (ZMod M) :=
  (B ∪ B.image Neg.neg).erase 0

/-- Definitional equation for `symmetricMaskSet`. -/
theorem symmetricMaskSet_def {M : ℕ} [DecidableEq (ZMod M)] (B : Finset (ZMod M)) :
    symmetricMaskSet B = (B ∪ B.image Neg.neg).erase 0 := by
  simp [symmetricMaskSet]

/-- `0` never belongs to `symmetricMaskSet B`. -/
@[simp]
theorem zero_notMem_symmetricMaskSet {M : ℕ} [DecidableEq (ZMod M)] (B : Finset (ZMod M)) :
    (0 : ZMod M) ∉ symmetricMaskSet B := by
  rw [symmetricMaskSet_def]
  exact Finset.notMem_erase 0 _

/-- `symmetricMaskSet B` is closed under negation. -/
theorem neg_mem_symmetricMaskSet {M : ℕ} [DecidableEq (ZMod M)] (B : Finset (ZMod M))
    {a : ZMod M} (ha : a ∈ symmetricMaskSet B) :
    -a ∈ symmetricMaskSet B := by
  rw [symmetricMaskSet_def, Finset.mem_erase, Finset.mem_union, Finset.mem_image] at ha ⊢
  refine ⟨neg_ne_zero.mpr ha.1, ?_⟩
  rcases ha.2 with haB | ⟨b, hb, rfl⟩
  · exact Or.inr ⟨a, haB, rfl⟩
  · rw [neg_neg]
    exact Or.inl hb

/-- When $B \cap (-B) = \emptyset$ and $0 \notin B$, `symmetricMaskSet B` equals $B \cup (-B)$. -/
theorem symmetricMaskSet_eq_union_of_disjoint {M : ℕ} [DecidableEq (ZMod M)]
    {B : Finset (ZMod M)} (hdisj : Disjoint B (B.image Neg.neg)) (h0 : (0 : ZMod M) ∉ B) :
    symmetricMaskSet B = B ∪ B.image Neg.neg := by
  have _ := hdisj
  rw [symmetricMaskSet_def]
  refine Finset.erase_eq_of_notMem ?_
  rw [Finset.mem_union, Finset.mem_image]
  rintro (h | ⟨b, hb, hb0⟩)
  · exact h0 h
  · have hb' : b = 0 := neg_eq_zero.mp hb0
    exact h0 (hb' ▸ hb)

/-- When $B \cap (-B) = \emptyset$ and $0 \notin B$, $|A| = 2 |B|$. -/
theorem card_symmetricMaskSet_eq_two_mul {M : ℕ} [DecidableEq (ZMod M)]
    {B : Finset (ZMod M)} (hdisj : Disjoint B (B.image Neg.neg)) (h0 : (0 : ZMod M) ∉ B) :
    (symmetricMaskSet B).card = 2 * B.card := by
  rw [symmetricMaskSet_eq_union_of_disjoint hdisj h0, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective B neg_injective]
  ring

private lemma complex_exp_two_pi_mul_I_int_cb (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma cexp_neg_fourier_phase_neg {M : ℕ} [NeZero M] (m a : ZMod M) :
    Complex.exp (-2 * Real.pi * Complex.I * ((m.val * (-a).val : ℕ) : ℂ) / (M : ℂ)) =
      starRingEnd ℂ
        (Complex.exp (-2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ))) := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcongr : (((-a).val + a.val : ℤ) : ZMod M) = ((0 : ℤ) : ZMod M) := by
    push_cast
    simp
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff ((-a).val + a.val) 0 M).mp hcongr)
  have hqZ : (((-a).val : ℤ) + (a.val : ℤ)) = -(M : ℤ) * q := by linarith
  have hqC : (((-a).val : ℂ) + (a.val : ℂ)) = -(M : ℂ) * (q : ℂ) := by exact_mod_cast hqZ
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ
      (-2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ)) =
      2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ) := by
    simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      map_ofNat]
    ring
  rw [hconj]
  have hnum :
      -2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * (-a).val : ℕ) : ℂ) =
        2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * a.val : ℕ) : ℂ) +
          2 * (↑Real.pi : ℂ) * Complex.I * (m.val : ℂ) * ((M : ℂ) * (q : ℂ)) := by
    push_cast
    linear_combination -2 * (↑Real.pi : ℂ) * Complex.I * (m.val : ℂ) * hqC
  have hexp :
      -2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * (-a).val : ℕ) : ℂ) / (M : ℂ) =
        2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ) +
          2 * (↑Real.pi : ℂ) * Complex.I * (((m.val : ℤ) * q : ℤ) : ℂ) := by
    rw [hnum]
    field_simp [hMne]
    push_cast
    ring
  rw [hexp, Complex.exp_add, complex_exp_two_pi_mul_I_int_cb, mul_one]

private lemma dftStar_indicatorVec_image_neg {M : ℕ} [NeZero M] [DecidableEq (ZMod M)]
    (B : Finset (ZMod M)) (m : ZMod M) :
    dftStar (indicatorVec (B.image Neg.neg)) m =
      starRingEnd ℂ (dftStar (indicatorVec B) m) := by
  simp only [dftStar_def, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
  refine congrArg ((1 / (M : ℂ)) * ·) ?_
  calc ∑ a : ZMod M,
        indicatorVec (B.image Neg.neg) a *
          Complex.exp (-2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ))
      = ∑ a : ZMod M,
          indicatorVec (B.image Neg.neg) (-a) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ((m.val * (-a).val : ℕ) : ℂ) / (M : ℂ)) :=
          (Equiv.sum_comp (Equiv.neg (ZMod M)) fun a : ZMod M ↦
            indicatorVec (B.image Neg.neg) a *
              Complex.exp (-2 * Real.pi * Complex.I * ((m.val * a.val : ℕ) : ℂ) / (M : ℂ))).symm
    _ = ∑ a : ZMod M,
          starRingEnd ℂ (indicatorVec B a) *
            starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I *
              ((m.val * a.val : ℕ) : ℂ) / (M : ℂ))) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hind : indicatorVec (B.image Neg.neg) (-a) = starRingEnd ℂ (indicatorVec B a) := by
            by_cases ha : a ∈ B
            · have hmem : -a ∈ B.image Neg.neg := Finset.mem_image_of_mem _ ha
              simp [ha, hmem]
            · have hnmem : -a ∉ B.image Neg.neg := by
                rw [Finset.mem_image]
                rintro ⟨b, hb, hba⟩
                exact ha ((neg_injective hba) ▸ hb)
              simp [ha, hnmem]
          rw [hind, cexp_neg_fourier_phase_neg]

/-- **Eq. (4)**: when $B \cap (-B) = \emptyset$ and
$0 \notin B$, the symmetric set $A = (B \cup (-B)) \setminus \{0\}$ satisfies
$\|A\|_u \le 2 \|B\|_u$. -/
theorem fourierBias_symmetricMaskSet_le_two_mul {M : ℕ} [NeZero M] [DecidableEq (ZMod M)]
    {B : Finset (ZMod M)} (hdisj : Disjoint B (B.image Neg.neg)) (h0 : (0 : ZMod M) ∉ B) :
    fourierBias (symmetricMaskSet B) ≤ 2 * fourierBias B := by
  refine fourierBias_le_of_forall (symmetricMaskSet B)
    (mul_nonneg zero_le_two (fourierBias_nonneg B)) fun m hm ↦ ?_
  have hA : symmetricMaskSet B = B ∪ B.image Neg.neg :=
    symmetricMaskSet_eq_union_of_disjoint hdisj h0
  have hdft_sum : dftStar (indicatorVec (symmetricMaskSet B)) m =
      dftStar (indicatorVec B) m + dftStar (indicatorVec (B.image Neg.neg)) m := by
    simp only [dftStar_def, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg ((1 / (M : ℂ)) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← add_mul]
    refine congrArg (· * _) ?_
    by_cases haB : a ∈ B
    · have haN : a ∉ B.image Neg.neg := Finset.disjoint_left.mp hdisj haB
      have haA : a ∈ symmetricMaskSet B := hA ▸ Finset.mem_union_left _ haB
      simp [haA, haB, haN]
    · by_cases haN : a ∈ B.image Neg.neg
      · have haA : a ∈ symmetricMaskSet B := hA ▸ Finset.mem_union_right _ haN
        simp [haA, haB, haN]
      · have haA : a ∉ symmetricMaskSet B := by
          rw [hA, Finset.mem_union]
          tauto
        simp [haA, haB, haN]
  rw [hdft_sum, dftStar_indicatorVec_image_neg]
  calc ‖dftStar (indicatorVec B) m + starRingEnd ℂ (dftStar (indicatorVec B) m)‖
      ≤ ‖dftStar (indicatorVec B) m‖ + ‖starRingEnd ℂ (dftStar (indicatorVec B) m)‖ :=
          norm_add_le _ _
    _ = ‖dftStar (indicatorVec B) m‖ + ‖dftStar (indicatorVec B) m‖ := by
          rw [Complex.norm_conj]
    _ = 2 * ‖dftStar (indicatorVec B) m‖ := by ring
    _ ≤ 2 * fourierBias B :=
          mul_le_mul_of_nonneg_left (norm_dftStar_le_fourierBias B hm) zero_le_two

end SymmetricMaskSet

/-! ### 2. Collision-Free and Cardinality Concentration (`Lemma 6`) -/

section NoCollisions

private lemma indicator_mem_Icc {M : ℕ} (B : Finset (ZMod M)) (m : ZMod M) :
    (if m ∈ B then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs <;> simp

private lemma measureReal_mem_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {M : ℕ} (B : Ω → Finset (ZMod M))
    (hB_meas : ∀ m : ZMod M, Measurable fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0) (m : ZMod M) :
    μ.real {ω | m ∈ B ω} = μ[fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0] := by
  let f : Ω → ℝ := fun ω ↦ if m ∈ B ω then 1 else 0
  have hf_eq : {ω | m ∈ B ω} = {ω | f ω = 1} := by
    ext ω
    simp [f]
  have hset : MeasurableSet {ω | f ω = 1} := (hB_meas m) (measurableSet_singleton 1)
  have hint : μ[f] = μ.real {ω | f ω = 1} := by
    rw [← integral_indicator_one hset]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hm : m ∈ B ω
    · simp [f, hm]
    · simp [f, hm]
  rw [hf_eq, ← hint]

private lemma card_zmod_two_mul_eq_zero_le_two (M : ℕ) [NeZero M] :
    (Finset.univ.filter fun m : ZMod M ↦ (2 : ZMod M) * m = 0).card ≤ 2 := by
  let S := Finset.univ.filter fun m : ZMod M ↦ (2 : ZMod M) * m = 0
  have hsub : S.image ZMod.val ⊆ ({0, M / 2} : Finset ℕ) := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    have hm2 : (2 : ZMod M) * m = 0 := (Finset.mem_filter.mp hm).2
    have hval2 : ((2 * m.val : ℕ) : ZMod M) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hm2
    have hdvd : M ∣ 2 * m.val := (ZMod.natCast_eq_zero_iff (2 * m.val) M).mp hval2
    obtain ⟨k, hk⟩ := hdvd
    have hlt : m.val < M := ZMod.val_lt m
    have hk_lt : k < 2 := by nlinarith
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · have hv0 : m.val = 0 := by omega
      simp [hv0]
    · have hv1 : m.val = M / 2 := by omega
      simp [hv1]
  calc S.card = (S.image ZMod.val).card :=
        (Finset.card_image_of_injective S (ZMod.val_injective M)).symm
    _ ≤ ({0, M / 2} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_insert_le _ _

private lemma integral_finset_sum_complex {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact integrable_zero _ _ _
    | @insert a t ha ih =>
      intro ht
      simp only [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hsum_int s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Lemma 6**: for independent Bernoulli indicators
$\mathbf{1}_{m \in B}$ with mean $p = \frac{c \log M}{M}$, the simultaneous event that
(i) $B \cap (-B) = \emptyset$, (ii) $0 \notin B$, and
(iii) $\frac{1}{2} c \log M \le |B| \le \frac{3}{2} c \log M$ fails with probability at most
$M p^2 + 3 p + 2 e^{-(c \log M)/12}$. -/
theorem noCollisions_prob_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) {c : ℝ} (hc : 0 < c)
    (B : Ω → Finset (ZMod M))
    (hB_meas : ∀ m : ZMod M, Measurable fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0)
    (hB_indep : ProbabilityTheory.iIndepFun
      (fun (m : ZMod M) (ω : Ω) ↦ if m ∈ B ω then (1 : ℝ) else 0) μ)
    (hB_mean : ∀ m : ZMod M,
      μ[fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0] = c * Real.log (M : ℝ) / (M : ℝ))
    (hp_le : c * Real.log (M : ℝ) / (M : ℝ) ≤ 1) :
    let p : ℝ := c * Real.log (M : ℝ) / (M : ℝ)
    μ.real {ω | ¬ (Disjoint (B ω) ((B ω).image Neg.neg) ∧ (0 : ZMod M) ∉ B ω ∧
      (1 / 2 : ℝ) * c * Real.log (M : ℝ) ≤ ((B ω).card : ℝ) ∧
        ((B ω).card : ℝ) ≤ (3 / 2 : ℝ) * c * Real.log (M : ℝ))} ≤
      (M : ℝ) * p ^ 2 + 3 * p + 2 * Real.exp (-c * Real.log (M : ℝ) / 12) := by
  intro p
  let ind : ZMod M → Ω → ℝ := fun m ω ↦ if m ∈ B ω then 1 else 0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hp_nonneg : 0 ≤ p :=
    div_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hlog_pos)) (le_of_lt hM_pos)
  have hp_le_one : p ≤ 1 := hp_le
  have hprob_m : ∀ m : ZMod M, μ.real {ω | m ∈ B ω} = p := fun m ↦
    (measureReal_mem_eq_integral B hB_meas m).trans (hB_mean m)
  let E_coll : Set Ω := {ω | ∃ m : ZMod M, m ∈ B ω ∧ -m ∈ B ω}
  let E_zero : Set Ω := {ω | (0 : ZMod M) ∈ B ω}
  let E_low : Set Ω := {ω | ((B ω).card : ℝ) < (1 / 2 : ℝ) * c * Real.log (M : ℝ)}
  let E_high : Set Ω := {ω | (3 / 2 : ℝ) * c * Real.log (M : ℝ) < ((B ω).card : ℝ)}
  have hsub_union :
      {ω | ¬ (Disjoint (B ω) ((B ω).image Neg.neg) ∧ (0 : ZMod M) ∉ B ω ∧
        (1 / 2 : ℝ) * c * Real.log (M : ℝ) ≤ ((B ω).card : ℝ) ∧
          ((B ω).card : ℝ) ≤ (3 / 2 : ℝ) * c * Real.log (M : ℝ))} ⊆
        E_coll ∪ E_zero ∪ E_low ∪ E_high := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_and_or, not_not, not_le] at hω
    simp only [Set.mem_union, E_coll, E_zero, E_low, E_high, Set.mem_ofPred_eq]
    rcases hω with hdisj | h0 | hlo | hhi
    · left; left; left
      rw [Finset.disjoint_left] at hdisj
      push Not at hdisj
      obtain ⟨m, hmB, hmN⟩ := hdisj
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hmN
      exact ⟨b, hbB, neg_neg b ▸ hmB⟩
    · left; left; right; exact h0
    · left; right; exact hlo
    · right; exact hhi
  have hcoll_bound : μ.real E_coll ≤ (M : ℝ) * p ^ 2 + 2 * p := by
    have hE_eq : E_coll = ⋃ m ∈ (Finset.univ : Finset (ZMod M)), {ω | m ∈ B ω ∧ -m ∈ B ω} := by
      ext ω
      simp [E_coll]
    rw [hE_eq]
    calc μ.real (⋃ m ∈ (Finset.univ : Finset (ZMod M)), {ω | m ∈ B ω ∧ -m ∈ B ω})
        ≤ ∑ m ∈ (Finset.univ : Finset (ZMod M)), μ.real {ω | m ∈ B ω ∧ -m ∈ B ω} :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ (Finset.univ : Finset (ZMod M)),
            (p ^ 2 + if (2 : ZMod M) * m = 0 then p else 0) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          by_cases h2m : (2 : ZMod M) * m = 0
          · simp only [h2m, ↓reduceIte]
            have hle : μ.real {ω | m ∈ B ω ∧ -m ∈ B ω} ≤ μ.real {ω | m ∈ B ω} :=
              measureReal_mono fun _ h ↦ h.1
            rw [hprob_m m] at hle
            nlinarith [sq_nonneg p]
          · simp only [h2m, ↓reduceIte, add_zero]
            have hne : m ≠ -m := by
              intro h
              apply h2m
              calc (2 : ZMod M) * m = m + m := two_mul m
                _ = m + -m := by conv_lhs => rhs; rw [h]
                _ = 0 := add_neg_cancel m
            have hindep2 := hB_indep.indepFun hne
            have h1 : {ω | m ∈ B ω} = ind m ⁻¹' {1} := by
              ext ω; simp [ind]
            have h2 : {ω | -m ∈ B ω} = ind (-m) ⁻¹' {1} := by
              ext ω; simp [ind]
            have hinter : {ω | m ∈ B ω ∧ -m ∈ B ω} =
                (ind m ⁻¹' {1}) ∩ (ind (-m) ⁻¹' {1}) := by
              rw [← h1, ← h2]
              rfl
            have hmul := hindep2.measure_inter_preimage_eq_mul {1} {1}
              (measurableSet_singleton 1) (measurableSet_singleton 1)
            change μ (ind m ⁻¹' {1} ∩ ind (-m) ⁻¹' {1}) =
              μ (ind m ⁻¹' {1}) * μ (ind (-m) ⁻¹' {1}) at hmul
            rw [hinter, measureReal_def, hmul, ENNReal.toReal_mul,
              ← measureReal_def, ← measureReal_def, ← h1, ← h2,
              hprob_m m, hprob_m (-m), sq]
      _ = (M : ℝ) * p ^ 2 +
            ((Finset.univ.filter fun m : ZMod M ↦ (2 : ZMod M) * m = 0).card : ℝ) * p := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          congr 1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * p ^ 2 + 2 * p := by
          have hcard2 :
              ((Finset.univ.filter fun m : ZMod M ↦ (2 : ZMod M) * m = 0).card : ℝ) ≤ 2 := by
            exact_mod_cast card_zmod_two_mul_eq_zero_le_two M
          nlinarith
  have hsum_card : ∀ ω : Ω, ∑ m : ZMod M, ind m ω = ((B ω).card : ℝ) := fun ω ↦ by
    simp only [ind, Finset.sum_boole]
    congr 2
    ext x
    simp
  have hsum_mean : ∑ m : ZMod M, μ[ind m] = c * Real.log (M : ℝ) := by
    simp only [ind, hB_mean, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hM_pos.ne']
  have hAEM : ∀ m ∈ (Finset.univ : Finset (ZMod M)), AEMeasurable (ind m) μ :=
    fun m _ ↦ (hB_meas m).aemeasurable
  have h01 : ∀ m ∈ (Finset.univ : Finset (ZMod M)), ∀ᵐ ω ∂μ, ind m ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun m _ ↦ Filter.Eventually.of_forall fun ω ↦ indicator_mem_Icc (B ω) m
  have hhigh_bound : μ.real E_high ≤ Real.exp (-c * Real.log (M : ℝ) / 12) := by
    have hsub : E_high ⊆ {ω | (1 + (1 / 2 : ℝ)) * (∑ m : ZMod M, μ[ind m]) ≤
        ∑ m : ZMod M, ind m ω} := by
      intro ω hω
      simp only [E_high, Set.mem_ofPred_eq] at hω ⊢
      rw [hsum_card, hsum_mean]
      linarith
    calc μ.real E_high
        ≤ μ.real {ω | (1 + (1 / 2 : ℝ)) * (∑ m : ZMod M, μ[ind m]) ≤
            ∑ m : ZMod M, ind m ω} := measureReal_mono hsub
      _ ≤ Real.exp (-(∑ m : ZMod M, μ[ind m]) * (1 / 2 : ℝ) ^ 2 / 3) :=
            hB_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hAEM h01 (by norm_num)
              (by norm_num)
      _ = Real.exp (-c * Real.log (M : ℝ) / 12) := by
            rw [hsum_mean]
            congr 1
            ring
  have hlow_bound : μ.real E_low ≤ Real.exp (-c * Real.log (M : ℝ) / 12) := by
    have hsub : E_low ⊆ {ω | ∑ m : ZMod M, ind m ω ≤
        (1 - (1 / 2 : ℝ)) * (∑ m : ZMod M, μ[ind m])} := by
      intro ω hω
      simp only [E_low, Set.mem_ofPred_eq] at hω ⊢
      rw [hsum_card, hsum_mean]
      linarith
    calc μ.real E_low
        ≤ μ.real {ω | ∑ m : ZMod M, ind m ω ≤
            (1 - (1 / 2 : ℝ)) * (∑ m : ZMod M, μ[ind m])} := measureReal_mono hsub
      _ ≤ Real.exp (-(∑ m : ZMod M, μ[ind m]) * (1 / 2 : ℝ) ^ 2 / 2) :=
            hB_indep.measureReal_sum_le_one_sub_mul_le_exp hAEM h01 (by norm_num)
      _ ≤ Real.exp (-c * Real.log (M : ℝ) / 12) := by
            rw [hsum_mean]
            refine Real.exp_le_exp.mpr ?_
            have hclog : 0 ≤ c * Real.log (M : ℝ) := mul_nonneg (le_of_lt hc) (le_of_lt hlog_pos)
            linarith
  calc μ.real {ω | ¬ (Disjoint (B ω) ((B ω).image Neg.neg) ∧ (0 : ZMod M) ∉ B ω ∧
        (1 / 2 : ℝ) * c * Real.log (M : ℝ) ≤ ((B ω).card : ℝ) ∧
          ((B ω).card : ℝ) ≤ (3 / 2 : ℝ) * c * Real.log (M : ℝ))}
      ≤ μ.real (E_coll ∪ E_zero ∪ E_low ∪ E_high) := measureReal_mono hsub_union
    _ ≤ μ.real (E_coll ∪ E_zero ∪ E_low) + μ.real E_high := measureReal_union_le _ _
    _ ≤ μ.real (E_coll ∪ E_zero) + μ.real E_low + μ.real E_high := by
          linarith [measureReal_union_le (μ := μ) (E_coll ∪ E_zero) E_low]
    _ ≤ μ.real E_coll + μ.real E_zero + μ.real E_low + μ.real E_high := by
          linarith [measureReal_union_le (μ := μ) E_coll E_zero]
    _ ≤ ((M : ℝ) * p ^ 2 + 2 * p) + p +
          Real.exp (-c * Real.log (M : ℝ) / 12) + Real.exp (-c * Real.log (M : ℝ) / 12) := by
          have hz : μ.real E_zero = p := hprob_m 0
          linarith
    _ = (M : ℝ) * p ^ 2 + 3 * p + 2 * Real.exp (-c * Real.log (M : ℝ) / 12) := by ring

end NoCollisions

/-! ### 3. Complex Bernstein / Chernoff Concentration (`Lemma 8`) -/

section ComplexChernoff

private lemma bernstein_exponent_le_max {t σ : ℝ} (ht : 0 < t) (hσ0 : 0 < σ) :
    Real.exp (-((t * σ / Real.sqrt 2) ^ 2) /
      (2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3))) ≤
      max (Real.exp (-t ^ 2 / 8)) (Real.exp (-t * σ / (2 * Real.sqrt 2))) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hnum : (t * σ / Real.sqrt 2) ^ 2 = t ^ 2 * σ ^ 2 / 2 := by
    rw [div_pow, hsqrt2_sq]
    ring
  rw [hnum]
  by_cases hcase : t * σ / (3 * Real.sqrt 2) ≤ σ ^ 2
  · refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_left _ _)
    have hden_pos : 0 < 2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3) := by positivity
    have hden_le : 2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3) ≤ 4 * σ ^ 2 := by
      have h1 : 1 * (t * σ / Real.sqrt 2) / 3 = t * σ / (3 * Real.sqrt 2) := by ring
      linarith
    have hq : t ^ 2 / 8 ≤ (t ^ 2 * σ ^ 2 / 2) /
        (2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      have hnonneg : 0 ≤ t ^ 2 * σ ^ 2 := by positivity
      nlinarith
    rw [neg_div, neg_div]
    exact neg_le_neg hq
  · push Not at hcase
    refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
    have hden_pos : 0 < 2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3) := by positivity
    have hden_le : 2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3) ≤ Real.sqrt 2 * t * σ := by
      have h1 : 1 * (t * σ / Real.sqrt 2) / 3 = t * σ / (3 * Real.sqrt 2) := by ring
      have h2 : 4 * (t * σ / (3 * Real.sqrt 2)) = (4 / 3) * (t * σ / Real.sqrt 2) := by ring
      have h3 : (4 / 3) * (t * σ / Real.sqrt 2) ≤ 2 * (t * σ / Real.sqrt 2) := by
        have : 0 ≤ t * σ / Real.sqrt 2 := by positivity
        linarith
      have h4 : 2 * (t * σ / Real.sqrt 2) = Real.sqrt 2 * t * σ := by
        calc 2 * (t * σ / Real.sqrt 2) = (Real.sqrt 2 ^ 2) * t * σ / Real.sqrt 2 := by
              rw [hsqrt2_sq]; ring
          _ = Real.sqrt 2 * t * σ := by field_simp [hsqrt2_pos.ne']
      linarith
    have hq : t * σ / (2 * Real.sqrt 2) ≤ (t ^ 2 * σ ^ 2 / 2) /
        (2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hnonneg : 0 ≤ t ^ 2 * σ ^ 2 := by positivity
      have hid : t * σ * (Real.sqrt 2 * t * σ) = (2 * Real.sqrt 2) * (t ^ 2 * σ ^ 2 / 2) := by
        ring
      nlinarith
    have hneg1 : -t * σ / (2 * Real.sqrt 2) = -(t * σ / (2 * Real.sqrt 2)) := by ring
    rw [hneg1, neg_div]
    exact neg_le_neg hq

private lemma real_component_chernoff_bound
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {X : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_mean : ∀ i ∈ s, μ[X i] = 0)
    (hX_bound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ 1)
    {t σ : ℝ} (ht : 0 < t) (hσ_nonneg : 0 ≤ σ)
    (hvar_le : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2) :
    μ.real {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|} ≤
      2 * max (Real.exp (-t ^ 2 / 8)) (Real.exp (-t * σ / (2 * Real.sqrt 2))) := by
  let vX : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hvX_nonneg : 0 ≤ vX := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hvX_nonneg.eq_or_lt with hv0 | hv_pos
  · have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
      MemLp.of_bound (hX_meas i hi).aestronglyMeasurable 1 (by simpa using hX_bound i hi)
    by_cases hσ0 : σ = 0
    · subst hσ0
      have hexp1 : (1 : ℝ) ≤ Real.exp (-t * 0 / (2 * Real.sqrt 2)) := by simp
      have hmax1 : (1 : ℝ) ≤ max (Real.exp (-t ^ 2 / 8)) (Real.exp (-t * 0 / (2 * Real.sqrt 2))) :=
        le_trans hexp1 (le_max_right _ _)
      have hle1 : μ.real {ω | t * 0 / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|} ≤ 1 := measureReal_le_one
      linarith
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nonneg (Ne.symm hσ0)
      have hε_pos : 0 < t * σ / Real.sqrt 2 := by positivity
      have hsub : {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|} ⊆
          {ω | t * σ / Real.sqrt 2 ≤ ∑ i ∈ s, X i ω} ∪
            {ω | t * σ / Real.sqrt 2 ≤ ∑ i ∈ s, -X i ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib] at hω ⊢
        rcases le_abs.mp hω with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      have hneg_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ -X i ω) μ :=
        h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
      have h0_up :=
        h_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm hε_pos
      have h0_lo := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun i hi ↦ (hL2 i hi).neg) (by simpa [neg_sq] using hv0.symm) hε_pos
      have hzero : μ.real {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|} = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        calc μ.real {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|}
            ≤ μ.real ({ω | t * σ / Real.sqrt 2 ≤ ∑ i ∈ s, X i ω} ∪
                {ω | t * σ / Real.sqrt 2 ≤ ∑ i ∈ s, -X i ω}) := measureReal_mono hsub
          _ ≤ μ.real {ω | t * σ / Real.sqrt 2 ≤ ∑ i ∈ s, X i ω} +
                μ.real {ω | t * σ / Real.sqrt 2 ≤ ∑ i ∈ s, -X i ω} := measureReal_union_le _ _
          _ = 0 := by rw [h0_up, h0_lo, add_zero]
      rw [hzero]
      positivity
  · have hσ_pos : 0 < σ := by
      by_contra hle0
      have hσ0 : σ = 0 := le_antisymm (not_lt.mp hle0) hσ_nonneg
      subst hσ0
      have hvX_le0 : vX ≤ 0 := by simpa [vX] using hvar_le
      linarith
    have hben := h_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      (fun i hi ↦ (hX_meas i hi).aemeasurable) hX_mean hX_bound zero_lt_one hv_pos
      (by positivity : 0 ≤ t * σ / Real.sqrt 2)
    have hbern := ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hv_pos
      (by positivity : 0 ≤ t * σ / Real.sqrt 2)
    have hvar_mono :
        Real.exp (-((t * σ / Real.sqrt 2) ^ 2) / (2 * (vX + 1 * (t * σ / Real.sqrt 2) / 3))) ≤
          Real.exp (-((t * σ / Real.sqrt 2) ^ 2) /
            (2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div]
      refine neg_le_neg ?_
      have hd1 : 0 < 2 * (vX + 1 * (t * σ / Real.sqrt 2) / 3) := by positivity
      have hd2 : 0 < 2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3) := by positivity
      rw [div_le_div_iff₀ hd2 hd1]
      have hnum_nn : 0 ≤ (t * σ / Real.sqrt 2) ^ 2 := sq_nonneg _
      have hden_le : 2 * (vX + 1 * (t * σ / Real.sqrt 2) / 3) ≤
          2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3) := by linarith
      exact mul_le_mul_of_nonneg_left hden_le hnum_nn
    have hexp_le := bernstein_exponent_le_max ht hσ_pos
    calc μ.real {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|}
        ≤ 2 * Real.exp (-(vX / 1 ^ 2) *
            ProbabilityTheory.bennettRate (1 * (t * σ / Real.sqrt 2) / vX)) := hben
      _ ≤ 2 * Real.exp (-((t * σ / Real.sqrt 2) ^ 2) /
            (2 * (vX + 1 * (t * σ / Real.sqrt 2) / 3))) :=
            mul_le_mul_of_nonneg_left hbern zero_le_two
      _ ≤ 2 * Real.exp (-((t * σ / Real.sqrt 2) ^ 2) /
            (2 * (σ ^ 2 + 1 * (t * σ / Real.sqrt 2) / 3))) :=
            mul_le_mul_of_nonneg_left hvar_mono zero_le_two
      _ ≤ 2 * max (Real.exp (-t ^ 2 / 8)) (Real.exp (-t * σ / (2 * Real.sqrt 2))) :=
            mul_le_mul_of_nonneg_left hexp_le zero_le_two

/-- **Lemma 8**: if $\{Z_i\}_{i \in s}$ are jointly independent
complex random variables satisfying $|Z_i - \mathbb{E}[Z_i]| \le 1$ almost surely, then for
$Z = \sum_{i \in s} Z_i$, $\sigma = \sqrt{\sum_{i \in s} \mathbb{E}[|Z_i - \mathbb{E}[Z_i]|^2]}$,
and every $t > 0$,
$\Pr(|Z - \mathbb{E}[Z]| \ge t \sigma) \le 4 \max\{e^{-t^2/8}, e^{-t\sigma / (2\sqrt{2})}\}$. -/
theorem complex_bernstein_chernoff_bound
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {Z : ι → Ω → ℂ}
    (h_indep : ProbabilityTheory.iIndepFun Z μ)
    (hZ_meas : ∀ i ∈ s, Measurable (Z i))
    (hZ_bound : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω - ∫ ω', Z i ω' ∂μ‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    let S : Ω → ℂ := fun ω ↦ ∑ i ∈ s, Z i ω
    let v : ℝ := ∑ i ∈ s, ∫ ω, ‖Z i ω - ∫ ω', Z i ω' ∂μ‖ ^ 2 ∂μ
    let σ : ℝ := Real.sqrt v
    μ.real {ω | t * σ ≤ ‖S ω - ∫ ω', S ω' ∂μ‖} ≤
      4 * max (Real.exp (-t ^ 2 / 8)) (Real.exp (-t * σ / (2 * Real.sqrt 2))) := by
  intro S v σ
  let X : ι → Ω → ℝ := fun i ω ↦ (Z i ω - ∫ ω', Z i ω' ∂μ).re
  let Y : ι → Ω → ℝ := fun i ω ↦ (Z i ω - ∫ ω', Z i ω' ∂μ).im
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = v := Real.sq_sqrt hv_nonneg
  have hZ_int : ∀ i ∈ s, Integrable (Z i) μ := fun i hi ↦ by
    have hshift : Integrable (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) μ :=
      Integrable.of_bound ((hZ_meas i hi).sub measurable_const).aestronglyMeasurable 1
        (hZ_bound i hi)
    have hadd : (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) + (fun _ ↦ ∫ ω', Z i ω' ∂μ) = Z i := by
      ext ω; simp
    rw [← hadd]
    exact hshift.add (integrable_const _)
  have hS_sub : ∀ ω : Ω, S ω - ∫ ω', S ω' ∂μ =
      ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ) := fun ω ↦ by
    dsimp only [S]
    rw [integral_finset_sum_complex s hZ_int, ← Finset.sum_sub_distrib]
  have hsub_union : {ω | t * σ ≤ ‖S ω - ∫ ω', S ω' ∂μ‖} ⊆
      {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|} ∪
        {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, Y i ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hre : (S ω - ∫ ω', S ω' ∂μ).re = ∑ i ∈ s, X i ω := by
      rw [hS_sub, Complex.re_sum]
    have him : (S ω - ∫ ω', S ω' ∂μ).im = ∑ i ∈ s, Y i ω := by
      rw [hS_sub, Complex.im_sum]
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hr_nn : 0 ≤ t * σ / Real.sqrt 2 := by positivity
    have hx_sq : |∑ i ∈ s, X i ω| ^ 2 < (t * σ / Real.sqrt 2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_abs, abs_of_nonneg hr_nn]; exact hnot.1)
    have hy_sq : |∑ i ∈ s, Y i ω| ^ 2 < (t * σ / Real.sqrt 2) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_abs, abs_of_nonneg hr_nn]; exact hnot.2)
    have hnorm_sq : ‖S ω - ∫ ω', S ω' ∂μ‖ ^ 2 < (t * σ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have h1 : (t * σ / Real.sqrt 2) ^ 2 = t ^ 2 * σ ^ 2 / 2 := by
        rw [div_pow, hsqrt2_sq]; ring
      rw [sq_abs] at hx_sq hy_sq
      nlinarith
    have hnorm_lt : ‖S ω - ∫ ω', S ω' ∂μ‖ < t * σ := by
      nlinarith [norm_nonneg (S ω - ∫ ω', S ω' ∂μ), show 0 ≤ t * σ by positivity]
    linarith
  have hX_indep : ProbabilityTheory.iIndepFun X μ :=
    h_indep.comp (fun i (z : ℂ) ↦ (z - ∫ ω', Z i ω' ∂μ).re) fun _ ↦
      Complex.measurable_re.comp (measurable_id.sub measurable_const)
  have hY_indep : ProbabilityTheory.iIndepFun Y μ :=
    h_indep.comp (fun i (z : ℂ) ↦ (z - ∫ ω', Z i ω' ∂μ).im) fun _ ↦
      Complex.measurable_im.comp (measurable_id.sub measurable_const)
  have hX_meas : ∀ i ∈ s, Measurable (X i) := fun i hi ↦
    Complex.measurable_re.comp ((hZ_meas i hi).sub measurable_const)
  have hY_meas : ∀ i ∈ s, Measurable (Y i) := fun i hi ↦
    Complex.measurable_im.comp ((hZ_meas i hi).sub measurable_const)
  have hX_mean : ∀ i ∈ s, μ[X i] = 0 := fun i hi ↦ by
    have hshift : Integrable (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) μ :=
      (hZ_int i hi).sub (integrable_const _)
    have hre_int := Complex.reCLM.integral_comp_comm hshift
    simp only [Complex.reCLM_apply] at hre_int
    dsimp only [X]
    rw [hre_int, integral_sub (hZ_int i hi) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, Complex.zero_re]
  have hY_mean : ∀ i ∈ s, μ[Y i] = 0 := fun i hi ↦ by
    have hshift : Integrable (fun ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ) μ :=
      (hZ_int i hi).sub (integrable_const _)
    have him_int := Complex.imCLM.integral_comp_comm hshift
    simp only [Complex.imCLM_apply] at him_int
    dsimp only [Y]
    rw [him_int, integral_sub (hZ_int i hi) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, Complex.zero_im]
  have hX_bound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 := fun i hi ↦
    (hZ_bound i hi).mono fun ω hω ↦ le_trans (Complex.abs_re_le_norm _) hω
  have hY_bound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |Y i ω| ≤ 1 := fun i hi ↦
    (hZ_bound i hi).mono fun ω hω ↦ le_trans (Complex.abs_im_le_norm _) hω
  have hvar_sum :
      (∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + (∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ) = σ ^ 2 := by
    rw [← Finset.sum_add_distrib, hσ_sq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hXi_int : Integrable (fun ω ↦ X i ω ^ 2) μ :=
      Integrable.of_bound ((hX_meas i hi).pow_const 2).aestronglyMeasurable 1
        ((hX_bound i hi).mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |X i ω| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
          rwa [sq_abs, one_pow] at h1)
    have hYi_int : Integrable (fun ω ↦ Y i ω ^ 2) μ :=
      Integrable.of_bound ((hY_meas i hi).pow_const 2).aestronglyMeasurable 1
        ((hY_bound i hi).mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |Y i ω| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2
          rwa [sq_abs, one_pow] at h1)
    rw [← integral_add hXi_int hYi_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [X, Y]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hvarX_le : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ σ ^ 2 := by
    have hY_nn : 0 ≤ ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hvarY_le : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ σ ^ 2 := by
    have hX_nn : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hX_tail := real_component_chernoff_bound hX_indep hX_meas hX_mean hX_bound ht hσ_nonneg
    hvarX_le
  have hY_tail := real_component_chernoff_bound hY_indep hY_meas hY_mean hY_bound ht hσ_nonneg
    hvarY_le
  calc μ.real {ω | t * σ ≤ ‖S ω - ∫ ω', S ω' ∂μ‖}
      ≤ μ.real ({ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|} ∪
          {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, Y i ω|}) := measureReal_mono hsub_union
    _ ≤ μ.real {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, X i ω|} +
          μ.real {ω | t * σ / Real.sqrt 2 ≤ |∑ i ∈ s, Y i ω|} := measureReal_union_le _ _
    _ ≤ 4 * max (Real.exp (-t ^ 2 / 8)) (Real.exp (-t * σ / (2 * Real.sqrt 2))) := by linarith

end ComplexChernoff

/-! ### 4. Fourier Bias Concentration for Random Subsets (`Lemma 7`) -/

section SmallFourierBias

private lemma sum_cexp_fourier_eq_zero {M : ℕ} [NeZero M] {m : ZMod M} (hm : m ≠ 0) :
    ∑ m' : ZMod M,
      Complex.exp (-2 * Real.pi * Complex.I * ((m.val * m'.val : ℕ) : ℂ) / (M : ℂ)) = 0 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero (fun h ↦ hm ((ZMod.val_eq_zero m).mp h))
  have hm_lt : m.val < M := ZMod.val_lt m
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (m.val : ℂ) / (M : ℂ))
  have hζ_pow : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (M : ℂ) * (-2 * (↑Real.pi : ℂ) * Complex.I * (m.val : ℂ) / (M : ℂ)) =
        2 * (↑Real.pi : ℂ) * Complex.I * ((-(m.val : ℤ) : ℤ) : ℂ) := by
      field_simp [hMne]; push_cast; ring
    rw [hexp, complex_exp_two_pi_mul_I_int_cb]
  have hζ_ne1 : ζ ≠ 1 := by
    rw [ne_eq, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hnum : (((-2 : ℝ) : ℂ) * (↑Real.pi : ℂ) * Complex.I * (m.val : ℂ) / (M : ℂ)).im =
        -2 * Real.pi * (m.val : ℝ) / (M : ℝ) := by
      simp only [div_eq_mul_inv, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.natCast_im, Complex.natCast_re,
        Complex.inv_im, Complex.inv_re, Complex.normSq_natCast]
      field_simp [hM_pos.ne']
      ring
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have hneg2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, hneg2] at hn
    have him' := congrArg Complex.im hn
    rw [hnum] at him'
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
      Complex.intCast_im, Complex.intCast_re, mul_zero, zero_mul, add_zero, mul_one] at him'
    have heq_real : -(m.val : ℝ) = (n : ℝ) * (M : ℝ) := by
      have h2 : -2 * Real.pi * (m.val : ℝ) = (n : ℝ) * (2 * Real.pi) * (M : ℝ) :=
        (div_eq_iff hM_pos.ne').mp him'
      nlinarith
    have heq_int : -(m.val : ℤ) = n * (M : ℤ) := by exact_mod_cast heq_real
    have hdvd : (M : ℤ) ∣ (m.val : ℤ) := ⟨-n, by linarith⟩
    have hle := Nat.le_of_dvd hm_pos (Int.ofNat_dvd.mp hdvd)
    omega
  have hterm : ∀ m' : ZMod M,
      Complex.exp (-2 * Real.pi * Complex.I * ((m.val * m'.val : ℕ) : ℂ) / (M : ℂ)) =
        ζ ^ m'.val := fun m' ↦ by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hfin : ∑ m' : ZMod M, ζ ^ m'.val = ∑ k ∈ Finset.range M, ζ ^ k :=
    Finset.sum_bij (fun (m' : ZMod M) _ ↦ m'.val)
      (fun m' _ ↦ Finset.mem_range.mpr (ZMod.val_lt m'))
      (fun _ _ _ _ h ↦ ZMod.val_injective M h)
      (fun k hk ↦ ⟨(k : ZMod M), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ ↦ rfl)
  simp_rw [hterm]
  rw [hfin, geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]

private lemma single_frequency_fourier_prob_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) {c : ℝ} (hc : 4 ≤ c)
    (B : Ω → Finset (ZMod M))
    (hB_meas : ∀ m : ZMod M, Measurable fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0)
    (hB_indep : ProbabilityTheory.iIndepFun
      (fun (m : ZMod M) (ω : Ω) ↦ if m ∈ B ω then (1 : ℝ) else 0) μ)
    (hB_mean : ∀ m : ZMod M,
      μ[fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0] = c * Real.log (M : ℝ) / (M : ℝ))
    (hp_le : c * Real.log (M : ℝ) / (M : ℝ) ≤ 1)
    {m : ZMod M} (hm : m ≠ 0) :
    μ.real {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) ≤
      ‖dftStar (indicatorVec (B ω)) m‖} ≤
      4 * max ((M : ℝ) ^ (-(9 / 8 : ℝ))) ((M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2))) := by
  let p : ℝ := c * Real.log (M : ℝ) / (M : ℝ)
  let ind : ZMod M → Ω → ℝ := fun m' ω ↦ if m' ∈ B ω then 1 else 0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hc_pos : 0 < c := by linarith
  have hp_pos : 0 < p := div_pos (mul_pos hc_pos hlog_pos) hM_pos
  have hMp_eq : (M : ℝ) * p = c * Real.log (M : ℝ) := by
    dsimp only [p]
    field_simp [hM_pos.ne']
  rcases lt_or_eq_of_le hp_le with hp_lt1 | hp_eq1
  · let phase : ZMod M → ℂ := fun m' ↦
      Complex.exp (-2 * Real.pi * Complex.I * ((m.val * m'.val : ℕ) : ℂ) / (M : ℂ))
    have hphase_norm : ∀ m' : ZMod M, ‖phase m'‖ = 1 := fun m' ↦ by
      dsimp only [phase]
      have harg : -2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * m'.val : ℕ) : ℂ) / (M : ℂ) =
          ((-2 * Real.pi * ((m.val * m'.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    let Z : ZMod M → Ω → ℂ := fun m' ω ↦ (1 / 2 : ℂ) * (ind m' ω : ℂ) * phase m'
    have hZ_indep : ProbabilityTheory.iIndepFun Z μ :=
      hB_indep.comp (fun m' (x : ℝ) ↦ (1 / 2 : ℂ) * (x : ℂ) * phase m') fun _ ↦
        (measurable_const.mul Complex.measurable_ofReal).mul measurable_const
    have hZ_meas : ∀ m' ∈ (Finset.univ : Finset (ZMod M)), Measurable (Z m') := fun m' _ ↦
      (measurable_const.mul (Complex.measurable_ofReal.comp (hB_meas m'))).mul measurable_const
    have hind_int : ∀ m' : ZMod M, Integrable (ind m') μ := fun m' ↦
      Integrable.of_mem_Icc 0 1 (hB_meas m').aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ indicator_mem_Icc (B ω) m')
    have hZ_mean : ∀ m' : ZMod M, ∫ ω', Z m' ω' ∂μ = (1 / 2 : ℂ) * (p : ℂ) * phase m' :=
      fun m' ↦ by
        dsimp only [Z]
        rw [integral_mul_const, integral_const_mul]
        change (1 / 2 * ∫ a : Ω, Complex.ofRealCLM (ind m' a) ∂μ) * phase m' = _
        rw [Complex.ofRealCLM.integral_comp_comm (hind_int m'), Complex.ofRealCLM_apply, hB_mean m']
    have hZ_int' : ∀ m' ∈ (Finset.univ : Finset (ZMod M)), Integrable (Z m') μ := fun m' _ ↦ by
      have h1 : Integrable (fun ω ↦ (ind m' ω : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp (hind_int m')
      exact (h1.const_mul (1 / 2 : ℂ)).mul_const (phase m')
    have hS_mean : ∫ ω', (∑ m' : ZMod M, Z m' ω') ∂μ = 0 := by
      rw [integral_finset_sum_complex Finset.univ hZ_int']
      simp_rw [hZ_mean]
      rw [← Finset.mul_sum, sum_cexp_fourier_eq_zero hm, mul_zero]
    have hZ_bound : ∀ m' ∈ (Finset.univ : Finset (ZMod M)),
        ∀ᵐ ω ∂μ, ‖Z m' ω - ∫ ω', Z m' ω' ∂μ‖ ≤ 1 := fun m' _ ↦
      Filter.Eventually.of_forall fun ω ↦ by
        rw [hZ_mean]
        have hdiff : Z m' ω - (1 / 2 : ℂ) * (p : ℂ) * phase m' =
            (1 / 2 : ℂ) * ((ind m' ω - p : ℝ) : ℂ) * phase m' := by
          dsimp only [Z]
          push_cast
          ring
        rw [hdiff, norm_mul, norm_mul, hphase_norm m', mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf]
        have hind01 := indicator_mem_Icc (B ω) m'
        have habs : |ind m' ω - p| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hind01.1], by linarith [hind01.2]⟩
        linarith
    have hvar_m' : ∀ m' : ZMod M,
        ∫ ω, ‖Z m' ω - ∫ ω', Z m' ω' ∂μ‖ ^ 2 ∂μ = (1 / 4 : ℝ) * p * (1 - p) := fun m' ↦ by
      have hpt : ∀ ω : Ω, ‖Z m' ω - ∫ ω', Z m' ω' ∂μ‖ ^ 2 =
          (1 / 4 : ℝ) * ((1 - 2 * p) * ind m' ω + p ^ 2) := fun ω ↦ by
        rw [hZ_mean]
        have hdiff : Z m' ω - (1 / 2 : ℂ) * (p : ℂ) * phase m' =
            (1 / 2 : ℂ) * ((ind m' ω - p : ℝ) : ℂ) * phase m' := by
          dsimp only [Z]
          push_cast
          ring
        rw [hdiff, norm_mul, norm_mul, hphase_norm m', mul_one, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
        rw [hhalf]
        have hidem : ind m' ω ^ 2 = ind m' ω := by
          dsimp only [ind]
          split_ifs <;> norm_num
        nlinarith [hidem]
      simp_rw [hpt]
      rw [integral_const_mul,
        integral_add ((hind_int m').const_mul _) (integrable_const _),
        integral_const_mul, hB_mean m', integral_const, probReal_univ, one_smul]
      ring
    let v : ℝ := ∑ m' : ZMod M, ∫ ω, ‖Z m' ω - ∫ ω', Z m' ω' ∂μ‖ ^ 2 ∂μ
    have hv_eq : v = (1 / 4 : ℝ) * c * Real.log (M : ℝ) * (1 - p) := by
      dsimp only [v]
      simp_rw [hvar_m', Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      calc (M : ℝ) * ((1 / 4 : ℝ) * p * (1 - p))
          = (1 / 4 : ℝ) * ((M : ℝ) * p) * (1 - p) := by ring
        _ = (1 / 4 : ℝ) * c * Real.log (M : ℝ) * (1 - p) := by rw [hMp_eq]; ring
    have hv_pos : 0 < v := by
      rw [hv_eq]
      have h1p : 0 < 1 - p := sub_pos.mpr hp_lt1
      positivity
    let σ : ℝ := Real.sqrt v
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
    have hσ_sq : σ ^ 2 = v := Real.sq_sqrt (le_of_lt hv_pos)
    let t : ℝ := (3 / 2 : ℝ) * Real.sqrt c * Real.log (M : ℝ) / σ
    have ht_pos : 0 < t := by positivity
    have hS_norm : ∀ ω : Ω,
        ‖(∑ m' : ZMod M, Z m' ω) - ∫ ω', (∑ m' : ZMod M, Z m' ω') ∂μ‖ =
          ((M : ℝ) / 2) * ‖dftStar (indicatorVec (B ω)) m‖ := fun ω ↦ by
      rw [hS_mean, sub_zero]
      have hsum_eq : (∑ m' : ZMod M, Z m' ω) =
          (((M : ℝ) / 2 : ℝ) : ℂ) * dftStar (indicatorVec (B ω)) m := by
        simp only [Z, dftStar_def, phase, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        have hindC : (ind m' ω : ℂ) = indicatorVec (B ω) m' := by
          dsimp only [ind]
          rw [indicatorVec_def]
          split_ifs <;> simp
        rw [hindC]
        push_cast
        field_simp [hMne]
      rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsub : {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) ≤
        ‖dftStar (indicatorVec (B ω)) m‖} ⊆
        {ω | t * σ ≤ ‖(∑ m' : ZMod M, Z m' ω) - ∫ ω', (∑ m' : ZMod M, Z m' ω') ∂μ‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hS_norm ω]
      have htσ : t * σ = (3 / 2 : ℝ) * Real.sqrt c * Real.log (M : ℝ) :=
        div_mul_cancel₀ _ hσ_pos.ne'
      rw [htσ]
      have hmul : ((M : ℝ) / 2) * (3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ))) =
          (3 / 2 : ℝ) * Real.sqrt c * Real.log (M : ℝ) := by
        field_simp [hM_pos.ne']
      nlinarith
    have hexp1 : Real.exp (-t ^ 2 / 8) ≤ (M : ℝ) ^ (-(9 / 8 : ℝ)) := by
      rw [Real.rpow_def_of_pos hM_pos]
      refine Real.exp_le_exp.mpr ?_
      have ht2 : t ^ 2 / 8 = (9 / 8 : ℝ) * Real.log (M : ℝ) / (1 - p) := by
        dsimp only [t]
        rw [div_pow, mul_pow, mul_pow, hσ_sq, hv_eq, Real.sq_sqrt (le_of_lt hc_pos)]
        have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp_lt1).ne'
        field_simp [hc_pos.ne', hlog_pos.ne', h1p]
        ring
      have h1p_le1 : 1 - p ≤ 1 := by linarith
      have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
      have hdiv_ge : (9 / 8 : ℝ) * Real.log (M : ℝ) ≤
          (9 / 8 : ℝ) * Real.log (M : ℝ) / (1 - p) := by
        rw [le_div_iff₀ h1p_pos]
        nlinarith [show 0 ≤ (9 / 8 : ℝ) * Real.log (M : ℝ) by positivity]
      rw [neg_div]
      linarith
    have hexp2 : Real.exp (-t * σ / (2 * Real.sqrt 2)) ≤
        (M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2)) := by
      rw [Real.rpow_def_of_pos hM_pos]
      refine Real.exp_le_exp.mpr ?_
      have htσ : t * σ = (3 / 2 : ℝ) * Real.sqrt c * Real.log (M : ℝ) :=
        div_mul_cancel₀ _ hσ_pos.ne'
      have heq : -t * σ / (2 * Real.sqrt 2) =
          Real.log (M : ℝ) * (-3 * Real.sqrt c / (4 * Real.sqrt 2)) := by
        have hneg : -t * σ = -(t * σ) := by ring
        rw [hneg, htσ]
        ring
      linarith
    have hcher := complex_bernstein_chernoff_bound hZ_indep hZ_meas hZ_bound ht_pos
    calc μ.real {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) ≤
          ‖dftStar (indicatorVec (B ω)) m‖}
        ≤ μ.real {ω | t * σ ≤
            ‖(∑ m' : ZMod M, Z m' ω) - ∫ ω', (∑ m' : ZMod M, Z m' ω') ∂μ‖} :=
            measureReal_mono hsub
      _ ≤ 4 * max (Real.exp (-t ^ 2 / 8)) (Real.exp (-t * σ / (2 * Real.sqrt 2))) := hcher
      _ ≤ 4 * max ((M : ℝ) ^ (-(9 / 8 : ℝ)))
            ((M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2))) :=
            mul_le_mul_of_nonneg_left (max_le_max hexp1 hexp2) (by norm_num)
  · have hae_all : ∀ᵐ ω ∂μ, ∀ m' : ZMod M, m' ∈ B ω := by
      rw [Filter.eventually_all]
      intro m'
      have hprob1 : μ.real {ω | m' ∈ B ω} = 1 :=
        (measureReal_mem_eq_integral B hB_meas m').trans ((hB_mean m').trans hp_eq1)
      have hmeas_set : MeasurableSet {ω | m' ∈ B ω} := by
        have heq : {ω | m' ∈ B ω} = ind m' ⁻¹' {1} := by
          ext ω; simp [ind]
        rw [heq]
        exact (hB_meas m') (measurableSet_singleton 1)
      have hcompl0 : μ.real {ω | m' ∉ B ω} = 0 := by
        have hcompl_eq : {ω | m' ∉ B ω} = {ω | m' ∈ B ω}ᶜ := rfl
        have hsum1 := measureReal_add_measureReal_compl (μ := μ) hmeas_set
        rw [probReal_univ, hprob1] at hsum1
        rw [hcompl_eq]
        linarith
      rw [measureReal_eq_zero_iff] at hcompl0
      exact ae_iff.mpr hcompl0
    have hzero_ae : ∀ᵐ ω ∂μ, ‖dftStar (indicatorVec (B ω)) m‖ = 0 := by
      refine hae_all.mono fun ω hω ↦ ?_
      have hdft0 : dftStar (indicatorVec (B ω)) m = 0 := by
        simp only [dftStar_def, mul_eq_zero, one_div, inv_eq_zero]
        right
        have hsum1 : ∑ m' : ZMod M, indicatorVec (B ω) m' *
            Complex.exp (-2 * Real.pi * Complex.I * ((m.val * m'.val : ℕ) : ℂ) / (M : ℂ)) =
            ∑ m' : ZMod M,
              Complex.exp (-2 * Real.pi * Complex.I * ((m.val * m'.val : ℕ) : ℂ) / (M : ℂ)) :=
          Finset.sum_congr rfl fun m' _ ↦ by simp [indicatorVec_of_mem (hω m')]
        rw [hsum1, sum_cexp_fourier_eq_zero hm]
      rw [hdft0, norm_zero]
    have hnull : μ.real {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) ≤
        ‖dftStar (indicatorVec (B ω)) m‖} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero_ae)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hpos : 0 < 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) := by positivity
      linarith
    rw [hnull]
    positivity

/-- **Lemma 7**: for $c \ge 4$ and independent Bernoulli
indicators $\mathbf{1}_{m \in B}$ with mean $p = \frac{c \log M}{M} \le 1$, the Fourier bias
exceeds $3 \sqrt{c} \frac{\log M}{M}$ with probability at most
$4 \max\{M^{-1/8}, M^{1 - 3\sqrt{c}/(4\sqrt{2})}\}$. -/
theorem fourierBias_le_three_mul_sqrt_prob_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) {c : ℝ} (hc : 4 ≤ c)
    (B : Ω → Finset (ZMod M))
    (hB_meas : ∀ m : ZMod M, Measurable fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0)
    (hB_indep : ProbabilityTheory.iIndepFun
      (fun (m : ZMod M) (ω : Ω) ↦ if m ∈ B ω then (1 : ℝ) else 0) μ)
    (hB_mean : ∀ m : ZMod M,
      μ[fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0] = c * Real.log (M : ℝ) / (M : ℝ))
    (hp_le : c * Real.log (M : ℝ) / (M : ℝ) ≤ 1) :
    μ.real {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) < fourierBias (B ω)} ≤
      4 * max ((M : ℝ) ^ (-(1 / 8 : ℝ))) ((M : ℝ) ^ (1 - 3 * Real.sqrt c / (4 * Real.sqrt 2))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_gt1 : 1 < M := by omega
  let S₀ : Finset (ZMod M) := Finset.univ.erase 0
  have hsub :
      {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) < fourierBias (B ω)} ⊆
        ⋃ m ∈ S₀, {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) ≤
          ‖dftStar (indicatorVec (B ω)) m‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, fourierBias_def_of_one_lt hM_gt1, Finset.lt_sup'_iff,
      Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, hlt⟩ := hω
    exact ⟨m, hm, le_of_lt hlt⟩
  have hS₀_card : (S₀.card : ℝ) ≤ (M : ℝ) := by
    have hc : S₀.card ≤ M := by
      dsimp only [S₀]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
    exact_mod_cast hc
  have hm_mul1 : (M : ℝ) * (M : ℝ) ^ (-(9 / 8 : ℝ)) = (M : ℝ) ^ (-(1 / 8 : ℝ)) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hM_pos]
    congr 1
    norm_num
  have hm_mul2 : (M : ℝ) * (M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2)) =
      (M : ℝ) ^ (1 - 3 * Real.sqrt c / (4 * Real.sqrt 2)) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add hM_pos]
    congr 1
    ring
  calc μ.real {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) < fourierBias (B ω)}
      ≤ μ.real (⋃ m ∈ S₀, {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) ≤
          ‖dftStar (indicatorVec (B ω)) m‖}) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ m ∈ S₀, μ.real {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) ≤
          ‖dftStar (indicatorVec (B ω)) m‖} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ S₀, 4 * max ((M : ℝ) ^ (-(9 / 8 : ℝ)))
          ((M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2))) :=
          Finset.sum_le_sum fun m hm ↦
            single_frequency_fourier_prob_bound hM hc B hB_meas hB_indep hB_mean hp_le
              (Finset.mem_erase.mp hm).1
    _ = (S₀.card : ℝ) * (4 * max ((M : ℝ) ^ (-(9 / 8 : ℝ)))
          ((M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (4 * max ((M : ℝ) ^ (-(9 / 8 : ℝ)))
          ((M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2)))) := by
          refine mul_le_mul_of_nonneg_right hS₀_card (by positivity)
    _ = 4 * max ((M : ℝ) * (M : ℝ) ^ (-(9 / 8 : ℝ)))
          ((M : ℝ) * (M : ℝ) ^ (-3 * Real.sqrt c / (4 * Real.sqrt 2))) := by
          rw [mul_left_comm, mul_max_of_nonneg _ _ (le_of_lt hM_pos)]
    _ = 4 * max ((M : ℝ) ^ (-(1 / 8 : ℝ)))
          ((M : ℝ) ^ (1 - 3 * Real.sqrt c / (4 * Real.sqrt 2))) := by
          rw [hm_mul1, hm_mul2]

end SmallFourierBias

end Papers.arxiv_1303_4458
