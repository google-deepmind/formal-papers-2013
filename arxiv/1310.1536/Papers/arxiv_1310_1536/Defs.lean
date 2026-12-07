module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Ma, Lei Lin, Chulong Liang, Xiujie
   Huang, Baoming Bai, "An information spectrum approach to the capacity region of GIFC",
   arXiv:1310.1536 (v1), https://arxiv.org/abs/1310.1536. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ErgodicChannelRate
public import PaperLib.InformationTheory.ChannelCapacity.InformationSpectrumExt
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General Two-User Interference Channels and Information-Spectrum Definitions

Formalizes Section II of Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, and Baoming Bai,
*"An Information-Spectrum Approach to the Capacity Region of the Interference Channel"*
(`arXiv:1310.1536v1`):

- General two-user interference channel $\mathbf{W} = \{W^n\}_{n=1}^{\infty}$ and marginal
  channels $W_1^n, W_2^n$ (Section II.A, eqs. (1)–(2)).
- $(n, M_n^{(1)}, M_n^{(2)}, \varepsilon_n^{(1)}, \varepsilon_n^{(2)})$ codes with disjoint
  decoding partitions and average error probabilities (Definition 1).
- Optimality of maximum-likelihood decoding partitions (Section II.A, unnumbered Remark).
- Achievable rate pairs and capacity region $\mathcal{C}(\mathbf{W})$ (Definitions 2–3).
- Limit inferior in probability $p\text{-}\liminf_{n \to \infty} Z^n$ (`pLiminf`) taking values in
  $\overline{\mathbb{R}}$ (`EReal`), with $\pm \infty$ boundary cases (Section II.B, Definition 4).
- Independent input process pairs $S_I$, effective single-user channels
  $P_{Y_1^n \mid X_1^n}, P_{Y_2^n \mid X_2^n}$, spectral inf-mutual information rates
  $\underline{I}(\mathbf{X}_1; \mathbf{Y}_1), \underline{I}(\mathbf{X}_2; \mathbf{Y}_2)$ (and their
  identification with `pLiminf`), and achievable rate rectangles
  $\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$
  (Section II.B, Definitions 5–6, eqs. (3)–(7); Theorem 1, eqs. (9)–(10)).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_1310_1536

section GeneralIC

/-- A general two-user interference channel $\mathbf{W} = \{W^n\}_{n=1}^{\infty}$ specified by
block transition kernels on length-$n$ input and output sequences
(Section II.A, `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:218-223`). -/
abbrev GeneralInterferenceChannel (X₁ X₂ Y₁ Y₂ : Type*) :=
  ∀ n : ℕ, DiscreteChannel (Fin n → X₁ × X₂) (Fin n → Y₁ × Y₂)

private def tupleProdEquiv (n : ℕ) (A B : Type*) :
    (Fin n → A × B) ≃ (Fin n → A) × (Fin n → B) where
  toFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Marginal transition distribution $W_1^n({\bf y}_1 \mid {\bf x}_1, {\bf x}_2)$ of Receiver 1
(Section II.A, eq. (1),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:224-228`). -/
def marginalChannel₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) : PMF (Fin n → Y₁) :=
  (W n fun i ↦ (x₁ i, x₂ i)).map (fun z i ↦ (z i).1)

/-- Definitional unfolding of `marginalChannel₁`. -/
lemma marginalChannel₁_def {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    marginalChannel₁ W n x₁ x₂ =
      (W n fun i ↦ (x₁ i, x₂ i)).map (fun z i ↦ (z i).1) := by rfl

/-- Pointwise evaluation of $W_1^n({\bf y}_1 \mid {\bf x}_1, {\bf x}_2)$ as a sum over
${\bf y}_2 \in \mathcal{Y}_2^n$ (eq. (1)). -/
@[simp] theorem marginalChannel₁_apply {X₁ X₂ Y₁ Y₂ : Type*} [Finite Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y₁ : Fin n → Y₁) :
    marginalChannel₁ W n x₁ x₂ y₁ =
      ∑ y₂ : Fin n → Y₂, W n (fun i ↦ (x₁ i, x₂ i)) (fun i ↦ (y₁ i, y₂ i)) := by
  classical
  let _ := Fintype.ofFinite Y₁
  rw [marginalChannel₁_def, PMF.map_apply, tsum_fintype,
    ← (tupleProdEquiv n Y₁ Y₂).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [Finset.sum_eq_single y₁]
  · simp [tupleProdEquiv]
  · intro y₁' _ hy₁'
    simp [tupleProdEquiv, hy₁'.symm]
  · intro hy₁; exact False.elim (hy₁ (Finset.mem_univ y₁))

/-- Marginal transition distribution $W_2^n({\bf y}_2 \mid {\bf x}_1, {\bf x}_2)$ of Receiver 2
(Section II.A, eq. (2),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:224-228`). -/
def marginalChannel₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) : PMF (Fin n → Y₂) :=
  (W n fun i ↦ (x₁ i, x₂ i)).map (fun z i ↦ (z i).2)

/-- Definitional unfolding of `marginalChannel₂`. -/
lemma marginalChannel₂_def {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    marginalChannel₂ W n x₁ x₂ =
      (W n fun i ↦ (x₁ i, x₂ i)).map (fun z i ↦ (z i).2) := by rfl

/-- Pointwise evaluation of $W_2^n({\bf y}_2 \mid {\bf x}_1, {\bf x}_2)$ as a sum over
${\bf y}_1 \in \mathcal{Y}_1^n$ (eq. (2)). -/
@[simp] theorem marginalChannel₂_apply {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁] [Finite Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y₂ : Fin n → Y₂) :
    marginalChannel₂ W n x₁ x₂ y₂ =
      ∑ y₁ : Fin n → Y₁, W n (fun i ↦ (x₁ i, x₂ i)) (fun i ↦ (y₁ i, y₂ i)) := by
  classical
  let _ := Fintype.ofFinite Y₂
  rw [marginalChannel₂_def, PMF.map_apply, tsum_fintype,
    ← (tupleProdEquiv n Y₁ Y₂).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Finset.sum_eq_single y₂]
  · simp [tupleProdEquiv]
  · intro y₂' _ hy₂'
    simp [tupleProdEquiv, hy₂'.symm]
  · intro hy₂; exact False.elim (hy₂ (Finset.mem_univ y₂))

/-- An $(n, M_n^{(1)}, M_n^{(2)}, \varepsilon_n^{(1)}, \varepsilon_n^{(2)})$ code for a
two-user interference channel (Section II.A, Definition 1,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:229-269`), consisting of
codebooks `enc₁, enc₂` and disjoint partitions `decSet₁, decSet₂` of $\mathcal{Y}_1^n$ and
$\mathcal{Y}_2^n$. -/
structure InterferenceChannelCode (X₁ X₂ Y₁ Y₂ : Type*) (n M₁ M₂ : ℕ) where
  /-- Codeword map of Encoder 1. -/
  enc₁ : Fin M₁ → (Fin n → X₁)
  /-- Codeword map of Encoder 2. -/
  enc₂ : Fin M₂ → (Fin n → X₂)
  /-- Decoding regions $\{\mathcal{B}_{1i}\}_{i=1}^{M_n^{(1)}}$ of Decoder 1. -/
  decSet₁ : Fin M₁ → Set (Fin n → Y₁)
  /-- Decoding regions $\{\mathcal{B}_{2j}\}_{j=1}^{M_n^{(2)}}$ of Decoder 2. -/
  decSet₂ : Fin M₂ → Set (Fin n → Y₂)
  /-- Pairwise disjointness of Decoder 1's decoding sets. -/
  pairwiseDisjoint_decSet₁ : (Set.univ : Set (Fin M₁)).PairwiseDisjoint decSet₁
  /-- Exhaustiveness of Decoder 1's decoding sets over $\mathcal{Y}_1^n$. -/
  iUnion_decSet₁ : (⋃ i : Fin M₁, decSet₁ i) = Set.univ
  /-- Pairwise disjointness of Decoder 2's decoding sets. -/
  pairwiseDisjoint_decSet₂ : (Set.univ : Set (Fin M₂)).PairwiseDisjoint decSet₂
  /-- Exhaustiveness of Decoder 2's decoding sets over $\mathcal{Y}_2^n$. -/
  iUnion_decSet₂ : (⋃ j : Fin M₂, decSet₂ j) = Set.univ

/-- Average decoding error probability $\varepsilon_n^{(1)}$ for User 1 under uniform independent
messages (Section II.A, Definition 1(d),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:259-267`). -/
def err₁ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) : ℝ :=
  (1 / ((M₁ : ℝ) * (M₂ : ℝ))) *
    ∑ i : Fin M₁, ∑ j : Fin M₂,
      ∑ y₁ : Fin n → Y₁, (C.decSet₁ i)ᶜ.indicator
        (fun y₁ ↦ (marginalChannel₁ W n (C.enc₁ i) (C.enc₂ j) y₁).toReal) y₁

/-- Definitional unfolding of `err₁`. -/
lemma err₁_def {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    err₁ W C = (1 / ((M₁ : ℝ) * (M₂ : ℝ))) *
      ∑ i : Fin M₁, ∑ j : Fin M₂,
        ∑ y₁ : Fin n → Y₁, (C.decSet₁ i)ᶜ.indicator
          (fun y₁ ↦ (marginalChannel₁ W n (C.enc₁ i) (C.enc₂ j) y₁).toReal) y₁ := by rfl

/-- Average decoding error probability $\varepsilon_n^{(2)}$ for User 2 under uniform independent
messages (Section II.A, Definition 1(d),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:259-267`). -/
def err₂ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) : ℝ :=
  (1 / ((M₁ : ℝ) * (M₂ : ℝ))) *
    ∑ i : Fin M₁, ∑ j : Fin M₂,
      ∑ y₂ : Fin n → Y₂, (C.decSet₂ j)ᶜ.indicator
        (fun y₂ ↦ (marginalChannel₂ W n (C.enc₁ i) (C.enc₂ j) y₂).toReal) y₂

/-- Definitional unfolding of `err₂`. -/
lemma err₂_def {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    err₂ W C = (1 / ((M₁ : ℝ) * (M₂ : ℝ))) *
      ∑ i : Fin M₁, ∑ j : Fin M₂,
        ∑ y₂ : Fin n → Y₂, (C.decSet₂ j)ᶜ.indicator
          (fun y₂ ↦ (marginalChannel₂ W n (C.enc₁ i) (C.enc₂ j) y₂).toReal) y₂ := by rfl

/-- Nonnegativity of `err₁`. -/
theorem err₁_nonneg {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    0 ≤ err₁ W C := by
  unfold err₁
  refine mul_nonneg (one_div_nonneg.mpr (by positivity)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

/-- Nonnegativity of `err₂`. -/
theorem err₂_nonneg {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    0 ≤ err₂ W C := by
  unfold err₂
  refine mul_nonneg (one_div_nonneg.mpr (by positivity)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

/-- Upper bound `err₁ W C ≤ 1`. -/
theorem err₁_le_one {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    err₁ W C ≤ 1 := by
  rcases Nat.eq_zero_or_pos M₁ with rfl | hM₁
  · simp [err₁]
  rcases Nat.eq_zero_or_pos M₂ with rfl | hM₂
  · simp [err₁]
  unfold err₁
  have hsum : (∑ i : Fin M₁, ∑ j : Fin M₂,
      ∑ y₁ : Fin n → Y₁, (C.decSet₁ i)ᶜ.indicator
        (fun y₁ ↦ (marginalChannel₁ W n (C.enc₁ i) (C.enc₂ j) y₁).toReal) y₁) ≤
      (M₁ : ℝ) * (M₂ : ℝ) := by
    calc
      _ ≤ ∑ i : Fin M₁, ∑ j : Fin M₂,
            ∑ y₁ : Fin n → Y₁, (marginalChannel₁ W n (C.enc₁ i) (C.enc₂ j) y₁).toReal :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun y₁ _ ↦
              Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) y₁
      _ = ∑ _i : Fin M₁, ∑ _j : Fin M₂, (1 : ℝ) := by
          simp_rw [(marginalChannel₁ W n _ _).sum_toReal_eq_one]
      _ = (M₁ : ℝ) * (M₂ : ℝ) := by simp
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  simpa using hsum

/-- Upper bound `err₂ W C ≤ 1`. -/
theorem err₂_le_one {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    err₂ W C ≤ 1 := by
  rcases Nat.eq_zero_or_pos M₁ with rfl | hM₁
  · simp [err₂]
  rcases Nat.eq_zero_or_pos M₂ with rfl | hM₂
  · simp [err₂]
  unfold err₂
  have hsum : (∑ i : Fin M₁, ∑ j : Fin M₂,
      ∑ y₂ : Fin n → Y₂, (C.decSet₂ j)ᶜ.indicator
        (fun y₂ ↦ (marginalChannel₂ W n (C.enc₁ i) (C.enc₂ j) y₂).toReal) y₂) ≤
      (M₁ : ℝ) * (M₂ : ℝ) := by
    calc
      _ ≤ ∑ i : Fin M₁, ∑ j : Fin M₂,
            ∑ y₂ : Fin n → Y₂, (marginalChannel₂ W n (C.enc₁ i) (C.enc₂ j) y₂).toReal :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun y₂ _ ↦
              Set.indicator_le_self' (fun _ _ ↦ ENNReal.toReal_nonneg) y₂
      _ = ∑ _i : Fin M₁, ∑ _j : Fin M₂, (1 : ℝ) := by
          simp_rw [(marginalChannel₂ W n _ _).sum_toReal_eq_one]
      _ = (M₁ : ℝ) * (M₂ : ℝ) := by simp
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  simpa using hsum

/-- Average marginal likelihood $\Pr\{{\bf y}_1 \mid {\bf x}_1(i)\}$ averaged over uniform
messages $j \in \mathcal{M}_n^{(2)}$ (Section II.A, unnumbered Remark). -/
def avgMarginalLikelihood₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc₁ : Fin M₁ → (Fin n → X₁)) (enc₂ : Fin M₂ → (Fin n → X₂))
    (i : Fin M₁) (y₁ : Fin n → Y₁) : ℝ :=
  (1 / (M₂ : ℝ)) * ∑ j : Fin M₂, (marginalChannel₁ W n (enc₁ i) (enc₂ j) y₁).toReal

/-- Average marginal likelihood $\Pr\{{\bf y}_2 \mid {\bf x}_2(j)\}$ averaged over uniform
messages $i \in \mathcal{M}_n^{(1)}$ (Section II.A, unnumbered Remark). -/
def avgMarginalLikelihood₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (enc₁ : Fin M₁ → (Fin n → X₁)) (enc₂ : Fin M₂ → (Fin n → X₂))
    (j : Fin M₂) (y₂ : Fin n → Y₂) : ℝ :=
  (1 / (M₁ : ℝ)) * ∑ i : Fin M₁, (marginalChannel₂ W n (enc₁ i) (enc₂ j) y₂).toReal

private lemma err_partition_complement_identity {Y : Type*} [Fintype Y] {M A : ℕ}
    (hM : 0 < M) (hA : 0 < A) (K : Fin M → Fin A → PMF Y) (B : Fin M → Set Y) :
    (1 / ((M : ℝ) * (A : ℝ))) *
      (∑ m : Fin M, ∑ a : Fin A,
        ∑ y : Y, (B m)ᶜ.indicator (fun y ↦ (K m a y).toReal) y) =
    1 - (1 / (M : ℝ)) * ∑ y : Y, ∑ m : Fin M,
      (B m).indicator (fun _ ↦ (1 / (A : ℝ)) * ∑ a : Fin A, (K m a y).toReal) y := by
  have hsplit : ∀ m : Fin M,
      (∑ a : Fin A, ∑ y : Y, (B m)ᶜ.indicator (fun y ↦ (K m a y).toReal) y) =
      (A : ℝ) - ∑ y : Y, (B m).indicator (fun _ ↦ ∑ a : Fin A, (K m a y).toReal) y := by
    intro m
    rw [Finset.sum_comm]
    have htot : (∑ y : Y, ∑ a : Fin A, (K m a y).toReal) = (A : ℝ) := by
      rw [Finset.sum_comm]
      simp_rw [(K m _).sum_toReal_eq_one]
      simp
    have hcompl : (∑ y : Y, ∑ a : Fin A, (B m)ᶜ.indicator (fun y ↦ (K m a y).toReal) y) +
        (∑ y : Y, (B m).indicator (fun _ ↦ ∑ a : Fin A, (K m a y).toReal) y) =
        ∑ y : Y, ∑ a : Fin A, (K m a y).toReal := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ B m <;> simp [hy]
    linarith
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_comm]
  have hind_mul : ∀ (y : Y) (m : Fin M),
      (1 / (A : ℝ)) * (B m).indicator (fun _ ↦ ∑ a : Fin A, (K m a y).toReal) y =
      (B m).indicator (fun _ ↦ (1 / (A : ℝ)) * ∑ a : Fin A, (K m a y).toReal) y := by
    intro y m
    by_cases hy : y ∈ B m <;> simp [hy]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hmul : (1 / ((M : ℝ) * (A : ℝ))) *
      ((M : ℝ) * (A : ℝ) - ∑ y : Y, ∑ m : Fin M,
        (B m).indicator (fun _ ↦ ∑ a : Fin A, (K m a y).toReal) y) =
      1 - (1 / (M : ℝ)) * ∑ y : Y, ∑ m : Fin M,
        (1 / (A : ℝ)) * (B m).indicator (fun _ ↦ ∑ a : Fin A, (K m a y).toReal) y := by
    simp_rw [← Finset.mul_sum]
    field_simp [hM_ne, hA_ne]
  rw [hmul]
  simp_rw [hind_mul]

private lemma err₁_eq_one_sub_avgMarginalLikelihood₁ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    err₁ W C = 1 - (1 / (M₁ : ℝ)) * ∑ y₁ : Fin n → Y₁, ∑ i : Fin M₁,
      (C.decSet₁ i).indicator (fun _ ↦ avgMarginalLikelihood₁ W C.enc₁ C.enc₂ i y₁) y₁ :=
  err_partition_complement_identity hM₁ hM₂
    (fun i j ↦ marginalChannel₁ W n (C.enc₁ i) (C.enc₂ j)) C.decSet₁

private lemma err₂_eq_one_sub_avgMarginalLikelihood₂ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    err₂ W C = 1 - (1 / (M₂ : ℝ)) * ∑ y₂ : Fin n → Y₂, ∑ j : Fin M₂,
      (C.decSet₂ j).indicator (fun _ ↦ avgMarginalLikelihood₂ W C.enc₁ C.enc₂ j y₂) y₂ := by
  have hswap : err₂ W C = (1 / ((M₂ : ℝ) * (M₁ : ℝ))) *
      ∑ j : Fin M₂, ∑ i : Fin M₁,
        ∑ y₂ : Fin n → Y₂, (C.decSet₂ j)ᶜ.indicator
          (fun y₂ ↦ (marginalChannel₂ W n (C.enc₁ i) (C.enc₂ j) y₂).toReal) y₂ := by
    unfold err₂
    rw [Finset.sum_comm, mul_comm (M₁ : ℝ) (M₂ : ℝ)]
  rw [hswap]
  exact err_partition_complement_identity hM₂ hM₁
    (fun j i ↦ marginalChannel₂ W n (C.enc₁ i) (C.enc₂ j)) C.decSet₂

/-- **Section II.A Remark (Maximum-Likelihood Decoding Optimality for Receiver 1)**
(`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:272-276`): for fixed
codebooks `enc₁, enc₂` with $M_n^{(1)}, M_n^{(2)} > 0$, every decoding partition achieves error
probability at least
$1 - \frac{1}{M_n^{(1)}} \sum_{{\bf y}_1} \max_i \Pr\{{\bf y}_1 \mid {\bf x}_1(i)\}$. -/
theorem mlDecoding_optimal₁ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    1 - (1 / (M₁ : ℝ)) * ∑ y₁ : Fin n → Y₁,
        Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₁⟩⟩)
          (fun i ↦ avgMarginalLikelihood₁ W C.enc₁ C.enc₂ i y₁) ≤ err₁ W C := by
  have hne₁ : (Finset.univ : Finset (Fin M₁)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₁⟩⟩
  have hpart_sum : ∀ y₁ : Fin n → Y₁,
      (∑ i : Fin M₁, (C.decSet₁ i).indicator
        (fun _ ↦ avgMarginalLikelihood₁ W C.enc₁ C.enc₂ i y₁) y₁) ≤
      Finset.sup' Finset.univ hne₁
        (fun i ↦ avgMarginalLikelihood₁ W C.enc₁ C.enc₂ i y₁) := by
    intro y₁
    have hy₁_mem : y₁ ∈ ⋃ i : Fin M₁, C.decSet₁ i := by
      rw [C.iUnion_decSet₁]; trivial
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hy₁_mem
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀]
      exact Finset.le_sup' (fun i ↦ avgMarginalLikelihood₁ W C.enc₁ C.enc₂ i y₁)
        (Finset.mem_univ i₀)
    · intro i _ hi_ne
      have hdisj := C.pairwiseDisjoint_decSet₁ trivial trivial hi_ne
      have hnot : y₁ ∉ C.decSet₁ i := fun hi ↦ Set.disjoint_left.mp hdisj hi hi₀
      exact Set.indicator_of_notMem hnot _
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  rw [err₁_eq_one_sub_avgMarginalLikelihood₁ W hM₁ hM₂ C]
  have hsum_le : (∑ y₁ : Fin n → Y₁, ∑ i : Fin M₁,
      (C.decSet₁ i).indicator (fun _ ↦ avgMarginalLikelihood₁ W C.enc₁ C.enc₂ i y₁) y₁) ≤
      ∑ y₁ : Fin n → Y₁, Finset.sup' Finset.univ hne₁
        (fun i ↦ avgMarginalLikelihood₁ W C.enc₁ C.enc₂ i y₁) :=
    Finset.sum_le_sum fun y₁ _ ↦ hpart_sum y₁
  have hnonneg : (0 : ℝ) ≤ 1 / (M₁ : ℝ) := one_div_nonneg.mpr (by positivity)
  nlinarith

/-- **Section II.A Remark (Attainability of ML Decoding for Receiver 1)**: for any codebooks
`enc₁, enc₂` with $M_n^{(1)}, M_n^{(2)} > 0$, there exists a disjoint decoding partition `decSet₁`
attaining the maximum-likelihood lower bound. -/
theorem exists_mlDecoding_attains₁ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → (Fin n → X₁)) (enc₂ : Fin M₂ → (Fin n → X₂)) :
    ∃ (decSet₁ : Fin M₁ → Set (Fin n → Y₁))
      (hdisj₁ : (Set.univ : Set (Fin M₁)).PairwiseDisjoint decSet₁)
      (hcov₁ : (⋃ i : Fin M₁, decSet₁ i) = Set.univ),
      ∀ decSet₂ (hdisj₂ : (Set.univ : Set (Fin M₂)).PairwiseDisjoint decSet₂)
        (hcov₂ : (⋃ j : Fin M₂, decSet₂ j) = Set.univ),
        err₁ W ⟨enc₁, enc₂, decSet₁, decSet₂, hdisj₁, hcov₁, hdisj₂, hcov₂⟩ =
          1 - (1 / (M₁ : ℝ)) * ∑ y₁ : Fin n → Y₁,
            Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₁⟩⟩)
              (fun i ↦ avgMarginalLikelihood₁ W enc₁ enc₂ i y₁) := by
  classical
  have hne₁ : (Finset.univ : Finset (Fin M₁)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₁⟩⟩
  let f : (Fin n → Y₁) → Fin M₁ := fun y₁ ↦
    (Finset.exists_max_image Finset.univ
      (fun i ↦ avgMarginalLikelihood₁ W enc₁ enc₂ i y₁) hne₁).choose
  have hf_max : ∀ y₁ : Fin n → Y₁,
      avgMarginalLikelihood₁ W enc₁ enc₂ (f y₁) y₁ =
        Finset.sup' Finset.univ hne₁
          (fun i ↦ avgMarginalLikelihood₁ W enc₁ enc₂ i y₁) := by
    intro y₁
    have hspec := (Finset.exists_max_image Finset.univ
      (fun i ↦ avgMarginalLikelihood₁ W enc₁ enc₂ i y₁) hne₁).choose_spec
    refine le_antisymm
      (Finset.le_sup' (fun i ↦ avgMarginalLikelihood₁ W enc₁ enc₂ i y₁) (Finset.mem_univ (f y₁)))
      (Finset.sup'_le hne₁ _ fun i hi ↦ hspec.2 i hi)
  have hdisj₁ : (Set.univ : Set (Fin M₁)).PairwiseDisjoint (fun i ↦ {y₁ | f y₁ = i}) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y₁ h1 h2
    exact hne (h1.symm.trans h2)
  have hcov₁ : (⋃ i : Fin M₁, {y₁ | f y₁ = i}) = Set.univ := by
    ext y₁
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨f y₁, rfl⟩
  refine ⟨fun i ↦ {y₁ | f y₁ = i}, hdisj₁, hcov₁, ?_⟩
  intro decSet₂ hdisj₂ hcov₂
  let C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂ :=
    ⟨enc₁, enc₂, fun i ↦ {y₁ | f y₁ = i}, decSet₂, hdisj₁, hcov₁, hdisj₂, hcov₂⟩
  refine le_antisymm ?_ (mlDecoding_optimal₁ W hM₁ hM₂ C)
  rw [err₁_eq_one_sub_avgMarginalLikelihood₁ W hM₁ hM₂ C]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₁ _ ↦ ?_)
    (one_div_nonneg.mpr (by positivity))) 1
  rw [Finset.sum_eq_single (f y₁)]
  · have hmem : y₁ ∈ C.decSet₁ (f y₁) := rfl
    rw [Set.indicator_of_mem hmem, hf_max y₁]
  · intro i _ hi
    have hnot : y₁ ∉ C.decSet₁ i := fun h ↦ hi (Set.mem_ofPred_eq.mp h).symm
    exact Set.indicator_of_notMem hnot _
  · intro h; exact False.elim (h (Finset.mem_univ (f y₁)))

/-- **Section II.A Remark (Maximum-Likelihood Decoding Optimality for Receiver 2)**. -/
theorem mlDecoding_optimal₂ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂) :
    1 - (1 / (M₂ : ℝ)) * ∑ y₂ : Fin n → Y₂,
        Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₂⟩⟩)
          (fun j ↦ avgMarginalLikelihood₂ W C.enc₁ C.enc₂ j y₂) ≤ err₂ W C := by
  have hne₂ : (Finset.univ : Finset (Fin M₂)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₂⟩⟩
  have hpart_sum : ∀ y₂ : Fin n → Y₂,
      (∑ j : Fin M₂, (C.decSet₂ j).indicator
        (fun _ ↦ avgMarginalLikelihood₂ W C.enc₁ C.enc₂ j y₂) y₂) ≤
      Finset.sup' Finset.univ hne₂
        (fun j ↦ avgMarginalLikelihood₂ W C.enc₁ C.enc₂ j y₂) := by
    intro y₂
    have hy₂_mem : y₂ ∈ ⋃ j : Fin M₂, C.decSet₂ j := by
      rw [C.iUnion_decSet₂]; trivial
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hy₂_mem
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem hj₀]
      exact Finset.le_sup' (fun j ↦ avgMarginalLikelihood₂ W C.enc₁ C.enc₂ j y₂)
        (Finset.mem_univ j₀)
    · intro j _ hj_ne
      have hdisj := C.pairwiseDisjoint_decSet₂ trivial trivial hj_ne
      have hnot : y₂ ∉ C.decSet₂ j := fun hj ↦ Set.disjoint_left.mp hdisj hj hj₀
      exact Set.indicator_of_notMem hnot _
    · intro h; exact False.elim (h (Finset.mem_univ j₀))
  rw [err₂_eq_one_sub_avgMarginalLikelihood₂ W hM₁ hM₂ C]
  have hsum_le : (∑ y₂ : Fin n → Y₂, ∑ j : Fin M₂,
      (C.decSet₂ j).indicator (fun _ ↦ avgMarginalLikelihood₂ W C.enc₁ C.enc₂ j y₂) y₂) ≤
      ∑ y₂ : Fin n → Y₂, Finset.sup' Finset.univ hne₂
        (fun j ↦ avgMarginalLikelihood₂ W C.enc₁ C.enc₂ j y₂) :=
    Finset.sum_le_sum fun y₂ _ ↦ hpart_sum y₂
  have hnonneg : (0 : ℝ) ≤ 1 / (M₂ : ℝ) := one_div_nonneg.mpr (by positivity)
  nlinarith

/-- **Section II.A Remark (Attainability of ML Decoding for Receiver 2)**: for any codebooks
`enc₁, enc₂` with $M_n^{(1)}, M_n^{(2)} > 0$, there exists a disjoint decoding partition `decSet₂`
attaining the maximum-likelihood lower bound. -/
theorem exists_mlDecoding_attains₂ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n M₁ M₂ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → (Fin n → X₁)) (enc₂ : Fin M₂ → (Fin n → X₂)) :
    ∃ (decSet₂ : Fin M₂ → Set (Fin n → Y₂))
      (hdisj₂ : (Set.univ : Set (Fin M₂)).PairwiseDisjoint decSet₂)
      (hcov₂ : (⋃ j : Fin M₂, decSet₂ j) = Set.univ),
      ∀ decSet₁ (hdisj₁ : (Set.univ : Set (Fin M₁)).PairwiseDisjoint decSet₁)
        (hcov₁ : (⋃ i : Fin M₁, decSet₁ i) = Set.univ),
        err₂ W ⟨enc₁, enc₂, decSet₁, decSet₂, hdisj₁, hcov₁, hdisj₂, hcov₂⟩ =
          1 - (1 / (M₂ : ℝ)) * ∑ y₂ : Fin n → Y₂,
            Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₂⟩⟩)
              (fun j ↦ avgMarginalLikelihood₂ W enc₁ enc₂ j y₂) := by
  classical
  have hne₂ : (Finset.univ : Finset (Fin M₂)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hM₂⟩⟩
  let g : (Fin n → Y₂) → Fin M₂ := fun y₂ ↦
    (Finset.exists_max_image Finset.univ
      (fun j ↦ avgMarginalLikelihood₂ W enc₁ enc₂ j y₂) hne₂).choose
  have hg_max : ∀ y₂ : Fin n → Y₂,
      avgMarginalLikelihood₂ W enc₁ enc₂ (g y₂) y₂ =
        Finset.sup' Finset.univ hne₂
          (fun j ↦ avgMarginalLikelihood₂ W enc₁ enc₂ j y₂) := by
    intro y₂
    have hspec := (Finset.exists_max_image Finset.univ
      (fun j ↦ avgMarginalLikelihood₂ W enc₁ enc₂ j y₂) hne₂).choose_spec
    refine le_antisymm
      (Finset.le_sup' (fun j ↦ avgMarginalLikelihood₂ W enc₁ enc₂ j y₂) (Finset.mem_univ (g y₂)))
      (Finset.sup'_le hne₂ _ fun j hj ↦ hspec.2 j hj)
  have hdisj₂ : (Set.univ : Set (Fin M₂)).PairwiseDisjoint (fun j ↦ {y₂ | g y₂ = j}) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y₂ h1 h2
    exact hne (h1.symm.trans h2)
  have hcov₂ : (⋃ j : Fin M₂, {y₂ | g y₂ = j}) = Set.univ := by
    ext y₂
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨g y₂, rfl⟩
  refine ⟨fun j ↦ {y₂ | g y₂ = j}, hdisj₂, hcov₂, ?_⟩
  intro decSet₁ hdisj₁ hcov₁
  let C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂ :=
    ⟨enc₁, enc₂, decSet₁, fun j ↦ {y₂ | g y₂ = j}, hdisj₁, hcov₁, hdisj₂, hcov₂⟩
  refine le_antisymm ?_ (mlDecoding_optimal₂ W hM₁ hM₂ C)
  rw [err₂_eq_one_sub_avgMarginalLikelihood₂ W hM₁ hM₂ C]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₂ _ ↦ ?_)
    (one_div_nonneg.mpr (by positivity))) 1
  rw [Finset.sum_eq_single (g y₂)]
  · have hmem : y₂ ∈ C.decSet₂ (g y₂) := rfl
    rw [Set.indicator_of_mem hmem, hg_max y₂]
  · intro j _ hj
    have hnot : y₂ ∉ C.decSet₂ j := fun h ↦ hj (Set.mem_ofPred_eq.mp h).symm
    exact Set.indicator_of_notMem hnot _
  · intro h; exact False.elim (h (Finset.mem_univ (g y₂)))

/-- Achievability of a rate pair $(R_1, R_2)$ over the general interference channel $\mathbf{W}$
(Section II.A, Definition 2,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:279-285`), requiring
$R_1, R_2 \ge 0$ and a sequence of codes whose error probabilities vanish and whose normalized
log-message sizes asymptotically dominate $(R_1, R_2)$, expressed via eventual lower bounds
(equivalent in $\overline{\mathbb{R}}$ to
$\liminf_{n\to\infty} \frac{1}{n}\log M_n^{(k)} \ge R_k$). -/
def IsAchievableRatePair {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n)),
    (∀ n, 0 < M₁ n ∧ 0 < M₂ n) ∧
    Tendsto (fun n ↦ err₁ W (C n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ err₂ W (C n)) atTop (𝓝 0) ∧
    (∀ γ > 0, ∀ᶠ n in atTop, R.1 - γ ≤ Real.log (M₁ n) / (n : ℝ)) ∧
    (∀ γ > 0, ∀ᶠ n in atTop, R.2 - γ ≤ Real.log (M₂ n) / (n : ℝ))

/-- Definitional unfolding of `IsAchievableRatePair`. -/
lemma isAchievableRatePair_def {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (R : ℝ × ℝ) :
    IsAchievableRatePair W R ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      ∃ (M₁ M₂ : ℕ → ℕ) (C : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n)),
        (∀ n, 0 < M₁ n ∧ 0 < M₂ n) ∧
        Tendsto (fun n ↦ err₁ W (C n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ err₂ W (C n)) atTop (𝓝 0) ∧
        (∀ γ > 0, ∀ᶠ n in atTop, R.1 - γ ≤ Real.log (M₁ n) / (n : ℝ)) ∧
        (∀ γ > 0, ∀ᶠ n in atTop, R.2 - γ ≤ Real.log (M₂ n) / (n : ℝ)) := by rfl

/-- Equivalent `EReal` `liminf` characterization of the asymptotic rate condition in Definition 2:
`(∀ γ > 0, ∀ᶠ n in atTop, R - γ ≤ f n)` holds iff
`(R : EReal) ≤ liminf (fun n ↦ (f n : EReal)) atTop`. -/
theorem eventually_rate_ge_iff_le_ereal_liminf (f : ℕ → ℝ) (R : ℝ) :
    (∀ γ > 0, ∀ᶠ n in atTop, R - γ ≤ f n) ↔
      (R : EReal) ≤ liminf (fun n ↦ (f n : EReal)) atTop := by
  constructor
  · intro h
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    rcases eq_bot_or_bot_lt b with rfl | hb_bot
    · exact bot_le
    · lift b to ℝ using ⟨ne_top_of_lt hb, hb_bot.ne'⟩
      have hRb : 0 < R - b := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb)
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [h (R - b) hRb] with n hn
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  · intro h γ hγ
    have hlt : ((R - γ : ℝ) : EReal) < liminf (fun n ↦ (f n : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h
    filter_upwards [eventually_lt_of_lt_liminf hlt (by isBoundedDefault)] with n hn
    exact (EReal.coe_lt_coe_iff.mp hn).le

/-- The capacity region $\mathcal{C}(\mathbf{W})$ of the general interference channel
$\mathbf{W}$ (Section II.A, Definition 3,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:287-289`). -/
def capacityRegion {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) : Set (ℝ × ℝ) :=
  {R | IsAchievableRatePair W R}

/-- Membership characterization for `capacityRegion`. -/
@[simp] theorem mem_capacityRegion_iff {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (R : ℝ × ℝ) :
    R ∈ capacityRegion W ↔ IsAchievableRatePair W R := by rfl

end GeneralIC

section InputProcessesAndMutualInfo

/-- The limit inferior in probability $p\text{-}\liminf_{n \to \infty} Z^n$ taking values in
$\overline{\mathbb{R}} = \mathrm{EReal}$ (Section II.B, Definition 4,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:293-296`), defined as
$\sup\{\beta \in \mathbb{R} \mid \lim_{n \to \infty} \Pr\{Z^n < \beta\} = 0\}$. -/
def pLiminf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ, ProbabilityMeasure (Ω n))
    (Z : ∀ n : ℕ, Ω n → ℝ) : EReal :=
  sSup ((fun β : ℝ ↦ (β : EReal)) ''
    {β : ℝ | Tendsto (fun n ↦ (μ n : Measure (Ω n)).real {ω | Z n ω < β}) atTop (𝓝 0)})

private lemma eReal_sSup_image_coe_eq_bot_iff (S : Set ℝ) :
    sSup ((fun β : ℝ ↦ (β : EReal)) '' S) = ⊥ ↔ S = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun β hβ ↦ ?_
    have hle : (β : EReal) ≤ ⊥ := h ▸ le_sSup ⟨β, hβ, rfl⟩
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe β))
  · rintro rfl
    simp

private lemma eReal_sSup_image_coe_eq_top_iff (S : Set ℝ) :
    sSup ((fun β : ℝ ↦ (β : EReal)) '' S) = ⊤ ↔ ¬ BddAbove S := by
  constructor
  · intro h ⟨M, hM⟩
    have hle : sSup ((fun β : ℝ ↦ (β : EReal)) '' S) ≤ (M : EReal) :=
      sSup_le fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr (hM hβ)
    rw [h] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top M))
  · intro hUnbdd
    by_contra hne
    have hlt_top : sSup ((fun β : ℝ ↦ (β : EReal)) '' S) < ⊤ := lt_top_iff_ne_top.mpr hne
    rcases eq_bot_or_bot_lt (sSup ((fun β : ℝ ↦ (β : EReal)) '' S)) with hbot | hgt_bot
    · have hS_empty : S = ∅ := (eReal_sSup_image_coe_eq_bot_iff S).mp hbot
      exact hUnbdd (hS_empty ▸ bddAbove_empty)
    · set s := sSup ((fun β : ℝ ↦ (β : EReal)) '' S)
      have hs_eq : (s.toReal : EReal) = s := EReal.coe_toReal hlt_top.ne hgt_bot.ne'
      obtain ⟨β, hβ, hxβ⟩ := not_bddAbove_iff.mp hUnbdd s.toReal
      have hle : (β : EReal) ≤ (s.toReal : EReal) := hs_eq.symm ▸ le_sSup ⟨β, hβ, rfl⟩
      exact absurd (EReal.coe_le_coe_iff.mp hle) (not_le_of_gt hxβ)

private lemma eReal_sSup_image_coe_eq_sSup (S : Set ℝ) (hNe : S.Nonempty) (hBdd : BddAbove S) :
    sSup ((fun β : ℝ ↦ (β : EReal)) '' S) = ((sSup S : ℝ) : EReal) := by
  have hx_ne_top : sSup ((fun β : ℝ ↦ (β : EReal)) '' S) ≠ ⊤ :=
    fun h ↦ (eReal_sSup_image_coe_eq_top_iff S).mp h hBdd
  have hx_ne_bot : sSup ((fun β : ℝ ↦ (β : EReal)) '' S) ≠ ⊥ :=
    fun h ↦ hNe.ne_empty ((eReal_sSup_image_coe_eq_bot_iff S).mp h)
  set s := sSup ((fun β : ℝ ↦ (β : EReal)) '' S)
  have hs_eq : (s.toReal : EReal) = s := EReal.coe_toReal hx_ne_top hx_ne_bot
  rw [← hs_eq]
  refine congrArg (fun r : ℝ ↦ (r : EReal)) (le_antisymm ?_ (csSup_le hNe fun β hβ ↦ ?_))
  · exact EReal.coe_le_coe_iff.mp (hs_eq.symm ▸ sSup_le fun _ ⟨β, hβ, hEq⟩ ↦
      hEq ▸ EReal.coe_le_coe_iff.mpr (le_csSup hBdd hβ))
  · exact EReal.coe_le_coe_iff.mp (hs_eq.symm ▸ le_sSup ⟨β, hβ, rfl⟩)

/-- Characterization of when `pLiminf μ Z = ⊥` (empty lower-tail vanishing threshold set). -/
theorem pLiminf_eq_bot_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ, ProbabilityMeasure (Ω n))
    (Z : ∀ n : ℕ, Ω n → ℝ) :
    pLiminf μ Z = ⊥ ↔
      {β : ℝ | Tendsto (fun n ↦ (μ n : Measure (Ω n)).real {ω | Z n ω < β}) atTop (𝓝 0)} =
        ∅ :=
  eReal_sSup_image_coe_eq_bot_iff _

/-- Characterization of when `pLiminf μ Z = ⊤` (unbounded lower-tail vanishing threshold set). -/
theorem pLiminf_eq_top_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ, ProbabilityMeasure (Ω n))
    (Z : ∀ n : ℕ, Ω n → ℝ) :
    pLiminf μ Z = ⊤ ↔
      ¬ BddAbove
        {β : ℝ | Tendsto (fun n ↦ (μ n : Measure (Ω n)).real {ω | Z n ω < β}) atTop (𝓝 0)} :=
  eReal_sSup_image_coe_eq_top_iff _

/-- When the lower-tail vanishing threshold set is nonempty and bounded above, `pLiminf μ Z` agrees
with the real-valued `ProbabilityTheory.probLiminf` coerced into `EReal`. -/
theorem pLiminf_eq_probLiminf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ, ProbabilityMeasure (Ω n))
    (Z : ∀ n : ℕ, Ω n → ℝ)
    (hNe : {β : ℝ | Tendsto (fun n ↦ (μ n : Measure (Ω n)).real {ω | Z n ω < β})
      atTop (𝓝 0)}.Nonempty)
    (hBdd : BddAbove {β : ℝ | Tendsto (fun n ↦ (μ n : Measure (Ω n)).real {ω | Z n ω < β})
      atTop (𝓝 0)}) :
    pLiminf μ Z = (ProbabilityTheory.probLiminf (fun n ↦ (μ n : Measure (Ω n))) Z : EReal) := by
  rw [pLiminf, ProbabilityTheory.probLiminf_def]
  exact eReal_sSup_image_coe_eq_sSup _ hNe hBdd

/-- Constant sequences have `pLiminf μ (fun _ _ ↦ c) = (c : EReal)`. -/
@[simp] theorem pLiminf_const {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n : ℕ, ProbabilityMeasure (Ω n))
    (c : ℝ) : pLiminf μ (fun _ _ ↦ c) = (c : EReal) := by
  have hNe :
      {β : ℝ | Tendsto (fun n ↦ (μ n : Measure (Ω n)).real {ω | c < β})
        atTop (𝓝 0)}.Nonempty := by
    refine ⟨c, ?_⟩
    simp
  have hBdd :
      BddAbove {β : ℝ | Tendsto (fun n ↦ (μ n : Measure (Ω n)).real {ω | c < β})
        atTop (𝓝 0)} := by
    refine ⟨c, fun β hβ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have huniv : ∀ n : ℕ, {ω : Ω n | c < β} = Set.univ := fun _ ↦
      Set.eq_univ_of_forall fun _ ↦ hlt
    rw [Set.mem_ofPred_eq] at hβ
    simp only [huniv, probReal_univ] at hβ
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hβ)
  rw [pLiminf_eq_probLiminf μ (fun _ _ ↦ c) hNe hBdd, ProbabilityTheory.probLiminf_const]

/-- For $Z^n \equiv -n$ on `Fin 1`, `pLiminf` equals `⊥` ($-\infty$), confirming that `pLiminf`
preserves $-\infty$ rather than collapsing it to $0$. -/
theorem pLiminf_neg_nat_eq_bot :
    pLiminf (Ω := fun _ ↦ Fin 1)
      (fun _ ↦ ((PMF.pure (0 : Fin 1)).toMeasure).toProbabilityMeasure)
      (fun n _ ↦ -(n : ℝ)) = ⊥ := by
  rw [pLiminf_eq_bot_iff]
  refine Set.eq_empty_iff_forall_notMem.mpr fun β hβ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (-β)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((PMF.pure (0 : Fin 1)).toMeasure).real {ω : Fin 1 | -(n : ℝ) < β} = 1 := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hlt : -(n : ℝ) < β := by
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have huniv : {ω : Fin 1 | -(n : ℝ) < β} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ hlt
    rw [huniv, probReal_univ]
  have h1 : Tendsto (fun n : ℕ ↦
      ((PMF.pure (0 : Fin 1)).toMeasure).real {ω : Fin 1 | -(n : ℝ) < β}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact one_ne_zero (tendsto_nhds_unique h1 hβ)

/-- For $Z^n \equiv n$ on `Fin 1`, `pLiminf` equals `⊤` ($+\infty$), confirming that `pLiminf`
preserves $+\infty$ rather than collapsing it to $0$. -/
theorem pLiminf_nat_eq_top :
    pLiminf (Ω := fun _ ↦ Fin 1)
      (fun _ ↦ ((PMF.pure (0 : Fin 1)).toMeasure).toProbabilityMeasure)
      (fun n _ ↦ (n : ℝ)) = ⊤ := by
  rw [pLiminf_eq_top_iff]
  refine not_bddAbove_iff.mpr fun K ↦ ⟨K + 1, ?_, by linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (K + 1)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((PMF.pure (0 : Fin 1)).toMeasure).real {ω : Fin 1 | (n : ℝ) < K + 1} = 0 := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hge : K + 1 < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    have hemp : {ω : Fin 1 | (n : ℝ) < K + 1} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ lt_asymm hge h
    rw [hemp, measureReal_empty]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- A general discrete input process $\mathbf{X} = \{X^n\}_{n=1}^{\infty}$ represented by its
sequence of finite-dimensional input PMFs $P_{X^n} \in \mathcal{P}(\mathcal{X}^n)$. -/
abbrev InputProcess (X : Type*) := ∀ n : ℕ, PMF (Fin n → X)

/-- Independence $\mathbf{X}_1 \perp \mathbf{X}_2$ of two input processes
(Section II.B, Definition 5, eq. (3),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:298-305`). -/
def AreIndependentProcesses {X₁ X₂ : Type*}
    (P₁₂ : InputProcess (X₁ × X₂))
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) : Prop :=
  ∀ n (x₁ : Fin n → X₁) (x₂ : Fin n → X₂),
    P₁₂ n (fun i ↦ (x₁ i, x₂ i)) = X₁_proc n x₁ * X₂_proc n x₂

/-- Definitional unfolding of `AreIndependentProcesses`. -/
lemma AreIndependentProcesses_def {X₁ X₂ : Type*}
    (P₁₂ : InputProcess (X₁ × X₂))
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    AreIndependentProcesses P₁₂ X₁_proc X₂_proc ↔
      ∀ n (x₁ : Fin n → X₁) (x₂ : Fin n → X₂),
        P₁₂ n (fun i ↦ (x₁ i, x₂ i)) = X₁_proc n x₁ * X₂_proc n x₂ := by rfl

/-- Marginal input process $\mathbf{X}_1 = \{X_1^n\}_{n=1}^{\infty}$ extracted from a joint
input process $\mathbf{P}_{12} = \{P_{X_1^n X_2^n}\}_{n=1}^{\infty}$. -/
def jointProcessMarginal₁ {X₁ X₂ : Type*} (P₁₂ : InputProcess (X₁ × X₂)) :
    InputProcess X₁ :=
  fun n ↦ (P₁₂ n).map (fun z i ↦ (z i).1)

/-- Definitional unfolding of `jointProcessMarginal₁`. -/
lemma jointProcessMarginal₁_def {X₁ X₂ : Type*} (P₁₂ : InputProcess (X₁ × X₂)) :
    jointProcessMarginal₁ P₁₂ = fun n ↦ (P₁₂ n).map (fun z i ↦ (z i).1) := by rfl

/-- Pointwise evaluation of `jointProcessMarginal₁`. -/
@[simp] theorem jointProcessMarginal₁_apply {X₁ X₂ : Type*} [Finite X₁] [Fintype X₂]
    (P₁₂ : InputProcess (X₁ × X₂)) (n : ℕ) (x₁ : Fin n → X₁) :
    jointProcessMarginal₁ P₁₂ n x₁ =
      ∑ x₂ : Fin n → X₂, P₁₂ n (fun i ↦ (x₁ i, x₂ i)) := by
  classical
  let _ := Fintype.ofFinite X₁
  rw [jointProcessMarginal₁_def, PMF.map_apply, tsum_fintype,
    ← (tupleProdEquiv n X₁ X₂).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.sum_eq_single x₁]
  · simp [tupleProdEquiv]
  · intro x₁' _ hx₁'
    simp [tupleProdEquiv, hx₁'.symm]
  · intro hx₁; exact False.elim (hx₁ (Finset.mem_univ x₁))

/-- Marginal input process $\mathbf{X}_2 = \{X_2^n\}_{n=1}^{\infty}$ extracted from a joint
input process $\mathbf{P}_{12} = \{P_{X_1^n X_2^n}\}_{n=1}^{\infty}$. -/
def jointProcessMarginal₂ {X₁ X₂ : Type*} (P₁₂ : InputProcess (X₁ × X₂)) :
    InputProcess X₂ :=
  fun n ↦ (P₁₂ n).map (fun z i ↦ (z i).2)

/-- Definitional unfolding of `jointProcessMarginal₂`. -/
lemma jointProcessMarginal₂_def {X₁ X₂ : Type*} (P₁₂ : InputProcess (X₁ × X₂)) :
    jointProcessMarginal₂ P₁₂ = fun n ↦ (P₁₂ n).map (fun z i ↦ (z i).2) := by rfl

/-- Pointwise evaluation of `jointProcessMarginal₂`. -/
@[simp] theorem jointProcessMarginal₂_apply {X₁ X₂ : Type*} [Fintype X₁] [Finite X₂]
    (P₁₂ : InputProcess (X₁ × X₂)) (n : ℕ) (x₂ : Fin n → X₂) :
    jointProcessMarginal₂ P₁₂ n x₂ =
      ∑ x₁ : Fin n → X₁, P₁₂ n (fun i ↦ (x₁ i, x₂ i)) := by
  classical
  let _ := Fintype.ofFinite X₂
  rw [jointProcessMarginal₂_def, PMF.map_apply, tsum_fintype,
    ← (tupleProdEquiv n X₁ X₂).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_eq_single x₂]
  · simp [tupleProdEquiv]
  · intro x₂' _ hx₂'
    simp [tupleProdEquiv, hx₂'.symm]
  · intro hx₂; exact False.elim (hx₂ (Finset.mem_univ x₂))

/-- The set $S_I \stackrel{\triangle}{=} \{(\mathbf{X}_1, \mathbf{X}_2) \mid \mathbf{X}_1 \perp
\mathbf{X}_2\}$ of independent joint input processes (Section II.B, Definition 6,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:308-319`). -/
def indepProcessPairSet (X₁ X₂ : Type*) : Set (InputProcess (X₁ × X₂)) :=
  {P₁₂ | AreIndependentProcesses P₁₂
    (jointProcessMarginal₁ P₁₂) (jointProcessMarginal₂ P₁₂)}

/-- Membership characterization for `indepProcessPairSet`. -/
@[simp] theorem mem_indepProcessPairSet_iff {X₁ X₂ : Type*}
    (P₁₂ : InputProcess (X₁ × X₂)) :
    P₁₂ ∈ indepProcessPairSet X₁ X₂ ↔
      AreIndependentProcesses P₁₂
        (jointProcessMarginal₁ P₁₂) (jointProcessMarginal₂ P₁₂) := by rfl

/-- Effective single-user transition channel $P_{Y_1^n \mid X_1^n}({\bf y}_1 \mid {\bf x}_1)$
induced by $\mathbf{W}$ and $\mathbf{X}_2$ (Section II.B, Definition 6, eq. (6),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:315-318`). -/
def effectiveChannel₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₂_proc : InputProcess X₂) (n : ℕ) :
    DiscreteChannel (Fin n → X₁) (Fin n → Y₁) :=
  fun x₁ ↦ (X₂_proc n).bind fun x₂ ↦ marginalChannel₁ W n x₁ x₂

/-- Definitional unfolding of `effectiveChannel₁`. -/
lemma effectiveChannel₁_def {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₂_proc : InputProcess X₂) (n : ℕ) :
    effectiveChannel₁ W X₂_proc n =
      fun x₁ ↦ (X₂_proc n).bind fun x₂ ↦ marginalChannel₁ W n x₁ x₂ := by rfl

/-- Pointwise formula for $P_{Y_1^n \mid X_1^n}({\bf y}_1 \mid {\bf x}_1)$ (eq. (6)). -/
@[simp] theorem effectiveChannel₁_apply {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₂] [Finite Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₂_proc : InputProcess X₂) (n : ℕ)
    (x₁ : Fin n → X₁) (y₁ : Fin n → Y₁) :
    effectiveChannel₁ W X₂_proc n x₁ y₁ =
      ∑ x₂ : Fin n → X₂, ∑ y₂ : Fin n → Y₂,
        X₂_proc n x₂ * W n (fun i ↦ (x₁ i, x₂ i)) (fun i ↦ (y₁ i, y₂ i)) := by
  rw [effectiveChannel₁_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [marginalChannel₁_apply, Finset.mul_sum]

/-- Effective single-user transition channel $P_{Y_2^n \mid X_2^n}({\bf y}_2 \mid {\bf x}_2)$
induced by $\mathbf{W}$ and $\mathbf{X}_1$ (Section II.B, Definition 6, eq. (7),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:315-318`). -/
def effectiveChannel₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (n : ℕ) :
    DiscreteChannel (Fin n → X₂) (Fin n → Y₂) :=
  fun x₂ ↦ (X₁_proc n).bind fun x₁ ↦ marginalChannel₂ W n x₁ x₂

/-- Definitional unfolding of `effectiveChannel₂`. -/
lemma effectiveChannel₂_def {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (n : ℕ) :
    effectiveChannel₂ W X₁_proc n =
      fun x₂ ↦ (X₁_proc n).bind fun x₁ ↦ marginalChannel₂ W n x₁ x₂ := by rfl

/-- Pointwise formula for $P_{Y_2^n \mid X_2^n}({\bf y}_2 \mid {\bf x}_2)$ (eq. (7)). -/
@[simp] theorem effectiveChannel₂_apply {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Finite Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (n : ℕ)
    (x₂ : Fin n → X₂) (y₂ : Fin n → Y₂) :
    effectiveChannel₂ W X₁_proc n x₂ y₂ =
      ∑ x₁ : Fin n → X₁, ∑ y₁ : Fin n → Y₁,
        X₁_proc n x₁ * W n (fun i ↦ (x₁ i, x₂ i)) (fun i ↦ (y₁ i, y₂ i)) := by
  rw [effectiveChannel₂_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [marginalChannel₂_apply, Finset.mul_sum]

private lemma spectralInfMutualInfo_coe_eq_pLiminf {X Y : Type*} [Finite X] [Finite Y]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → X) (Fin n → Y))
    (p : ∀ n : ℕ, PMF (Fin n → X)) :
    (spectralInfMutualInfo W p : EReal) =
      @pLiminf (fun n ↦ (Fin n → X) × (Fin n → Y)) (fun _ ↦ ⊤)
        (fun n ↦ @Measure.toProbabilityMeasure _ ⊤
          (@PMF.toMeasure _ ⊤ (channelJointPMF (p n) (W n)))
          (@PMF.toMeasure.isProbabilityMeasure _ ⊤ _))
        (generalInfoDensity W p) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have _ : Nonempty X := ⟨(p 1).support_nonempty.choose 0⟩
  let m : ∀ n : ℕ, MeasurableSpace ((Fin n → X) × (Fin n → Y)) := fun _ ↦ ⊤
  let μ : ∀ n : ℕ, ProbabilityMeasure ((Fin n → X) × (Fin n → Y)) :=
    fun n ↦ @Measure.toProbabilityMeasure _ (m n)
      (@PMF.toMeasure _ (m n) (channelJointPMF (p n) (W n)))
      (@PMF.toMeasure.isProbabilityMeasure _ (m n) _)
  have hsum : ∀ (n : ℕ) (β : ℝ),
      ((μ n : Measure ((Fin n → X) × (Fin n → Y)))).real
          {z | generalInfoDensity W p n z < β} =
        ∑ z : (Fin n → X) × (Fin n → Y),
          if generalInfoDensity W p n z < β
          then (channelJointPMF (p n) (W n) z).toReal else 0 := fun n β ↦ by
    let _ := m n
    have _ : MeasurableSingletonClass ((Fin n → X) × (Fin n → Y)) := ⟨fun _ ↦ trivial⟩
    rw [show (μ n : Measure ((Fin n → X) × (Fin n → Y))) =
        @PMF.toMeasure _ (m n) (channelJointPMF (p n) (W n)) from
          @Measure.coe_toProbabilityMeasure _ (m n) _ _,
      measureReal_channelJointPMF_eq_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : generalInfoDensity W p n z < β <;> simp [hz]
  have hNe : {β : ℝ | Tendsto (fun n ↦ ((μ n : Measure ((Fin n → X) × (Fin n → Y)))).real
      {z | generalInfoDensity W p n z < β}) atTop (𝓝 0)}.Nonempty := by
    refine ⟨-1, ?_⟩
    have hfn : (fun n : ℕ ↦ ((μ n : Measure ((Fin n → X) × (Fin n → Y)))).real
          {z | generalInfoDensity W p n z < (-1 : ℝ)}) =
        fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
          if generalInfoDensity W p n z < (-1 : ℝ)
          then (channelJointPMF (p n) (W n) z).toReal else 0 :=
      funext fun n ↦ hsum n (-1)
    rw [Set.mem_ofPred_eq, hfn]
    refine squeeze_zero'
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      ((eventually_ge_atTop 1).mono fun n hn ↦ prob_generalInfoDensity_lt_neg_le hn) ?_
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((-1 : ℝ) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop)
    exact hexp.congr fun n ↦ by ring_nf
  have hBdd : BddAbove {β : ℝ | Tendsto (fun n ↦
      ((μ n : Measure ((Fin n → X) × (Fin n → Y)))).real
        {z | generalInfoDensity W p n z < β}) atTop (𝓝 0)} := by
    refine ⟨Real.log (Fintype.card X), fun β hβ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    let δ : ℝ := β - Real.log (Fintype.card X)
    have hδ : 0 < δ := sub_pos.mpr hlt
    have htail : Tendsto (fun n : ℕ ↦
        ∑ z : (Fin n → X) × (Fin n → Y),
          if Real.log (Fintype.card X) + δ ≤ generalInfoDensity W p n z
          then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0) := by
      refine squeeze_zero'
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        ((eventually_ge_atTop 1).mono fun n hn ↦
          prob_generalInfoDensity_ge_log_card_left_add_le hn hδ) ?_
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-δ * (n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)
            tendsto_natCast_atTop_atTop)
      exact hexp.congr fun n ↦ by ring_nf
    have hβ_sum : Tendsto (fun n : ℕ ↦
        ∑ z : (Fin n → X) × (Fin n → Y),
          if generalInfoDensity W p n z < β
          then (channelJointPMF (p n) (W n) z).toReal else 0) atTop (𝓝 0) := by
      have hfn : (fun n : ℕ ↦ ((μ n : Measure ((Fin n → X) × (Fin n → Y)))).real
            {z | generalInfoDensity W p n z < β}) =
          fun n ↦ ∑ z : (Fin n → X) × (Fin n → Y),
            if generalInfoDensity W p n z < β
            then (channelJointPMF (p n) (W n) z).toReal else 0 :=
        funext fun n ↦ hsum n β
      have hβ' : Tendsto (fun n ↦ ((μ n : Measure ((Fin n → X) × (Fin n → Y)))).real
          {z | generalInfoDensity W p n z < β}) atTop (𝓝 0) := hβ
      exact hfn ▸ hβ'
    have hsum_one : ∀ n : ℕ,
        (∑ z : (Fin n → X) × (Fin n → Y),
          if generalInfoDensity W p n z < β
            then (channelJointPMF (p n) (W n) z).toReal else 0) +
        (∑ z : (Fin n → X) × (Fin n → Y),
          if Real.log (Fintype.card X) + δ ≤ generalInfoDensity W p n z
            then (channelJointPMF (p n) (W n) z).toReal else 0) = 1 := fun n ↦ by
      rw [← Finset.sum_add_distrib]
      have hsplit : ∀ z : (Fin n → X) × (Fin n → Y),
          (if generalInfoDensity W p n z < β
            then (channelJointPMF (p n) (W n) z).toReal else 0) +
          (if Real.log (Fintype.card X) + δ ≤ generalInfoDensity W p n z
            then (channelJointPMF (p n) (W n) z).toReal else 0) =
          (channelJointPMF (p n) (W n) z).toReal := fun z ↦ by
        have hKδ : Real.log (Fintype.card X) + δ = β := by dsimp [δ]; ring
        rw [hKδ]
        by_cases hz : generalInfoDensity W p n z < β
        · simp [hz, not_le.mpr hz]
        · simp [hz, not_lt.mp hz]
      simp_rw [hsplit, (channelJointPMF (p n) (W n)).sum_toReal_eq_one]
    have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      have hadd := hβ_sum.add htail
      rw [add_zero] at hadd
      exact hadd.congr fun n ↦ hsum_one n
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h0)
  rw [spectralInfMutualInfo_def]
  exact (@pLiminf_eq_probLiminf _ m μ (generalInfoDensity W p) hNe hBdd).symm

/-- Spectral inf-mutual information rate $\underline{I}(\mathbf{X}_1; \mathbf{Y}_1)$ for
Receiver 1 (Section II.B, Definition 6, eq. (4),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:308-319`). -/
def spectralInfMutualInfo₁ {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₁] [Finite Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) : ℝ :=
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  sSup {β : ℝ | Tendsto (fun n ↦ ∑ z : (Fin n → X₁) × (Fin n → Y₁),
    if generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc n z < β
    then (channelJointPMF (X₁_proc n) (effectiveChannel₁ W X₂_proc n) z).toReal else 0)
    atTop (𝓝 0)}

/-- Identification of `spectralInfMutualInfo₁` with `InformationTheory.spectralInfMutualInfo` of the
effective channel. -/
lemma spectralInfMutualInfo₁_def {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₁] [Finite Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    spectralInfMutualInfo₁ W X₁_proc X₂_proc =
      spectralInfMutualInfo (effectiveChannel₁ W X₂_proc) X₁_proc := by
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  exact (spectralInfMutualInfo_eq_sSup_sum (effectiveChannel₁ W X₂_proc) X₁_proc).symm

/-- Identification of `(spectralInfMutualInfo₁ W X₁_proc X₂_proc : EReal)` with the
`EReal`-valued `pLiminf` of the normalized information density (Section II.B, Definitions 4 & 6). -/
theorem spectralInfMutualInfo₁_coe_eq_pLiminf {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₁] [Finite Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    (spectralInfMutualInfo₁ W X₁_proc X₂_proc : EReal) =
      @pLiminf (fun n ↦ (Fin n → X₁) × (Fin n → Y₁)) (fun _ ↦ ⊤)
        (fun n ↦ @Measure.toProbabilityMeasure _ ⊤
          (@PMF.toMeasure _ ⊤
            (channelJointPMF (X₁_proc n) (effectiveChannel₁ W X₂_proc n)))
          (@PMF.toMeasure.isProbabilityMeasure _ ⊤ _))
        (generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc) := by
  rw [spectralInfMutualInfo₁_def]
  exact spectralInfMutualInfo_coe_eq_pLiminf (effectiveChannel₁ W X₂_proc) X₁_proc

/-- Spectral inf-mutual information rate $\underline{I}(\mathbf{X}_2; \mathbf{Y}_2)$ for
Receiver 2 (Section II.B, Definition 6, eq. (5),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:308-319`). -/
def spectralInfMutualInfo₂ {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₂] [Finite Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) : ℝ :=
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  sSup {β : ℝ | Tendsto (fun n ↦ ∑ z : (Fin n → X₂) × (Fin n → Y₂),
    if generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc n z < β
    then (channelJointPMF (X₂_proc n) (effectiveChannel₂ W X₁_proc n) z).toReal else 0)
    atTop (𝓝 0)}

/-- Identification of `spectralInfMutualInfo₂` with `InformationTheory.spectralInfMutualInfo` of the
effective channel. -/
lemma spectralInfMutualInfo₂_def {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₂] [Finite Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    spectralInfMutualInfo₂ W X₁_proc X₂_proc =
      spectralInfMutualInfo (effectiveChannel₂ W X₁_proc) X₂_proc := by
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  exact (spectralInfMutualInfo_eq_sSup_sum (effectiveChannel₂ W X₁_proc) X₂_proc).symm

/-- Identification of `(spectralInfMutualInfo₂ W X₁_proc X₂_proc : EReal)` with the
`EReal`-valued `pLiminf` of the normalized information density (Section II.B, Definitions 4 & 6). -/
theorem spectralInfMutualInfo₂_coe_eq_pLiminf {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₂] [Finite Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    (spectralInfMutualInfo₂ W X₁_proc X₂_proc : EReal) =
      @pLiminf (fun n ↦ (Fin n → X₂) × (Fin n → Y₂)) (fun _ ↦ ⊤)
        (fun n ↦ @Measure.toProbabilityMeasure _ ⊤
          (@PMF.toMeasure _ ⊤
            (channelJointPMF (X₂_proc n) (effectiveChannel₂ W X₁_proc n)))
          (@PMF.toMeasure.isProbabilityMeasure _ ⊤ _))
        (generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc) := by
  rw [spectralInfMutualInfo₂_def]
  exact spectralInfMutualInfo_coe_eq_pLiminf (effectiveChannel₂ W X₁_proc) X₂_proc

/-- Achievable rate rectangle $\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$ determined
by an independent input process pair (Section III.A, Theorem 1, eqs. (9)–(10),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:328-338`). -/
def achievableRect {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) : Set (ℝ × ℝ) :=
  {R | (0 ≤ R.1 ∧ R.1 ≤ spectralInfMutualInfo₁ W X₁_proc X₂_proc) ∧
    (0 ≤ R.2 ∧ R.2 ≤ spectralInfMutualInfo₂ W X₁_proc X₂_proc)}

/-- Membership characterization for `achievableRect`. -/
@[simp] theorem mem_achievableRect_iff {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) (R : ℝ × ℝ) :
    R ∈ achievableRect W X₁_proc X₂_proc ↔
      (0 ≤ R.1 ∧ R.1 ≤ spectralInfMutualInfo₁ W X₁_proc X₂_proc) ∧
      (0 ≤ R.2 ∧ R.2 ≤ spectralInfMutualInfo₂ W X₁_proc X₂_proc) := by rfl

end InputProcessesAndMutualInfo

end Papers.arxiv_1310_1536
