module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Yutong Chen, Dustin G.
   Mixon, "Phase retrieval from power spectra of masked signals", arXiv:1303.4458 (v1),
   https://arxiv.org/abs/1303.4458. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1303_4458.ConcentrationBounds
public import Papers.arxiv_1303_4458.LowerBoundAndOperators
public import Papers.arxiv_1303_4458.PolarizationAndFrames

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Spectral Gap Guarantee and $\mathcal{O}(\log M)$ Injective Fourier Masks (`Theorems 9 & 10`)

This module combines the polarization recovery framework (`PolarizationAndFrames`), spectral
graph expansion (`SpectralConnectivity` and `MaskGraphSpectrum`), and concentration bounds
(`ConcentrationBounds`) to prove the main theorems of Bandeira, Chen, and Mixon
(`arXiv:1303.4458v1`):
- `Theorem 9`: for $c \ge 4$ and $A = (B \cup (-B))
  \setminus \{0\}$ with $B \subseteq \mathbb{Z}_M$ drawn with independent $\mathrm{Bernoulli}(
  \frac{c \log M}{M})$ entries, $\mathrm{spg}(G(K, A)) \ge 1 - \frac{6}{\sqrt{c}}$ with high
  probability.
- `Theorem 10`: taking $K = 12$ and $c = 144$, the ensemble of
  at most $2 \cdot 10^5 \log M$ Fourier masks $\{D_k\}_{k=0}^{K-1} \cup \{D_k + \omega^r E^a
  D_{k'}\}_{0 \le k' \le k < K,\, 0 \le r \le 2,\, a \in A}$ lends injective intensity
  measurements up to global phase with high probability.

## Main declarations

- `spectralGap_symmetricMaskSet_ge_of_good_event`, `spectralGap_symmetricMaskSet_prob_bound`:
  deterministic and probabilistic spectral gap guarantees $\mathrm{spg}(G(K, A)) \ge 1 -
  \frac{6}{\sqrt{c}}$ (`Theorem 9` / `\label{theorem.bound on spectral gap}`).
- `hasInjectiveIntensities_and_card_le_of_good_event`,
  `hasInjectiveIntensities_deterministicMaskFreq_of_good_event`, `main_result_prob_bound`,
  `main_result_deterministicMaskFreq_prob_bound`: main $\mathcal{O}(\log M)$ injective Fourier
  mask ensemble theorems (`Theorem 10` / `\label{theorem.main result}`).
- `nondegenerate_domain_sanity_witness`: concrete non-degenerate instantiation on $K = 2$,
  $M = 5$, $A = \{1, 4\} \subseteq \mathbb{Z}_5$ verifying joint satisfiability of all graph,
  frame, and spectral gap hypotheses.

## Source correspondence

From `FourierMasks.tex` (`arXiv:1303.4458v1`, Section 3):
- `Theorem 9` (`\label{theorem.bound on spectral gap}`, lines 427–451):
  `spectralGap_symmetricMaskSet_ge_of_good_event`, `spectralGap_symmetricMaskSet_prob_bound`.
- `Theorem 10` (`\label{theorem.main result}`, lines 455–498):
  `hasInjectiveIntensities_and_card_le_of_good_event`,
  `hasInjectiveIntensities_deterministicMaskFreq_of_good_event`, `main_result_prob_bound`,
  `main_result_deterministicMaskFreq_prob_bound`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ProbabilityTheory Matrix

namespace Papers.arxiv_1303_4458

/-! ### 1. Spectral Gap Bound for Random Symmetric Mask Sets (`Theorem 9`) -/

section SpectralGapBound

/-- Deterministic bridge for **Theorem 9**: whenever $B \subseteq \mathbb{Z}_M$ satisfies
$B \cap (-B) = \emptyset$, $0 \notin B$, $|B| \ge \frac{1}{2} c \log M$, and
$\|B\|_u \le 3 \sqrt{c} \frac{\log M}{M}$, the mask graph $G(K, A)$ with
$A = (B \cup (-B)) \setminus \{0\}$ has spectral gap
$\mathrm{spg}(G(K, A)) \ge 1 - \frac{6}{\sqrt{c}}$. -/
theorem spectralGap_symmetricMaskSet_ge_of_good_event
    {K M : ℕ} (hK : 1 ≤ K) [NeZero M] (hM : 2 ≤ M) {c : ℝ} (hc : 0 < c)
    {B : Finset (ZMod M)}
    (hdisj : Disjoint B (B.image Neg.neg))
    (h0 : (0 : ZMod M) ∉ B)
    (hcard_lo : (1 / 2 : ℝ) * c * Real.log (M : ℝ) ≤ (B.card : ℝ))
    (hbias : fourierBias B ≤ 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)))
    [DecidableRel (maskGraph K M (symmetricMaskSet B)
      (zero_notMem_symmetricMaskSet B) (fun _ ha ↦ neg_mem_symmetricMaskSet B ha)).Adj] :
    1 - 6 / Real.sqrt c ≤
      spectralGap (maskGraph K M (symmetricMaskSet B)
        (zero_notMem_symmetricMaskSet B) (fun _ ha ↦ neg_mem_symmetricMaskSet B ha))
        (K * (symmetricMaskSet B).card) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    have h1 : 0 < (1 / 2 : ℝ) * c * Real.log (M : ℝ) := by positivity
    linarith
  have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_pos)
  have hA_card : ((symmetricMaskSet B).card : ℝ) = 2 * (B.card : ℝ) := by
    exact_mod_cast card_symmetricMaskSet_eq_two_mul hdisj h0
  have hA_ne : (symmetricMaskSet B).Nonempty := by
    rw [← Finset.card_pos]
    have hA_pos : (0 : ℝ) < ((symmetricMaskSet B).card : ℝ) := by linarith
    exact Nat.cast_pos.mp hA_pos
  have hKM : 1 < K * M := by nlinarith
  rw [spectralGap_maskGraph hK hKM (symmetricMaskSet B) hA_ne
    (zero_notMem_symmetricMaskSet B) (fun _ ha ↦ neg_mem_symmetricMaskSet B ha)]
  have hbias_A : fourierBias (symmetricMaskSet B) ≤ 2 * fourierBias B :=
    fourierBias_symmetricMaskSet_le_two_mul hdisj h0
  have hterm1 : (M : ℝ) / ((symmetricMaskSet B).card : ℝ) * fourierBias (symmetricMaskSet B) ≤
      (M : ℝ) / (B.card : ℝ) * fourierBias B := by
    rw [hA_card]
    have h1 : (M : ℝ) / (2 * (B.card : ℝ)) * fourierBias (symmetricMaskSet B) ≤
        (M : ℝ) / (2 * (B.card : ℝ)) * (2 * fourierBias B) :=
      mul_le_mul_of_nonneg_left hbias_A (by positivity)
    have h2 : (M : ℝ) / (2 * (B.card : ℝ)) * (2 * fourierBias B) =
        (M : ℝ) / (B.card : ℝ) * fourierBias B := by
      field_simp [hB_pos.ne']
    linarith
  have hterm2 : (M : ℝ) / (B.card : ℝ) * fourierBias B ≤
      (M : ℝ) / ((1 / 2 : ℝ) * c * Real.log (M : ℝ)) *
        (3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ))) := by
    have hinv : (M : ℝ) / (B.card : ℝ) ≤ (M : ℝ) / ((1 / 2 : ℝ) * c * Real.log (M : ℝ)) :=
      div_le_div_of_nonneg_left (le_of_lt hM_pos) (by positivity) hcard_lo
    calc (M : ℝ) / (B.card : ℝ) * fourierBias B
        ≤ (M : ℝ) / (B.card : ℝ) * (3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hbias (by positivity)
      _ ≤ (M : ℝ) / ((1 / 2 : ℝ) * c * Real.log (M : ℝ)) *
            (3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
  have hterm3 : (M : ℝ) / ((1 / 2 : ℝ) * c * Real.log (M : ℝ)) *
      (3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ))) = 6 / Real.sqrt c := by
    have hcsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (le_of_lt hc)
    rw [eq_div_iff hsqrtc_pos.ne']
    field_simp [hM_pos.ne', hlog_pos.ne', hc.ne']
    linarith
  linarith

/-- **Theorem 9**: for $c \ge 4$ and independent
Bernoulli indicators $\mathbf{1}_{m \in B}$ with mean $p = \frac{c \log M}{M} \le 1$, the mask
graph $G(K, A)$ with $A = (B \cup (-B)) \setminus \{0\}$ fails to satisfy
$\mathrm{spg}(G(K, A)) \ge 1 - \frac{6}{\sqrt{c}}$ with probability at most
$(M p^2 + 3 p + 2 e^{-(c \log M)/12}) + 4 \max\{M^{-1/8}, M^{1 - 3\sqrt{c}/(4\sqrt{2})}\}$. -/
theorem spectralGap_symmetricMaskSet_prob_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K M : ℕ} (hK : 1 ≤ K) [NeZero M] (hM : 2 ≤ M) {c : ℝ} (hc : 4 ≤ c)
    (B : Ω → Finset (ZMod M))
    (hB_meas : ∀ m : ZMod M, Measurable fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0)
    (hB_indep : ProbabilityTheory.iIndepFun
      (fun (m : ZMod M) (ω : Ω) ↦ if m ∈ B ω then (1 : ℝ) else 0) μ)
    (hB_mean : ∀ m : ZMod M,
      μ[fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0] = c * Real.log (M : ℝ) / (M : ℝ))
    (hp_le : c * Real.log (M : ℝ) / (M : ℝ) ≤ 1)
    [∀ ω, DecidableRel (maskGraph K M (symmetricMaskSet (B ω))
      (zero_notMem_symmetricMaskSet (B ω))
      (fun _ ha ↦ neg_mem_symmetricMaskSet (B ω) ha)).Adj] :
    let p : ℝ := c * Real.log (M : ℝ) / (M : ℝ)
    μ.real {ω | spectralGap (maskGraph K M (symmetricMaskSet (B ω))
        (zero_notMem_symmetricMaskSet (B ω)) (fun _ ha ↦ neg_mem_symmetricMaskSet (B ω) ha))
        (K * (symmetricMaskSet (B ω)).card) < 1 - 6 / Real.sqrt c} ≤
      ((M : ℝ) * p ^ 2 + 3 * p + 2 * Real.exp (-c * Real.log (M : ℝ) / 12)) +
        4 * max ((M : ℝ) ^ (-(1 / 8 : ℝ)))
          ((M : ℝ) ^ (1 - 3 * Real.sqrt c / (4 * Real.sqrt 2))) := by
  intro p
  have hc_pos : 0 < c := by linarith
  let E₁ : Set Ω := {ω | ¬ (Disjoint (B ω) ((B ω).image Neg.neg) ∧ (0 : ZMod M) ∉ B ω ∧
    (1 / 2 : ℝ) * c * Real.log (M : ℝ) ≤ ((B ω).card : ℝ) ∧
      ((B ω).card : ℝ) ≤ (3 / 2 : ℝ) * c * Real.log (M : ℝ))}
  let E₂ : Set Ω := {ω | 3 * Real.sqrt c * (Real.log (M : ℝ) / (M : ℝ)) < fourierBias (B ω)}
  have hsub :
      {ω | spectralGap (maskGraph K M (symmetricMaskSet (B ω))
        (zero_notMem_symmetricMaskSet (B ω)) (fun _ ha ↦ neg_mem_symmetricMaskSet (B ω) ha))
        (K * (symmetricMaskSet (B ω)).card) < 1 - 6 / Real.sqrt c} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, E₁, E₂] at hω ⊢
    by_cases h1 : Disjoint (B ω) ((B ω).image Neg.neg) ∧ (0 : ZMod M) ∉ B ω ∧
      (1 / 2 : ℝ) * c * Real.log (M : ℝ) ≤ ((B ω).card : ℝ) ∧
        ((B ω).card : ℝ) ≤ (3 / 2 : ℝ) * c * Real.log (M : ℝ)
    · right
      by_contra h2
      push Not at h2
      have hspg := spectralGap_symmetricMaskSet_ge_of_good_event hK hM hc_pos h1.1 h1.2.1
        h1.2.2.1 h2
      linarith
    · exact Or.inl h1
  have hb1 := noCollisions_prob_bound hM hc_pos B hB_meas hB_indep hB_mean hp_le
  have hb2 := fourierBias_le_three_mul_sqrt_prob_bound hM hc B hB_meas hB_indep hB_mean hp_le
  calc μ.real {ω | spectralGap (maskGraph K M (symmetricMaskSet (B ω))
        (zero_notMem_symmetricMaskSet (B ω)) (fun _ ha ↦ neg_mem_symmetricMaskSet (B ω) ha))
        (K * (symmetricMaskSet (B ω)).card) < 1 - 6 / Real.sqrt c}
      ≤ μ.real (E₁ ∪ E₂) := measureReal_mono hsub
    _ ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ ((M : ℝ) * p ^ 2 + 3 * p + 2 * Real.exp (-c * Real.log (M : ℝ) / 12)) +
          4 * max ((M : ℝ) ^ (-(1 / 8 : ℝ)))
            ((M : ℝ) ^ (1 - 3 * Real.sqrt c / (4 * Real.sqrt 2))) := add_le_add hb1 hb2

end SpectralGapBound

/-! ### 2. Main $\mathcal{O}(\log M)$ Injective Fourier Mask Theorem (`Theorem 10`) -/

section MainResult

/-- Deterministic core of **Theorem 10**: with $K = 12$ and $c = 144$, for any full-spark
vertex-mask generator $\alpha : \mathrm{Fin}\,12 \to \mathbb{C}$ and any subset
$B \subseteq \mathbb{Z}_M$ satisfying the high-probability conditions of Lemmas 6 and 8, the
symmetric set $A = (B \cup (-B)) \setminus \{0\}$ yields a masked-DFT ensemble
`maskEnsemble 12 M α A` of cardinality at most $2 \cdot 10^5 \log M$ that lends injective
intensity measurements up to global phase. -/
theorem hasInjectiveIntensities_and_card_le_of_good_event
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) {α : Fin 12 → ℂ}
    (hspark : (vertexFrame 12 M α).IsFullSpark)
    {B : Finset (ZMod M)}
    (hdisj : Disjoint B (B.image Neg.neg))
    (h0 : (0 : ZMod M) ∉ B)
    (hcard_lo : (1 / 2 : ℝ) * 144 * Real.log (M : ℝ) ≤ (B.card : ℝ))
    (hcard_hi : (B.card : ℝ) ≤ (3 / 2 : ℝ) * 144 * Real.log (M : ℝ))
    (hbias : fourierBias B ≤ 3 * Real.sqrt 144 * (Real.log (M : ℝ) / (M : ℝ))) :
    HasInjectiveIntensities (maskEnsemble 12 M α (symmetricMaskSet B)) ∧
      ((maskEnsemble 12 M α (symmetricMaskSet B)).card : ℝ) ≤
        2 * (10 : ℝ) ^ 5 * Real.log (M : ℝ) := by
  classical
  let A : Finset (ZMod M) := symmetricMaskSet B
  let G := maskGraph 12 M A (zero_notMem_symmetricMaskSet B)
    (fun _ ha ↦ neg_mem_symmetricMaskSet B ha)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hsqrt144 : Real.sqrt 144 = 12 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hspg_ge : (1 / 2 : ℝ) ≤ spectralGap G (12 * A.card) := by
    have hspg := spectralGap_symmetricMaskSet_ge_of_good_event (K := 12) (by norm_num) hM
      (by norm_num : (0 : ℝ) < 144) hdisj h0 hcard_lo hbias
    rw [hsqrt144] at hspg
    linarith
  have hspg_pos : 0 < spectralGap G (12 * A.card) := by linarith
  have hreg : G.IsRegularOfDegree (12 * A.card) :=
    isRegularOfDegree_maskGraph 12 M A (zero_notMem_symmetricMaskSet B)
      (fun _ ha ↦ neg_mem_symmetricMaskSet B ha)
  refine ⟨?_, ?_⟩
  · refine hasInjectiveIntensities_maskEnsemble_of_isFullSpark (by norm_num) hspark
      (zero_notMem_symmetricMaskSet B) (fun _ ha ↦ neg_mem_symmetricMaskSet B ha) fun x hx ↦ ?_
    let Z : Finset (Fin 12 × ZMod M) :=
      Finset.univ.filter fun p : Fin 12 × ZMod M ↦
        signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2) = 0
    have hZ_lt : Z.card < M := by
      have hlt := orthogonal_vertex_card_lt_of_isFullSpark (vertexFrame 12 M α) hspark hx
      have heq : Z = Finset.univ.filter fun p : Fin 12 × ZMod M ↦
          signalInner x (fun m' : ZMod M ↦ vertexFrame 12 M α ⟨m'.val, ZMod.val_lt m'⟩ p) = 0 := by
        ext p
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcol : (fun m' : ZMod M ↦ vertexFrame 12 M α ⟨m'.val, ZMod.val_lt m'⟩ p) =
            diagMask M (α p.1) *ᵥ sinusoid M p.2 := by
          ext m'
          rw [vertexFrame_def, Matrix.of_apply, ZMod.natCast_zmod_val]
        rw [hcol]
      rwa [heq]
    have hV_card : Fintype.card (Fin 12 × ZMod M) = 12 * M := by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have hZ_le : (Z.card : ℝ) ≤ (1 / 12 : ℝ) * (Fintype.card (Fin 12 × ZMod M) : ℝ) := by
      rw [hV_card]
      push_cast
      have hZM : (Z.card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt hZ_lt)
      linarith
    have heps_le : (1 / 12 : ℝ) ≤ spectralGap G (12 * A.card) / 6 := by linarith
    have hcomp_ge : (M : ℝ) ≤
        (1 - 2 * (1 / 12 : ℝ) / spectralGap G (12 * A.card)) *
          (Fintype.card (Fin 12 × ZMod M) : ℝ) := by
      rw [hV_card]
      push_cast
      have hdiv_le : 2 * (1 / 12 : ℝ) / spectralGap G (12 * A.card) ≤ 1 / 3 := by
        rw [div_le_iff₀ hspg_pos]
        linarith
      nlinarith
    have hgt1 : 1 < (1 - 2 * (1 / 12 : ℝ) / spectralGap G (12 * A.card)) *
        (Fintype.card (Fin 12 × ZMod M) : ℝ) := by
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    obtain ⟨C, hC⟩ := exists_induce_connectedComponent_natCard_ge_of_card_le G hreg
      (by norm_num) heps_le hspg_pos Z hZ_le hgt1
    have hset_eq : {p : Fin 12 × ZMod M |
        signalInner x (diagMask M (α p.1) *ᵥ sinusoid M p.2) ≠ 0} =
        {p : Fin 12 × ZMod M | p ∉ Z} := by
      ext p
      simp [Z]
    have hMC : (M : ℝ) ≤ (Nat.card C : ℝ) := le_trans hcomp_ge hC
    have hMC_nat : M ≤ Nat.card C := Nat.cast_le.mp hMC
    rw [hset_eq]
    exact ⟨C, hMC_nat⟩
  · have hA_card : (A.card : ℝ) = 2 * (B.card : ℝ) := by
      exact_mod_cast card_symmetricMaskSet_eq_two_mul hdisj h0
    have hens_le := card_maskEnsemble_le 12 M α A
    have hens_real : ((maskEnsemble 12 M α A).card : ℝ) ≤
        (12 + 3 * Nat.choose 13 2 * A.card : ℕ) := Nat.cast_le.mpr hens_le
    have hchoose : Nat.choose 13 2 = 78 := by decide
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (M : ℝ) := by
      have hlogM : Real.log 2 ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hM)
      have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    push_cast at hens_real
    rw [hchoose, hA_card] at hens_real
    norm_num at hens_real
    change ((maskEnsemble 12 M α A).card : ℝ) ≤ 2 * (10 : ℝ) ^ 5 * Real.log (M : ℝ)
    linarith

/-- Deterministic specialization of **Theorem 10** using the explicit deterministic full-spark
generators $\alpha_k = e^{2\pi i k / (12 M)}$ (`deterministicMaskFreq 12 M`). -/
theorem hasInjectiveIntensities_deterministicMaskFreq_of_good_event
    {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {B : Finset (ZMod M)}
    (hdisj : Disjoint B (B.image Neg.neg))
    (h0 : (0 : ZMod M) ∉ B)
    (hcard_lo : (1 / 2 : ℝ) * 144 * Real.log (M : ℝ) ≤ (B.card : ℝ))
    (hcard_hi : (B.card : ℝ) ≤ (3 / 2 : ℝ) * 144 * Real.log (M : ℝ))
    (hbias : fourierBias B ≤ 3 * Real.sqrt 144 * (Real.log (M : ℝ) / (M : ℝ))) :
    HasInjectiveIntensities
        (maskEnsemble 12 M (deterministicMaskFreq 12 M) (symmetricMaskSet B)) ∧
      ((maskEnsemble 12 M (deterministicMaskFreq 12 M) (symmetricMaskSet B)).card : ℝ) ≤
        2 * (10 : ℝ) ^ 5 * Real.log (M : ℝ) :=
  hasInjectiveIntensities_and_card_le_of_good_event hM
    (isFullSpark_vertexFrame_deterministicMaskFreq (by norm_num)) hdisj h0 hcard_lo hcard_hi hbias

/-- **Theorem 10**: take $K = 12$ and $c = 144$, suppose the
entries of $\mathbf{1}_B$ are independent Bernoulli random variables with mean
$p = \frac{144 \log M}{M} \le 1$, and set $A = (B \cup (-B)) \setminus \{0\}$. For any
full-spark vertex-mask generator $\alpha : \mathrm{Fin}\,12 \to \mathbb{C}$, the probability that
the ensemble `maskEnsemble 12 M α A` fails either to have at most $2 \cdot 10^5 \log M$ masks or
to lend injective intensity measurements up to global phase is at most
$(M p^2 + 3 p + 2 e^{-(144 \log M)/12}) + 4 \max\{M^{-1/8}, M^{1 - 3\sqrt{144}/(4\sqrt{2})}\}$. -/
theorem main_result_prob_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} [NeZero M] (hM : 2 ≤ M) {α : Fin 12 → ℂ}
    (hspark : (vertexFrame 12 M α).IsFullSpark)
    (B : Ω → Finset (ZMod M))
    (hB_meas : ∀ m : ZMod M, Measurable fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0)
    (hB_indep : ProbabilityTheory.iIndepFun
      (fun (m : ZMod M) (ω : Ω) ↦ if m ∈ B ω then (1 : ℝ) else 0) μ)
    (hB_mean : ∀ m : ZMod M,
      μ[fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0] = 144 * Real.log (M : ℝ) / (M : ℝ))
    (hp_le : 144 * Real.log (M : ℝ) / (M : ℝ) ≤ 1) :
    let p : ℝ := 144 * Real.log (M : ℝ) / (M : ℝ)
    μ.real {ω | ¬ (HasInjectiveIntensities (maskEnsemble 12 M α (symmetricMaskSet (B ω))) ∧
      ((maskEnsemble 12 M α (symmetricMaskSet (B ω))).card : ℝ) ≤
        2 * (10 : ℝ) ^ 5 * Real.log (M : ℝ))} ≤
      ((M : ℝ) * p ^ 2 + 3 * p + 2 * Real.exp (-144 * Real.log (M : ℝ) / 12)) +
        4 * max ((M : ℝ) ^ (-(1 / 8 : ℝ)))
          ((M : ℝ) ^ (1 - 3 * Real.sqrt 144 / (4 * Real.sqrt 2))) := by
  intro p
  let E₁ : Set Ω := {ω | ¬ (Disjoint (B ω) ((B ω).image Neg.neg) ∧ (0 : ZMod M) ∉ B ω ∧
    (1 / 2 : ℝ) * 144 * Real.log (M : ℝ) ≤ ((B ω).card : ℝ) ∧
      ((B ω).card : ℝ) ≤ (3 / 2 : ℝ) * 144 * Real.log (M : ℝ))}
  let E₂ : Set Ω := {ω | 3 * Real.sqrt 144 * (Real.log (M : ℝ) / (M : ℝ)) < fourierBias (B ω)}
  have hsub :
      {ω | ¬ (HasInjectiveIntensities (maskEnsemble 12 M α (symmetricMaskSet (B ω))) ∧
        ((maskEnsemble 12 M α (symmetricMaskSet (B ω))).card : ℝ) ≤
          2 * (10 : ℝ) ^ 5 * Real.log (M : ℝ))} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, E₁, E₂] at hω ⊢
    by_cases h1 : Disjoint (B ω) ((B ω).image Neg.neg) ∧ (0 : ZMod M) ∉ B ω ∧
      (1 / 2 : ℝ) * 144 * Real.log (M : ℝ) ≤ ((B ω).card : ℝ) ∧
        ((B ω).card : ℝ) ≤ (3 / 2 : ℝ) * 144 * Real.log (M : ℝ)
    · right
      by_contra h2
      push Not at h2
      exact hω (hasInjectiveIntensities_and_card_le_of_good_event hM hspark h1.1 h1.2.1
        h1.2.2.1 h1.2.2.2 h2)
    · exact Or.inl h1
  have hb1 := noCollisions_prob_bound hM (by norm_num : (0 : ℝ) < 144) B hB_meas hB_indep
    hB_mean hp_le
  have hb2 := fourierBias_le_three_mul_sqrt_prob_bound hM (by norm_num : (4 : ℝ) ≤ 144) B
    hB_meas hB_indep hB_mean hp_le
  calc μ.real {ω | ¬ (HasInjectiveIntensities (maskEnsemble 12 M α (symmetricMaskSet (B ω))) ∧
        ((maskEnsemble 12 M α (symmetricMaskSet (B ω))).card : ℝ) ≤
          2 * (10 : ℝ) ^ 5 * Real.log (M : ℝ))}
      ≤ μ.real (E₁ ∪ E₂) := measureReal_mono hsub
    _ ≤ μ.real E₁ + μ.real E₂ := measureReal_union_le E₁ E₂
    _ ≤ ((M : ℝ) * p ^ 2 + 3 * p + 2 * Real.exp (-144 * Real.log (M : ℝ) / 12)) +
          4 * max ((M : ℝ) ^ (-(1 / 8 : ℝ)))
            ((M : ℝ) ^ (1 - 3 * Real.sqrt 144 / (4 * Real.sqrt 2))) := add_le_add hb1 hb2

/-- **Theorem 10 with deterministic full-spark vertex masks**:
specialization of `main_result_prob_bound` to $\alpha_k = e^{2\pi i k / (12 M)}$. -/
theorem main_result_deterministicMaskFreq_prob_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    (B : Ω → Finset (ZMod M))
    (hB_meas : ∀ m : ZMod M, Measurable fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0)
    (hB_indep : ProbabilityTheory.iIndepFun
      (fun (m : ZMod M) (ω : Ω) ↦ if m ∈ B ω then (1 : ℝ) else 0) μ)
    (hB_mean : ∀ m : ZMod M,
      μ[fun ω ↦ if m ∈ B ω then (1 : ℝ) else 0] = 144 * Real.log (M : ℝ) / (M : ℝ))
    (hp_le : 144 * Real.log (M : ℝ) / (M : ℝ) ≤ 1) :
    let p : ℝ := 144 * Real.log (M : ℝ) / (M : ℝ)
    μ.real {ω | ¬ (HasInjectiveIntensities
        (maskEnsemble 12 M (deterministicMaskFreq 12 M) (symmetricMaskSet (B ω))) ∧
      ((maskEnsemble 12 M (deterministicMaskFreq 12 M) (symmetricMaskSet (B ω))).card : ℝ) ≤
        2 * (10 : ℝ) ^ 5 * Real.log (M : ℝ))} ≤
      ((M : ℝ) * p ^ 2 + 3 * p + 2 * Real.exp (-144 * Real.log (M : ℝ) / 12)) +
        4 * max ((M : ℝ) ^ (-(1 / 8 : ℝ)))
          ((M : ℝ) ^ (1 - 3 * Real.sqrt 144 / (4 * Real.sqrt 2))) :=
  main_result_prob_bound hM (isFullSpark_vertexFrame_deterministicMaskFreq (by norm_num))
    B hB_meas hB_indep hB_mean hp_le

end MainResult

/-! ### 3. Non-Degenerate Domain Sanity Witness -/

section SanityWitness

/-- Joint non-vacuity witness on the non-trivial group $\mathbb{Z}_5$ with $K = 2$ masks,
deterministic full-spark generators $\alpha_k = e^{2\pi i k / 10}$, and symmetric zero-free
generator set $A = \{1, 4\} = \mathrm{symmetricMaskSet}(\{1\})$: the vertex frame is full spark,
the mask graph $G(2, A)$ is $4$-regular with exact spectral gap $1 - \frac{5}{2}\|A\|_u$, and
the mask ensemble has cardinality at most $20$. -/
theorem nondegenerate_domain_sanity_witness :
    let B : Finset (ZMod 5) := {1}
    let A : Finset (ZMod 5) := symmetricMaskSet B
    let α : Fin 2 → ℂ := deterministicMaskFreq 2 5
    (vertexFrame 2 5 α).IsFullSpark ∧
      A.Nonempty ∧
      (maskGraph 2 5 A (zero_notMem_symmetricMaskSet B)
        (fun _ ha ↦ neg_mem_symmetricMaskSet B ha)).IsRegularOfDegree 4 ∧
      spectralGap (maskGraph 2 5 A (zero_notMem_symmetricMaskSet B)
        (fun _ ha ↦ neg_mem_symmetricMaskSet B ha)) 4 = 1 - (5 / 2 : ℝ) * fourierBias A ∧
      (maskEnsemble 2 5 α A).card ≤ 20 := by
  classical
  dsimp only
  have hB_disj : Disjoint ({1} : Finset (ZMod 5)) (({1} : Finset (ZMod 5)).image Neg.neg) := by
    decide
  have hB_zero : (0 : ZMod 5) ∉ ({1} : Finset (ZMod 5)) := by decide
  have hA_card : (symmetricMaskSet ({1} : Finset (ZMod 5))).card = 2 := by
    rw [card_symmetricMaskSet_eq_two_mul hB_disj hB_zero]
    decide
  have hA_ne : (symmetricMaskSet ({1} : Finset (ZMod 5))).Nonempty :=
    Finset.card_pos.mp (by omega)
  refine ⟨isFullSpark_vertexFrame_deterministicMaskFreq (by norm_num), hA_ne, ?_, ?_, ?_⟩
  · have hreg := isRegularOfDegree_maskGraph 2 5
      (symmetricMaskSet ({1} : Finset (ZMod 5)))
      (zero_notMem_symmetricMaskSet _) (fun _ ha ↦ neg_mem_symmetricMaskSet _ ha)
    rwa [hA_card] at hreg
  · have hspg := spectralGap_maskGraph (K := 2) (M := 5) (by norm_num) (by norm_num)
      (symmetricMaskSet ({1} : Finset (ZMod 5))) hA_ne
      (zero_notMem_symmetricMaskSet _) (fun _ ha ↦ neg_mem_symmetricMaskSet _ ha)
    rw [hA_card] at hspg
    simpa [Nat.cast_ofNat] using hspg
  · calc (maskEnsemble 2 5 (deterministicMaskFreq 2 5)
          (symmetricMaskSet ({1} : Finset (ZMod 5)))).card
        ≤ 2 + 3 * Nat.choose 3 2 * (symmetricMaskSet ({1} : Finset (ZMod 5))).card :=
          card_maskEnsemble_le 2 5 _ _
      _ = 20 := by rw [hA_card]; decide

end SanityWitness

end Papers.arxiv_1303_4458
