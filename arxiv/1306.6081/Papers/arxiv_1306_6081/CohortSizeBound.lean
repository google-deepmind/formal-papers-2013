module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh,
   "An improvement of the Beck-Fiala theorem", arXiv:1306.6081v1 (2013-06-25),
   https://arxiv.org/abs/1306.6081. Original paper copyright (c) 2013 Boris Bukh,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   legalcode: https://creativecommons.org/licenses/by/3.0/legalcode), provided without
   warranties (Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_1306_6081.Correctness

/-!
# Cohort and General-Pool Floating-Size Bounds (`arXiv:1306.6081v1`)

This module formalizes the first part of Section 5 (`\label{sec:newcohort}`) of Boris Bukh's paper
*An improvement of the Beck-Fiala theorem* (`arXiv:1306.6081v1`, 2013-06-25): assuming invariants
`1`–`14` and that Steps 4–8 cannot be executed, each cohort $\mathcal{C}_i$ satisfies
$d(|\mathcal{C}_i| - |M_i|) < W + \sum_{S \in \mathcal{C}_i} (\mathrm{Sz}(S) - 1)$, and summing
across all cohorts and double-counting vertex degrees bounds the general-pool excess
$\sum_{S \in \mathcal{G}} (\mathrm{Sz}(S) - d) \le 0$ (strictly negative whenever cohorts exist).

## Main declarations

- `Papers.«arxiv-1306.6081».sixteen_logStar_lt_of_twelve_le`: $16 \log^* d < d$ when
  $12 \le \log^* d$.
- `Papers.«arxiv-1306.6081».cohort_sz_sub_one_gt`: `\label{lem:cohortconstr}`,
  $d(|\mathcal{C}_i| - |M_i|) < W + \sum_{S \in \mathcal{C}_i} (\mathrm{Sz}(S) - 1)$.
- `Papers.«arxiv-1306.6081».sum_floatSize_sub_le_zero`: `\label{lem:Gszbnd}`,
  $\sum_{S \in \mathcal{G}} (\mathrm{Sz}(S) - d) \le 0$.
- `Papers.«arxiv-1306.6081».sum_floatSize_sub_lt_zero_of_cohorts_ne_nil`: strict inequality in
  `\label{lem:Gszbnd}` when `st.cohorts ≠ []`.

## Source correspondence

From `bf2.tex`:
- Section 5 (`\label{sec:newcohort}`, lines 951–1024): `\label{lem:cohortconstr}` and
  `\label{lem:Gszbnd}`.

## Formalization notes

See `README.md#formalization-notes`: Lemma `lem:cohortconstr` uses the repaired standing
threshold $12 \le \log^* d$ (for `(4h)`) and the repaired $(1 - \alpha/2) R_D$ scaling in
Invariants `12`–`13` together with the factor $(1 - \gamma)$ in `cohort_other_chi_bound`.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section CohortSizeBound

variable {X : Type*}

/-- Under `12 ≤ logStar d`, `16 * logStar d < d`. -/
lemma sixteen_logStar_lt_of_twelve_le {d : ℕ} (hd : 12 ≤ logStar d) :
    16 * logStar d < d := by
  have h1 := const_ineq_a (logStar d) (logStar d - 1)
  have h2 := sixteen_tw_lt_d hd
  omega

private lemma sum_range_two_pow (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 : ℝ) ^ i) = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

private lemma cohort_matched_partition [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {delta : ℕ} (hwf : st.WellFormed F delta)
    {C : Cohort X} (hC : C ∈ st.cohorts) [DecidablePred fun S ↦ C.isMatched S] :
    (C.sets.filter fun S ↦ C.isMatched S) = C.matching.biUnion Sym2.toFinset ∧
      (C.matching : Set (Sym2 (Finset X))).PairwiseDisjoint Sym2.toFinset ∧
      (C.sets.filter fun S ↦ C.isMatched S).card = 2 * C.matching.card := by
  have hdisj : (C.matching : Set (Sym2 (Finset X))).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    have hpw := hwf.matching_disjoint C hC he₁ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Sym2.mem_toFinset] at h1 h2
    exact Set.disjoint_left.mp hpw h1 h2
  have hpart : (C.sets.filter fun S ↦ C.isMatched S) = C.matching.biUnion Sym2.toFinset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Sym2.mem_toFinset, Cohort.isMatched_iff]
    constructor
    · rintro ⟨_, e, he, hSe⟩
      exact ⟨e, he, hSe⟩
    · rintro ⟨e, he, hSe⟩
      exact ⟨hwf.matching_mem_sets C hC e he S hSe, e, he, hSe⟩
  have hcard : (C.sets.filter fun S ↦ C.isMatched S).card = 2 * C.matching.card := by
    rw [hpart, Finset.card_biUnion hdisj]
    have htwo : ∀ e ∈ C.matching, e.toFinset.card = 2 := fun e he ↦
      Sym2.card_toFinset_of_not_isDiag _ (hwf.matching_non_diag C hC e he)
    rw [Finset.sum_congr rfl htwo]
    simp [mul_comm]
  exact ⟨hpart, hdisj, hcard⟩

private lemma matched_pair_sz_sub_one_ge [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d delta W : ℕ} (hinv : st.Invariants F d delta W)
    (h6 : ¬ CanStep6 st d) {C : Cohort X} (hC : C ∈ st.cohorts)
    {e : Sym2 (Finset X)} (he : e ∈ C.matching) :
    (d : ℝ) - ∑ S ∈ e.toFinset, (2 : ℝ) ^ (C.defeats S) + 1 ≤
      ∑ S ∈ e.toFinset, ((floatSize st.chi S : ℝ) - 1) := by
  have hnd := hinv.wf.matching_non_diag C hC e he
  obtain ⟨S, S', hne, hset⟩ := Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e hnd)
  have hSe : S ∈ e := Sym2.mem_toFinset.mp (hset ▸ Finset.mem_insert_self S {S'})
  have hS'e : S' ∈ e :=
    Sym2.mem_toFinset.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S'))
  have hnot : ¬ (floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) - 2 ≤ d) := by
    intro hle
    exact h6 (canStep6_iff.mpr ⟨C, hC, e, he, S, hSe, S', hS'e, hne, hle⟩)
  have h2pow : 2 ≤ 2 ^ (C.defeats S + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hnat : d + 1 + 2 ≤ floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) := by
    omega
  have hreal : (d : ℝ) + 1 + 2 ≤
      (floatSize st.chi S : ℝ) + (floatSize st.chi S' : ℝ) + (2 : ℝ) ^ (C.defeats S + 1) := by
    exact_mod_cast hnat
  have heqD : C.defeats S' = C.defeats S := (hinv.eq_matching C hC e he S hSe S' hS'e).symm
  rw [pow_succ'] at hreal
  rw [hset, Finset.sum_pair hne, Finset.sum_pair hne, heqD]
  linarith

private lemma unmatched_sz_sub_one_gt [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (h4 : ¬ CanStep4 st d (logStar d))
    {C : Cohort X} (hC : C ∈ st.cohorts) {S : Finset X} (hS : S ∈ C.sets)
    (hunm : ¬ C.isMatched S) :
    (d : ℝ) - (2 : ℝ) ^ (C.defeats S + 3) * (tw (logStar d) C.r : ℝ) <
      (floatSize st.chi S : ℝ) - 1 := by
  set delta := logStar d
  set D := C.defeats S with hD
  set r := C.r with hr
  have hdelta_pos : 1 ≤ delta := by omega
  have hdelta_le : delta ≤ d := by
    have h16 := sixteen_logStar_lt_of_twelve_le hd
    omega
  have hthmax : 2 * (d : ℝ) - (delta : ℝ) < thMax st.chi S := by
    by_contra! hle
    exact h4 (canStep4_iff.mpr ⟨C, hC, S, hS, hunm, hle⟩)
  have hone : thSigned C.sign st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) :=
    cohort_onesided_benign hinv hdelta_le hC hS
  have ha0 : 0 ≤ alphaConst := by rw [alphaConst_def]; norm_num
  have ha1 : alphaConst ≤ 1 := by rw [alphaConst_def]; norm_num
  have hother := cohort_other_chi_bound hinv hC hS ha0 ha1
  rw [← hD] at hother
  have hS_sub : ∀ x ∈ S, |st.chi x| ≤ 1 := fun x _ ↦ hinv.wf.chi_bound x
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp (hinv.wf.chi_bound C.banner)
  have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ D * (betaConst delta r : ℝ) := by positivity
  have hcomb : 2 * (floatSize st.chi S : ℝ) >
      2 * (d : ℝ) - (delta : ℝ) -
        (1 - alphaConst) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (D + 1)) -
        (2 : ℝ) ^ (D + 1) * (betaConst delta r : ℝ) * alphaConst -
        (2 : ℝ) ^ (D + 1) * (tw delta r : ℝ) +
        2 * (1 - alphaConst / 2) * (rConst delta D : ℝ) := by
    cases hsign : C.sign with
    | true =>
      rw [hsign, thSigned_true] at hone
      rw [hsign, signVal_true, one_mul, thSigned_true] at hother
      have hneg_gt : 2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S := by
        rw [thMax_def] at hthmax
        exact (lt_max_iff.mp hthmax).resolve_right (not_lt.mpr hone)
      have hfl := floatSum_le_floatSize hS_sub
      have hth_eq := thNeg_eq_floatSize_add_floatSum_sub st.chi S
      have hfree := hinv.coh_chi_free_pos C hC hsign S hS hunm
      rw [← hD, ← hr] at hfree
      have hb_mul : (2 : ℝ) ^ D * (betaConst delta r : ℝ) * (st.chi C.banner - 1 + alphaConst) ≤
          (2 : ℝ) ^ D * (betaConst delta r : ℝ) * alphaConst :=
        mul_le_mul_of_nonneg_left (by linarith) h2pow_pos
      have hpow_eq : (2 : ℝ) ^ (D + 1) = 2 * (2 : ℝ) ^ D := by rw [pow_succ']
      rw [hpow_eq] at hother ⊢
      rw [alphaConst_def] at hfree hother hb_mul ⊢
      linarith
    | false =>
      rw [hsign, thSigned_false] at hone
      rw [hsign, signVal_false, neg_one_mul, thSigned_false] at hother
      have hpos_gt : 2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S := by
        rw [thMax_def] at hthmax
        exact (lt_max_iff.mp hthmax).resolve_left (not_lt.mpr hone)
      have hfl := neg_floatSize_le_floatSum hS_sub
      have hth_eq := thPos_eq_floatSize_sub_floatSum_add st.chi S
      have hfree := hinv.coh_chi_free_neg C hC hsign S hS hunm
      rw [← hD, ← hr] at hfree
      have hb_mul : -((2 : ℝ) ^ D * (betaConst delta r : ℝ) * (st.chi C.banner + 1 - alphaConst)) ≤
          (2 : ℝ) ^ D * (betaConst delta r : ℝ) * alphaConst := by
        have h1 : -(st.chi C.banner + 1 - alphaConst) ≤ alphaConst := by linarith
        linarith [mul_le_mul_of_nonneg_left h1 h2pow_pos]
      have hpow_eq : (2 : ℝ) ^ (D + 1) = 2 * (2 : ℝ) ^ D := by rw [pow_succ']
      rw [hpow_eq] at hother ⊢
      rw [alphaConst_def] at hfree hother hb_mul ⊢
      linarith
  have hD_nonneg : (0 : ℝ) ≤ (7 / 4 : ℝ) * (D : ℝ) * (2 : ℝ) ^ D := by positivity
  have hexpand : -(delta : ℝ) - (1 - alphaConst) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (D + 1)) -
      (2 : ℝ) ^ (D + 1) * (betaConst delta r : ℝ) * alphaConst -
      (2 : ℝ) ^ (D + 1) * (tw delta r : ℝ) +
      2 * (1 - alphaConst / 2) * (rConst delta D : ℝ) =
      2 + (7 / 4 : ℝ) * (D : ℝ) * (2 : ℝ) ^ D -
        (2 : ℝ) ^ D * (2 + (7 / 4 : ℝ) * (delta : ℝ) +
          2 * (betaConst delta r : ℝ) * alphaConst + 2 * (tw delta r : ℝ)) := by
    simp only [rConst_def, alphaConst_def, pow_succ']
    push_cast
    ring
  have htw_pos : (1 : ℝ) ≤ (tw delta r : ℝ) := by exact_mod_cast tw_pos hdelta_pos r
  have hdelta_tw : (delta : ℝ) ≤ (tw delta r : ℝ) := by exact_mod_cast const_ineq_a delta r
  have hcoeff : 2 + (7 / 4 : ℝ) * (delta : ℝ) + 2 * (betaConst delta r : ℝ) * alphaConst +
      2 * (tw delta r : ℝ) ≤ 16 * (tw delta r : ℝ) := by
    rw [betaConst_def, alphaConst_def]
    push_cast
    linarith
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ D := by positivity
  have hmul : (2 : ℝ) ^ D * (2 + (7 / 4 : ℝ) * (delta : ℝ) +
      2 * (betaConst delta r : ℝ) * alphaConst + 2 * (tw delta r : ℝ)) ≤
      (2 : ℝ) ^ D * (16 * (tw delta r : ℝ)) :=
    mul_le_mul_of_nonneg_left hcoeff hpow_nonneg
  have hpow_shift : (2 : ℝ) ^ D * (16 * (tw delta r : ℝ)) =
      2 * ((2 : ℝ) ^ (D + 3) * (tw delta r : ℝ)) := by
    rw [pow_add]
    ring
  linarith

private lemma sum_unmatched_sz_sub_one_gt [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (h4 : ¬ CanStep4 st d (logStar d))
    (h7 : ¬ CanStep7 st) {C : Cohort X} (hC : C ∈ st.cohorts)
    [DecidablePred fun S ↦ ¬ C.isMatched S] :
    (d : ℝ) * ((C.sets.filter fun S ↦ ¬ C.isMatched S).card : ℝ) -
        (2 : ℝ) ^ (4 * tw (logStar d) C.r + 4) * (tw (logStar d) C.r : ℝ) <
      ∑ S ∈ C.sets.filter fun S ↦ ¬ C.isMatched S, ((floatSize st.chi S : ℝ) - 1) := by
  set delta := logStar d
  set L := 4 * tw delta C.r
  set U := C.sets.filter fun S ↦ ¬ C.isMatched S
  have hdelta_pos : 1 ≤ delta := by omega
  have htw_pos : (0 : ℝ) < (tw delta C.r : ℝ) := by
    exact_mod_cast tw_pos hdelta_pos C.r
  have hinj : Set.InjOn C.defeats (U : Set (Finset X)) := by
    intro S hS S' hS' heq
    by_contra hne
    obtain ⟨hSC, hunm⟩ := Finset.mem_filter.mp hS
    obtain ⟨hS'C, hunm'⟩ := Finset.mem_filter.mp hS'
    exact h7 (canStep7_iff.mpr ⟨C, hC, S, hSC, S', hS'C, hne, hunm, hunm', heq⟩)
  have hsub : U.image C.defeats ⊆ Finset.range (L + 1) := by
    intro k hk
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hinv.d_bound C hC S (Finset.mem_filter.mp hS).1))
  have herr_sum : ∑ S ∈ U, (2 : ℝ) ^ (C.defeats S + 3) * (tw delta C.r : ℝ) <
      (2 : ℝ) ^ (L + 4) * (tw delta C.r : ℝ) := by
    calc
      ∑ S ∈ U, (2 : ℝ) ^ (C.defeats S + 3) * (tw delta C.r : ℝ)
        = ∑ k ∈ U.image C.defeats, (2 : ℝ) ^ (k + 3) * (tw delta C.r : ℝ) := by
          rw [← Finset.sum_image (f := fun k ↦ (2 : ℝ) ^ (k + 3) * (tw delta C.r : ℝ))
            (fun S hS S' hS' ↦ hinj hS hS')]
      _ ≤ ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ (k + 3) * (tw delta C.r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = (∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ k) * (8 * (tw delta C.r : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_add]
          ring
      _ = ((2 : ℝ) ^ (L + 1) - 1) * (8 * (tw delta C.r : ℝ)) := by rw [sum_range_two_pow]
      _ < (2 : ℝ) ^ (L + 1) * (8 * (tw delta C.r : ℝ)) := by nlinarith
      _ = (2 : ℝ) ^ (L + 4) * (tw delta C.r : ℝ) := by
          rw [show L + 4 = (L + 1) + 3 by omega, pow_add]
          ring
  by_cases hU : U.Nonempty
  · have hlt : ∑ S ∈ U, ((d : ℝ) - (2 : ℝ) ^ (C.defeats S + 3) * (tw delta C.r : ℝ)) <
        ∑ S ∈ U, ((floatSize st.chi S : ℝ) - 1) := by
      refine Finset.sum_lt_sum_of_nonempty hU fun S hS ↦ ?_
      obtain ⟨hSC, hunm⟩ := Finset.mem_filter.mp hS
      exact unmatched_sz_sub_one_gt hd hinv h4 hC hSC hunm
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    rw [hU]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, Finset.sum_empty]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (L + 4) * (tw delta C.r : ℝ) := by positivity
    linarith

/-- **Lemma (`lem:cohortconstr`)**: under invariants `1`–`14`, `12 ≤ logStar d`, and the
negation of Steps 4, 6, and 7, each cohort `C ∈ st.cohorts` satisfies
`d * (C.sets.card - C.matching.card) < W + ∑ S ∈ C.sets, (floatSize st.chi S - 1)`. -/
theorem cohort_sz_sub_one_gt [DecidableEq X] {st : AlgoState X} {F : Finset (Finset X)}
    {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h4 : ¬ CanStep4 st d (logStar d)) (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st)
    {C : Cohort X} (hC : C ∈ st.cohorts) :
    (d : ℝ) * ((C.sets.card : ℝ) - (C.matching.card : ℝ)) <
      (cohortSize d : ℝ) + ∑ S ∈ C.sets, ((floatSize st.chi S : ℝ) - 1) := by
  classical
  set delta := logStar d
  set L := 4 * tw delta C.r
  set V := C.sets.filter fun S ↦ C.isMatched S
  set U := C.sets.filter fun S ↦ ¬ C.isMatched S
  obtain ⟨hpart, hdisj, hcardV⟩ := cohort_matched_partition hinv.wf hC
  have hcard_total : V.card + U.card = C.sets.card :=
    Finset.card_filter_add_card_filter_not (s := C.sets) (p := fun S ↦ C.isMatched S)
  have hsum_split : ∀ f : Finset X → ℝ,
      ∑ S ∈ C.sets, f S = (∑ S ∈ V, f S) + (∑ S ∈ U, f S) := by
    intro f
    have h := Finset.sum_filter_add_sum_filter_not (s := C.sets) (p := fun S ↦ C.isMatched S) f
    exact h.symm
  have hV_sum : ∀ f : Finset X → ℝ,
      ∑ S ∈ V, f S = ∑ e ∈ C.matching, ∑ S ∈ e.toFinset, f S := by
    intro f
    dsimp only [V]
    rw [hpart, Finset.sum_biUnion hdisj]
  have hmatched : (d : ℝ) * (C.matching.card : ℝ) - ∑ S ∈ V, (2 : ℝ) ^ (C.defeats S) +
      (C.matching.card : ℝ) ≤ ∑ S ∈ V, ((floatSize st.chi S : ℝ) - 1) := by
    have h1 : ∑ e ∈ C.matching, ((d : ℝ) - ∑ S ∈ e.toFinset, (2 : ℝ) ^ (C.defeats S) + 1) ≤
        ∑ e ∈ C.matching, ∑ S ∈ e.toFinset, ((floatSize st.chi S : ℝ) - 1) :=
      Finset.sum_le_sum fun e he ↦ matched_pair_sz_sub_one_ge hinv h6 hC he
    rw [← hV_sum (fun S ↦ (floatSize st.chi S : ℝ) - 1)] at h1
    have hsum_lhs : ∑ e ∈ C.matching,
        ((d : ℝ) - ∑ S ∈ e.toFinset, (2 : ℝ) ^ (C.defeats S) + 1) =
        (d : ℝ) * (C.matching.card : ℝ) - ∑ S ∈ V, (2 : ℝ) ^ (C.defeats S) +
          (C.matching.card : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← hV_sum (fun S ↦ (2 : ℝ) ^ (C.defeats S))]
      ring
    linarith
  have hunmatched := sum_unmatched_sz_sub_one_gt hd hinv h4 h7 hC
  have hcard_rel : (C.sets.card : ℝ) - (C.matching.card : ℝ) =
      (C.matching.card : ℝ) + (U.card : ℝ) := by
    have hnat : V.card = 2 * C.matching.card := hcardV
    have h1 : (V.card : ℝ) + (U.card : ℝ) = (C.sets.card : ℝ) := by exact_mod_cast hcard_total
    have h2 : (V.card : ℝ) = 2 * (C.matching.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hcomb : (d : ℝ) * ((C.sets.card : ℝ) - (C.matching.card : ℝ)) -
      ∑ S ∈ V, (2 : ℝ) ^ (C.defeats S) + (C.matching.card : ℝ) -
      (2 : ℝ) ^ (L + 4) * (tw delta C.r : ℝ) <
      ∑ S ∈ C.sets, ((floatSize st.chi S : ℝ) - 1) := by
    rw [hsum_split, hcard_rel, mul_add]
    linarith
  by_cases hM : (2 : ℝ) ^ (L + 4) * (tw delta C.r : ℝ) ≤ (C.matching.card : ℝ)
  · have helim : ∑ S ∈ V, (2 : ℝ) ^ (C.defeats S) ≤ (cohortSize d : ℝ) := by
      have hsub_V : V ⊆ C.sets := Finset.filter_subset _ _
      have h1 : ∑ S ∈ V, (2 : ℕ) ^ (C.defeats S) ≤ ∑ S ∈ C.sets, (2 : ℕ) ^ (C.defeats S) :=
        Finset.sum_le_sum_of_subset hsub_V
      have h2 := hinv.elim_sum C hC
      exact_mod_cast h1.trans h2
    linarith
  · push Not at hM
    have hM_nat : C.matching.card ≤ 2 ^ (L + 4) * tw delta C.r := by
      have hlt : (C.matching.card : ℝ) < ((2 ^ (L + 4) * tw delta C.r : ℕ) : ℝ) := by
        push_cast; exact hM
      exact (Nat.cast_lt.mp hlt).le
    have hV_le : V.card ≤ 2 ^ (L + 5) * tw delta C.r := by
      rw [hcardV, show 2 ^ (L + 5) * tw delta C.r = 2 * (2 ^ (L + 4) * tw delta C.r) by
        rw [show L + 5 = (L + 4) + 1 by omega, pow_succ']; ring]
      omega
    have hsumV_le : ∑ S ∈ V, 2 ^ (C.defeats S) ≤ V.card * 2 ^ L := by
      calc
        ∑ S ∈ V, 2 ^ (C.defeats S) ≤ ∑ _S ∈ V, 2 ^ L :=
          Finset.sum_le_sum fun S hS ↦ Nat.pow_le_pow_right (by norm_num)
            (hinv.d_bound C hC S (Finset.mem_filter.mp hS).1)
        _ = V.card * 2 ^ L := by simp
    have hpow_sum : ∑ S ∈ V, 2 ^ (C.defeats S) + 2 ^ (L + 4) * tw delta C.r ≤
        2 ^ (2 * L + 6) * tw delta C.r := by
      have h1 : V.card * 2 ^ L ≤ 2 ^ (2 * L + 5) * tw delta C.r := by
        calc
          V.card * 2 ^ L ≤ (2 ^ (L + 5) * tw delta C.r) * 2 ^ L :=
            Nat.mul_le_mul_right _ hV_le
          _ = 2 ^ (2 * L + 5) * tw delta C.r := by
            rw [mul_right_comm, ← pow_add, show L + 5 + L = 2 * L + 5 by omega]
      have h2 : 2 ^ (L + 4) * tw delta C.r ≤ 2 ^ (2 * L + 5) * tw delta C.r :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : 2 ^ (2 * L + 5) * tw delta C.r + 2 ^ (2 * L + 5) * tw delta C.r =
          2 ^ (2 * L + 6) * tw delta C.r := by
        rw [show 2 * L + 6 = (2 * L + 5) + 1 by omega, pow_succ']
        ring
      omega
    have hW_lt : 2 ^ (2 * L + 6) * tw delta C.r < cohortSize d := by
      have h8 := const_ineq_h hd (hinv.wf.cohort_r_lt C hC)
      simpa [L, show 2 * (4 * tw delta C.r) + 6 = 8 * tw delta C.r + 6 by omega] using h8
    have hreal_lt : ∑ S ∈ V, (2 : ℝ) ^ (C.defeats S) +
        (2 : ℝ) ^ (L + 4) * (tw delta C.r : ℝ) < (cohortSize d : ℝ) := by
      exact_mod_cast hpow_sum.trans_lt hW_lt
    have hM_nonneg : (0 : ℝ) ≤ (C.matching.card : ℝ) := Nat.cast_nonneg _
    linarith

end CohortSizeBound

section GeneralSizeBound

variable {X : Type*}

private lemma sum_wellFormed_eq [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {delta : ℕ} (hwf : st.WellFormed F delta) (g : Finset X → ℝ) :
    ∑ S ∈ F, g S = (∑ S ∈ st.benign, g S) + (∑ S ∈ st.general, g S) +
      (st.cohorts.map fun C ↦ ∑ S ∈ C.sets, g S).sum := by
  have hfold_sum : ∀ (L : List (Cohort X)),
      L.Pairwise (fun C₁ C₂ ↦ Disjoint C₁.sets C₂.sets) →
      (∑ S ∈ L.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅, g S) =
        (L.map fun C ↦ ∑ S ∈ C.sets, g S).sum := by
    intro L hpw
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hpw' := List.pairwise_cons.mp hpw
      have hdisj : Disjoint hd.sets
          (tl.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro S hS hfold
        obtain ⟨C, hC, hSC⟩ := mem_foldr_sets_iff.mp hfold
        exact Finset.disjoint_left.mp (hpw'.1 C hC) hS hSC
      rw [Finset.sum_union hdisj, ih hpw'.2]
  have hbg : Disjoint (st.benign ∪ st.general)
      (st.cohorts.foldr (fun C (acc : Finset (Finset X)) ↦ C.sets ∪ acc) ∅) := by
    rw [Finset.disjoint_left]
    intro S hS hfold
    obtain ⟨C, hC, hSC⟩ := mem_foldr_sets_iff.mp hfold
    rcases Finset.mem_union.mp hS with hb | hg
    · exact Finset.disjoint_left.mp (hwf.benign_cohort_disj C hC) hb hSC
    · exact Finset.disjoint_left.mp (hwf.general_cohort_disj C hC) hg hSC
  rw [hwf.cover, Finset.sum_union hbg, Finset.sum_union hwf.benign_general_disj,
    hfold_sum _ hwf.cohorts_pairwise_disj]

private lemma int_cast_list_sum {α : Type*} (L : List α) (f : α → ℤ) :
    ((L.map f).sum : ℝ) = (L.map fun x ↦ (f x : ℝ)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma nat_cast_list_sum {α : Type*} (L : List α) (f : α → ℕ) :
    ((L.map f).sum : ℝ) = (L.map fun x ↦ (f x : ℝ)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma sum_filter_banner_eq (L : List (Cohort X))
    (A : Finset X) (hA : ∀ C ∈ L, C.banner ∈ A) (p : Cohort X → X → Bool)
    (hp : ∀ C b, p C b = true ↔ C.banner = b) (f : Cohort X → ℤ) :
    ∑ b ∈ A, ((L.filter fun C ↦ p C b).map f).sum = (L.map f).sum := by
  classical
  induction L with
  | nil => simp
  | cons C tl ih =>
    have hC : C.banner ∈ A := hA C (by simp)
    have htl : ∀ C' ∈ tl, C'.banner ∈ A := fun C' hC' ↦ hA C' (by simp [hC'])
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hstep : ∀ b ∈ A, ((if p C b = true then C :: tl.filter fun C' ↦ p C' b
        else tl.filter fun C' ↦ p C' b).map f).sum =
        (if b = C.banner then f C else 0) + ((tl.filter fun C' ↦ p C' b).map f).sum := by
      intro b _
      by_cases hb : b = C.banner
      · subst hb
        have hpb : p C C.banner = true := (hp C C.banner).mpr rfl
        rw [hpb]
        simp
      · have hpb : p C b = false := Bool.eq_false_iff.mpr fun h ↦ hb ((hp C b).mp h).symm
        simp [hpb, hb]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' A C.banner]
    simp [hC, ih htl]

private lemma sum_benign_floatSize_ge [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d : ℕ}
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (A : Finset X) (hA : ∀ C ∈ st.cohorts, C.banner ∈ A)
    (hA_fl : ∀ x ∈ A, ¬ isFrozenAt st.chi x) :
    (st.cohorts.map fun C ↦ (cohortSize d : ℝ) - (C.sets.card : ℝ)).sum ≤
      ∑ S ∈ st.benign, (floatSize st.chi S : ℝ) := by
  classical
  have hsum_le : ∑ b ∈ A, ((st.cohorts.filter fun C ↦ decide (C.banner = b)).map
      fun C ↦ (cohortSize d : ℤ) - (C.sets.card : ℤ)).sum ≤
      ∑ b ∈ A, ((st.benign.filter fun S ↦ b ∈ S).card : ℤ) :=
    Finset.sum_le_sum fun b _ ↦ by convert hinv.banner_cnt b
  have hlhs : ∑ b ∈ A, ((st.cohorts.filter fun C ↦ decide (C.banner = b)).map
      fun C ↦ (cohortSize d : ℤ) - (C.sets.card : ℤ)).sum =
      (st.cohorts.map fun C ↦ (cohortSize d : ℤ) - (C.sets.card : ℤ)).sum :=
    sum_filter_banner_eq st.cohorts A hA (fun C b ↦ decide (C.banner = b))
      (fun _ _ ↦ decide_eq_true_iff) _
  have hrhs : ∑ b ∈ A, ((st.benign.filter fun S ↦ b ∈ S).card : ℤ) ≤
      ∑ S ∈ st.benign, (floatSize st.chi S : ℤ) := by
    have hs1 : ∑ b ∈ A, ((st.benign.filter fun S ↦ b ∈ S).card : ℤ) =
        ∑ S ∈ st.benign, ((A.filter fun b ↦ b ∈ S).card : ℤ) := by
      calc ∑ b ∈ A, ((st.benign.filter fun S ↦ b ∈ S).card : ℤ)
          = ∑ b ∈ A, ∑ S ∈ st.benign, (if b ∈ S then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun b _ ↦ by rw [Finset.card_filter]; push_cast; rfl
        _ = ∑ S ∈ st.benign, ∑ b ∈ A, (if b ∈ S then (1 : ℤ) else 0) := Finset.sum_comm
        _ = ∑ S ∈ st.benign, ((A.filter fun b ↦ b ∈ S).card : ℤ) :=
            Finset.sum_congr rfl fun S _ ↦ by rw [Finset.card_filter]; push_cast; rfl
    rw [hs1]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    have hsub : A.filter (fun b ↦ b ∈ S) ⊆ S.filter fun x ↦ ¬ isFrozenAt st.chi x :=
      fun x hx ↦ let ⟨hxA, hxS⟩ := Finset.mem_filter.mp hx
        Finset.mem_filter.mpr ⟨hxS, hA_fl x hxA⟩
    rw [floatSize_def]
    exact_mod_cast Finset.card_le_card hsub
  have hcomb : (st.cohorts.map fun C ↦ (cohortSize d : ℤ) - (C.sets.card : ℤ)).sum ≤
      ∑ S ∈ st.benign, (floatSize st.chi S : ℤ) :=
    hlhs.symm.trans_le (hsum_le.trans hrhs)
  have hreal : ((st.cohorts.map fun C ↦ (cohortSize d : ℤ) - (C.sets.card : ℤ)).sum : ℝ) ≤
      ((∑ S ∈ st.benign, (floatSize st.chi S : ℤ) : ℤ) : ℝ) := by exact_mod_cast hcomb
  rw [int_cast_list_sum] at hreal
  push_cast at hreal
  exact hreal

private lemma sum_cohort_rhs_ge [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h4 : ¬ CanStep4 st d (logStar d)) (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st) :
    (d : ℝ) * (st.cohorts.map fun C ↦ ((C.sets.card - C.matching.card : ℕ) : ℝ)).sum ≤
      (st.cohorts.map fun C ↦ (cohortSize d : ℝ) - (C.sets.card : ℝ)).sum +
        (st.cohorts.map fun C ↦ ∑ S ∈ C.sets, (floatSize st.chi S : ℝ)).sum ∧
    (st.cohorts ≠ [] →
      (d : ℝ) * (st.cohorts.map fun C ↦ ((C.sets.card - C.matching.card : ℕ) : ℝ)).sum <
        (st.cohorts.map fun C ↦ (cohortSize d : ℝ) - (C.sets.card : ℝ)).sum +
          (st.cohorts.map fun C ↦ ∑ S ∈ C.sets, (floatSize st.chi S : ℝ)).sum) := by
  classical
  have hmem : ∀ C ∈ st.cohorts,
      (d : ℝ) * ((C.sets.card : ℝ) - (C.matching.card : ℝ)) <
        ((cohortSize d : ℝ) - (C.sets.card : ℝ)) + ∑ S ∈ C.sets, (floatSize st.chi S : ℝ) := by
    intro C hC
    have hlt := cohort_sz_sub_one_gt hd hinv h4 h6 h7 hC
    have hsum : ∑ S ∈ C.sets, ((floatSize st.chi S : ℝ) - 1) =
        (∑ S ∈ C.sets, (floatSize st.chi S : ℝ)) - (C.sets.card : ℝ) := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hind : ∀ L : List (Cohort X),
      (∀ C ∈ L, (d : ℝ) * ((C.sets.card : ℝ) - (C.matching.card : ℝ)) <
        ((cohortSize d : ℝ) - (C.sets.card : ℝ)) + ∑ S ∈ C.sets, (floatSize st.chi S : ℝ)) →
      (d : ℝ) * (L.map fun C ↦ (C.sets.card : ℝ) - (C.matching.card : ℝ)).sum ≤
        (L.map fun C ↦ (cohortSize d : ℝ) - (C.sets.card : ℝ)).sum +
          (L.map fun C ↦ ∑ S ∈ C.sets, (floatSize st.chi S : ℝ)).sum ∧
      (L ≠ [] →
        (d : ℝ) * (L.map fun C ↦ (C.sets.card : ℝ) - (C.matching.card : ℝ)).sum <
          (L.map fun C ↦ (cohortSize d : ℝ) - (C.sets.card : ℝ)).sum +
            (L.map fun C ↦ ∑ S ∈ C.sets, (floatSize st.chi S : ℝ)).sum) := by
    intro L hL
    induction L with
    | nil => simp
    | cons C tl ih =>
      have hC := hL C (by simp)
      have htl := ih fun C' hC' ↦ hL C' (by simp [hC'])
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact ⟨by linarith [htl.1], fun _ ↦ by linarith [htl.1]⟩
  have hres := hind st.cohorts hmem
  have hmap_eq : (st.cohorts.map fun C ↦ ((C.sets.card - C.matching.card : ℕ) : ℝ)) =
      (st.cohorts.map fun C ↦ (C.sets.card : ℝ) - (C.matching.card : ℝ)) := by
    refine List.map_congr_left fun C hC ↦ ?_
    obtain ⟨_, _, hcardV⟩ := cohort_matched_partition hinv.wf hC
    have hV_le : (C.sets.filter fun S ↦ C.isMatched S).card ≤ C.sets.card :=
      Finset.card_filter_le _ _
    exact Nat.cast_sub (by omega : C.matching.card ≤ C.sets.card)
  simpa [hmap_eq] using hres

private lemma sum_floatSize_sub_core [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d) (hdeg : HasMaxDegreeLe F d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h4 : ¬ CanStep4 st d (logStar d)) (h5 : ¬ CanStep5 st)
    (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st) (h8 : ¬ CanStep8 st) :
    ∑ S ∈ st.general, ((floatSize st.chi S : ℝ) - (d : ℝ)) ≤ 0 ∧
      (st.cohorts ≠ [] → ∑ S ∈ st.general, ((floatSize st.chi S : ℝ) - (d : ℝ)) < 0) := by
  classical
  set A : Finset X := Finset.univ.filter fun x ↦ ¬ isFrozenAt st.chi x
  have hA_card : A.card = numFloating st.chi := by rw [numFloating_def, floatSize_def]
  have hsum_F_nat : ∑ S ∈ F, floatSize st.chi S ≤ d * numFloating st.chi := by
    have h1 := sum_card_inter_le_of_hasMaxDegreeLe hdeg A
    rw [hA_card] at h1
    refine le_trans (Finset.sum_le_sum fun S _ ↦ ?_) h1
    rw [floatSize_def, show (S.filter fun x ↦ ¬ isFrozenAt st.chi x) = S ∩ A by
      ext x; simp [A, Finset.mem_inter]]
  have hsum_F : ∑ S ∈ F, (floatSize st.chi S : ℝ) ≤ (d : ℝ) * (numFloating st.chi : ℝ) := by
    exact_mod_cast hsum_F_nat
  have h8_nat : numFloating st.chi ≤
      st.general.card + (st.cohorts.map fun C ↦ C.sets.card - C.matching.card).sum := by
    by_contra! hlt
    exact h8 (canStep8_iff.mpr (by simpa [numLinearEqs_def] using hlt))
  have h8_real : (d : ℝ) * (numFloating st.chi : ℝ) ≤ (d : ℝ) * (st.general.card : ℝ) +
      (d : ℝ) * (st.cohorts.map fun C ↦ ((C.sets.card - C.matching.card : ℕ) : ℝ)).sum := by
    have hr : (d : ℝ) * (numFloating st.chi : ℝ) ≤ (d : ℝ) * (st.general.card : ℝ) +
        (d : ℝ) * (((st.cohorts.map fun C ↦ C.sets.card - C.matching.card).sum : ℕ) : ℝ) := by
      exact_mod_cast (by rw [← mul_add]; exact Nat.mul_le_mul_left d h8_nat :
        d * numFloating st.chi ≤
          d * st.general.card + d * (st.cohorts.map fun C ↦ C.sets.card - C.matching.card).sum)
    rwa [nat_cast_list_sum] at hr
  have hpart := sum_wellFormed_eq hinv.wf (fun S ↦ (floatSize st.chi S : ℝ))
  have hA_ban : ∀ C ∈ st.cohorts, C.banner ∈ A := fun C hC ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfr ↦ h5 (canStep5_iff.mpr ⟨C, hC, hfr⟩)⟩
  have hben := sum_benign_floatSize_ge hinv A hA_ban fun x hx ↦ (Finset.mem_filter.mp hx).2
  obtain ⟨hcoh_le, hcoh_lt⟩ := sum_cohort_rhs_ge hd hinv h4 h6 h7
  have hsub_eq : ∑ S ∈ st.general, ((floatSize st.chi S : ℝ) - (d : ℝ)) =
      (∑ S ∈ st.general, (floatSize st.chi S : ℝ)) - (d : ℝ) * (st.general.card : ℝ) := by
    simp [Finset.sum_sub_distrib, mul_comm]
  rw [hsub_eq]
  exact ⟨by linarith, fun hne ↦ by have hlt := hcoh_lt hne; linarith⟩

/-- **Lemma (`lem:Gszbnd`)**: under invariants `1`–`14`, `12 ≤ logStar d`, `HasMaxDegreeLe F d`,
and the negation of Steps 4–8, $\sum_{S \in \mathcal{G}} (\mathrm{Sz}(S) - d) \le 0$. -/
theorem sum_floatSize_sub_le_zero [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hdeg : HasMaxDegreeLe F d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h4 : ¬ CanStep4 st d (logStar d)) (h5 : ¬ CanStep5 st)
    (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st) (h8 : ¬ CanStep8 st) :
    ∑ S ∈ st.general, ((floatSize st.chi S : ℝ) - (d : ℝ)) ≤ 0 :=
  (sum_floatSize_sub_core hd hdeg hinv h4 h5 h6 h7 h8).1

/-- Strict part of **Lemma (`lem:Gszbnd`)**: if `st.cohorts ≠ []`, then
$\sum_{S \in \mathcal{G}} (\mathrm{Sz}(S) - d) < 0$. -/
theorem sum_floatSize_sub_lt_zero_of_cohorts_ne_nil [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hdeg : HasMaxDegreeLe F d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h4 : ¬ CanStep4 st d (logStar d)) (h5 : ¬ CanStep5 st)
    (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st) (h8 : ¬ CanStep8 st)
    (hne : st.cohorts ≠ []) :
    ∑ S ∈ st.general, ((floatSize st.chi S : ℝ) - (d : ℝ)) < 0 :=
  (sum_floatSize_sub_core hd hdeg hinv h4 h5 h6 h7 h8).2 hne

end GeneralSizeBound

end Papers.arxiv_1306_6081
