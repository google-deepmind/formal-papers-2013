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

public import Papers.arxiv_1306_6081.EarlySteps

/-!
# Invariant Preservation, Termination, and Final Rounding (`arXiv:1306.6081v1`)

This module completes the proof that every step of Boris Bukh's two-coloring algorithm (`AlgoStep`)
preserves all fourteen invariants (`AlgoState.Invariants`), defines the lexicographic termination
potential `algoPotential` and proves its strict decrease across every step, and proves the final
rounding theorem for terminating states (`F = st.benign`).

## Main declarations

- `Papers.«arxiv-1306.6081».algoStep_preserves_invariants`: full preservation of
  `AlgoState.Invariants` across all branches of `AlgoStep` when `12 ≤ logStar d`.
- `Papers.«arxiv-1306.6081».algoPotential`, `Papers.«arxiv-1306.6081».algoPotential_lt_of_step`:
  well-founded lexicographic potential strictly decreasing on every `AlgoStep` from a `WellFormed`
  state.
- `Papers.«arxiv-1306.6081».exists_signVector_of_benign_eq`,
  `Papers.«arxiv-1306.6081».hasSetDiscrepancyAtMost_of_benign_eq`: rounds a completed state
  (`F = st.benign`) to a full `±1` sign vector with discrepancy at most `2d - Δ`.

## Source correspondence

From `bf2.tex`:
- Section 4, invariant preservation (`\label{verif:i:frozen}` .. `\label{verif:i:Dbound}`,
  lines 690–914): Steps 6–9 and `algoStep_preserves_invariants`.
- Section 4, termination argument (lines 915–936): `algoPotential`, `algoPotential_lt_of_step`.
- Section 4, final rounding argument (lines 937–941): `exists_signVector_of_benign_eq`.

## Formalization notes

See `README.md#formalization-notes` for inequality `(4e)` at $\Delta = 11$ (requiring
`12 ≤ logStar d`) and the `(1 - alphaConst / 2)` scaling on `rConst` in Invariants `12`–`13`.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section LateStepsPreservation

variable {X : Type*}

private lemma sum_map_filter_append_cons_true {α : Type*} (p : α → Bool) (f : α → ℤ)
    (pre post : List α) {a : α} (ha : p a = true) :
    (((pre ++ a :: post).filter p).map f).sum =
      (((pre ++ post).filter p).map f).sum + f a := by
  simp only [List.filter_append, List.filter_cons, ha, ↓reduceIte, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons]
  omega

private lemma sum_map_filter_append_cons_false {α : Type*} (p : α → Bool) (f : α → ℤ)
    (pre post : List α) {a : α} (ha : p a = false) :
    (((pre ++ a :: post).filter p).map f).sum =
      (((pre ++ post).filter p).map f).sum := by
  simp only [List.filter_append, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte,
    List.map_append, List.sum_append]

private lemma sum_map_filter_append_singleton_zero {α : Type*} (p : α → Bool) (f : α → ℤ)
    (L : List α) {a : α} (ha : f a = 0) :
    (((L ++ [a]).filter p).map f).sum = ((L.filter p).map f).sum := by
  simp only [List.filter_append, List.filter_cons, List.filter_nil, List.map_append,
    List.sum_append]
  cases p a <;> simp [ha]

private lemma step6_benign_bound [DecidableEq X] {F : Finset (Finset X)} {d : ℕ}
    (hd : 12 ≤ logStar d) {st : AlgoState X}
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    {C : Cohort X} (hC : C ∈ st.cohorts) {e : Sym2 (Finset X)} (he : e ∈ C.matching)
    {S S' : Finset X} (hSe : S ∈ e) (hS'e : S' ∈ e) (hne : S ≠ S')
    (hsz : floatSize st.chi S' ≤ floatSize st.chi S)
    (hfin : floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) - 2 ≤ d) :
    thMax st.chi S' ≤ 2 * (d : ℝ) - (logStar d : ℝ) := by
  set delta := logStar d
  have hdelta : 1 ≤ delta := by omega
  have hd_le : delta ≤ d := by
    change logStar d ≤ d
    exact (const_ineq_a (logStar d) (logStar d - 1)).trans
      (by have := sixteen_tw_lt_d hd; omega)
  have hSC : S ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S hSe
  have hS'C : S' ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S' hS'e
  have hDeq : C.defeats S = C.defeats S' := hinv.eq_matching C hC e he S hSe S' hS'e
  have hpow2 : 2 ≤ 2 ^ (C.defeats S + 1) := by
    rw [pow_succ']
    have := Nat.one_le_pow (C.defeats S) 2 (by norm_num)
    omega
  have hfin' : floatSize st.chi S + floatSize st.chi S' + (2 ^ (C.defeats S + 1) - 2) ≤ d := by
    rwa [← Nat.add_sub_assoc hpow2]
  have hsz2 : 2 * floatSize st.chi S' ≤ d := by omega
  have hszr : 2 * (floatSize st.chi S' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsz2
  have ha0 : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
  have ha1 : alphaConst / 2 ≤ 1 := by rw [alphaConst_def]; norm_num
  have hoth := cohort_other_chi_bound hinv hC hSC ha0 ha1
  have hrconst := rConst_scaled_step_bound hdelta (hinv.d_bound C hC S hSC)
  obtain ⟨hbmul, htmul⟩ := pow_defeats_mul_bounds (hinv.d_bound C hC S hSC)
  have hci := const_ineq_i hd (hinv.wf.cohort_r_lt C hC)
  have hS'_sub : ∀ x ∈ S', |st.chi x| ≤ 1 := fun x _ ↦ hinv.wf.chi_bound x
  have hfl_le := floatSum_le_floatSize hS'_sub
  have hfl_ge := neg_floatSize_le_floatSum hS'_sub
  have hsum_th := thPos_add_thNeg st.chi S'
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp (hinv.wf.chi_bound C.banner)
  have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) := by
    positivity
  have hones := cohort_onesided_benign hinv hd_le hC hS'C
  cases hsign : C.sign with
  | true =>
    rw [hsign, thSigned_true] at hones
    rw [hsign, signVal_true, one_mul, thSigned_true] at hoth
    have hm := hinv.coh_chi_matched_pos C hC hsign e he S hSe S' hS'e hne
    have hban : (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (st.chi C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * alphaConst :=
      mul_le_mul_of_nonneg_left (by linarith) h2pow_pos
    have hneg1 : thNeg st.chi S' ≤ 2 * (floatSize st.chi S' : ℝ) - colorSum st.chi S' := by
      rw [thNeg_eq_floatSize_add_floatSum_sub]; linarith
    have hscaled : (1 - alphaConst / 2) * thNeg st.chi S' ≤
        (1 - alphaConst / 2) * (2 * (d : ℝ) - (delta : ℝ)) := by
      rw [alphaConst_def] at *
      linarith
    have hneg : thNeg st.chi S' ≤ 2 * (d : ℝ) - (delta : ℝ) := by
      have hc : 0 < 1 - alphaConst / 2 := by rw [alphaConst_def]; norm_num
      exact le_of_mul_le_mul_left hscaled hc
    rw [thMax_def]
    exact max_le hneg hones
  | false =>
    rw [hsign, thSigned_false] at hones
    rw [hsign, signVal_false, neg_one_mul, thSigned_false] at hoth
    have hm := hinv.coh_chi_matched_neg C hC hsign e he S hSe S' hS'e hne
    have hban : -((2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (st.chi C.banner + 1 - alphaConst)) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * alphaConst := by
      have h := mul_le_mul_of_nonneg_left (by linarith : -(st.chi C.banner + 1 - alphaConst) ≤
        alphaConst) h2pow_pos
      linarith
    have hpos1 : thPos st.chi S' ≤ 2 * (floatSize st.chi S' : ℝ) + colorSum st.chi S' := by
      rw [thPos_eq_floatSize_sub_floatSum_add]; linarith
    have hscaled : (1 - alphaConst / 2) * thPos st.chi S' ≤
        (1 - alphaConst / 2) * (2 * (d : ℝ) - (delta : ℝ)) := by
      rw [alphaConst_def] at *
      linarith
    have hpos : thPos st.chi S' ≤ 2 * (d : ℝ) - (delta : ℝ) := by
      have hc : 0 < 1 - alphaConst / 2 := by rw [alphaConst_def]; norm_num
      exact le_of_mul_le_mul_left hscaled hc
    rw [thMax_def]
    exact max_le hones hpos

private lemma step6_coh_chi_free [DecidableEq X] {F : Finset (Finset X)} {d delta W : ℕ}
    {st : AlgoState X} (hinv : st.Invariants F d delta W) {C : Cohort X} (hC : C ∈ st.cohorts)
    {e : Sym2 (Finset X)} (he : e ∈ C.matching) {S S' : Finset X} (hSe : S ∈ e)
    (hS'e : S' ∈ e) (hne : S ≠ S') :
    (C.sign = false →
      colorSum st.chi S +
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner + 1 - alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * thNeg st.chi S -
          (1 - alphaConst / 2) * (rConst delta (C.defeats S + 1) : ℝ)) ∧
    (C.sign = true →
      -colorSum st.chi S -
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * thPos st.chi S -
          (1 - alphaConst / 2) * (rConst delta (C.defeats S + 1) : ℝ)) := by
  have hS'C : S' ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S' hS'e
  have hDeq : C.defeats S' = C.defeats S := (hinv.eq_matching C hC e he S hSe S' hS'e).symm
  have ha0 : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
  have ha1 : alphaConst / 2 ≤ 1 := by rw [alphaConst_def]; norm_num
  have hoth := cohort_other_chi_bound hinv hC hS'C ha0 ha1
  have hrec : (rConst delta (C.defeats S + 1) : ℝ) =
      2 * (rConst delta (C.defeats S) : ℝ) - ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) := by
    have h := two_mul_rConst_sub_succ delta (C.defeats S)
    have hr : (2 * rConst delta (C.defeats S) - rConst delta (C.defeats S + 1) : ℝ) =
        ((delta : ℤ) + 2 - (2 : ℤ) ^ (C.defeats S + 1) : ℝ) := by
      exact_mod_cast h
    push_cast at hr
    linarith
  refine ⟨fun hsign ↦ ?_, fun hsign ↦ ?_⟩
  · have hm := hinv.coh_chi_matched_neg C hC hsign e he S hSe S' hS'e hne
    rw [hsign, signVal_false, neg_one_mul, thSigned_false, hDeq] at hoth
    have hrhs : -(1 - alphaConst / 2) * (rConst delta (C.defeats S + 1) : ℝ) =
        -2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
          (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) := by
      rw [hrec]; ring
    linarith
  · have hm := hinv.coh_chi_matched_pos C hC hsign e he S hSe S' hS'e hne
    rw [hsign, signVal_true, one_mul, thSigned_true, hDeq] at hoth
    have hrhs : -(1 - alphaConst / 2) * (rConst delta (C.defeats S + 1) : ℝ) =
        -2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
          (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) := by
      rw [hrec]; ring
    linarith

private lemma step6_c'_core [DecidableEq X] {F : Finset (Finset X)} {d : ℕ}
    (hd : 12 ≤ logStar d) {st : AlgoState X}
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (h5 : ¬ CanStep5 st)
    {pre post : List (Cohort X)} {C : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    {e : Sym2 (Finset X)} (he : e ∈ C.matching) {S S' : Finset X} (he_eq : e = s(S, S'))
    (hne : S ≠ S')
    (hfin : floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) - 2 ≤ d) :
    let delta := logStar d
    let cond := thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
    let C' : Cohort X :=
      { C with
        sets := if cond then (C.sets.erase S').erase S else C.sets.erase S'
        matching := C.matching.erase e
        defeats := fun T ↦ if T = S then C.defeats S + 1 else C.defeats T }
    (∀ T ∈ C'.sets, floatSize st.chi T + 2 ^ C'.defeats T ≤ d + 1) ∧
    (C'.sign = true → ∀ T ∈ C'.sets,
      thPos st.chi T ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C'.defeats T + 1)) ∧
    (C'.sign = false → ∀ T ∈ C'.sets,
      thNeg st.chi T ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C'.defeats T + 1)) ∧
    (C'.sign = false → ∀ T ∈ C'.sets, ¬ C'.isMatched T →
      colorSum st.chi T + (2 : ℝ) ^ C'.defeats T * (betaConst delta C'.r : ℝ) *
        (st.chi C'.banner + 1 - alphaConst) ≤
        (2 : ℝ) ^ C'.defeats T * (tw delta C'.r : ℝ) - (alphaConst / 2) * thNeg st.chi T -
          (1 - alphaConst / 2) * (rConst delta (C'.defeats T) : ℝ)) ∧
    (C'.sign = true → ∀ T ∈ C'.sets, ¬ C'.isMatched T →
      -colorSum st.chi T - (2 : ℝ) ^ C'.defeats T * (betaConst delta C'.r : ℝ) *
        (st.chi C'.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ C'.defeats T * (tw delta C'.r : ℝ) - (alphaConst / 2) * thPos st.chi T -
          (1 - alphaConst / 2) * (rConst delta (C'.defeats T) : ℝ)) := by
  intro delta cond C'
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hC_fl : ¬ isFrozenAt st.chi C.banner :=
    fun hfr ↦ h5 ((canStep5_iff).mpr ⟨C, hC, hfr⟩)
  have hSe : S ∈ e := he_eq ▸ Sym2.mem_mk_left S S'
  have hS'e : S' ∈ e := he_eq ▸ Sym2.mem_mk_right S S'
  have hS : S ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S hSe
  have hS' : S' ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S' hS'e
  have hsub : C'.sets ⊆ C.sets := by
    dsimp [C']; split_ifs <;> intro T hT
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    · exact (Finset.mem_erase.mp hT).2
  have hS'_not : S' ∉ C'.sets := by dsimp [C']; split_ifs <;> simp
  have hS_not_cond : S ∈ C'.sets → ¬ cond := fun hSc hc ↦ by
    dsimp [C'] at hSc; simp only [hc, ↓reduceIte] at hSc; exact (Finset.mem_erase.mp hSc).1 rfl
  have h1S' : 1 ≤ floatSize st.chi S' :=
    one_le_floatSize_of_mem hC_fl (hinv.banner_mem C hC S' hS')
  have hpow2 : 2 ≤ 2 ^ (C.defeats S + 1) := by
    rw [pow_succ']; have := Nat.one_le_pow (C.defeats S) 2 (by norm_num); omega
  have hfin' : floatSize st.chi S + floatSize st.chi S' + (2 ^ (C.defeats S + 1) - 2) ≤ d := by
    rwa [← Nat.add_sub_assoc hpow2]
  have hsmall_S : floatSize st.chi S + 2 ^ (C.defeats S + 1) ≤ d + 1 := by omega
  have hd_le : delta ≤ d := by
    change logStar d ≤ d
    exact (const_ineq_a (logStar d) (logStar d - 1)).trans
      (by have := sixteen_tw_lt_d hd; omega)
  have hunm_old : ∀ T ∈ C'.sets, T ≠ S → ¬ C'.isMatched T → ¬ C.isMatched T := by
    intro T hT hTS hm' hm
    obtain ⟨e', he', hTe'⟩ := (Cohort.isMatched_iff C T).mp hm
    have he'_ne : e' ≠ e := by
      rintro rfl
      rcases Sym2.mem_iff.mp (he_eq ▸ hTe') with rfl | rfl
      · exact hTS rfl
      · exact hS'_not hT
    exact hm' ((Cohort.isMatched_iff C' T).mpr ⟨e', Finset.mem_erase.mpr ⟨he'_ne, he'⟩, hTe'⟩)
  have hsmall : ∀ T ∈ C'.sets, floatSize st.chi T + 2 ^ C'.defeats T ≤ d + 1 := by
    intro T hT
    by_cases hTS : T = S
    · subst hTS; simpa [C'] using hsmall_S
    · simpa [C', hTS] using hinv.small_size C hC T (hsub hT)
  have hoth_p : C'.sign = true → ∀ T ∈ C'.sets,
      thPos st.chi T ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C'.defeats T + 1) := by
    intro hs T hT
    by_cases hTS : T = S
    · subst hTS
      have hnc := hS_not_cond hT
      have hones := cohort_onesided_benign hinv hd_le hC hS
      rw [show C.sign = true from hs, thSigned_true] at hones
      have hgt : 2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi T := by
        dsimp only [cond, thMax_def] at hnc
        push Not at hnc
        rcases lt_max_iff.mp hnc with h | h
        · exact h
        · linarith
      have hsum := thPos_add_thNeg st.chi T
      have hsmr : 2 * (floatSize st.chi T : ℝ) ≤
          2 * (d : ℝ) + 2 - (2 : ℝ) ^ (C.defeats T + 2) := by
        have hsm' : (floatSize st.chi T : ℝ) + (2 : ℝ) ^ (C.defeats T + 1) ≤ (d : ℝ) + 1 := by
          exact_mod_cast hsmall_S
        rw [pow_succ']
        linarith
      dsimp only [C']; simp only [↓reduceIte]
      have hpow_eq : (2 : ℝ) ^ (C.defeats T + 1 + 1) = (2 : ℝ) ^ (C.defeats T + 2) := rfl
      linarith
    · simpa [C', hTS] using hinv.other_threat_pos C hC hs T (hsub hT)
  have hoth_n : C'.sign = false → ∀ T ∈ C'.sets,
      thNeg st.chi T ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C'.defeats T + 1) := by
    intro hs T hT
    by_cases hTS : T = S
    · subst hTS
      have hnc := hS_not_cond hT
      have hones := cohort_onesided_benign hinv hd_le hC hS
      rw [show C.sign = false from hs, thSigned_false] at hones
      have hgt : 2 * (d : ℝ) - (delta : ℝ) < thPos st.chi T := by
        dsimp only [cond, thMax_def] at hnc
        push Not at hnc
        rcases lt_max_iff.mp hnc with h | h
        · linarith
        · exact h
      have hsum := thPos_add_thNeg st.chi T
      have hsmr : 2 * (floatSize st.chi T : ℝ) ≤
          2 * (d : ℝ) + 2 - (2 : ℝ) ^ (C.defeats T + 2) := by
        have hsm' : (floatSize st.chi T : ℝ) + (2 : ℝ) ^ (C.defeats T + 1) ≤ (d : ℝ) + 1 := by
          exact_mod_cast hsmall_S
        rw [pow_succ']
        linarith
      dsimp only [C']; simp only [↓reduceIte]
      have hpow_eq : (2 : ℝ) ^ (C.defeats T + 1 + 1) = (2 : ℝ) ^ (C.defeats T + 2) := rfl
      linarith
    · simpa [C', hTS] using hinv.other_threat_neg C hC hs T (hsub hT)
  have hfree := step6_coh_chi_free hinv hC he hSe hS'e hne
  refine ⟨hsmall, hoth_p, hoth_n, fun hs T hT hm ↦ ?_, fun hs T hT hm ↦ ?_⟩
  · by_cases hTS : T = S
    · subst hTS; simpa [C'] using hfree.1 hs
    · simpa [C', hTS] using hinv.coh_chi_free_neg C hC hs T (hsub hT) (hunm_old T hT hTS hm)
  · by_cases hTS : T = S
    · subst hTS; simpa [C'] using hfree.2 hs
    · simpa [C', hTS] using hinv.coh_chi_free_pos C hC hs T (hsub hT) (hunm_old T hT hTS hm)

private lemma step6_banner_cnt [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    {pre post : List (Cohort X)} {C : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    {e : Sym2 (Finset X)} (he : e ∈ C.matching) {S S' : Finset X} (he_eq : e = s(S, S'))
    (hne : S ≠ S') (cond : Prop) [Decidable cond] :
    let benign' := if cond then insert S (insert S' st.benign) else insert S' st.benign
    let C' : Cohort X :=
      { C with
        sets := if cond then (C.sets.erase S').erase S else C.sets.erase S'
        matching := C.matching.erase e
        defeats := fun T ↦ if T = S then C.defeats S + 1 else C.defeats T }
    ∀ b : X,
      have := Classical.decEq X
      (((pre ++ C' :: post).filter fun D ↦ decide (D.banner = b)).map
        fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤
        ((benign'.filter fun T ↦ b ∈ T).card : ℤ) := by
  intro benign' C' b
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hS : S ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S (he_eq ▸ Sym2.mem_mk_left S S')
  have hS' : S' ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S' (he_eq ▸ Sym2.mem_mk_right S S')
  have hle := hinv.banner_cnt b
  rw [hL] at hle
  let p : Cohort X → Bool := fun D ↦ @decide (D.banner = b) (Classical.decEq X D.banner b)
  let f : Cohort X → ℤ := fun D ↦ (W : ℤ) - (D.sets.card : ℤ)
  have hSB : S ∉ st.benign := Finset.disjoint_right.mp (hinv.wf.benign_cohort_disj C hC) hS
  have hS'B : S' ∉ st.benign := Finset.disjoint_right.mp (hinv.wf.benign_cohort_disj C hC) hS'
  have hS_in_er : S ∈ C.sets.erase S' := Finset.mem_erase.mpr ⟨hne, hS⟩
  have hcardC'_1 : (C.sets.erase S').card + 1 = C.sets.card := by
    rw [Finset.card_erase_of_mem hS']; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S', hS'⟩)
  have h1er := Finset.card_pos.mpr ⟨S, hS_in_er⟩
  have hcardC'_2 : ((C.sets.erase S').erase S).card + 2 = C.sets.card := by
    rw [Finset.card_erase_of_mem hS_in_er]; omega
  change (((pre ++ C' :: post).filter p).map f).sum ≤ _
  change (((pre ++ C :: post).filter p).map f).sum ≤ _ at hle
  by_cases hCb : C.banner = b
  · have hbS : b ∈ S := hCb ▸ hinv.banner_mem C hC S hS
    have hbS' : b ∈ S' := hCb ▸ hinv.banner_mem C hC S' hS'
    have hpC' : p C' = true := by simp [p, C', hCb]
    have hpC : p C = true := by simp [p, hCb]
    rw [sum_map_filter_append_cons_true p f pre post hpC']
    rw [sum_map_filter_append_cons_true p f pre post hpC] at hle
    by_cases hc : cond
    · have hf_diff : f C' = f C + 2 := by dsimp [f, C']; simp [hc]; omega
      dsimp only [benign']
      simp only [hc, ↓reduceIte, hf_diff]
      exact int_le_of_add_insert2 hSB hS'B hne hbS hbS' hle (by omega)
    · have hf_diff : f C' = f C + 1 := by dsimp [f, C']; simp [hc]; omega
      dsimp only [benign']
      simp only [hc, ↓reduceIte, hf_diff]
      exact int_le_of_add_insert hS'B hbS' hle (by omega)
  · have hpC' : p C' = false := by simp [p, C', hCb]
    have hpC : p C = false := by simp [p, hCb]
    rw [sum_map_filter_append_cons_false p f pre post hpC']
    rw [sum_map_filter_append_cons_false p f pre post hpC] at hle
    have hsub : st.benign ⊆ benign' := by
      dsimp [benign']; split_ifs
      · exact (Finset.subset_insert S' _).trans (Finset.subset_insert S _)
      · exact Finset.subset_insert S' _
    exact int_le_of_le_mono hsub hle le_rfl

private lemma step6_elim_sum [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    {C : Cohort X} (hC : C ∈ st.cohorts) {e : Sym2 (Finset X)} (he : e ∈ C.matching)
    {S S' : Finset X} (he_eq : e = s(S, S')) (hne : S ≠ S') (cond : Prop) [Decidable cond] :
    let C' : Cohort X :=
      { C with
        sets := if cond then (C.sets.erase S').erase S else C.sets.erase S'
        matching := C.matching.erase e
        defeats := fun T ↦ if T = S then C.defeats S + 1 else C.defeats T }
    ∑ T ∈ C'.sets, 2 ^ C'.defeats T ≤ W := by
  intro C'
  have hSe : S ∈ e := he_eq ▸ Sym2.mem_mk_left S S'
  have hS'e : S' ∈ e := he_eq ▸ Sym2.mem_mk_right S S'
  have hS : S ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S hSe
  have hS' : S' ∈ C.sets := hinv.wf.matching_mem_sets C hC e he S' hS'e
  have hDeq : C.defeats S = C.defeats S' := hinv.eq_matching C hC e he S hSe S' hS'e
  have hsub : C'.sets ⊆ C.sets := by
    dsimp [C']; split_ifs <;> intro T hT
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    · exact (Finset.mem_erase.mp hT).2
  by_cases hc : cond
  · have hS_not_C' : S ∉ C'.sets := by
      dsimp [C']; simp only [hc, ↓reduceIte]; exact fun h ↦ (Finset.mem_erase.mp h).1 rfl
    have hsum_eq : ∑ T ∈ C'.sets, 2 ^ C'.defeats T = ∑ T ∈ C'.sets, 2 ^ C.defeats T :=
      Finset.sum_congr rfl fun T hT ↦ by
        have hTS : T ≠ S := fun hTS ↦ hS_not_C' (hTS ▸ hT)
        simp [C', hTS]
    rw [hsum_eq]
    exact (Finset.sum_le_sum_of_subset hsub).trans (hinv.elim_sum C hC)
  · have hS_in_er : S ∈ C.sets.erase S' := Finset.mem_erase.mpr ⟨hne, hS⟩
    have hC'sets : C'.sets = C.sets.erase S' := by dsimp [C']; simp [hc]
    have hsum_new : ∑ T ∈ C'.sets, 2 ^ C'.defeats T =
        2 ^ (C.defeats S + 1) + ∑ T ∈ (C.sets.erase S').erase S, 2 ^ C.defeats T := by
      rw [hC'sets, ← Finset.add_sum_erase _ _ hS_in_er]
      have hcong : ∑ T ∈ (C.sets.erase S').erase S, 2 ^ C'.defeats T =
          ∑ T ∈ (C.sets.erase S').erase S, 2 ^ C.defeats T :=
        Finset.sum_congr rfl fun T hT ↦ by simp [C', Finset.ne_of_mem_erase hT]
      simp only [C', ↓reduceIte] at hcong ⊢
      rw [hcong]
    have hsum_old : ∑ T ∈ C.sets, 2 ^ C.defeats T =
        2 ^ C.defeats S' + (2 ^ C.defeats S +
          ∑ T ∈ (C.sets.erase S').erase S, 2 ^ C.defeats T) := by
      rw [← Finset.add_sum_erase _ _ hS', ← Finset.add_sum_erase _ _ hS_in_er]
    have hpow_eq : 2 ^ (C.defeats S + 1) = 2 ^ C.defeats S' + 2 ^ C.defeats S := by
      rw [hDeq, pow_succ']; ring
    linarith [hinv.elim_sum C hC]

private lemma step6_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d) {st : AlgoState X}
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (h5 : ¬ CanStep5 st)
    {pre post : List (Cohort X)} {C : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    {e : Sym2 (Finset X)} (he : e ∈ C.matching) {S S' : Finset X} (he_eq : e = s(S, S'))
    (hne : S ≠ S') (hsz : floatSize st.chi S' ≤ floatSize st.chi S)
    (hfin : floatSize st.chi S + floatSize st.chi S' + 2 ^ (C.defeats S + 1) - 2 ≤ d) :
    let delta := logStar d
    let cond := thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)
    ({ st with
      benign := if cond then insert S (insert S' st.benign) else insert S' st.benign
      cohorts := pre ++ { C with
        sets := if cond then (C.sets.erase S').erase S else C.sets.erase S'
        matching := C.matching.erase e
        defeats := fun T ↦ if T = S then C.defeats S + 1 else C.defeats T } :: post } :
      AlgoState X).Invariants F d (logStar d) (cohortSize d) := by
  intro delta cond
  have hdelta : 1 ≤ delta := by omega
  have hd_le : delta ≤ d := by
    change logStar d ≤ d
    exact (const_ineq_a (logStar d) (logStar d - 1)).trans
      (by have := sixteen_tw_lt_d hd; omega)
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hSe : S ∈ e := he_eq ▸ Sym2.mem_mk_left S S'
  have hS'e : S' ∈ e := he_eq ▸ Sym2.mem_mk_right S S'
  have hS'_ben : thMax st.chi S' ≤ 2 * (d : ℝ) - (delta : ℝ) :=
    step6_benign_bound hd hinv hC he hSe hS'e hne hsz hfin
  let C' : Cohort X :=
    { C with
      sets := if cond then (C.sets.erase S').erase S else C.sets.erase S'
      matching := C.matching.erase e
      defeats := fun T ↦ if T = S then C.defeats S + 1 else C.defeats T }
  let st' : AlgoState X :=
    { st with
      benign := if cond then insert S (insert S' st.benign) else insert S' st.benign
      cohorts := pre ++ C' :: post }
  have hwf' : st'.WellFormed F delta := wellFormed_step6 hinv.wf hL he he_eq cond
  have hsub : C'.sets ⊆ C.sets := by
    dsimp [C']; split_ifs <;> intro T hT
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).2
    · exact (Finset.mem_erase.mp hT).2
  have hmem_cases : ∀ D ∈ pre ++ C' :: post, D ∈ st.cohorts ∨ D = C' := by
    intro D hD
    rcases mem_append_cons_cases hD with h | rfl
    · refine Or.inl ?_; rw [hL]
      rcases List.mem_append.mp h with hp | hq
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
    · exact Or.inr rfl
  obtain ⟨hsmall_C', hoth_p_C', hoth_n_C', hfree_n_C', hfree_p_C'⟩ :=
    step6_c'_core hd hinv h5 hL he he_eq hne hfin
  have hsmall' : ∀ D ∈ st'.cohorts, ∀ T ∈ D.sets, floatSize st'.chi T + 2 ^ D.defeats T ≤ d + 1 :=
    fun D hD T hT ↦ by
      rcases hmem_cases D hD with h | rfl
      · exact hinv.small_size D h T hT
      · exact hsmall_C' T hT
  have hothp' : ∀ D ∈ st'.cohorts, D.sign = true → ∀ T ∈ D.sets,
      thPos st'.chi T ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (D.defeats T + 1) :=
    fun D hD hs T hT ↦ by
      rcases hmem_cases D hD with h | rfl
      · exact hinv.other_threat_pos D h hs T hT
      · exact hoth_p_C' hs T hT
  have hothn' : ∀ D ∈ st'.cohorts, D.sign = false → ∀ T ∈ D.sets,
      thNeg st'.chi T ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (D.defeats T + 1) :=
    fun D hD hs T hT ↦ by
      rcases hmem_cases D hD with h | rfl
      · exact hinv.other_threat_neg D h hs T hT
      · exact hoth_n_C' hs T hT
  have hfreen' : ∀ D ∈ st'.cohorts, D.sign = false → ∀ T ∈ D.sets, ¬ D.isMatched T →
      colorSum st'.chi T + (2 : ℝ) ^ D.defeats T * (betaConst delta D.r : ℝ) *
        (st'.chi D.banner + 1 - alphaConst) ≤
      (2 : ℝ) ^ D.defeats T * (tw delta D.r : ℝ) - (alphaConst / 2) * thNeg st'.chi T -
        (1 - alphaConst / 2) * (rConst delta (D.defeats T) : ℝ) :=
    fun D hD hs T hT hm ↦ by
      rcases hmem_cases D hD with h | rfl
      · exact hinv.coh_chi_free_neg D h hs T hT hm
      · exact hfree_n_C' hs T hT hm
  have hfreep' : ∀ D ∈ st'.cohorts, D.sign = true → ∀ T ∈ D.sets, ¬ D.isMatched T →
      -colorSum st'.chi T - (2 : ℝ) ^ D.defeats T * (betaConst delta D.r : ℝ) *
        (st'.chi D.banner - 1 + alphaConst) ≤
      (2 : ℝ) ^ D.defeats T * (tw delta D.r : ℝ) - (alphaConst / 2) * thPos st'.chi T -
        (1 - alphaConst / 2) * (rConst delta (D.defeats T) : ℝ) :=
    fun D hD hs T hT hm ↦ by
      rcases hmem_cases D hD with h | rfl
      · exact hinv.coh_chi_free_pos D h hs T hT hm
      · exact hfree_p_C' hs T hT hm
  have heq_other : ∀ e' ∈ C'.matching, ∀ T ∈ e', T ≠ S := by
    intro e' he' T hT rfl
    obtain ⟨hne_e, he'C⟩ := Finset.mem_erase.mp he'
    exact Set.disjoint_left.mp (hinv.wf.matching_disjoint C hC he'C he hne_e) hT hSe
  exact
    { wf := hwf'
      benign_bound := fun T hT ↦ by
        dsimp only [st'] at hT
        split_ifs at hT with hc
        · rcases Finset.mem_insert.mp hT with rfl | hT'
          · exact hc
          · rcases Finset.mem_insert.mp hT' with rfl | hTB
            · exact hS'_ben
            · exact hinv.benign_bound T hTB
        · rcases Finset.mem_insert.mp hT with rfl | hTB
          · exact hS'_ben
          · exact hinv.benign_bound T hTB
      danger_bound := hinv.danger_bound
      banner_mem := fun D hD T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.banner_mem D h T hT
        · exact hinv.banner_mem C hC T (hsub hT)
      eq_matching := fun D hD e' he' T hT T' hT' ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.eq_matching D h e' he' T hT T' hT'
        · have h1 := heq_other e' he' T hT
          have h2 := heq_other e' he' T' hT'
          dsimp [C']; simp only [h1, h2, ↓reduceIte]
          exact hinv.eq_matching C hC e' (Finset.mem_erase.mp he').2 T hT T' hT'
      small_size := hsmall'
      other_threat_pos := hothp'
      other_threat_neg := hothn'
      coh_opp_threat_pos := fun D hD hs T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_opp_threat_pos D h hs T hT
        · exact hinv.coh_opp_threat_pos C hC hs T (hsub hT)
      coh_opp_threat_neg := fun D hD hs T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_opp_threat_neg D h hs T hT
        · exact hinv.coh_opp_threat_neg C hC hs T (hsub hT)
      coh_frozen_banner_size := fun D hD hfr T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_frozen_banner_size D h hfr T hT
        · exact hinv.coh_frozen_banner_size C hC hfr T (hsub hT)
      banner_cnt := step6_banner_cnt hinv hL he he_eq hne cond
      elim_sum := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.elim_sum D h
        · exact step6_elim_sum hinv hC he he_eq hne cond
      gen_chi_pos := hinv.gen_chi_pos
      gen_chi_neg := hinv.gen_chi_neg
      coh_chi_free_neg := hfreen'
      coh_chi_free_pos := hfreep'
      coh_chi_matched_neg := fun D hD hs e' he' T hT T' hT' hne' ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_matched_neg D h hs e' he' T hT T' hT' hne'
        · have h1 := heq_other e' he' T hT
          dsimp [C']; simp only [h1, ↓reduceIte]
          exact hinv.coh_chi_matched_neg C hC hs e' (Finset.mem_erase.mp he').2 T hT T' hT' hne'
      coh_chi_matched_pos := fun D hD hs e' he' T hT T' hT' hne' ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_matched_pos D h hs e' he' T hT T' hT' hne'
        · have h1 := heq_other e' he' T hT
          dsimp [C']; simp only [h1, ↓reduceIte]
          exact hinv.coh_chi_matched_pos C hC hs e' (Finset.mem_erase.mp he').2 T hT T' hT' hne'
      d_bound := fun D hD T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.d_bound D h T hT
        · by_cases hTS : T = S
          · subst hTS
            have hnc : ¬ cond := by
              by_contra hc; dsimp [C'] at hT; simp only [hc, ↓reduceIte] at hT
              exact (Finset.mem_erase.mp hT).1 rfl
            have hunm_C' : ¬ C'.isMatched T := by
              intro hm
              obtain ⟨e', he', hTe'⟩ := (Cohort.isMatched_iff C' T).mp hm
              exact heq_other e' he' T hTe' rfl
            have hC'_in : C' ∈ st'.cohorts := by simp [st']
            exact cohort_d_bound_of_free hwf' hsmall' hothp' hothn' hfreep' hfreen'
              hdelta hd_le hC'_in hT hunm_C' (lt_of_not_ge hnc)
          · simpa [C', hTS] using hinv.d_bound C hC T (hsub hT) }

private lemma step7_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) {pre post : List (Cohort X)} {C : Cohort X}
    (hL : st.cohorts = pre ++ C :: post) {S S' : Finset X} (hS : S ∈ C.sets)
    (hS' : S' ∈ C.sets) (hne : S ≠ S') (hunm : ¬ C.isMatched S) (hunm' : ¬ C.isMatched S')
    (heqD : C.defeats S = C.defeats S') :
    ({ st with cohorts := pre ++ { C with matching := insert s(S, S') C.matching } :: post } :
      AlgoState X).Invariants F d delta W := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  let C' : Cohort X := { C with matching := insert s(S, S') C.matching }
  have hmem_cases : ∀ D ∈ pre ++ C' :: post, D ∈ st.cohorts ∨ D = C' := by
    intro D hD
    rcases mem_append_cons_cases hD with h | rfl
    · refine Or.inl ?_; rw [hL]
      rcases List.mem_append.mp h with hp | hq
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
    · exact Or.inr rfl
  have hnot_m : ∀ T : Finset X, ¬ C'.isMatched T → ¬ C.isMatched T := by
    intro T hm' hm
    obtain ⟨e, he, hTe⟩ := (Cohort.isMatched_iff C T).mp hm
    exact hm' ((Cohort.isMatched_iff C' T).mpr ⟨e, Finset.mem_insert_of_mem he, hTe⟩)
  refine
    { wf := wellFormed_step7 hinv.wf hL hS hS' hne hunm hunm'
      benign_bound := hinv.benign_bound
      danger_bound := hinv.danger_bound
      banner_mem := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.banner_mem D h
        · exact hinv.banner_mem C hC
      eq_matching := fun D hD e he T hT T' hT' ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.eq_matching D h e he T hT T' hT'
        · rcases Finset.mem_insert.mp he with rfl | heC
          · rcases Sym2.mem_iff.mp hT with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hT' with rfl | rfl <;> simp [C', heqD]
          · exact hinv.eq_matching C hC e heC T hT T' hT'
      small_size := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.small_size D h
        · exact hinv.small_size C hC
      other_threat_pos := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.other_threat_pos D h
        · exact hinv.other_threat_pos C hC
      other_threat_neg := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.other_threat_neg D h
        · exact hinv.other_threat_neg C hC
      coh_opp_threat_pos := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_opp_threat_pos D h
        · exact hinv.coh_opp_threat_pos C hC
      coh_opp_threat_neg := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_opp_threat_neg D h
        · exact hinv.coh_opp_threat_neg C hC
      coh_frozen_banner_size := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_frozen_banner_size D h
        · exact hinv.coh_frozen_banner_size C hC
      banner_cnt := banner_cnt_replace_eq hinv hL rfl rfl
      elim_sum := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.elim_sum D h
        · exact hinv.elim_sum C hC
      gen_chi_pos := hinv.gen_chi_pos
      gen_chi_neg := hinv.gen_chi_neg
      coh_chi_free_neg := fun D hD hs T hT hm ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_free_neg D h hs T hT hm
        · exact hinv.coh_chi_free_neg C hC hs T hT (hnot_m T hm)
      coh_chi_free_pos := fun D hD hs T hT hm ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_free_pos D h hs T hT hm
        · exact hinv.coh_chi_free_pos C hC hs T hT (hnot_m T hm)
      coh_chi_matched_neg := fun D hD hs e he T hT T' hT' hne' ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_matched_neg D h hs e he T hT T' hT' hne'
        · rcases Finset.mem_insert.mp he with rfl | heC
          · have hf1 := hinv.coh_chi_free_neg C hC hs S hS hunm
            have hf2 := hinv.coh_chi_free_neg C hC hs S' hS' hunm'
            dsimp only [C']
            rcases Sym2.mem_iff.mp hT with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hT' with rfl | rfl
            · exact absurd rfl hne'
            · rw [← heqD] at hf2; rw [pow_succ']; linarith
            · rw [heqD] at hf1; rw [pow_succ']; linarith
            · exact absurd rfl hne'
          · exact hinv.coh_chi_matched_neg C hC hs e heC T hT T' hT' hne'
      coh_chi_matched_pos := fun D hD hs e he T hT T' hT' hne' ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_matched_pos D h hs e he T hT T' hT' hne'
        · rcases Finset.mem_insert.mp he with rfl | heC
          · have hf1 := hinv.coh_chi_free_pos C hC hs S hS hunm
            have hf2 := hinv.coh_chi_free_pos C hC hs S' hS' hunm'
            dsimp only [C']
            rcases Sym2.mem_iff.mp hT with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hT' with rfl | rfl
            · exact absurd rfl hne'
            · rw [← heqD] at hf2; rw [pow_succ']; linarith
            · rw [heqD] at hf1; rw [pow_succ']; linarith
            · exact absurd rfl hne'
          · exact hinv.coh_chi_matched_pos C hC hs e heC T hT T' hT' hne'
      d_bound := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.d_bound D h
        · exact hinv.d_bound C hC }

private lemma step8_cohort_banner_sign [DecidableEq X] {F : Finset (Finset X)} {d delta W : ℕ}
    {st : AlgoState X} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta)
    {τ : X → ℝ} (hτ_bound : ∀ x : X, |τ x| ≤ 1)
    (hτ_frozen : ∀ x : X, isFrozenAt st.chi x → τ x = st.chi x)
    (hτ_eqs : SatisfiesLinearEqs st delta τ)
    {C : Cohort X} (hC : C ∈ st.cohorts) (hne : C.sets.Nonempty) :
    if C.sign then 0 < τ C.banner else τ C.banner < 0 := by
  obtain ⟨_, hfree_eq, hmat_eq⟩ := (satisfiesLinearEqs_iff).mp hτ_eqs
  have ha0 : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
  have hother : ∀ S ∈ C.sets,
      signVal C.sign * colorSum τ S - (alphaConst / 2) * thSigned C.sign τ S ≤
      (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) := by
    intro S hS
    have hS_sub : ∀ x ∈ S, |τ x| ≤ 1 := fun x _ ↦ hτ_bound x
    cases hsign : C.sign with
    | true =>
      rw [signVal_true, one_mul, thSigned_true]
      have h8 := (thPos_anti_of_frozen_mono S hτ_frozen hτ_bound).trans
        (hinv.other_threat_pos C hC hsign S hS)
      have hfl := floatSum_le_floatSize hS_sub
      have hchi := colorSum_le_thPos hS_sub
      have hid : colorSum τ S - (alphaConst / 2) * thPos τ S =
          (1 - alphaConst / 2) * colorSum τ S -
            (alphaConst / 2) * ((floatSize τ S : ℝ) - floatSum τ S) := by
        rw [thPos_eq_floatSize_sub_floatSum_add]; ring
      rw [alphaConst_def] at *
      linarith
    | false =>
      rw [signVal_false, neg_one_mul, thSigned_false]
      have h8 := (thNeg_anti_of_frozen_mono S hτ_frozen hτ_bound).trans
        (hinv.other_threat_neg C hC hsign S hS)
      have hfl := neg_floatSize_le_floatSum hS_sub
      have hchi := neg_colorSum_le_thNeg hS_sub
      have hid : -colorSum τ S - (alphaConst / 2) * thNeg τ S =
          (1 - alphaConst / 2) * (-colorSum τ S) -
            (alphaConst / 2) * ((floatSize τ S : ℝ) + floatSum τ S) := by
        rw [thNeg_eq_floatSize_add_floatSum_sub]; ring
      rw [alphaConst_def] at *
      linarith
  have hineq : ∀ (S S' : Finset X), S ∈ C.sets → S' ∈ C.sets → C.defeats S' = C.defeats S →
      (-signVal C.sign) * (colorSum τ S + colorSum τ S') -
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
          (signVal C.sign * τ C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * (thSigned C.sign τ S + thSigned C.sign τ S') -
          2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) →
      if C.sign then 0 < τ C.banner else τ C.banner < 0 := by
    intro S S' hS hS' hD hcomb
    have hb1 := hother S hS
    have hb2 := hother S' hS'
    rw [hD] at hb2
    have hR_id : 2 * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) -
        2 * (rConst delta (C.defeats S) : ℝ) =
        (2 : ℝ) ^ (C.defeats S + 1) * ((delta : ℝ) - (C.defeats S : ℝ)) := by
      simp only [rConst_def, pow_succ]; push_cast; ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (C.defeats S + 1) := by positivity
    have hR_scaled : -2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
        2 * (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) =
        (2 : ℝ) ^ (C.defeats S + 1) *
          ((1 - alphaConst / 2) * ((delta : ℝ) - (C.defeats S : ℝ))) := by
      linear_combination (1 - alphaConst / 2) * hR_id
    have hmul_sq : (-signVal C.sign) * (colorSum τ S + colorSum τ S') =
        -(signVal C.sign * (colorSum τ S + colorSum τ S')) := by ring
    have hcomb' : (2 : ℝ) ^ (C.defeats S + 1) *
        (-(betaConst delta C.r : ℝ) * (signVal C.sign * τ C.banner - 1 + alphaConst)) ≤
        (2 : ℝ) ^ (C.defeats S + 1) *
          ((tw delta C.r : ℝ) + (1 - alphaConst / 2) * ((delta : ℝ) - (C.defeats S : ℝ))) := by
      linarith
    have hdiv := le_of_mul_le_mul_left hcomb' hpow_pos
    have hconst_b := const_ineq_b hdelta C.r
    have hc_delta : (1 - alphaConst / 2) * ((delta : ℝ) - (C.defeats S : ℝ)) ≤ (delta : ℝ) := by
      rw [alphaConst_def]
      have hd_pos : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg _
      have hD_nonneg : (0 : ℝ) ≤ (C.defeats S : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hbeta_pos : (0 : ℝ) < (betaConst delta C.r : ℝ) := by
      rw [betaConst_def]; exact_mod_cast Nat.mul_pos (by norm_num) (tw_pos hdelta C.r)
    have hsign_prod : 0 < signVal C.sign * τ C.banner := by nlinarith
    cases hs : C.sign <;> simp only [hs, signVal_true, signVal_false, one_mul, neg_one_mul,
      ↓reduceIte, Bool.false_eq_true] at hsign_prod ⊢
    · linarith
    · exact hsign_prod
  by_cases hM : C.matching.Nonempty
  · obtain ⟨e, he⟩ := hM
    obtain ⟨S, S', hne', hset⟩ := Finset.card_eq_two.mp
      (Sym2.card_toFinset_of_not_isDiag e (hinv.wf.matching_non_diag C hC e he))
    have hSe : S ∈ e := Sym2.mem_toFinset.mp (hset ▸ Finset.mem_insert_self S {S'})
    have hS'e : S' ∈ e :=
      Sym2.mem_toFinset.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S'))
    have hS := hinv.wf.matching_mem_sets C hC e he S hSe
    have hS' := hinv.wf.matching_mem_sets C hC e he S' hS'e
    have hD := (hinv.eq_matching C hC e he S hSe S' hS'e).symm
    have heq := hmat_eq C hC e he S hSe S' hS'e hne'
    refine hineq S S' hS hS' hD ?_
    cases hsign : C.sign with
    | true =>
      have hm := hinv.coh_chi_matched_pos C hC hsign e he S hSe S' hS'e hne'
      have hth1 := mul_le_mul_of_nonneg_left (thPos_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
      have hth2 := mul_le_mul_of_nonneg_left (thPos_anti_of_frozen_mono S' hτ_frozen hτ_bound) ha0
      simp only [signVal_true, thSigned_true]
      linarith
    | false =>
      have hm := hinv.coh_chi_matched_neg C hC hsign e he S hSe S' hS'e hne'
      have hth1 := mul_le_mul_of_nonneg_left (thNeg_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
      have hth2 := mul_le_mul_of_nonneg_left (thNeg_anti_of_frozen_mono S' hτ_frozen hτ_bound) ha0
      simp only [signVal_false, thSigned_false]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hM
    obtain ⟨S, hS⟩ := hne
    have hunm : ¬ C.isMatched S := Cohort.not_isMatched_empty hM S
    have heq := hfree_eq C hC S hS hunm
    refine hineq S S hS hS rfl ?_
    cases hsign : C.sign with
    | true =>
      have hf := hinv.coh_chi_free_pos C hC hsign S hS hunm
      have hth := mul_le_mul_of_nonneg_left (thPos_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
      simp only [signVal_true, thSigned_true, pow_succ']
      linarith
    | false =>
      have hf := hinv.coh_chi_free_neg C hC hsign S hS hunm
      have hth := mul_le_mul_of_nonneg_left (thNeg_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
      simp only [signVal_false, thSigned_false, pow_succ']
      linarith

private lemma step8_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta) (h5 : ¬ CanStep5 st)
    {τ : X → ℝ} (hτ_bound : ∀ x : X, |τ x| ≤ 1)
    (hτ_frozen : ∀ x : X, isFrozenAt st.chi x → τ x = st.chi x)
    (hτ_eqs : SatisfiesLinearEqs st delta τ) :
    ({ st with chi := τ } : AlgoState X).Invariants F d delta W := by
  obtain ⟨hgen_eq, hfree_eq, hmat_eq⟩ := (satisfiesLinearEqs_iff).mp hτ_eqs
  have ha0 : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
  have ha_nonneg : 0 ≤ alphaConst := by rw [alphaConst_def]; norm_num
  have hnot_fr : ∀ C ∈ st.cohorts, ¬ isFrozenAt st.chi C.banner :=
    fun C hC hfr ↦ h5 ((canStep5_iff).mpr ⟨C, hC, hfr⟩)
  refine
    { wf := { hinv.wf with chi_bound := hτ_bound }
      benign_bound := fun S hS ↦
        (thMax_anti_of_frozen_mono S hτ_frozen hτ_bound).trans (hinv.benign_bound S hS)
      danger_bound := danger_bound_of_chi_step hinv hdelta hτ_bound hτ_frozen
        (fun S hSG _ _ ↦ by rw [hgen_eq S hSG]; linarith)
        (fun S hSG _ _ ↦ by rw [hgen_eq S hSG]; linarith)
      banner_mem := hinv.banner_mem
      eq_matching := hinv.eq_matching
      small_size := fun C hC S hS ↦
        (Nat.add_le_add_right (floatSize_le_of_frozen_mono S hτ_frozen) _).trans
          (hinv.small_size C hC S hS)
      other_threat_pos := fun C hC hs S hS ↦
        (thPos_anti_of_frozen_mono S hτ_frozen hτ_bound).trans (hinv.other_threat_pos C hC hs S hS)
      other_threat_neg := fun C hC hs S hS ↦
        (thNeg_anti_of_frozen_mono S hτ_frozen hτ_bound).trans (hinv.other_threat_neg C hC hs S hS)
      coh_opp_threat_pos := fun C hC hs S hS ↦ by
        refine ⟨(thNeg_anti_of_frozen_mono S hτ_frozen hτ_bound).trans
          (hinv.coh_opp_threat_pos C hC hs S hS).1, fun hfrC ↦ ?_⟩
        have hb := step8_cohort_banner_sign hinv hdelta hτ_bound hτ_frozen hτ_eqs hC ⟨S, hS⟩
        simp only [hs, ↓reduceIte] at hb
        have hτ1 : τ C.banner = 1 := by
          rcases hfrC with h1 | hm1
          · exact h1
          · linarith
        have hdrop := thNeg_add_two_le_of_frozen_mono hτ_frozen hτ_bound
          (hinv.banner_mem C hC S hS) (hnot_fr C hC) hτ1
        have h1 := (hinv.coh_opp_threat_pos C hC hs S hS).1
        linarith
      coh_opp_threat_neg := fun C hC hs S hS ↦ by
        refine ⟨(thPos_anti_of_frozen_mono S hτ_frozen hτ_bound).trans
          (hinv.coh_opp_threat_neg C hC hs S hS).1, fun hfrC ↦ ?_⟩
        have hb := step8_cohort_banner_sign hinv hdelta hτ_bound hτ_frozen hτ_eqs hC ⟨S, hS⟩
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hb
        have hτm1 : τ C.banner = -1 := by
          rcases hfrC with h1 | hm1
          · linarith
          · exact hm1
        have hdrop := thPos_add_two_le_of_frozen_mono hτ_frozen hτ_bound
          (hinv.banner_mem C hC S hS) (hnot_fr C hC) hτm1
        have h1 := (hinv.coh_opp_threat_neg C hC hs S hS).1
        linarith
      coh_frozen_banner_size := fun C hC hfrC S hS ↦ by
        have hdrop := floatSize_add_one_le_of_frozen_mono hτ_frozen
          (hinv.banner_mem C hC S hS) (hnot_fr C hC) hfrC
        have hpow := Nat.one_le_pow (C.defeats S) 2 (by norm_num)
        have hsm := hinv.small_size C hC S hS
        dsimp only
        omega
      banner_cnt := hinv.banner_cnt
      elim_sum := hinv.elim_sum
      gen_chi_pos := gen_chi_pos_of_colorSum_le hinv hτ_bound hτ_frozen
        (fun S hSG ↦ (hgen_eq S hSG).le)
      gen_chi_neg := gen_chi_neg_of_neg_colorSum_le hinv hτ_bound hτ_frozen
        (fun S hSG ↦ by rw [hgen_eq S hSG])
      coh_chi_free_neg := fun C hC hs S hS hm ↦ by
        have heq := hfree_eq C hC S hS hm
        have hth := mul_le_mul_of_nonneg_left (thNeg_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
        have hf := hinv.coh_chi_free_neg C hC hs S hS hm
        linarith
      coh_chi_free_pos := fun C hC hs S hS hm ↦ by
        have heq := hfree_eq C hC S hS hm
        have hth := mul_le_mul_of_nonneg_left (thPos_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
        have hf := hinv.coh_chi_free_pos C hC hs S hS hm
        linarith
      coh_chi_matched_neg := fun C hC hs e he S hSe S' hS'e hne ↦ by
        have heq := hmat_eq C hC e he S hSe S' hS'e hne
        have hth1 := mul_le_mul_of_nonneg_left (thNeg_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
        have hth2 := mul_le_mul_of_nonneg_left (thNeg_anti_of_frozen_mono S' hτ_frozen hτ_bound) ha0
        have hm := hinv.coh_chi_matched_neg C hC hs e he S hSe S' hS'e hne
        linarith
      coh_chi_matched_pos := fun C hC hs e he S hSe S' hS'e hne ↦ by
        have heq := hmat_eq C hC e he S hSe S' hS'e hne
        have hth1 := mul_le_mul_of_nonneg_left (thPos_anti_of_frozen_mono S hτ_frozen hτ_bound) ha0
        have hth2 := mul_le_mul_of_nonneg_left (thPos_anti_of_frozen_mono S' hτ_frozen hτ_bound) ha0
        have hm := hinv.coh_chi_matched_pos C hC hs e he S hSe S' hS'e hne
        linarith
      d_bound := hinv.d_bound }

private lemma step9_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W)
    {b : X} {D : Finset (Finset X)} {r : ℕ} {sign : Bool} (hr : r < delta)
    (hD_sub : D ⊆ st.general) (hD_card : D.card = W) (hb_float : ¬ isFrozenAt st.chi b)
    (hb_sign : if sign then 1 - alphaConst < st.chi b else 1 - alphaConst < -st.chi b)
    (hD_sets : ∀ S ∈ D, b ∈ S ∧ floatSize st.chi S ≤ d ∧
      (if sign then thNeg st.chi S else thPos st.chi S) = 2 * (d : ℝ) - (r : ℝ)) :
    ({ st with
      general := st.general \ D
      cohorts := st.cohorts ++ [{
        sets := D, banner := b, sign := sign, r := r,
        matching := ∅, defeats := fun _ ↦ 0 }] } :
      AlgoState X).Invariants F d delta W := by
  let Cnew : Cohort X :=
    { sets := D, banner := b, sign := sign, r := r, matching := ∅, defeats := fun _ ↦ 0 }
  have hmem_cases : ∀ C ∈ st.cohorts ++ [Cnew], C ∈ st.cohorts ∨ C = Cnew := fun C hC ↦ by
    rcases List.mem_append.mp hC with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  have hbeta0 : (0 : ℝ) ≤ (betaConst delta r : ℝ) := Nat.cast_nonneg _
  refine
    { wf := wellFormed_step9 hinv.wf hr hD_sub
      benign_bound := hinv.benign_bound
      danger_bound := hinv.danger_bound
      banner_mem := fun C hC S hS ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.banner_mem C h S hS
        · exact (hD_sets S hS).1
      eq_matching := fun C hC e he ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.eq_matching C h e he
        · simp [Cnew] at he
      small_size := fun C hC S hS ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.small_size C h S hS
        · have hsz := (hD_sets S hS).2.1
          simp [Cnew]; omega
      other_threat_pos := fun C hC hs S hS ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.other_threat_pos C h hs S hS
        · have hsign : sign = true := hs
          obtain ⟨_, hsz, hth⟩ := hD_sets S hS
          simp only [hsign, ↓reduceIte] at hth
          have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
          have hpos := thPos_lt_of_thNeg_gt (delta := delta) hsz (by linarith)
          dsimp only [Cnew]; norm_num; linarith
      other_threat_neg := fun C hC hs S hS ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.other_threat_neg C h hs S hS
        · have hsign : sign = false := hs
          obtain ⟨_, hsz, hth⟩ := hD_sets S hS
          simp only [hsign, Bool.false_eq_true, ↓reduceIte] at hth
          have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
          have hneg := thNeg_lt_of_thPos_gt (delta := delta) hsz (by linarith)
          dsimp only [Cnew]; norm_num; linarith
      coh_opp_threat_pos := fun C hC hs S hS ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.coh_opp_threat_pos C h hs S hS
        · have hsign : sign = true := hs
          have hth := (hD_sets S hS).2.2
          simp only [hsign, ↓reduceIte] at hth
          exact ⟨by dsimp only [Cnew]; linarith, fun hfr ↦ absurd hfr hb_float⟩
      coh_opp_threat_neg := fun C hC hs S hS ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.coh_opp_threat_neg C h hs S hS
        · have hsign : sign = false := hs
          have hth := (hD_sets S hS).2.2
          simp only [hsign, Bool.false_eq_true, ↓reduceIte] at hth
          exact ⟨by dsimp only [Cnew]; linarith, fun hfr ↦ absurd hfr hb_float⟩
      coh_frozen_banner_size := fun C hC hfr ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.coh_frozen_banner_size C h hfr
        · exact absurd hfr hb_float
      banner_cnt := fun b₀ ↦ by
        let p : Cohort X → Bool := fun D ↦ @decide (D.banner = b₀) (Classical.decEq X D.banner b₀)
        let f : Cohort X → ℤ := fun D ↦ (W : ℤ) - (D.sets.card : ℤ)
        change (((st.cohorts ++ [Cnew]).filter p).map f).sum ≤ _
        rw [sum_map_filter_append_singleton_zero p f st.cohorts (by simp [f, Cnew, hD_card])]
        exact hinv.banner_cnt b₀
      elim_sum := fun C hC ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.elim_sum C h
        · simp [Cnew, hD_card]
      gen_chi_pos := fun S hS ↦ hinv.gen_chi_pos S (Finset.sdiff_subset hS)
      gen_chi_neg := fun S hS ↦ hinv.gen_chi_neg S (Finset.sdiff_subset hS)
      coh_chi_free_neg := fun C hC hs S hS hm ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.coh_chi_free_neg C h hs S hS hm
        · have hsign : sign = false := hs
          obtain ⟨_, hsz, hth⟩ := hD_sets S hS
          simp only [hsign, Bool.false_eq_true, ↓reduceIte] at hth hb_sign
          have hg := (hinv.gen_chi_pos S (hD_sub hS)).2 r hr hth hsz
          have hbm : (betaConst delta r : ℝ) * (st.chi b + 1 - alphaConst) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hbeta0 (by linarith)
          dsimp only [Cnew]
          simp only [pow_zero, one_mul, rConst_zero, Int.cast_zero, mul_zero, sub_zero]
          linarith
      coh_chi_free_pos := fun C hC hs S hS hm ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.coh_chi_free_pos C h hs S hS hm
        · have hsign : sign = true := hs
          obtain ⟨_, hsz, hth⟩ := hD_sets S hS
          simp only [hsign, ↓reduceIte] at hth hb_sign
          have hg := (hinv.gen_chi_neg S (hD_sub hS)).2 r hr hth hsz
          have hbm : 0 ≤ (betaConst delta r : ℝ) * (st.chi b - 1 + alphaConst) :=
            mul_nonneg hbeta0 (by linarith)
          dsimp only [Cnew]
          simp only [pow_zero, one_mul, rConst_zero, Int.cast_zero, mul_zero, sub_zero]
          linarith
      coh_chi_matched_neg := fun C hC hs e he ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.coh_chi_matched_neg C h hs e he
        · simp [Cnew] at he
      coh_chi_matched_pos := fun C hC hs e he ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.coh_chi_matched_pos C h hs e he
        · simp [Cnew] at he
      d_bound := fun C hC S hS ↦ by
        rcases hmem_cases C hC with h | rfl
        · exact hinv.d_bound C h S hS
        · simp [Cnew] }

/-- **Main step preservation theorem (`algoStep_preserves_invariants`)**: every `AlgoStep`
from a state satisfying all 14 invariants (with `12 ≤ logStar d`, `delta = logStar d`, and
`W = cohortSize d`) preserves `AlgoState.Invariants F d (logStar d) (cohortSize d)`. -/
theorem algoStep_preserves_invariants [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    {st st' : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (hstep : AlgoStep F d (logStar d) (cohortSize d) st st') :
    st'.Invariants F d (logStar d) (cohortSize d) := by
  have hdelta : 1 ≤ logStar d := by omega
  have hd_le : logStar d ≤ d :=
    (const_ineq_a (logStar d) (logStar d - 1)).trans (by have := sixteen_tw_lt_d hd; omega)
  cases hstep with
  | step1 S hS hth => exact step1_preserves_invariants hinv hS hth
  | step2 _ pre post C hL hEmpty => exact step2_preserves_invariants hinv hL hEmpty
  | step3_pos _ _ x hx => exact step3_pos_preserves_invariants hinv hdelta hx
  | step3_neg _ _ x hx => exact step3_neg_preserves_invariants hinv hdelta hx
  | step4 _ _ _ pre post C hL S hS hunm hth =>
    exact step4_preserves_invariants hinv hL hS hunm hth
  | step5 _ _ _ _ pre post C hL hfr =>
    exact step5_preserves_invariants hinv hdelta hd_le hL hfr
  | step6 _ _ _ _ h5 pre post C hL e he S S' he_eq hne hsz hfin =>
    exact step6_preserves_invariants hd hinv h5 hL he he_eq hne hsz hfin
  | step7 _ _ _ _ _ _ pre post C hL S S' hS hS' hne hunm hunm' heqD =>
    exact step7_preserves_invariants hinv hL hS hS' hne hunm hunm' heqD
  | step8 _ _ _ _ h5 _ _ _ τ hτ_bound hτ_frozen hτ_eqs _ =>
    exact step8_preserves_invariants hinv hdelta h5 hτ_bound hτ_frozen hτ_eqs
  | step9 _ _ _ _ _ _ _ _ _ b D r sign hr hD_sub hD_card hb_float hb_sign hD_sets =>
    exact step9_preserves_invariants hinv hr hD_sub hD_card hb_float hb_sign hD_sets

end LateStepsPreservation

section TerminationAndRounding

variable {X : Type*}

/-- Boolean indicator for whether cohort `C`'s banner is frozen under `χ`. -/
noncomputable def isFrozenBannerBool (χ : X → ℝ) (C : Cohort X) : Bool :=
  @decide (isFrozenAt χ C.banner) (Classical.propDecidable _)

/-- Lexicographic termination potential `I` for Bukh's algorithm:
`(nonBenignCount, floatingCount, frozenBannerCohorts, generalCount, unmatchedCohortWork)`.
Strictly decreases across every `AlgoStep` from a `WellFormed` state (for `1 ≤ W`). -/
noncomputable def algoPotential [Fintype X] [DecidableEq X]
    (F : Finset (Finset X)) (st : AlgoState X) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex
    ((F \ st.benign).card,
     toLex (numFloating st.chi,
     toLex ((st.cohorts.filter (isFrozenBannerBool st.chi)).length,
     toLex (st.general.card,
       (st.cohorts.map fun C ↦ 1 + C.sets.card - C.matching.card).sum))))

private lemma mem_F_of_mem_general [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {S : Finset X} (hS : S ∈ st.general) :
    S ∈ F := by
  rw [hwf.cover]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hS)

private lemma mem_F_of_mem_cohort [DecidableEq X] {F : Finset (Finset X)} {delta : ℕ}
    {st : AlgoState X} (hwf : st.WellFormed F delta) {C : Cohort X} (hC : C ∈ st.cohorts)
    {S : Finset X} (hS : S ∈ C.sets) : S ∈ F := by
  rw [hwf.cover]
  exact Finset.mem_union_right _ (mem_foldr_sets_iff.mpr ⟨C, hC, hS⟩)

private lemma card_sdiff_insert_lt [DecidableEq X] {F B : Finset (Finset X)} {S : Finset X}
    (hSF : S ∈ F) (hSB : S ∉ B) : (F \ insert S B).card < (F \ B).card := by
  have heq : F \ insert S B = (F \ B).erase S := by
    ext T; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
  have hS_in : S ∈ F \ B := Finset.mem_sdiff.mpr ⟨hSF, hSB⟩
  rw [heq]
  exact Finset.card_erase_lt_of_mem hS_in

private lemma card_matching_add_two_le_sets [DecidableEq X] {F : Finset (Finset X)}
    {delta : ℕ} {st : AlgoState X} (hwf : st.WellFormed F delta) {C : Cohort X}
    (hC : C ∈ st.cohorts) {S S' : Finset X} (hS : S ∈ C.sets) (hS' : S' ∈ C.sets)
    (hne : S ≠ S') (hunm : ¬ C.isMatched S) (hunm' : ¬ C.isMatched S') :
    2 * C.matching.card + 2 ≤ C.sets.card := by
  have hsub : C.matching.biUnion Sym2.toFinset ⊆ (C.sets.erase S').erase S := by
    intro T hT
    obtain ⟨e, he, hTe⟩ := Finset.mem_biUnion.mp hT
    have hTe' : T ∈ e := Sym2.mem_toFinset.mp hTe
    have hTC : T ∈ C.sets := hwf.matching_mem_sets C hC e he T hTe'
    have hTS : T ≠ S := fun h ↦ hunm ⟨e, he, h ▸ hTe'⟩
    have hTS' : T ≠ S' := fun h ↦ hunm' ⟨e, he, h ▸ hTe'⟩
    exact Finset.mem_erase.mpr ⟨hTS, Finset.mem_erase.mpr ⟨hTS', hTC⟩⟩
  have hdisj : (C.matching : Set (Sym2 (Finset X))).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne_e
    rw [Function.onFun, Finset.disjoint_left]
    intro T hT₁ hT₂
    exact Set.disjoint_left.mp (hwf.matching_disjoint C hC he₁ he₂ hne_e)
      (Sym2.mem_toFinset.mp hT₁) (Sym2.mem_toFinset.mp hT₂)
  have hcard_u : (C.matching.biUnion Sym2.toFinset).card = 2 * C.matching.card := by
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ e ∈ C.matching, e.toFinset.card
        = ∑ _e ∈ C.matching, 2 := Finset.sum_congr rfl fun e he ↦
          Sym2.card_toFinset_of_not_isDiag e (hwf.matching_non_diag C hC e he)
      _ = 2 * C.matching.card := by simp [mul_comm]
  have hcard_rhs : ((C.sets.erase S').erase S).card + 2 = C.sets.card := by
    have h1 : (C.sets.erase S').card + 1 = C.sets.card := by
      rw [Finset.card_erase_of_mem hS']; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S', hS'⟩)
    have hSin : S ∈ C.sets.erase S' := Finset.mem_erase.mpr ⟨hne, hS⟩
    have h2 := Finset.card_pos.mpr ⟨S, hSin⟩
    rw [Finset.card_erase_of_mem hSin]
    omega
  have hle := Finset.card_le_card hsub
  omega

private lemma list_filter_append_cons_length {α : Type*} (p : α → Bool) (pre post : List α)
    (a : α) :
    ((pre ++ a :: post).filter p).length =
      ((pre ++ post).filter p).length + if p a then 1 else 0 := by
  simp only [List.filter_append, List.filter_cons, List.length_append]
  cases p a
  · simp
  · simp; omega

private lemma list_map_append_cons_sum {α : Type*} (f : α → ℕ) (pre post : List α) (a : α) :
    ((pre ++ a :: post).map f).sum = ((pre ++ post).map f).sum + f a := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- Strictly decreasing lexicographic potential theorem (`algoPotential_lt_of_step`):
every `AlgoStep` from a `WellFormed` state strictly decreases `algoPotential` when `1 ≤ W`. -/
theorem algoPotential_lt_of_step [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} (hW : 1 ≤ W)
    {st st' : AlgoState X} (hwf : st.WellFormed F delta)
    (hstep : AlgoStep F d delta W st st') :
    algoPotential F st' < algoPotential F st := by
  dsimp only [algoPotential]
  cases hstep with
  | step1 S hS _ =>
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (card_sdiff_insert_lt (mem_F_of_mem_general hwf hS)
      (Finset.disjoint_right.mp hwf.benign_general_disj hS))
  | step2 _ pre post C hL hEmpty =>
    have hC : C ∈ st.cohorts := by rw [hL]; simp
    have hM : C.matching = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases e with ⟨S, _⟩
      have hS := hwf.matching_mem_sets C hC s(S, _) he S (Sym2.mem_mk_left S _)
      simp [hEmpty] at hS
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    have hlen := list_filter_append_cons_length (isFrozenBannerBool st.chi) pre post C
    rw [Prod.Lex.toLex_lt_toLex]
    cases hp : isFrozenBannerBool st.chi C
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, add_zero] at hlen
      refine Or.inr ⟨by dsimp; rw [hL]; exact hlen.symm, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
      have hsum := list_map_append_cons_sum
        (fun D : Cohort X ↦ 1 + D.sets.card - D.matching.card) pre post C
      dsimp; rw [hL, hsum, hEmpty, hM]; simp
    · simp only [hp, ↓reduceIte] at hlen
      exact Or.inl (by dsimp; rw [hL]; omega)
  | step3_pos _ _ x hx =>
    obtain ⟨_, hx_fl, _⟩ := (canStep3Pos_iff).mp hx
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inl ?_
    have h1 := one_le_floatSize_of_mem hx_fl (Finset.mem_univ x)
    have hsz := floatSize_update hx_fl (Or.inl rfl) (Finset.univ : Finset X)
    simp only [Finset.mem_univ, ↓reduceIte] at hsz
    rw [numFloating_def, numFloating_def]; dsimp only; omega
  | step3_neg _ _ x hx =>
    obtain ⟨_, hx_fl, _⟩ := (canStep3Neg_iff).mp hx
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inl ?_
    have h1 := one_le_floatSize_of_mem hx_fl (Finset.mem_univ x)
    have hsz := floatSize_update hx_fl (Or.inr rfl) (Finset.univ : Finset X)
    simp only [Finset.mem_univ, ↓reduceIte] at hsz
    rw [numFloating_def, numFloating_def]; dsimp only; omega
  | step4 _ _ _ pre post C hL S hS _ _ =>
    have hC : C ∈ st.cohorts := by rw [hL]; simp
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (card_sdiff_insert_lt (mem_F_of_mem_cohort hwf hC hS)
      (Finset.disjoint_right.mp (hwf.benign_cohort_disj C hC) hS))
  | step5 _ _ _ _ pre post C hL hfr =>
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    have hlen := list_filter_append_cons_length (isFrozenBannerBool st.chi) pre post C
    have hp : isFrozenBannerBool st.chi C = true := by
      rw [isFrozenBannerBool, @decide_eq_true_eq _ (Classical.propDecidable _)]; exact hfr
    simp only [hp, ↓reduceIte] at hlen
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by dsimp; rw [hL]; omega)
  | step6 _ _ _ _ _ pre post C hL e he S S' he_eq _ _ _ =>
    have hC : C ∈ st.cohorts := by rw [hL]; simp
    have hS' : S' ∈ C.sets := hwf.matching_mem_sets C hC e he S' (he_eq ▸ Sym2.mem_mk_right S S')
    have hS : S ∈ C.sets := hwf.matching_mem_sets C hC e he S (he_eq ▸ Sym2.mem_mk_left S S')
    have hS'B : S' ∉ st.benign := Finset.disjoint_right.mp (hwf.benign_cohort_disj C hC) hS'
    have hSB : S ∉ st.benign := Finset.disjoint_right.mp (hwf.benign_cohort_disj C hC) hS
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inl ?_
    dsimp only
    split_ifs
    · have h1 := card_sdiff_insert_lt (mem_F_of_mem_cohort hwf hC hS') hS'B
      by_cases hSS' : S = S'
      · subst hSS'; simpa [Finset.insert_idem] using h1
      · have hS_not : S ∉ insert S' st.benign := by simp [hSS', hSB]
        exact (card_sdiff_insert_lt (mem_F_of_mem_cohort hwf hC hS) hS_not).trans h1
    · exact card_sdiff_insert_lt (mem_F_of_mem_cohort hwf hC hS') hS'B
  | step7 _ _ _ _ _ _ pre post C hL S S' hS hS' hne hunm hunm' _ =>
    have hC : C ∈ st.cohorts := by rw [hL]; simp
    let C' : Cohort X := { C with matching := insert s(S, S') C.matching }
    have hcard_le := card_matching_add_two_le_sets hwf hC hS hS' hne hunm hunm'
    have he_not : s(S, S') ∉ C.matching := fun hm ↦ hunm ⟨s(S, S'), hm, Sym2.mem_mk_left S S'⟩
    have hM' : C'.matching.card = C.matching.card + 1 := Finset.card_insert_of_notMem he_not
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    have hlen1 := list_filter_append_cons_length (isFrozenBannerBool st.chi) pre post C'
    have hlen2 := list_filter_append_cons_length (isFrozenBannerBool st.chi) pre post C
    have hp_eq : isFrozenBannerBool st.chi C' = isFrozenBannerBool st.chi C := rfl
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨by dsimp; rw [hL, hlen1, hlen2, hp_eq], ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    let f : Cohort X → ℕ := fun D ↦ 1 + D.sets.card - D.matching.card
    have hs1 := list_map_append_cons_sum f pre post C'
    have hs2 := list_map_append_cons_sum f pre post C
    have hf_lt : f C' < f C := by dsimp [f, C']; rw [hM']; omega
    dsimp; rw [hL, hs1, hs2]; omega
  | step8 _ _ _ _ _ _ _ _ τ _ _ _ hτ_more =>
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; exact Or.inl hτ_more
  | step9 _ _ _ _ _ _ _ _ _ b D r sign _ hD_sub hD_card hb_float _ _ =>
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨rfl, ?_⟩
    let Cnew : Cohort X :=
      { sets := D, banner := b, sign := sign, r := r, matching := ∅, defeats := fun _ ↦ 0 }
    have hfalse : isFrozenBannerBool st.chi Cnew = false := by
      rw [isFrozenBannerBool, @decide_eq_false_iff_not _ (Classical.propDecidable _)]
      exact hb_float
    have hp_eq : ((st.cohorts ++ [Cnew]).filter (isFrozenBannerBool st.chi)).length =
        (st.cohorts.filter (isFrozenBannerBool st.chi)).length := by
      simp [List.filter_append, hfalse]
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inr ⟨hp_eq, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex]; refine Or.inl ?_
    have hcard_sdiff : (st.general \ D).card + D.card = st.general.card := by
      have h := Finset.card_sdiff_add_card_inter st.general D
      rwa [Finset.inter_eq_right.mpr hD_sub] at h
    dsimp; omega

/-- Final rounding theorem (`exists_signVector_of_benign_eq`): when the algorithm reaches a
state with `F = st.benign` satisfying the invariants (in particular `benign_bound` and
`chi_bound`), rounding every floating coordinate arbitrarily to `±1` yields a full sign vector
`ε : X → ℝ` with `|colorSum ε S| ≤ 2 * d - delta` for every `S ∈ F`. -/
theorem exists_signVector_of_benign_eq [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    (hdone : F = st.benign) :
    ∃ ε : X → ℝ, IsSignVector ε ∧ ∀ S ∈ F, |colorSum ε S| ≤ 2 * (d : ℝ) - (delta : ℝ) := by
  let ε : X → ℝ := fun x ↦ if st.chi x = -1 then -1 else 1
  have hε_sv : IsSignVector ε := (isSignVector_iff).mpr fun x ↦ by
    dsimp [ε]; split_ifs <;> simp
  refine ⟨ε, hε_sv, fun S hS ↦ ?_⟩
  have hfr : ∀ x ∈ S, isFrozenAt st.chi x → ε x = st.chi x := fun x _ hfx ↦ by
    rcases hfx with h1 | hm1
    · dsimp [ε]; rw [h1]; norm_num
    · dsimp [ε]; simp [hm1]
  have hε_bound : ∀ x ∈ S, |ε x| ≤ 1 := fun x _ ↦ (hε_sv.abs_eq_one x).le
  exact (abs_colorSum_le_thMax_of_frozen_agree hfr hε_bound).trans
    (hinv.benign_bound S (hdone ▸ hS))

/-- Discrepancy corollary of `exists_signVector_of_benign_eq`: a completed state with
`F = st.benign` witnesses `HasSetDiscrepancyAtMost (F : Set (Finset X)) (2 * d - delta)`. -/
theorem hasSetDiscrepancyAtMost_of_benign_eq [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    (hdone : F = st.benign) :
    HasSetDiscrepancyAtMost (F : Set (Finset X)) (2 * (d : ℝ) - (delta : ℝ)) := by
  obtain ⟨ε, hε, hbound⟩ := exists_signVector_of_benign_eq hinv hdone
  refine (hasSetDiscrepancyAtMost_iff).mpr ⟨ε, hε, fun S hS ↦ ?_⟩
  simpa [colorSum_def] using hbound S (Finset.mem_coe.mp hS)

end TerminationAndRounding

end Papers.arxiv_1306_6081
