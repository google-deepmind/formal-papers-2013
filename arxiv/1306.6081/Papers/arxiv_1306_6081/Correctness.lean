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

public import Papers.arxiv_1306_6081.Algorithm

/-!
# Correctness of Bukh's Algorithm: Section 4 Lemmas and Initialization (`arXiv:1306.6081v1`)

This module proves all six helper lemmas of Section 4 (`lem:thmonotone`, `lem:genonesided_benign`,
`lem:onesided_benign`, `lem:other_chi_bound`, `lem:bannersign`, `lem:Dbound`) and verifies that
`initAlgoState F` satisfies all fourteen invariants. Invariant preservation across Steps 1–9,
termination, and final rounding appear in `Papers/arxiv-1306.6081/Invariants.lean`.

## Main declarations

- `Papers.«arxiv-1306.6081».thPos_anti_of_frozen_mono`,
  `Papers.«arxiv-1306.6081».thNeg_anti_of_frozen_mono`,
  `Papers.«arxiv-1306.6081».thMax_anti_of_frozen_mono`: `\label{lem:thmonotone}`.
- `Papers.«arxiv-1306.6081».thNeg_lt_of_thPos_gt`, `Papers.«arxiv-1306.6081».thPos_lt_of_thNeg_gt`:
  Lemma `lem:genonesided_benign`.
- `Papers.«arxiv-1306.6081».cohort_onesided_benign`: Lemma `lem:onesided_benign`.
- `Papers.«arxiv-1306.6081».cohort_other_chi_bound`: repaired Lemma `lem:other_chi_bound`
  (retaining factor `1 - γ` on $\Delta + 2 - 2^{D+1}$ when $\Delta + 2 - 2^{D+1} < 0$).
- `Papers.«arxiv-1306.6081».cohort_banner_sign`: Lemma `lem:bannersign`.
- `Papers.«arxiv-1306.6081».cohort_d_bound_of_free`: Lemma `lem:Dbound`.
- `Papers.«arxiv-1306.6081».initAlgoState_invariants`: all 14 invariants hold at initialization.
- `Papers.«arxiv-1306.6081».rConst_scaled_step_bound`: auxiliary bound
  `-2(1 - \alpha/2) R_D + (1 - \alpha/2)(\Delta + 2 - 2^{D+1}) \le 2^{4\mathrm{Tw}_r}\Delta`
  for `D ≤ 4 * tw delta r`.

## Source correspondence

From `bf2.tex`:
- Section 4, Lemmas 1–6 (`\label{lem:thmonotone}` .. `\label{lem:Dbound}`, lines 571–684).
- Section 4, initialization verification (lines 686–688).

## Formalization notes

See `README.md#formalization-notes` for both inequality `(4e)` at $\Delta = 11$ and Lemma
`lem:other_chi_bound` (lines 600–622, dropping `1 - γ` when $\Delta + 2 - 2^{D+1} < 0$) and the
resulting `(1 - \alpha/2) R_D` scaling in Invariants 12–13.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section Section4Lemmas

variable {X : Type*}

/-- **Lemma (`lem:thmonotone`)**: if every element frozen in `χ₁` remains frozen with the same
sign in `χ₂`, then $\mathrm{Th}_+(S)$ is non-increasing. -/
lemma thPos_anti_of_frozen_mono {χ₁ χ₂ : X → ℝ} (S : Finset X)
    (hfr : ∀ x : X, isFrozenAt χ₁ x → χ₂ x = χ₁ x) (hχ₂ : ∀ x : X, |χ₂ x| ≤ 1) :
    thPos χ₂ S ≤ thPos χ₁ S := by
  classical
  let A₁ := S.filter fun x ↦ isFrozenAt χ₁ x
  let A₂ := S.filter fun x ↦ isFrozenAt χ₂ x
  have hsub : A₁ ⊆ A₂ := by
    intro x hx
    obtain ⟨hxS, h1⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    rw [isFrozenAt_iff, hfr x h1]
    exact h1
  let D := A₂ \ A₁
  have hD_part : A₁ ∪ D = A₂ := Finset.union_sdiff_of_subset hsub
  have hD_disj : Disjoint A₁ D := Finset.disjoint_sdiff
  have hsz_eq : floatSize χ₁ S = floatSize χ₂ S + D.card := by
    rw [floatSize_def, floatSize_def]
    have h1 : (S.filter fun x ↦ ¬ isFrozenAt χ₁ x).card + A₁.card = S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ isFrozenAt χ₁ x)
      rw [add_comm] at h
      exact h
    have h2 : (S.filter fun x ↦ ¬ isFrozenAt χ₂ x).card + A₂.card = S.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ isFrozenAt χ₂ x)
      rw [add_comm] at h
      exact h
    have hA2 : A₂.card = A₁.card + D.card := by
      rw [← hD_part, Finset.card_union_of_disjoint hD_disj]
    omega
  have hfr_diff : frozenSum χ₂ S - frozenSum χ₁ S = ∑ x ∈ D, χ₂ x := by
    rw [frozenSum_def, frozenSum_def]
    have hsplit : ∑ x ∈ A₂, χ₂ x = (∑ x ∈ A₁, χ₂ x) + ∑ x ∈ D, χ₂ x := by
      rw [← hD_part, Finset.sum_union hD_disj]
    have hA1_eq : ∑ x ∈ A₁, χ₂ x = ∑ x ∈ A₁, χ₁ x :=
      Finset.sum_congr rfl fun x hx ↦ hfr x (Finset.mem_filter.mp hx).2
    change ∑ x ∈ A₂, χ₂ x - ∑ x ∈ A₁, χ₁ x = ∑ x ∈ D, χ₂ x
    linarith
  have hD_bound : ∑ x ∈ D, χ₂ x ≤ D.card := by
    calc
      ∑ x ∈ D, χ₂ x ≤ ∑ x ∈ D, |χ₂ x| := Finset.sum_le_sum fun x _ ↦ le_abs_self _
      _ ≤ ∑ _x ∈ D, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ hχ₂ x
      _ = D.card := by simp
  rw [thPos_def, thPos_def, hsz_eq, Nat.cast_add]
  linarith

/-- **Lemma (`lem:thmonotone`)**, negative threat: under frozen monotonicity, $\mathrm{Th}_-(S)$
is non-increasing. -/
lemma thNeg_anti_of_frozen_mono {χ₁ χ₂ : X → ℝ} (S : Finset X)
    (hfr : ∀ x : X, isFrozenAt χ₁ x → χ₂ x = χ₁ x) (hχ₂ : ∀ x : X, |χ₂ x| ≤ 1) :
    thNeg χ₂ S ≤ thNeg χ₁ S := by
  have hneg : ∀ x : X, isFrozenAt (-χ₁) x → (-χ₂) x = (-χ₁) x := by
    intro x hx
    have hx' : isFrozenAt χ₁ x := by
      rcases hx with h1 | hm1
      · right; simp only [Pi.neg_apply] at h1; linarith
      · left; simp only [Pi.neg_apply] at hm1; linarith
    simp [hfr x hx']
  have hneg2 : ∀ x : X, |(-χ₂) x| ≤ 1 := fun x ↦ by simpa using hχ₂ x
  have hpos := thPos_anti_of_frozen_mono S hneg hneg2
  have hconv : ∀ χ : X → ℝ, thPos (-χ) S = thNeg χ S := by
    intro χ
    classical
    have hfeq : (S.filter fun x ↦ isFrozenAt (-χ) x) = S.filter fun x ↦ isFrozenAt χ x := by
      ext x; simp only [Finset.mem_filter, isFrozenAt_iff, Pi.neg_apply]
      constructor <;> rintro ⟨hx, h | h⟩ <;> refine ⟨hx, ?_⟩
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
    have hneq : (S.filter fun x ↦ ¬ isFrozenAt (-χ) x) = S.filter fun x ↦ ¬ isFrozenAt χ x := by
      ext x; simp only [Finset.mem_filter, isFrozenAt_iff, Pi.neg_apply]
      constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun h' ↦ h ?_⟩ <;> rcases h' with h1 | h1
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
    rw [thPos_def, thNeg_def, floatSize_def, floatSize_def, hneq, frozenSum_def, frozenSum_def,
      hfeq]
    simp [Finset.sum_neg_distrib, sub_eq_add_neg]
  rwa [hconv, hconv] at hpos

/-- **Lemma (`lem:thmonotone`)**, combined threat: under frozen monotonicity, $\mathrm{Th}(S)$ is
non-increasing. -/
lemma thMax_anti_of_frozen_mono {χ₁ χ₂ : X → ℝ} (S : Finset X)
    (hfr : ∀ x : X, isFrozenAt χ₁ x → χ₂ x = χ₁ x) (hχ₂ : ∀ x : X, |χ₂ x| ≤ 1) :
    thMax χ₂ S ≤ thMax χ₁ S :=
  max_le_max (thNeg_anti_of_frozen_mono S hfr hχ₂) (thPos_anti_of_frozen_mono S hfr hχ₂)

/-- Step 3 / Step 8 frozen preservation helper: `AlgoStep` never changes a frozen coordinate. -/
lemma AlgoStep.frozen_mono [Fintype X] [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st st' : AlgoState X} (h : AlgoStep F d delta W st st') :
    ∀ x : X, isFrozenAt st.chi x → st'.chi x = st.chi x := by
  cases h with
  | step3_pos _ _ y hy =>
    intro x hfr
    by_cases hxy : x = y
    · subst hxy; exact absurd hfr hy.2.1
    · simp [Function.update_of_ne hxy]
  | step3_neg _ _ y hy =>
    intro x hfr
    by_cases hxy : x = y
    · subst hxy; exact absurd hfr hy.2.1
    · simp [Function.update_of_ne hxy]
  | step8 _ _ _ _ _ _ _ _ τ _ hτ_fr _ _ => exact hτ_fr
  | _ => intro _ _; rfl

/-- **Lemma (`lem:genonesided_benign`)**, `+` branch: if $\mathrm{Sz}(S) \le d$ and
$\mathrm{Th}_+(S) > 2d - \Delta$, then $\mathrm{Th}_-(S) < \Delta$. -/
lemma thNeg_lt_of_thPos_gt {χ : X → ℝ} {S : Finset X} {d delta : ℕ}
    (hsz : floatSize χ S ≤ d) (hth : 2 * (d : ℝ) - (delta : ℝ) < thPos χ S) :
    thNeg χ S < (delta : ℝ) := by
  have hsum := thPos_add_thNeg χ S
  have hszr : (floatSize χ S : ℝ) ≤ d := by exact_mod_cast hsz
  linarith

/-- **Lemma (`lem:genonesided_benign`)**, `-` branch: if $\mathrm{Sz}(S) \le d$ and
$\mathrm{Th}_-(S) > 2d - \Delta$, then $\mathrm{Th}_+(S) < \Delta$. -/
lemma thPos_lt_of_thNeg_gt {χ : X → ℝ} {S : Finset X} {d delta : ℕ}
    (hsz : floatSize χ S ≤ d) (hth : 2 * (d : ℝ) - (delta : ℝ) < thNeg χ S) :
    thPos χ S < (delta : ℝ) := by
  have hsum := thPos_add_thNeg χ S
  have hszr : (floatSize χ S : ℝ) ≤ d := by exact_mod_cast hsz
  linarith

/-- **Lemma (`lem:onesided_benign`)**: under `Invariants` and `delta ≤ d`, every cohort set
$S \in \mathcal{C}_i$ satisfies $\mathrm{Th}_{\varepsilon_i}(S) \le 2d - \Delta$. -/
lemma cohort_onesided_benign [DecidableEq X] {st : AlgoState X} {F : Finset (Finset X)}
    {d delta W : ℕ} (hinv : st.Invariants F d delta W) (hd : delta ≤ d)
    {C : Cohort X} (hC : C ∈ st.cohorts) {S : Finset X} (hS : S ∈ C.sets) :
    thSigned C.sign st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (C.defeats S + 1) := by
    exact_mod_cast
      (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _) : 2 ^ 1 ≤ 2 ^ (C.defeats S + 1))
  have hdeltar : (delta : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  cases hsign : C.sign with
  | true =>
    have h8 := hinv.other_threat_pos C hC hsign S hS
    rw [thSigned_true]
    linarith
  | false =>
    have h8 := hinv.other_threat_neg C hC hsign S hS
    rw [thSigned_false]
    linarith

/-- Minimal-hypothesis core of repaired Lemma `lem:other_chi_bound` (`cohort_other_chi_bound`),
depending only on `|χ x| ≤ 1` and Invariants `8+`/`8-` for a single cohort `C`. -/
lemma cohort_other_chi_bound_of {χ : X → ℝ} {delta : ℕ}
    (hχ : ∀ x : X, |χ x| ≤ 1)
    {C : Cohort X}
    (hothp : C.sign = true → ∀ S ∈ C.sets,
      thPos χ S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1))
    (hothn : C.sign = false → ∀ S ∈ C.sets,
      thNeg χ S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1))
    {S : Finset X} (hS : S ∈ C.sets) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    signVal C.sign * colorSum χ S - γ * thSigned C.sign χ S ≤
      (1 - γ) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) := by
  have hS_sub : ∀ x ∈ S, |χ x| ≤ 1 := fun x _ ↦ hχ x
  cases hsign : C.sign with
  | true =>
    rw [signVal_true, one_mul, thSigned_true]
    have hfl : floatSum χ S ≤ floatSize χ S := floatSum_le_floatSize hS_sub
    have hchi_le : colorSum χ S ≤ thPos χ S := colorSum_le_thPos hS_sub
    have h8 := hothp hsign S hS
    have h1 : colorSum χ S - γ * thPos χ S =
        (1 - γ) * colorSum χ S - γ * ((floatSize χ S : ℝ) - floatSum χ S) := by
      rw [thPos_eq_floatSize_sub_floatSum_add]; ring
    have h2 : (1 - γ) * colorSum χ S ≤ (1 - γ) * thPos χ S :=
      mul_le_mul_of_nonneg_left hchi_le (by linarith)
    have h3 : 0 ≤ γ * ((floatSize χ S : ℝ) - floatSum χ S) :=
      mul_nonneg hγ0 (by linarith)
    have h4 : (1 - γ) * thPos χ S ≤
        (1 - γ) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) :=
      mul_le_mul_of_nonneg_left h8 (by linarith)
    linarith
  | false =>
    rw [signVal_false, neg_one_mul, thSigned_false]
    have hfl : -(floatSize χ S : ℝ) ≤ floatSum χ S := neg_floatSize_le_floatSum hS_sub
    have hchi_le : -colorSum χ S ≤ thNeg χ S := neg_colorSum_le_thNeg hS_sub
    have h8 := hothn hsign S hS
    have h1 : -colorSum χ S - γ * thNeg χ S =
        (1 - γ) * (-colorSum χ S) - γ * ((floatSize χ S : ℝ) + floatSum χ S) := by
      rw [thNeg_eq_floatSize_add_floatSum_sub]; ring
    have h2 : (1 - γ) * (-colorSum χ S) ≤ (1 - γ) * thNeg χ S :=
      mul_le_mul_of_nonneg_left hchi_le (by linarith)
    have h3 : 0 ≤ γ * ((floatSize χ S : ℝ) + floatSum χ S) :=
      mul_nonneg hγ0 (by linarith)
    have h4 : (1 - γ) * thNeg χ S ≤
        (1 - γ) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) :=
      mul_le_mul_of_nonneg_left h8 (by linarith)
    linarith

/-- **Lemma (`lem:other_chi_bound`)** (repaired sharp version valid for all $D \ge 0$ and
$0 \le \gamma \le 1$, including when $\Delta + 2 - 2^{D+1} < 0$): under Invariants `8+`/`8-`,
$\varepsilon_i \chi(S) - \gamma \mathrm{Th}_{\varepsilon_i}(S) \le
(1 - \gamma)(\Delta + 2 - 2^{D[S] + 1})$. -/
lemma cohort_other_chi_bound [DecidableEq X] {st : AlgoState X} {F : Finset (Finset X)}
    {d delta W : ℕ} (hinv : st.Invariants F d delta W) {C : Cohort X} (hC : C ∈ st.cohorts)
    {S : Finset X} (hS : S ∈ C.sets) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    signVal C.sign * colorSum st.chi S - γ * thSigned C.sign st.chi S ≤
      (1 - γ) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) :=
  cohort_other_chi_bound_of hinv.wf.chi_bound
    (fun hsign ↦ hinv.other_threat_pos C hC hsign)
    (fun hsign ↦ hinv.other_threat_neg C hC hsign) hS hγ0 hγ1

/-- Minimal-hypothesis core of Lemma `lem:bannersign` for a single nonempty cohort `C`. -/
lemma cohort_banner_sign_of {χ : X → ℝ} {delta : ℕ} {C : Cohort X}
    (hχ : ∀ x : X, |χ x| ≤ 1)
    (hnd : ∀ e ∈ C.matching, ¬ e.IsDiag)
    (hmems : ∀ e ∈ C.matching, ∀ S ∈ e, S ∈ C.sets)
    (heq : ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, C.defeats S = C.defeats S')
    (hothp : C.sign = true → ∀ S ∈ C.sets,
      thPos χ S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1))
    (hothn : C.sign = false → ∀ S ∈ C.sets,
      thNeg χ S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1))
    (hfreen : C.sign = false → ∀ S ∈ C.sets, ¬ C.isMatched S →
      colorSum χ S +
        (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (χ C.banner + 1 - alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * thNeg χ S -
            (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ))
    (hfreep : C.sign = true → ∀ S ∈ C.sets, ¬ C.isMatched S →
      -colorSum χ S -
        (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (χ C.banner - 1 + alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * thPos χ S -
            (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ))
    (hmatn : C.sign = false → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      colorSum χ S + colorSum χ S' +
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * (χ C.banner + 1 - alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * (thNeg χ S + thNeg χ S') -
            2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ))
    (hmatp : C.sign = true → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      -colorSum χ S - colorSum χ S' -
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * (χ C.banner - 1 + alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * (thPos χ S + thPos χ S') -
            2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ))
    (hdelta : 1 ≤ delta) (hne : C.sets.Nonempty) :
    if C.sign then 0 < χ C.banner else χ C.banner < 0 := by
  classical
  have hineq : ∀ (S S' : Finset X), S ∈ C.sets → S' ∈ C.sets → C.defeats S' = C.defeats S →
      (-signVal C.sign) * (colorSum χ S + colorSum χ S') -
        (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
          (signVal C.sign * χ C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * (thSigned C.sign χ S + thSigned C.sign χ S') -
          2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) →
      if C.sign then 0 < χ C.banner else χ C.banner < 0 := by
    intro S S' hS hS' hD hcomb
    have ha0 : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
    have ha1 : alphaConst / 2 ≤ 1 := by rw [alphaConst_def]; norm_num
    have hb1 := cohort_other_chi_bound_of hχ hothp hothn hS ha0 ha1
    have hb2 := cohort_other_chi_bound_of hχ hothp hothn hS' ha0 ha1
    rw [hD] at hb2
    have hsum_b : signVal C.sign * (colorSum χ S + colorSum χ S') -
        (alphaConst / 2) * (thSigned C.sign χ S + thSigned C.sign χ S') ≤
        2 * (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) := by
      linarith
    have hcomb' : -(2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (signVal C.sign * χ C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
          2 * (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) := by
      have hmul_sq : (-signVal C.sign) * (colorSum χ S + colorSum χ S') =
          -(signVal C.sign * (colorSum χ S + colorSum χ S')) := by ring
      linarith
    have hR_id : 2 * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) -
        2 * (rConst delta (C.defeats S) : ℝ) =
        (2 : ℝ) ^ (C.defeats S + 1) * ((delta : ℝ) - (C.defeats S : ℝ)) := by
      simp only [rConst_def, pow_succ]
      push_cast
      ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (C.defeats S + 1) := by positivity
    have hR_scaled : -2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
        2 * (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1)) =
        (2 : ℝ) ^ (C.defeats S + 1) *
          ((1 - alphaConst / 2) * ((delta : ℝ) - (C.defeats S : ℝ))) := by
      linear_combination (1 - alphaConst / 2) * hR_id
    have hdiv : -(betaConst delta C.r : ℝ) * (signVal C.sign * χ C.banner - 1 + alphaConst) ≤
        (tw delta C.r : ℝ) + (1 - alphaConst / 2) * ((delta : ℝ) - (C.defeats S : ℝ)) := by
      have h1 : (2 : ℝ) ^ (C.defeats S + 1) *
          (-(betaConst delta C.r : ℝ) * (signVal C.sign * χ C.banner - 1 + alphaConst)) ≤
          (2 : ℝ) ^ (C.defeats S + 1) *
            ((tw delta C.r : ℝ) + (1 - alphaConst / 2) * ((delta : ℝ) - (C.defeats S : ℝ))) := by
        linarith [hcomb', hR_scaled]
      exact le_of_mul_le_mul_left h1 hpow_pos
    have hconst_b := const_ineq_b hdelta C.r
    have hc_delta : (1 - alphaConst / 2) * ((delta : ℝ) - (C.defeats S : ℝ)) ≤ (delta : ℝ) := by
      rw [alphaConst_def]
      have hd_pos : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg _
      have hD_nonneg : (0 : ℝ) ≤ (C.defeats S : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hstrict : -(betaConst delta C.r : ℝ) *
        (signVal C.sign * χ C.banner - 1 + alphaConst) <
        (betaConst delta C.r : ℝ) * (1 - alphaConst) := by
      linarith [hdiv, hconst_b, hc_delta]
    have hbeta_pos : (0 : ℝ) < (betaConst delta C.r : ℝ) := by
      rw [betaConst_def]
      exact_mod_cast Nat.mul_pos (by norm_num) (tw_pos hdelta C.r)
    have hsign_prod : 0 < signVal C.sign * χ C.banner := by nlinarith
    cases hs : C.sign <;> simp only [hs, signVal_true, signVal_false, one_mul, neg_one_mul,
      ↓reduceIte, Bool.false_eq_true] at hsign_prod ⊢
    · linarith
    · exact hsign_prod
  by_cases hM : C.matching.Nonempty
  · obtain ⟨e, he⟩ := hM
    have hnd_e := hnd e he
    obtain ⟨S, S', hne', hset⟩ := Finset.card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag e hnd_e)
    have hSe : S ∈ e := Sym2.mem_toFinset.mp (hset ▸ Finset.mem_insert_self S {S'})
    have hS'e : S' ∈ e :=
      Sym2.mem_toFinset.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self S'))
    have hS : S ∈ C.sets := hmems e he S hSe
    have hS' : S' ∈ C.sets := hmems e he S' hS'e
    have hD := (heq e he S hSe S' hS'e).symm
    refine hineq S S' hS hS' hD ?_
    cases hsign : C.sign with
    | true =>
      have hm := hmatp hsign e he S hSe S' hS'e hne'
      simp only [signVal_true, thSigned_true]
      linarith
    | false =>
      have hm := hmatn hsign e he S hSe S' hS'e hne'
      simp only [signVal_false, thSigned_false]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hM
    obtain ⟨S, hS⟩ := hne
    have hunm : ¬ C.isMatched S := Cohort.not_isMatched_empty hM S
    refine hineq S S hS hS rfl ?_
    cases hsign : C.sign with
    | true =>
      have hf := hfreep hsign S hS hunm
      have heq1 : -1 * (colorSum χ S + colorSum χ S) -
          (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
            (1 * χ C.banner - 1 + alphaConst) =
          2 * (-colorSum χ S - (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
            (χ C.banner - 1 + alphaConst)) := by
        rw [pow_succ']; ring
      have heq_rhs : (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * (thPos χ S + thPos χ S) -
          2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) =
          2 * ((2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * thPos χ S -
            (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) := by
        rw [pow_succ']; ring
      simp only [signVal_true, thSigned_true]
      rw [heq1, heq_rhs]
      linarith
    | false =>
      have hf := hfreen hsign S hS hunm
      have heq1 : -(-1 : ℝ) * (colorSum χ S + colorSum χ S) -
          (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
            ((-1 : ℝ) * χ C.banner - 1 + alphaConst) =
          2 * (colorSum χ S + (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
            (χ C.banner + 1 - alphaConst)) := by
        rw [pow_succ']; ring
      have heq_rhs : (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
          (alphaConst / 2) * (thNeg χ S + thNeg χ S) -
          2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) =
          2 * ((2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * thNeg χ S -
            (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) := by
        rw [pow_succ']; ring
      simp only [signVal_false, thSigned_false]
      rw [heq1, heq_rhs]
      linarith

/-- **Lemma (`lem:bannersign`)**: if all invariants hold and cohort `C` is non-empty, then
`st.chi C.banner` has strict sign matching `C.sign`. -/
lemma cohort_banner_sign [DecidableEq X] {st : AlgoState X} {F : Finset (Finset X)}
    {d delta W : ℕ} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta)
    {C : Cohort X} (hC : C ∈ st.cohorts) (hne : C.sets.Nonempty) :
    if C.sign then 0 < st.chi C.banner else st.chi C.banner < 0 :=
  cohort_banner_sign_of hinv.wf.chi_bound
    (hinv.wf.matching_non_diag C hC) (hinv.wf.matching_mem_sets C hC)
    (hinv.eq_matching C hC) (hinv.other_threat_pos C hC) (hinv.other_threat_neg C hC)
    (hinv.coh_chi_free_neg C hC) (hinv.coh_chi_free_pos C hC)
    (hinv.coh_chi_matched_neg C hC) (hinv.coh_chi_matched_pos C hC) hdelta hne


/-- **Lemma (`lem:Dbound`)**: if `small_size`, `other_threat_*`, and `coh_chi_free_*` hold (with
`delta ≤ d` and `1 ≤ delta`), then any unmatched $S \in \mathcal{C}_i$ with
$\mathrm{Th}(S) > 2d - \Delta$ satisfies $D[S] \le 4\mathrm{Tw}_{r_i}$. -/
lemma cohort_d_bound_of_free [DecidableEq X] {st : AlgoState X} {F : Finset (Finset X)}
    {d delta : ℕ}
    (hwf : st.WellFormed F delta)
    (hsmall : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets, floatSize st.chi S + 2 ^ (C.defeats S) ≤ d + 1)
    (hothp : ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets,
      thPos st.chi S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1))
    (hothn : ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets,
      thNeg st.chi S ≤ (delta : ℝ) + 2 - (2 : ℝ) ^ (C.defeats S + 1))
    (hfreep : ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets, ¬ C.isMatched S →
      -colorSum st.chi S -
        (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (st.chi C.banner - 1 + alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * thPos st.chi S -
            (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ))
    (hfreen : ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets, ¬ C.isMatched S →
      colorSum st.chi S +
        (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * (st.chi C.banner + 1 - alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) -
            (alphaConst / 2) * thNeg st.chi S -
            (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ))
    (hdelta : 1 ≤ delta) (hd : delta ≤ d)
    {C : Cohort X} (hC : C ∈ st.cohorts) {S : Finset X} (hS : S ∈ C.sets)
    (hunm : ¬ C.isMatched S) (hth : 2 * (d : ℝ) - (delta : ℝ) < thMax st.chi S) :
    C.defeats S ≤ 4 * tw delta C.r := by
  have hS_sub : ∀ x ∈ S, |st.chi x| ≤ 1 := fun x _ ↦ hwf.chi_bound x
  have hfl_le := floatSum_le_floatSize hS_sub
  have hfl_ge := neg_floatSize_le_floatSum hS_sub
  have hsz_le : (floatSize st.chi S : ℝ) ≤ (d : ℝ) + 1 - (2 : ℝ) ^ (C.defeats S) := by
    have hreal : (floatSize st.chi S : ℝ) + ((2 ^ C.defeats S : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast hsmall C hC S hS
    push_cast at hreal
    linarith
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (C.defeats S + 1) := by
    exact_mod_cast
      (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _) : 2 ^ 1 ≤ 2 ^ (C.defeats S + 1))
  have hdeltar : (delta : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp (hwf.chi_bound C.banner)
  have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) := by positivity
  have hineq : (0 : ℝ) ≤ (2 : ℝ) ^ (C.defeats S) *
      ((betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) - 2 + alphaConst) -
      (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
      (2 - alphaConst) + (1 - alphaConst / 2) * (delta : ℝ) := by
    cases hsign : C.sign with
    | true =>
      have hoth : thPos st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) := by
        linarith [hothp C hC hsign S hS]
      have hneg_gt : 2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S := by
        rw [thMax_def] at hth
        rcases lt_max_iff.mp hth with hlt | hlt
        · exact hlt
        · linarith
      have hf := hfreep C hC hsign S hS hunm
      have hb_mul : (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner - 1 + alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * alphaConst :=
        mul_le_mul_of_nonneg_left (by linarith) h2pow_pos
      have hchi_eq : colorSum st.chi S - (alphaConst / 2) * thPos st.chi S =
          (1 - alphaConst) * (floatSize st.chi S : ℝ) + floatSum st.chi S -
            (1 - alphaConst / 2) * thNeg st.chi S := by
        rw [thPos_eq_floatSize_sub_floatSum_add, thNeg_eq_floatSize_add_floatSum_sub]; ring
      have h1ma_pos : 0 ≤ 2 - alphaConst := by rw [alphaConst_def]; norm_num
      have h1ma2_pos : 0 ≤ 1 - alphaConst / 2 := by rw [alphaConst_def]; norm_num
      nlinarith
    | false =>
      have hoth : thNeg st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) := by
        linarith [hothn C hC hsign S hS]
      have hpos_gt : 2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S := by
        rw [thMax_def] at hth
        rcases lt_max_iff.mp hth with hlt | hlt
        · linarith
        · linarith
      have hf := hfreen C hC hsign S hS hunm
      have hb_mul : -((2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner + 1 - alphaConst)) ≤
          (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * alphaConst := by
        have : -(st.chi C.banner + 1 - alphaConst) ≤ alphaConst := by linarith
        have h := mul_le_mul_of_nonneg_left this h2pow_pos
        linarith
      have hchi_eq : -colorSum st.chi S - (alphaConst / 2) * thNeg st.chi S =
          (1 - alphaConst) * (floatSize st.chi S : ℝ) - floatSum st.chi S -
            (1 - alphaConst / 2) * thPos st.chi S := by
        rw [thPos_eq_floatSize_sub_floatSum_add, thNeg_eq_floatSize_add_floatSum_sub]; ring
      have h1ma_pos : 0 ≤ 2 - alphaConst := by rw [alphaConst_def]; norm_num
      have h1ma2_pos : 0 ≤ 1 - alphaConst / 2 := by rw [alphaConst_def]; norm_num
      nlinarith
  have hexpand : (2 : ℝ) ^ (C.defeats S) *
      ((betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) - 2 + alphaConst) -
      (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
      (2 - alphaConst) + (1 - alphaConst / 2) * (delta : ℝ) =
      (2 : ℝ) ^ (C.defeats S) *
        ((betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) +
          (1 - alphaConst / 2) * (delta : ℝ) - (1 - alphaConst / 2) * (C.defeats S : ℝ)) := by
    simp only [rConst_def]
    push_cast
    ring
  rw [hexpand] at hineq
  have h2pow_strict : (0 : ℝ) < (2 : ℝ) ^ (C.defeats S) := by positivity
  have hcoeff : 0 ≤ (betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) +
      (1 - alphaConst / 2) * (delta : ℝ) - (1 - alphaConst / 2) * (C.defeats S : ℝ) := by
    nlinarith
  have ha := const_ineq_a delta C.r
  have hTw_pos : (1 : ℝ) ≤ (tw delta C.r : ℝ) := by exact_mod_cast tw_pos hdelta C.r
  have hdelta_real : (delta : ℝ) ≤ (tw delta C.r : ℝ) := by exact_mod_cast ha
  by_contra hgt
  have h4tw : 4 * tw delta C.r + 1 ≤ C.defeats S := by omega
  have h4twr : 4 * (tw delta C.r : ℝ) + 1 ≤ (C.defeats S : ℝ) := by exact_mod_cast h4tw
  rw [alphaConst_def, betaConst_def] at hcoeff
  push_cast at hcoeff
  nlinarith

/-- Helper bound for Step 5 and Step 6 invariant verification using the `(1 - α/2) R_D` scaling:
for `1 ≤ delta` and `D ≤ 4 * tw delta r`,
`-2 * (1 - alphaConst / 2) * rConst delta D + (1 - alphaConst / 2) * (delta + 2 - 2^{D+1}) ≤
2^{4 * tw delta r} * delta`. -/
lemma rConst_scaled_step_bound {delta r D : ℕ} (hdelta : 1 ≤ delta) (hD : D ≤ 4 * tw delta r) :
    -2 * (1 - alphaConst / 2) * (rConst delta D : ℝ) +
      (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (D + 1)) ≤
      (2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ) := by
  have hraw : -2 * rConst delta D + (delta : ℤ) ≤ (2 : ℤ) ^ (4 * tw delta r) * (delta : ℤ) :=
    neg_two_mul_rConst_add_le hdelta hD
  have hraw_r : -2 * (rConst delta D : ℝ) + (delta : ℝ) ≤
      (2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ) := by
    exact_mod_cast hraw
  have hc0 : 0 ≤ 1 - alphaConst / 2 := by rw [alphaConst_def]; norm_num
  have hc1 : 1 - alphaConst / 2 ≤ 1 := by rw [alphaConst_def]; norm_num
  have hpow_pos : (2 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _) : 2 ^ 1 ≤ 2 ^ (D + 1))
  have hle1 : -2 * (rConst delta D : ℝ) + ((delta : ℝ) + 2 - (2 : ℝ) ^ (D + 1)) ≤
      -2 * (rConst delta D : ℝ) + (delta : ℝ) := by linarith
  have hrhs_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ) := by positivity
  calc
    -2 * (1 - alphaConst / 2) * (rConst delta D : ℝ) +
        (1 - alphaConst / 2) * ((delta : ℝ) + 2 - (2 : ℝ) ^ (D + 1))
      = (1 - alphaConst / 2) *
          (-2 * (rConst delta D : ℝ) + ((delta : ℝ) + 2 - (2 : ℝ) ^ (D + 1))) := by ring
    _ ≤ (1 - alphaConst / 2) * ((2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ)) :=
      mul_le_mul_of_nonneg_left (hle1.trans hraw_r) hc0
    _ ≤ 1 * ((2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ)) := mul_le_mul_of_nonneg_right hc1 hrhs_nonneg
    _ = (2 : ℝ) ^ (4 * tw delta r) * (delta : ℝ) := one_mul _

/-- Initialization (`χ = 0`, `B = ∅`, `G = F`, `cohorts = []`) satisfies all 14 invariants. -/
lemma initAlgoState_invariants [DecidableEq X] (F : Finset (Finset X)) {d delta W : ℕ} :
    (initAlgoState F).Invariants F d delta W := by
  have hwf : (initAlgoState F).WellFormed F delta :=
    { chi_bound := fun _ ↦ by simp
      benign_general_disj := by simp
      benign_cohort_disj := fun _ hC ↦ by simp at hC
      general_cohort_disj := fun _ hC ↦ by simp at hC
      cohorts_pairwise_disj := by simp
      cover := by simp
      cohort_r_lt := fun _ hC ↦ by simp at hC
      matching_non_diag := fun _ hC ↦ by simp at hC
      matching_mem_sets := fun _ hC ↦ by simp at hC
      matching_disjoint := fun _ hC ↦ by simp at hC }
  have hfr0 : ∀ S : Finset X, frozenSum (0 : X → ℝ) S = 0 := by
    intro S; classical
    rw [frozenSum_def]
    exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hth0 : ∀ S : Finset X, thPos (0 : X → ℝ) S = (floatSize (0 : X → ℝ) S : ℝ) ∧
      thNeg (0 : X → ℝ) S = (floatSize (0 : X → ℝ) S : ℝ) := by
    intro S; simp [thPos_def, thNeg_def, hfr0 S]
  refine
    { wf := hwf
      benign_bound := fun _ hS ↦ by simp at hS
      danger_bound := fun S _ hsz ↦ by
        obtain ⟨hp, hn⟩ := hth0 S
        rw [initAlgoState_chi, thMax_def, hp, hn, max_self]
        have hszr : (floatSize (0 : X → ℝ) S : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsz
        linarith
      banner_mem := fun _ hC ↦ by simp at hC
      eq_matching := fun _ hC ↦ by simp at hC
      small_size := fun _ hC ↦ by simp at hC
      other_threat_pos := fun _ hC ↦ by simp at hC
      other_threat_neg := fun _ hC ↦ by simp at hC
      coh_opp_threat_pos := fun _ hC ↦ by simp at hC
      coh_opp_threat_neg := fun _ hC ↦ by simp at hC
      coh_frozen_banner_size := fun _ hC ↦ by simp at hC
      banner_cnt := fun _ ↦ by simp
      elim_sum := fun _ hC ↦ by simp at hC
      gen_chi_pos := fun S _ ↦ by
        have hchi : colorSum (initAlgoState F).chi S = 0 := by simp [colorSum_def]
        rw [hchi]
        refine ⟨fun _ _ ↦ le_rfl, fun r hr hth hsz ↦ ?_⟩
        simp only [initAlgoState_chi] at hth hsz ⊢
        have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
        have hlt := thNeg_lt_of_thPos_gt (delta := delta) hsz (by linarith)
        have htwr : (delta : ℝ) ≤ (tw delta r : ℝ) := by exact_mod_cast const_ineq_a delta r
        rw [alphaConst_def]
        linarith
      gen_chi_neg := fun S _ ↦ by
        have hchi : colorSum (initAlgoState F).chi S = 0 := by simp [colorSum_def]
        rw [hchi, neg_zero]
        refine ⟨fun _ _ ↦ le_rfl, fun r hr hth hsz ↦ ?_⟩
        simp only [initAlgoState_chi] at hth hsz ⊢
        have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
        have hlt := thPos_lt_of_thNeg_gt (delta := delta) hsz (by linarith)
        have htwr : (delta : ℝ) ≤ (tw delta r : ℝ) := by exact_mod_cast const_ineq_a delta r
        rw [alphaConst_def]
        linarith
      coh_chi_free_neg := fun _ hC ↦ by simp at hC
      coh_chi_free_pos := fun _ hC ↦ by simp at hC
      coh_chi_matched_neg := fun _ hC ↦ by simp at hC
      coh_chi_matched_pos := fun _ hC ↦ by simp at hC
      d_bound := fun _ hC ↦ by simp at hC }

/-- **Lemma (`lem:bannersign`, binder-minimal form)**: if all invariants hold and cohort `C` is
non-empty, then `st.chi C.banner` has strict sign matching `C.sign` (`1 ≤ delta` follows
automatically from `C.r < delta` in `WellFormed`). -/
lemma cohort_banner_sign_of_invariants [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d delta W : ℕ} (hinv : st.Invariants F d delta W)
    {C : Cohort X} (hC : C ∈ st.cohorts) (hne : C.sets.Nonempty) :
    if C.sign then 0 < st.chi C.banner else st.chi C.banner < 0 :=
  cohort_banner_sign hinv (by have := hinv.wf.cohort_r_lt C hC; omega) hC hne

private lemma reachable_chi_and_onesided [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} (hd : delta ≤ d) {st : AlgoState X}
    (hreach : Relation.ReflTransGen (AlgoStep F d delta W) (initAlgoState F) st) :
    (∀ x : X, |st.chi x| ≤ 1) ∧
      ∀ C ∈ st.cohorts, C.r < delta ∧ ∀ S ∈ C.sets,
        thSigned C.sign st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ) := by
  induction hreach with
  | refl =>
    exact ⟨fun _ ↦ by simp, fun _ hC ↦ by simp at hC⟩
  | @tail st₁ st₂ _ hstep ih =>
    obtain ⟨hχ₁, hone₁⟩ := ih
    have hfr := hstep.frozen_mono
    have hχ₂ : ∀ x : X, |st₂.chi x| ≤ 1 := by
      cases hstep with
      | step3_pos _ _ y _ =>
        intro x; by_cases hxy : x = y
        · subst hxy; simp
        · simpa [Function.update_of_ne hxy] using hχ₁ x
      | step3_neg _ _ y _ =>
        intro x; by_cases hxy : x = y
        · subst hxy; simp
        · simpa [Function.update_of_ne hxy] using hχ₁ x
      | step8 _ _ _ _ _ _ _ _ _ hτ_bound _ _ _ => exact hτ_bound
      | _ => exact hχ₁
    have hth_anti : ∀ (b : Bool) (S : Finset X),
        thSigned b st₂.chi S ≤ thSigned b st₁.chi S := by
      intro b S
      cases b with
      | true => exact thPos_anti_of_frozen_mono S hfr hχ₂
      | false => exact thNeg_anti_of_frozen_mono S hfr hχ₂
    refine ⟨hχ₂, ?_⟩
    cases hstep with
    | step1 _ _ _ =>
      intro C hC; exact ⟨(hone₁ C hC).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC).2 S hS)⟩
    | step2 _ pre post C₀ hL _ =>
      intro C hC
      have hC₁ : C ∈ st₁.cohorts := by
        rw [hL]
        rcases List.mem_append.mp hC with hp | hq
        · exact List.mem_append.mpr (Or.inl hp)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
      exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
    | step3_pos _ _ _ _ =>
      intro C hC; exact ⟨(hone₁ C hC).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC).2 S hS)⟩
    | step3_neg _ _ _ _ =>
      intro C hC; exact ⟨(hone₁ C hC).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC).2 S hS)⟩
    | step4 _ _ _ pre post C₀ hL S₀ _ _ _ =>
      intro C hC
      dsimp only at hC
      rcases List.mem_append.mp hC with hp | hq
      · have hC₁ : C ∈ st₁.cohorts := by rw [hL]; exact List.mem_append.mpr (Or.inl hp)
        exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
      · rcases List.mem_cons.mp hq with rfl | hpost
        · have hC₁ : C₀ ∈ st₁.cohorts := by rw [hL]; simp
          exact ⟨(hone₁ C₀ hC₁).1, fun S hS ↦
            (hth_anti C₀.sign S).trans ((hone₁ C₀ hC₁).2 S (Finset.erase_subset _ _ hS))⟩
        · have hC₁ : C ∈ st₁.cohorts := by
            rw [hL]; exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))
          exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
    | step5 _ _ _ _ pre post C₀ hL _ =>
      intro C hC
      have hC₁ : C ∈ st₁.cohorts := by
        rw [hL]
        rcases List.mem_append.mp hC with hp | hq
        · exact List.mem_append.mpr (Or.inl hp)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
      exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
    | step6 _ _ _ _ _ pre post C₀ hL _ _ _ _ _ _ _ _ =>
      intro C hC
      dsimp only at hC
      rcases List.mem_append.mp hC with hp | hq
      · have hC₁ : C ∈ st₁.cohorts := by rw [hL]; exact List.mem_append.mpr (Or.inl hp)
        exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
      · rcases List.mem_cons.mp hq with rfl | hpost
        · have hC₁ : C₀ ∈ st₁.cohorts := by rw [hL]; simp
          refine ⟨(hone₁ C₀ hC₁).1, fun S hS ↦ ?_⟩
          have hsub : S ∈ C₀.sets := by
            dsimp only at hS
            split_ifs at hS
            · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hS)
            · exact Finset.erase_subset _ _ hS
          exact (hth_anti C₀.sign S).trans ((hone₁ C₀ hC₁).2 S hsub)
        · have hC₁ : C ∈ st₁.cohorts := by
            rw [hL]; exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))
          exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
    | step7 _ _ _ _ _ _ pre post C₀ hL _ _ _ _ _ _ _ _ =>
      intro C hC
      dsimp only at hC
      rcases List.mem_append.mp hC with hp | hq
      · have hC₁ : C ∈ st₁.cohorts := by rw [hL]; exact List.mem_append.mpr (Or.inl hp)
        exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
      · rcases List.mem_cons.mp hq with rfl | hpost
        · have hC₁ : C₀ ∈ st₁.cohorts := by rw [hL]; simp
          exact ⟨(hone₁ C₀ hC₁).1, fun S hS ↦ (hth_anti C₀.sign S).trans ((hone₁ C₀ hC₁).2 S hS)⟩
        · have hC₁ : C ∈ st₁.cohorts := by
            rw [hL]; exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))
          exact ⟨(hone₁ C hC₁).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC₁).2 S hS)⟩
    | step8 _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro C hC; exact ⟨(hone₁ C hC).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hC).2 S hS)⟩
    | step9 _ _ _ _ _ _ _ _ _ b D r sign hr _ _ _ _ hD_sets =>
      intro C hC
      dsimp only at hC
      rcases List.mem_append.mp hC with hCold | hCnew
      · exact ⟨(hone₁ C hCold).1, fun S hS ↦ (hth_anti C.sign S).trans ((hone₁ C hCold).2 S hS)⟩
      · rw [List.mem_singleton.mp hCnew]
        refine ⟨hr, fun S hS ↦ ?_⟩
        obtain ⟨_, hsz, hth⟩ := hD_sets S hS
        have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
        have hdeltar : (delta : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        cases sign with
        | true =>
          simp only [↓reduceIte] at hth
          have hlt := thPos_lt_of_thNeg_gt (delta := delta) hsz (by linarith)
          dsimp only [thSigned_true]
          linarith
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hth
          have hlt := thNeg_lt_of_thPos_gt (delta := delta) hsz (by linarith)
          dsimp only [thSigned_false]
          linarith

/-- **Lemma (`lem:onesided_benign`, exact trace statement)**: along any `AlgoStep` execution trace
from `initAlgoState F` (which maintains Invariant 1 `i:frozen`), every cohort set
$S \in \mathcal{C}_i$ satisfies $\mathrm{Th}_{\varepsilon_i}(S) \le 2d - \log^* d$. -/
lemma reachable_cohort_onesided_benign [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d W : ℕ} {st : AlgoState X}
    (hreach : Relation.ReflTransGen (AlgoStep F d (logStar d) W) (initAlgoState F) st)
    {C : Cohort X} (hC : C ∈ st.cohorts) {S : Finset X} (hS : S ∈ C.sets) :
    thSigned C.sign st.chi S ≤ 2 * (d : ℝ) - (logStar d : ℝ) :=
  ((reachable_chi_and_onesided (logStar_natCast_le_self d) hreach).2 C hC).2 S hS

/-- **Lemma (`lem:Dbound`, exact trace statement)**: on any state `st` reachable from
`initAlgoState F` via `AlgoStep` satisfying Invariant 7 (`small_size`) and Invariants `12-`/`12+`
(`coh_chi_free_neg`, `coh_chi_free_pos`), every unmatched $S \in C.sets$ with
$\mathrm{Th}(S) > 2d - \Delta$ satisfies $D[S] \le 4\mathrm{Tw}_{r_i}$. -/
lemma reachable_cohort_d_bound_of_free [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d W : ℕ} {st : AlgoState X}
    (hreach : Relation.ReflTransGen (AlgoStep F d (logStar d) W) (initAlgoState F) st)
    (hsmall : ∀ C ∈ st.cohorts, ∀ S ∈ C.sets, floatSize st.chi S + 2 ^ (C.defeats S) ≤ d + 1)
    (hfreen : ∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets, ¬ C.isMatched S →
      colorSum st.chi S +
        (2 : ℝ) ^ (C.defeats S) * (betaConst (logStar d) C.r : ℝ) *
          (st.chi C.banner + 1 - alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S) * (tw (logStar d) C.r : ℝ) -
          (alphaConst / 2) * thNeg st.chi S -
          (1 - alphaConst / 2) * (rConst (logStar d) (C.defeats S) : ℝ))
    (hfreep : ∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets, ¬ C.isMatched S →
      -colorSum st.chi S -
        (2 : ℝ) ^ (C.defeats S) * (betaConst (logStar d) C.r : ℝ) *
          (st.chi C.banner - 1 + alphaConst) ≤
        (2 : ℝ) ^ (C.defeats S) * (tw (logStar d) C.r : ℝ) -
          (alphaConst / 2) * thPos st.chi S -
          (1 - alphaConst / 2) * (rConst (logStar d) (C.defeats S) : ℝ))
    {C : Cohort X} (hC : C ∈ st.cohorts) {S : Finset X} (hS : S ∈ C.sets)
    (hunm : ¬ C.isMatched S) (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thMax st.chi S) :
    C.defeats S ≤ 4 * tw (logStar d) C.r := by
  set delta := logStar d
  obtain ⟨hχ, hone_all⟩ := reachable_chi_and_onesided (logStar_natCast_le_self d) hreach
  obtain ⟨hr_lt, hone_C⟩ := hone_all C hC
  have hdelta : 1 ≤ delta := by omega
  have hone := hone_C S hS
  have hS_sub : ∀ x ∈ S, |st.chi x| ≤ 1 := fun x _ ↦ hχ x
  have hfl_le := floatSum_le_floatSize hS_sub
  have hfl_ge := neg_floatSize_le_floatSum hS_sub
  have hsz_le : (floatSize st.chi S : ℝ) ≤ (d : ℝ) + 1 - (2 : ℝ) ^ (C.defeats S) := by
    have hreal : (floatSize st.chi S : ℝ) + ((2 ^ C.defeats S : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast hsmall C hC S hS
    push_cast at hreal
    linarith
  obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp (hχ C.banner)
  have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) := by positivity
  have hineq : (0 : ℝ) ≤ (2 : ℝ) ^ (C.defeats S) *
      ((betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) - 2 + alphaConst) -
      (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
      (2 - alphaConst) + (1 - alphaConst / 2) * (delta : ℝ) := by
    cases hsign : C.sign with
    | true =>
      rw [hsign, thSigned_true] at hone
      have hneg_gt : 2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S := by
        rw [thMax_def] at hth
        rcases lt_max_iff.mp hth with hlt | hlt
        · exact hlt
        · linarith
      have hf := hfreep C hC hsign S hS hunm
      have hb_mul : (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner - 1 + alphaConst) ≤
          (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * alphaConst :=
        mul_le_mul_of_nonneg_left (by linarith) h2pow_pos
      have hchi_eq : colorSum st.chi S - (alphaConst / 2) * thPos st.chi S =
          (1 - alphaConst) * (floatSize st.chi S : ℝ) + floatSum st.chi S -
            (1 - alphaConst / 2) * thNeg st.chi S := by
        rw [thPos_eq_floatSize_sub_floatSum_add, thNeg_eq_floatSize_add_floatSum_sub]; ring
      have h1ma_pos : 0 ≤ 2 - alphaConst := by rw [alphaConst_def]; norm_num
      have h1ma2_pos : 0 ≤ 1 - alphaConst / 2 := by rw [alphaConst_def]; norm_num
      nlinarith
    | false =>
      rw [hsign, thSigned_false] at hone
      have hpos_gt : 2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S := by
        rw [thMax_def] at hth
        rcases lt_max_iff.mp hth with hlt | hlt
        · linarith
        · exact hlt
      have hf := hfreen C hC hsign S hS hunm
      have hb_mul : -((2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
          (st.chi C.banner + 1 - alphaConst)) ≤
          (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) * alphaConst := by
        have : -(st.chi C.banner + 1 - alphaConst) ≤ alphaConst := by linarith
        linarith [mul_le_mul_of_nonneg_left this h2pow_pos]
      have hchi_eq : -colorSum st.chi S - (alphaConst / 2) * thNeg st.chi S =
          (1 - alphaConst) * (floatSize st.chi S : ℝ) - floatSum st.chi S -
            (1 - alphaConst / 2) * thPos st.chi S := by
        rw [thPos_eq_floatSize_sub_floatSum_add, thNeg_eq_floatSize_add_floatSum_sub]; ring
      have h1ma_pos : 0 ≤ 2 - alphaConst := by rw [alphaConst_def]; norm_num
      have h1ma2_pos : 0 ≤ 1 - alphaConst / 2 := by rw [alphaConst_def]; norm_num
      nlinarith
  have hexpand : (2 : ℝ) ^ (C.defeats S) *
      ((betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) - 2 + alphaConst) -
      (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) +
      (2 - alphaConst) + (1 - alphaConst / 2) * (delta : ℝ) =
      (2 : ℝ) ^ (C.defeats S) *
        ((betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) +
          (1 - alphaConst / 2) * (delta : ℝ) - (1 - alphaConst / 2) * (C.defeats S : ℝ)) := by
    simp only [rConst_def]
    push_cast
    ring
  rw [hexpand] at hineq
  have h2pow_strict : (0 : ℝ) < (2 : ℝ) ^ (C.defeats S) := by positivity
  have hcoeff : 0 ≤ (betaConst delta C.r : ℝ) * alphaConst + (tw delta C.r : ℝ) +
      (1 - alphaConst / 2) * (delta : ℝ) - (1 - alphaConst / 2) * (C.defeats S : ℝ) := by
    nlinarith
  have ha := const_ineq_a delta C.r
  have hTw_pos : (1 : ℝ) ≤ (tw delta C.r : ℝ) := by exact_mod_cast tw_pos hdelta C.r
  have hdelta_real : (delta : ℝ) ≤ (tw delta C.r : ℝ) := by exact_mod_cast ha
  by_contra hgt
  have h4tw : 4 * tw delta C.r + 1 ≤ C.defeats S := by omega
  have h4twr : 4 * (tw delta C.r : ℝ) + 1 ≤ (C.defeats S : ℝ) := by exact_mod_cast h4tw
  rw [alphaConst_def, betaConst_def] at hcoeff
  push_cast at hcoeff
  nlinarith

end Section4Lemmas

end Papers.arxiv_1306_6081
