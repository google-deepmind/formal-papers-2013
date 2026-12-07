module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh,
   "An improvement of the Beck-Fiala theorem", arXiv:1306.6081v3 (2013-06-25),
   https://arxiv.org/abs/1306.6081. Original paper copyright (c) 2013 Boris Bukh,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   legalcode: https://creativecommons.org/licenses/by/3.0/legalcode), provided without
   warranties (Sections 5-6). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_1306_6081.CohortSizeBound

/-!
# New-Cohort Charging Argument and Step-Progress Theorem (`arXiv:1306.6081v3`)

This module formalizes the charging argument and Step 9 cohort construction from Section 5 of Boris
Bukh's paper *An improvement of the Beck-Fiala theorem* (`arXiv:1306.6081v3`, 2013-06-25): assuming
invariants `1`–`14` and that none of Steps 1–8 can be executed while $\mathcal{F} \neq \mathcal{B}$,
there exists a valid Step 9 new-cohort witness $(b, \mathcal{D}, r, \varepsilon)$. Both the strict
`1 - α < ±χ(x)` nearly-frozen sets (`nearFrozenPos`, `nearFrozenNeg`, `charge`, matching the strict
`>` rounding/banner conditions of Steps 3 and 9) and the literal weak `1 - α ≤ ±χ(x)` sets of
`bf2.tex` lines 1028–1029 (`nearFrozenGePos`, `nearFrozenGeNeg`, `chargeGe`) are formalized with
all corresponding cardinality and charge bounds.

## Main declarations

- `Papers.«arxiv-1306.6081».nearFrozenPos`, `Papers.«arxiv-1306.6081».nearFrozenNeg`,
  `Papers.«arxiv-1306.6081».nearFrozenGePos`, `Papers.«arxiv-1306.6081».nearFrozenGeNeg`,
  `Papers.«arxiv-1306.6081».nearFrozen_card_ge_half_d`,
  `Papers.«arxiv-1306.6081».nearFrozenGe_card_ge_half_d`,
  `Papers.«arxiv-1306.6081».floatSize_ge_of_nearFrozen`: nearly-frozen sets $B^\pm$ and
  `\label{lem:manyfrozen}`.
- `Papers.«arxiv-1306.6081».charge`, `Papers.«arxiv-1306.6081».chargeGe`,
  `Papers.«arxiv-1306.6081».sum_charge_lt`, `Papers.«arxiv-1306.6081».sum_chargeGe_lt`,
  `Papers.«arxiv-1306.6081».exists_neg_charge_banner`,
  `Papers.«arxiv-1306.6081».exists_neg_chargeGe_banner`,
  `Papers.«arxiv-1306.6081».charge_neg_ge`, `Papers.«arxiv-1306.6081».chargeGe_neg_ge`,
  `Papers.«arxiv-1306.6081».charge_pos_ge`, `Papers.«arxiv-1306.6081».chargeGe_pos_ge`:
  charging rules, undercounting bounds (`\eqref{eq:changeundercount}`), banner existence
  (`\eqref{eq:negcharge}`), and Propositions `\label{prop:neg}` / `\label{prop:pos}`.
- `Papers.«arxiv-1306.6081».exists_newCohort_witness`,
  `Papers.«arxiv-1306.6081».exists_algoStep_of_ne_benign`: Step 9 witness extraction and master
  step-progress theorem.

## Source correspondence

From `bf2.tex`:
- Section 5 (`\label{sec:newcohort}`, lines 1026–1149): `\label{lem:manyfrozen}`,
  `\eqref{eq:changeundercount}`, `\eqref{eq:negcharge}`, `\label{prop:neg}`, `\label{prop:pos}`,
  and the Step 9 (`\label{s:newcohort}`) witness construction.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section ManyFrozenAndCharge

variable {X : Type*}

/-- Nearly-frozen elements with positive sign: floating elements $x \in X$ satisfying
$1 - \alpha < \chi(x)$. -/
noncomputable def nearFrozenPos [Fintype X] (χ : X → ℝ) : Finset X :=
  have := Classical.decPred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < χ x
  Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < χ x

/-- Definitional formula for `Papers.«arxiv-1306.6081».nearFrozenPos`. -/
lemma nearFrozenPos_def [Fintype X] (χ : X → ℝ)
    [DecidablePred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < χ x] :
    nearFrozenPos χ = Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < χ x := by
  dsimp [nearFrozenPos]; congr!

@[simp, grind =] lemma mem_nearFrozenPos [Fintype X] {χ : X → ℝ} {x : X} :
    x ∈ nearFrozenPos χ ↔ ¬ isFrozenAt χ x ∧ 1 - alphaConst < χ x := by
  classical
  simp [nearFrozenPos_def]

/-- Nearly-frozen elements with negative sign: floating elements $x \in X$ satisfying
$1 - \alpha < -\chi(x)$. -/
noncomputable def nearFrozenNeg [Fintype X] (χ : X → ℝ) : Finset X :=
  have := Classical.decPred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < -χ x
  Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < -χ x

/-- Definitional formula for `Papers.«arxiv-1306.6081».nearFrozenNeg`. -/
lemma nearFrozenNeg_def [Fintype X] (χ : X → ℝ)
    [DecidablePred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < -χ x] :
    nearFrozenNeg χ = Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst < -χ x := by
  dsimp [nearFrozenNeg]; congr!

@[simp, grind =] lemma mem_nearFrozenNeg [Fintype X] {χ : X → ℝ} {x : X} :
    x ∈ nearFrozenNeg χ ↔ ¬ isFrozenAt χ x ∧ 1 - alphaConst < -χ x := by
  classical
  simp [nearFrozenNeg_def]

private lemma disjoint_nearFrozenPos_nearFrozenNeg [Fintype X] (χ : X → ℝ) :
    Disjoint (nearFrozenPos χ) (nearFrozenNeg χ) := by
  rw [Finset.disjoint_left]
  intro x hpos hneg
  rw [mem_nearFrozenPos] at hpos
  rw [mem_nearFrozenNeg] at hneg
  rw [alphaConst_def] at hpos hneg
  linarith

private lemma sum_const_add_ite_subset {F_S K : Finset X} (hsub : K ⊆ F_S) (c w : ℝ)
    [DecidablePred fun x ↦ x ∈ K] :
    ∑ x ∈ F_S, (c + if x ∈ K then w else 0) = (F_S.card : ℝ) * c + (K.card : ℝ) * w := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hfil : (F_S.filter fun x ↦ x ∈ K) = K := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx ↦ hsub hx
  rw [hfil]

private lemma signed_floatSum_le_of_nearFrozen [Fintype X] [DecidableEq X] {χ : X → ℝ}
    (hχ : ∀ x : X, |χ x| ≤ 1) (S : Finset X) (sign : Bool) :
    (if sign then floatSum χ S else -floatSum χ S) ≤
      (1 - alphaConst) * (floatSize χ S : ℝ) +
        alphaConst *
          ((S ∩ if sign then nearFrozenPos χ else nearFrozenNeg χ).card : ℝ) := by
  classical
  set F_S : Finset X := S.filter fun x ↦ ¬ isFrozenAt χ x
  set B : Finset X := if sign then nearFrozenPos χ else nearFrozenNeg χ
  have hsub : S ∩ B ⊆ F_S := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    cases sign with
    | true => exact (mem_nearFrozenPos.mp hxB).1
    | false => exact (mem_nearFrozenNeg.mp hxB).1
  have hpt : ∀ x ∈ F_S, (if sign then χ x else -χ x) ≤
      (1 - alphaConst) + (if x ∈ S ∩ B then alphaConst else 0) := by
    intro x hx
    obtain ⟨hxS, hfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hχ x)
    by_cases hxB : x ∈ S ∩ B
    · simp only [hxB, ↓reduceIte]
      cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    · simp only [hxB, ↓reduceIte, add_zero]
      have hx_notB : x ∉ B := fun hmem ↦ hxB (Finset.mem_inter.mpr ⟨hxS, hmem⟩)
      cases sign with
      | true =>
        simp only [B, ↓reduceIte, mem_nearFrozenPos, not_and, not_lt] at hx_notB ⊢
        exact hx_notB hfl
      | false =>
        simp only [B, Bool.false_eq_true, ↓reduceIte, mem_nearFrozenNeg,
          not_and, not_lt] at hx_notB ⊢
        exact hx_notB hfl
  have hsum_eq : (if sign then floatSum χ S else -floatSum χ S) =
      ∑ x ∈ F_S, (if sign then χ x else -χ x) := by
    cases sign <;> simp [floatSum_def, F_S, Finset.sum_neg_distrib]
  have hsum_le := (Finset.sum_le_sum hpt).trans_eq
    (sum_const_add_ite_subset hsub (1 - alphaConst) alphaConst)
  have hF_card : (F_S.card : ℝ) = (floatSize χ S : ℝ) := by rw [floatSize_def]
  rw [hF_card] at hsum_le
  rw [hsum_eq]
  linarith

private lemma exists_r_lt_of_thSigned_gt [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d delta W : ℕ}
    (hinv : st.Invariants F d delta W) {S : Finset X} (hS : S ∈ st.general)
    (hsz : floatSize st.chi S ≤ d) (sign : Bool)
    (hth : 2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S) :
    ∃ r : ℕ, r < delta ∧ thSigned (!sign) st.chi S = 2 * (d : ℝ) - (r : ℝ) := by
  have hdanger := hinv.danger_bound S (hinv.wf.mem_general_sub hS) hsz
  have hle : thSigned (!sign) st.chi S ≤ 2 * (d : ℝ) := by
    rw [thMax_def] at hdanger
    cases sign with
    | true => exact (le_max_left _ _).trans hdanger
    | false => exact (le_max_right _ _).trans hdanger
  have hex : ∃ z : ℤ, thSigned (!sign) st.chi S = (z : ℝ) := by
    cases sign with
    | true => exact exists_int_eq_thNeg st.chi S
    | false => exact exists_int_eq_thPos st.chi S
  obtain ⟨z, hz⟩ := hex
  rw [hz] at hth hle
  have hlt_z : 2 * (d : ℤ) - (delta : ℤ) < z := by exact_mod_cast hth
  have hle_z : z ≤ 2 * (d : ℤ) := by exact_mod_cast hle
  refine ⟨(2 * (d : ℤ) - z).toNat, ?_, ?_⟩
  · omega
  · have hnonneg : 0 ≤ 2 * (d : ℤ) - z := by omega
    have hcast : (((2 * (d : ℤ) - z).toNat : ℕ) : ℤ) = 2 * (d : ℤ) - z :=
      Int.toNat_of_nonneg hnonneg
    have hreal : (((2 * (d : ℤ) - z).toNat : ℕ) : ℝ) = 2 * (d : ℝ) - (z : ℝ) := by
      exact_mod_cast hcast
    rw [hz, hreal]
    ring

private lemma manyfrozen_ineq_core [DecidableEq X] {st : AlgoState X}
    {F : Finset (Finset X)} {d : ℕ}
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    {S : Finset X} (hS : S ∈ st.general) (hsz : floatSize st.chi S ≤ d)
    (sign : Bool)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thSigned (!sign) st.chi S) :
    ∃ r : ℕ, r < logStar d ∧
      -(tw (logStar d) r : ℝ) ≤
        (1 - alphaConst) * (floatSize st.chi S : ℝ) +
          (if sign then floatSum st.chi S else -floatSum st.chi S) -
          (1 - alphaConst / 2) * thSigned (!sign) st.chi S := by
  obtain ⟨r, hr, hth_eq⟩ := exists_r_lt_of_thSigned_gt hinv hS hsz sign hth
  refine ⟨r, hr, ?_⟩
  have hsum := thPos_add_thNeg st.chi S
  cases sign with
  | true =>
    simp only [Bool.not_true, thSigned_false, ↓reduceIte] at hth_eq ⊢
    have hgen := (hinv.gen_chi_neg S hS).2 r hr hth_eq hsz
    have hthn := thNeg_eq_floatSize_add_floatSum_sub st.chi S
    rw [alphaConst_def] at hgen ⊢
    linarith
  | false =>
    simp only [Bool.not_false, thSigned_true, Bool.false_eq_true, ↓reduceIte] at hth_eq ⊢
    have hgen := (hinv.gen_chi_pos S hS).2 r hr hth_eq hsz
    have hthp := thPos_eq_floatSize_sub_floatSum_add st.chi S
    rw [alphaConst_def] at hgen ⊢
    linarith

/-- **Lemma (`lem:manyfrozen`, cardinality part)**: if `S ∈ st.general` has `floatSize st.chi S ≤ d`
and `2 * d - Δ < thSigned (!sign) st.chi S`, then at least `d / 2` elements of `S` lie in the
opposite nearly-frozen set (`nearFrozenPos` if `sign = true`, `nearFrozenNeg` if `sign = false`). -/
theorem nearFrozen_card_ge_half_d [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    {S : Finset X} (hS : S ∈ st.general) (hsz : floatSize st.chi S ≤ d)
    (sign : Bool)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thSigned (!sign) st.chi S) :
    (d : ℝ) / 2 ≤
      ((S ∩ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi).card : ℝ) := by
  set delta := logStar d
  obtain ⟨r, hr, hineq⟩ := manyfrozen_ineq_core hinv hS hsz sign hth
  have hfl := signed_floatSum_le_of_nearFrozen hinv.wf.chi_bound S sign
  have hsz_r : (floatSize st.chi S : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsz
  have htw_le : (tw delta r : ℝ) ≤ (tw delta (delta - 1) : ℝ) := by
    exact_mod_cast tw_mono delta (by omega : r ≤ delta - 1)
  have hf := const_ineq_f hd
  have hcomb : -(tw delta r : ℝ) <
      -alphaConst * (d : ℝ) +
        alphaConst * ((S ∩ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi).card : ℝ) +
        (1 - alphaConst / 2) * (delta : ℝ) := by
    rw [alphaConst_def] at hineq hfl ⊢
    linarith
  rw [alphaConst_def] at hcomb hf
  linarith

/-- **Lemma (`lem:manyfrozen`, size lower bound)**: if `S ∈ st.general` has `floatSize st.chi S ≤ d`
and `2 * d - Δ < thMax st.chi S`, then `d - Δ / 2 - Tw_{Δ - 1} ≤ floatSize st.chi S`. -/
theorem floatSize_ge_of_nearFrozen [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    {S : Finset X} (hS : S ∈ st.general) (hsz : floatSize st.chi S ≤ d)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thMax st.chi S) :
    (d : ℝ) - (logStar d : ℝ) / 2 - (tw (logStar d) (logStar d - 1) : ℝ) ≤
      (floatSize st.chi S : ℝ) := by
  set delta := logStar d
  have hdelta_pos : 1 ≤ delta := by omega
  have hS_sub : ∀ x ∈ S, |st.chi x| ≤ 1 := fun x _ ↦ hinv.wf.chi_bound x
  have hcore : ∀ sign : Bool, 2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S →
      (d : ℝ) - (delta : ℝ) / 2 - (tw delta (delta - 1) : ℝ) ≤ (floatSize st.chi S : ℝ) := by
    intro sign hth_s
    obtain ⟨r, hr, hineq⟩ := manyfrozen_ineq_core hinv hS hsz sign hth_s
    have hfl_bound : (if sign then floatSum st.chi S else -floatSum st.chi S) ≤
        (floatSize st.chi S : ℝ) := by
      cases sign with
      | true => exact floatSum_le_floatSize hS_sub
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [neg_floatSize_le_floatSum hS_sub]
    have htw_le : (tw delta r : ℝ) ≤ (tw delta (delta - 1) : ℝ) := by
      exact_mod_cast tw_mono delta (by omega : r ≤ delta - 1)
    have htw_nonneg : (0 : ℝ) ≤ (tw delta (delta - 1) : ℝ) := Nat.cast_nonneg _
    rw [alphaConst_def] at hineq
    linarith
  rw [thMax_def] at hth
  rcases lt_max_iff.mp hth with hneg | hpos
  · exact hcore true (by simpa using hneg)
  · exact hcore false (by simpa using hpos)

/-- Charge function `charge st d delta x S` distributing deficit/surplus of general sets `S ∈ G`
across nearly-frozen elements `x ∈ B⁺ ∪ B⁻`. -/
noncomputable def charge [Fintype X] [DecidableEq X] (st : AlgoState X) (d delta : ℕ) (x : X)
    (S : Finset X) : ℝ :=
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenPos st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S)
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenNeg st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S)
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenPos st.chi ∧ d + 1 ≤ floatSize st.chi S)
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenNeg st.chi ∧ d + 1 ≤ floatSize st.chi S)
  if x ∈ S ∩ nearFrozenPos st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenPos st.chi).card : ℝ)
  else if x ∈ S ∩ nearFrozenNeg st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenNeg st.chi).card : ℝ)
  else if x ∈ S ∩ nearFrozenPos st.chi ∧ d + 1 ≤ floatSize st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenPos st.chi).card : ℝ))
  else if x ∈ S ∩ nearFrozenNeg st.chi ∧ d + 1 ≤ floatSize st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenNeg st.chi).card : ℝ))
  else 0

/-- Definitional formula for `Papers.«arxiv-1306.6081».charge`. -/
lemma charge_def [Fintype X] [DecidableEq X] (st : AlgoState X) (d delta : ℕ) (x : X)
    (S : Finset X)
    [Decidable (x ∈ S ∩ nearFrozenPos st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S)]
    [Decidable (x ∈ S ∩ nearFrozenNeg st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S)]
    [Decidable (x ∈ S ∩ nearFrozenPos st.chi ∧ d + 1 ≤ floatSize st.chi S)]
    [Decidable (x ∈ S ∩ nearFrozenNeg st.chi ∧ d + 1 ≤ floatSize st.chi S)] :
    charge st d delta x S =
      if x ∈ S ∩ nearFrozenPos st.chi ∧ floatSize st.chi S ≤ d ∧
          2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenPos st.chi).card : ℝ)
      else if x ∈ S ∩ nearFrozenNeg st.chi ∧ floatSize st.chi S ≤ d ∧
          2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenNeg st.chi).card : ℝ)
      else if x ∈ S ∩ nearFrozenPos st.chi ∧ d + 1 ≤ floatSize st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenPos st.chi).card : ℝ))
      else if x ∈ S ∩ nearFrozenNeg st.chi ∧ d + 1 ≤ floatSize st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenNeg st.chi).card : ℝ))
      else 0 := by
  dsimp [charge]; congr!

private lemma charge_eq_zero_of_not_mem [Fintype X] [DecidableEq X] {st : AlgoState X}
    {d delta : ℕ} {x : X} (hx : x ∉ nearFrozenPos st.chi ∪ nearFrozenNeg st.chi) (S : Finset X) :
    charge st d delta x S = 0 := by
  classical
  have hx1 : x ∉ S ∩ nearFrozenPos st.chi := fun h ↦
    hx (Finset.mem_union_left _ (Finset.mem_inter.mp h).2)
  have hx2 : x ∉ S ∩ nearFrozenNeg st.chi := fun h ↦
    hx (Finset.mem_union_right _ (Finset.mem_inter.mp h).2)
  simp [charge_def, hx1, hx2]

private lemma charge_of_sign [Fintype X] [DecidableEq X] (st : AlgoState X) (d delta : ℕ)
    {x : X} (sign : Bool)
    (hx : x ∈ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi) (S : Finset X)
    [Decidable (x ∈ S ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S)]
    [Decidable (x ∈ S ∧ d + 1 ≤ floatSize st.chi S)] :
    charge st d delta x S =
      if x ∈ S ∧ floatSize st.chi S ≤ d ∧
          2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) /
          ((S ∩ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi).card : ℝ)
      else if x ∈ S ∧ d + 1 ≤ floatSize st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ)) /
          (4 * ((S ∩ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi).card : ℝ))
      else 0 := by
  classical
  have hdisj := disjoint_nearFrozenPos_nearFrozenNeg st.chi
  cases sign with
  | true =>
    have hx_not : x ∉ nearFrozenNeg st.chi := Finset.disjoint_left.mp hdisj hx
    have hnot : x ∉ S ∩ nearFrozenNeg st.chi := fun h ↦ hx_not (Finset.mem_inter.mp h).2
    have hmem : x ∈ S ∩ nearFrozenPos st.chi ↔ x ∈ S := by
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro _
      exact hx
    simp only [charge_def, hnot, hmem, false_and, ↓reduceIte, Bool.not_true,
      thSigned_false]
  | false =>
    have hx_not : x ∉ nearFrozenPos st.chi := Finset.disjoint_right.mp hdisj hx
    have hnot : x ∉ S ∩ nearFrozenPos st.chi := fun h ↦ hx_not (Finset.mem_inter.mp h).2
    have hmem : x ∈ S ∩ nearFrozenNeg st.chi ↔ x ∈ S := by
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro _
      exact hx
    simp only [charge_def, hnot, hmem, false_and, ↓reduceIte, Bool.not_false,
      thSigned_true, Bool.false_eq_true]

/-- Undercounting property of `charge`: for every `S ∈ st.general`,
`∑ x : X, charge st d (logStar d) x S < floatSize st.chi S - d`. -/
theorem sum_charge_lt [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h1 : ¬ CanStep1 st d (logStar d)) {S : Finset X} (hS : S ∈ st.general) :
    ∑ x : X, charge st d (logStar d) x S < (floatSize st.chi S : ℝ) - (d : ℝ) := by
  classical
  set delta := logStar d
  have h16 : 16 * delta < d := sixteen_logStar_lt_of_twelve_le hd
  by_cases hsz : floatSize st.chi S ≤ d
  · have hthmax : 2 * (d : ℝ) - (delta : ℝ) < thMax st.chi S := by
      by_contra! hle
      exact h1 (canStep1_iff.mpr ⟨S, hS, hle⟩)
    have hsum_th := thPos_add_thNeg st.chi S
    have hsz_r : (floatSize st.chi S : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsz
    have hdelta2 : 2 * (delta : ℝ) < 2 * (d : ℝ) := by exact_mod_cast (by omega : 2 * delta < 2 * d)
    have hnot_both : ¬ (2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S ∧
        2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S) := by
      rintro ⟨hn, hp⟩
      linarith
    have hbranch : ∀ sign : Bool,
        2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S →
        ¬ (2 * (d : ℝ) - (delta : ℝ) < thSigned sign st.chi S) →
        ∑ x : X, charge st d delta x S < (floatSize st.chi S : ℝ) - (d : ℝ) := by
      intro sign hthis hother
      set B : Finset X := if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi
      have hcard_ge := nearFrozen_card_ge_half_d hd hinv hS hsz sign hthis
      have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
        have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        linarith
      have hcard_pos : (0 : ℝ) < ((S ∩ B).card : ℝ) := hd_pos.trans_le hcard_ge
      have hpt : ∀ x : X, charge st d delta x S =
          if x ∈ S ∩ B then ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)
          else 0 := by
        intro x
        have hnot_d : ¬ (d + 1 ≤ floatSize st.chi S) := by omega
        cases sign with
        | true =>
          simp only [Bool.not_true, thSigned_false] at hthis
          simp only [thSigned_true] at hother
          simp only [B, ↓reduceIte]
          by_cases hx : x ∈ S ∩ nearFrozenPos st.chi
          · simp [charge_def, hx, hsz, hthis]
          · simp [charge_def, hx, hother, hnot_d]
        | false =>
          simp only [Bool.not_false, thSigned_true] at hthis
          simp only [thSigned_false] at hother
          simp only [B, Bool.false_eq_true, ↓reduceIte]
          have hdisj := disjoint_nearFrozenPos_nearFrozenNeg st.chi
          by_cases hx : x ∈ S ∩ nearFrozenNeg st.chi
          · have hx_not : x ∉ S ∩ nearFrozenPos st.chi := fun hmem ↦
              Finset.disjoint_left.mp hdisj
                (Finset.mem_inter.mp hmem).2 (Finset.mem_inter.mp hx).2
            simp [charge_def, hx, hx_not, hsz, hthis]
          · simp [charge_def, hx, hother, hnot_d]
      calc
        ∑ x : X, charge st d delta x S
          = ∑ x : X, (if x ∈ S ∩ B then
              ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ hpt x
        _ = ∑ _x ∈ S ∩ B, ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ((S ∩ B).card : ℝ) *
              (((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (floatSize st.chi S : ℝ) - (d : ℝ) - 1 := mul_div_cancel₀ _ hcard_pos.ne'
        _ < (floatSize st.chi S : ℝ) - (d : ℝ) := by linarith
    rw [thMax_def] at hthmax
    rcases lt_max_iff.mp hthmax with hneg | hpos
    · exact hbranch true hneg fun hp ↦ hnot_both ⟨hneg, hp⟩
    · exact hbranch false hpos fun hn ↦ hnot_both ⟨hn, hpos⟩
  · have hd1 : d + 1 ≤ floatSize st.chi S := by omega
    have hnot_le : ¬ (floatSize st.chi S ≤ d) := by omega
    have hdisj := disjoint_nearFrozenPos_nearFrozenNeg st.chi
    have hpt : ∀ x : X, charge st d delta x S =
        (if x ∈ S ∩ nearFrozenPos st.chi then
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenPos st.chi).card : ℝ))
        else 0) +
        (if x ∈ S ∩ nearFrozenNeg st.chi then
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenNeg st.chi).card : ℝ))
        else 0) := by
      intro x
      by_cases hp : x ∈ S ∩ nearFrozenPos st.chi
      · have hn : x ∉ S ∩ nearFrozenNeg st.chi := fun hmem ↦
          Finset.disjoint_left.mp hdisj
            (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hmem).2
        simp [charge_def, hnot_le, hp, hn, hd1]
      · by_cases hn : x ∈ S ∩ nearFrozenNeg st.chi
        · simp [charge_def, hnot_le, hp, hn, hd1]
        · simp [charge_def, hnot_le, hp, hn]
    have hquarter : ∀ B : Finset X,
        (∑ x : X, if x ∈ S ∩ B then
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ B).card : ℝ)) else 0) ≤
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 := by
      intro B
      have hdiff_nonneg : 0 ≤ (floatSize st.chi S : ℝ) - (d : ℝ) := by
        have : (d : ℝ) ≤ (floatSize st.chi S : ℝ) := by
          exact_mod_cast (by omega : d ≤ floatSize st.chi S)
        linarith
      rw [← Finset.sum_filter]
      have hfil : (Finset.univ.filter fun x ↦ x ∈ S ∩ B) = S ∩ B := by
        ext x; simp
      rw [hfil, Finset.sum_const, nsmul_eq_mul]
      by_cases hne : (S ∩ B).card = 0
      · simp only [hne, Nat.cast_zero, zero_mul]; linarith
      · have hpos : (0 : ℝ) < ((S ∩ B).card : ℝ) := by positivity
        have heq : ((S ∩ B).card : ℝ) *
            (((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ B).card : ℝ))) =
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 := by
          field_simp [hpos.ne']
        rw [heq]
    have hdiff_pos : 0 < (floatSize st.chi S : ℝ) - (d : ℝ) := by
      have : (d : ℝ) + 1 ≤ (floatSize st.chi S : ℝ) := by exact_mod_cast hd1
      linarith
    calc
      ∑ x : X, charge st d delta x S
        = (∑ x : X, if x ∈ S ∩ nearFrozenPos st.chi then
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenPos st.chi).card : ℝ))
          else 0) +
          (∑ x : X, if x ∈ S ∩ nearFrozenNeg st.chi then
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenNeg st.chi).card : ℝ))
          else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ hpt x
      _ ≤ ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 +
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 :=
          add_le_add (hquarter _) (hquarter _)
      _ < (floatSize st.chi S : ℝ) - (d : ℝ) := by linarith

/-- Existence of a nearly-frozen banner `b ∈ B⁺ ∪ B⁻` with negative total charge over `st.general`,
assuming `F ≠ st.benign`, invariants `1`–`14`, and that Steps 1 and 4–8 cannot execute. -/
theorem exists_neg_charge_banner [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hdeg : HasMaxDegreeLe F d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h1 : ¬ CanStep1 st d (logStar d)) (h4 : ¬ CanStep4 st d (logStar d))
    (h5 : ¬ CanStep5 st) (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st)
    (h8 : ¬ CanStep8 st) (hne : F ≠ st.benign) :
    ∃ b ∈ nearFrozenPos st.chi ∪ nearFrozenNeg st.chi,
      ∑ S ∈ st.general, charge st d (logStar d) b S < 0 := by
  classical
  have hG_ne : st.general.Nonempty := by
    by_contra hG_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hG_empty
    have hcohorts_nil : st.cohorts = [] := by
      by_contra hcohorts_ne
      have hlt := sum_floatSize_sub_lt_zero_of_cohorts_ne_nil hd hdeg hinv h4 h5 h6 h7 h8
        hcohorts_ne
      simp [hG_empty] at hlt
    have hF_eq : F = st.benign := by
      rw [hinv.wf.cover, hG_empty, hcohorts_nil]
      simp
    exact hne hF_eq
  have hsum_lt : ∑ x ∈ nearFrozenPos st.chi ∪ nearFrozenNeg st.chi,
      ∑ S ∈ st.general, charge st d (logStar d) x S < 0 := by
    have hrestrict : ∑ x ∈ nearFrozenPos st.chi ∪ nearFrozenNeg st.chi,
        ∑ S ∈ st.general, charge st d (logStar d) x S =
        ∑ x : X, ∑ S ∈ st.general, charge st d (logStar d) x S := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      exact Finset.sum_eq_zero fun S _ ↦ charge_eq_zero_of_not_mem hx S
    rw [hrestrict, Finset.sum_comm]
    have hlt_S : ∑ S ∈ st.general, ∑ x : X, charge st d (logStar d) x S <
        ∑ S ∈ st.general, ((floatSize st.chi S : ℝ) - (d : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hG_ne fun S hS ↦ sum_charge_lt hd hinv h1 hS
    have hle_zero := sum_floatSize_sub_le_zero hd hdeg hinv h4 h5 h6 h7 h8
    exact hlt_S.trans_le hle_zero
  by_contra! hnonneg
  have hsum_nonneg : 0 ≤ ∑ x ∈ nearFrozenPos st.chi ∪ nearFrozenNeg st.chi,
      ∑ S ∈ st.general, charge st d (logStar d) x S :=
    Finset.sum_nonneg fun x hx ↦ hnonneg x hx
  linarith

/-- **Proposition (`prop:neg`)**: for `S ∈ N_b` (containing `b ∈ B^±`, with `Sz(S) ≤ d` and
`2 * d - Δ < Th_{-sign}(S)`), `charge st d Δ b S ≥ -(Δ + 2 * Tw_{Δ - 1} + 2) / d`. -/
theorem charge_neg_ge [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (sign : Bool) {b : X}
    (hb : b ∈ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi)
    {S : Finset X} (hS : S ∈ st.general) (hbS : b ∈ S)
    (hsz : floatSize st.chi S ≤ d)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thSigned (!sign) st.chi S) :
    -((logStar d : ℝ) + 2 * (tw (logStar d) (logStar d - 1) : ℝ) + 2) / (d : ℝ) ≤
      charge st d (logStar d) b S := by
  classical
  set delta := logStar d
  set B : Finset X := if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi
  have h16 : 16 * delta < d := sixteen_logStar_lt_of_twelve_le hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcard_ge := nearFrozen_card_ge_half_d hd hinv hS hsz sign hth
  have hthmax : 2 * (d : ℝ) - (delta : ℝ) < thMax st.chi S := by
    rw [thMax_def]
    cases sign with
    | false => exact lt_max_of_lt_right (by simpa using hth)
    | true => exact lt_max_of_lt_left (by simpa using hth)
  have hsz_ge := floatSize_ge_of_nearFrozen hd hinv hS hsz hthmax
  have hcharge_eq : charge st d delta b S =
      ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) := by
    rw [charge_of_sign st d delta sign hb S]
    simp only [hbS, hsz, hth, and_self, ↓reduceIte, B]
  rw [hcharge_eq]
  have hnum_le : 0 ≤ (delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1 := by positivity
  have hnum_neg : -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) ≤
      (delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by linarith
  have hcard_pos : (0 : ℝ) < ((S ∩ B).card : ℝ) := hd2_pos.trans_le hcard_ge
  have hdiv : -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) ≤
      ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((d : ℝ) / 2) := by
    calc
      -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)
        ≤ ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((S ∩ B).card : ℝ) :=
          div_le_div_of_nonneg_right hnum_neg hcard_pos.le
      _ ≤ ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_left hnum_le hd2_pos hcard_ge
  have hrhs_eq : ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((d : ℝ) / 2) =
      ((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ) := by
    field_simp [hd_pos.ne']
  rw [hrhs_eq] at hdiv
  linarith [show -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) =
    -(((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)) by ring,
    show -((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ) =
    -(((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ)) by ring]

private lemma signed_floatSum_ge_of_nearFrozen [Fintype X] [DecidableEq X] {χ : X → ℝ}
    (hχ : ∀ x : X, |χ x| ≤ 1) (S : Finset X) (sign : Bool) :
    -(floatSize χ S : ℝ) +
        (2 - alphaConst) * ((S ∩ if sign then nearFrozenPos χ else nearFrozenNeg χ).card : ℝ) ≤
      (if sign then floatSum χ S else -floatSum χ S) := by
  classical
  set F_S : Finset X := S.filter fun x ↦ ¬ isFrozenAt χ x
  set B : Finset X := if sign then nearFrozenPos χ else nearFrozenNeg χ
  have hsub : S ∩ B ⊆ F_S := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    cases sign with
    | true => exact (mem_nearFrozenPos.mp hxB).1
    | false => exact (mem_nearFrozenNeg.mp hxB).1
  have hpt : ∀ x ∈ F_S,
      (-1 : ℝ) + (if x ∈ S ∩ B then (2 - alphaConst) else 0) ≤
        (if sign then χ x else -χ x) := by
    intro x hx
    obtain ⟨_, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hχ x)
    by_cases hxB : x ∈ S ∩ B
    · have hx_inB : x ∈ B := (Finset.mem_inter.mp hxB).2
      simp only [hxB, ↓reduceIte]
      cases sign with
      | true =>
        have hlt := (mem_nearFrozenPos.mp hx_inB).2
        simp only [↓reduceIte]
        linarith
      | false =>
        have hlt := (mem_nearFrozenNeg.mp hx_inB).2
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
    · simp only [hxB, ↓reduceIte, add_zero]
      cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  have hsum_eq : (if sign then floatSum χ S else -floatSum χ S) =
      ∑ x ∈ F_S, (if sign then χ x else -χ x) := by
    cases sign <;> simp [floatSum_def, F_S, Finset.sum_neg_distrib]
  have hsum_le := (sum_const_add_ite_subset hsub (-1 : ℝ) (2 - alphaConst)).symm.trans_le
    (Finset.sum_le_sum hpt)
  have hF_card : (F_S.card : ℝ) = (floatSize χ S : ℝ) := by rw [floatSize_def]
  rw [hF_card] at hsum_le
  rw [hsum_eq]
  linarith

/-- **Proposition (`prop:pos`)**: for `S ∈ P_b` (containing `b ∈ B^±`, with `d + 1 ≤ Sz(S)` and
`2 * d - Δ < Th_{sign}(S)`), `1 / (8 + 4 * Δ) ≤ charge st d Δ b S`. -/
theorem charge_pos_ge [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (sign : Bool) {b : X}
    (hb : b ∈ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi)
    {S : Finset X} (hS : S ∈ st.general) (hbS : b ∈ S)
    (hsz : d + 1 ≤ floatSize st.chi S)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thSigned sign st.chi S) :
    1 / (8 + 4 * (logStar d : ℝ)) ≤ charge st d (logStar d) b S := by
  classical
  set delta := logStar d
  set B : Finset X := if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi
  have hd_ge : d ≤ floatSize st.chi S := by omega
  have hnot_le : ¬ (floatSize st.chi S ≤ d) := by omega
  have hfl_upper : (if sign then floatSum st.chi S else -floatSum st.chi S) ≤
      (floatSize st.chi S : ℝ) - 2 * (d : ℝ) + (delta : ℝ) := by
    cases sign with
    | true =>
      rw [thSigned_true] at hth
      have hchi := (hinv.gen_chi_pos S hS).1 hth hd_ge
      have hthp := thPos_eq_floatSize_sub_floatSum_add st.chi S
      simp only [↓reduceIte]
      linarith
    | false =>
      rw [thSigned_false] at hth
      have hchi := (hinv.gen_chi_neg S hS).1 hth hd_ge
      have hthn := thNeg_eq_floatSize_add_floatSum_sub st.chi S
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
  have hfl_lower := signed_floatSum_ge_of_nearFrozen hinv.wf.chi_bound S sign
  have halpha_le : (1 : ℝ) ≤ 2 - alphaConst := by rw [alphaConst_def]; norm_num
  have hcard_nonneg : (0 : ℝ) ≤ ((S ∩ B).card : ℝ) := Nat.cast_nonneg _
  have hcard_mul : ((S ∩ B).card : ℝ) ≤ (2 - alphaConst) * ((S ∩ B).card : ℝ) := by
    nlinarith
  have hcard_upper : ((S ∩ B).card : ℝ) ≤
      2 * ((floatSize st.chi S : ℝ) - (d : ℝ)) + (delta : ℝ) := by
    change ((S ∩ B).card : ℝ) ≤ _ at hcard_mul
    linarith
  have hb_inter : b ∈ S ∩ B := Finset.mem_inter.mpr ⟨hbS, hb⟩
  have hcard_pos : (0 : ℝ) < ((S ∩ B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨b, hb_inter⟩
  have hcharge_eq : charge st d delta b S =
      ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ B).card : ℝ)) := by
    rw [charge_of_sign st d delta sign hb S]
    dsimp only [B]
    simp only [hbS, hnot_le, hsz, and_false, false_and, and_true, ↓reduceIte]
  rw [hcharge_eq]
  have hden_pos : 0 < 4 * ((S ∩ B).card : ℝ) := mul_pos (by norm_num) hcard_pos
  have h8_pos : 0 < 8 + 4 * (delta : ℝ) := by positivity
  rw [div_le_div_iff₀ h8_pos hden_pos]
  have hu_ge : (1 : ℝ) ≤ (floatSize st.chi S : ℝ) - (d : ℝ) := by
    have : (d : ℝ) + 1 ≤ (floatSize st.chi S : ℝ) := by exact_mod_cast hsz
    linarith
  have hdelta_nonneg : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma exists_newCohort_witness_of_banner [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h3 : ¬ CanStep3 st d (logStar d)) (sign : Bool) {b : X}
    (hb : b ∈ if sign then nearFrozenPos st.chi else nearFrozenNeg st.chi)
    (hcharge_neg : ∑ S ∈ st.general, charge st d (logStar d) b S < 0) :
    ∃ (D : Finset (Finset X)) (r : ℕ),
      r < logStar d ∧
      D ⊆ st.general ∧
      D.card = cohortSize d ∧
      ∀ S ∈ D, b ∈ S ∧ floatSize st.chi S ≤ d ∧
        thSigned (!sign) st.chi S = 2 * (d : ℝ) - (r : ℝ) := by
  classical
  set delta := logStar d
  set Nb : Finset (Finset X) := st.general.filter fun S ↦
    b ∈ S ∧ floatSize st.chi S ≤ d ∧ 2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S
  set Pb : Finset (Finset X) := st.general.filter fun S ↦
    b ∈ S ∧ d + 1 ≤ floatSize st.chi S ∧ 2 * (d : ℝ) - (delta : ℝ) < thSigned sign st.chi S
  have hPb_ne : Pb.Nonempty := by
    by_contra hPb_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hPb_empty
    have hfail : ∀ S ∈ st.general, b ∈ S →
        ¬ (d + 1 ≤ floatSize st.chi S ∧ 2 * (d : ℝ) - (delta : ℝ) < thSigned sign st.chi S) := by
      intro S hS hbS hbad
      have hmem : S ∈ Pb := Finset.mem_filter.mpr ⟨hS, hbS, hbad⟩
      simp [hPb_empty] at hmem
    cases sign with
    | true =>
      obtain ⟨hb_fl, hb_lt⟩ := mem_nearFrozenPos.mp hb
      exact h3 (canStep3_iff.mpr ⟨b, Or.inl (canStep3Pos_iff.mpr ⟨hb_lt, hb_fl, hfail⟩)⟩)
    | false =>
      obtain ⟨hb_fl, hb_lt⟩ := mem_nearFrozenNeg.mp hb
      exact h3 (canStep3_iff.mpr ⟨b, Or.inr (canStep3Neg_iff.mpr ⟨hb_lt, hb_fl, hfail⟩)⟩)
  obtain ⟨S₀, hS₀⟩ := hPb_ne
  obtain ⟨hS₀_gen, hS₀_b, hS₀_sz, hS₀_th⟩ := Finset.mem_filter.mp hS₀
  have hS₀_not_Nb : S₀ ∉ Nb := by
    intro hmem
    have hle := (Finset.mem_filter.mp hmem).2.2.1
    omega
  have hS₀_sdiff : S₀ ∈ st.general \ Nb := Finset.mem_sdiff.mpr ⟨hS₀_gen, hS₀_not_Nb⟩
  have hnonneg_out : ∀ S ∈ st.general \ Nb, 0 ≤ charge st d delta b S := by
    intro S hS
    obtain ⟨hS_gen, hS_not_Nb⟩ := Finset.mem_sdiff.mp hS
    rw [charge_of_sign st d delta sign hb S]
    by_cases c1 : b ∈ S ∧ floatSize st.chi S ≤ d ∧
        2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S
    · exact absurd (Finset.mem_filter.mpr ⟨hS_gen, c1⟩) hS_not_Nb
    · simp only [c1, ↓reduceIte]
      by_cases c2 : b ∈ S ∧ d + 1 ≤ floatSize st.chi S
      · simp only [c2]
        have hnum : 0 ≤ (floatSize st.chi S : ℝ) - (d : ℝ) := by
          have : (d : ℝ) ≤ (floatSize st.chi S : ℝ) := by
            exact_mod_cast (by omega : d ≤ floatSize st.chi S)
          linarith
        exact div_nonneg hnum (by positivity)
      · simp only [c2]
        exact le_rfl
  have hS₀_ge := charge_pos_ge hd hinv sign hb hS₀_gen hS₀_b hS₀_sz hS₀_th
  have hsum_out : 1 / (8 + 4 * (delta : ℝ)) ≤
      ∑ S ∈ st.general \ Nb, charge st d delta b S := by
    calc
      1 / (8 + 4 * (delta : ℝ)) ≤ charge st d delta b S₀ := hS₀_ge
      _ ≤ ∑ S ∈ st.general \ Nb, charge st d delta b S :=
          Finset.single_le_sum hnonneg_out hS₀_sdiff
  have hsum_Nb : -(Nb.card : ℝ) *
      (((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ)) ≤
      ∑ S ∈ Nb, charge st d delta b S := by
    have hmem : ∀ S ∈ Nb, -(((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ)) ≤
        charge st d delta b S := fun S hS ↦ by
      obtain ⟨hS_gen, hbS, hsz, hth⟩ := Finset.mem_filter.mp hS
      have hge := charge_neg_ge hd hinv sign hb hS_gen hbS hsz hth
      linarith [show -((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ) =
        -(((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ)) by ring]
    have hsum := Finset.sum_le_sum hmem
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  have hsplit : ∑ S ∈ st.general, charge st d delta b S =
      (∑ S ∈ Nb, charge st d delta b S) + ∑ S ∈ st.general \ Nb, charge st d delta b S := by
    have hsub : Nb ⊆ st.general := Finset.filter_subset _ st.general
    rw [← Finset.sum_sdiff hsub]
    ring
  have h16 := sixteen_logStar_lt_of_twelve_le hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h8_pos : (0 : ℝ) < 8 + 4 * (delta : ℝ) := by positivity
  have hlt_real : (d : ℝ) <
      (Nb.card : ℝ) * ((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) *
        (8 + 4 * (delta : ℝ)) := by
    have hcomb : -(Nb.card : ℝ) *
        (((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ)) +
        1 / (8 + 4 * (delta : ℝ)) < 0 := by linarith
    have hmul := mul_lt_mul_of_pos_right hcomb (mul_pos hd_pos h8_pos)
    rw [zero_mul] at hmul
    have hsimp : (-(Nb.card : ℝ) *
        (((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ)) +
        1 / (8 + 4 * (delta : ℝ))) * ((d : ℝ) * (8 + 4 * (delta : ℝ))) =
        (d : ℝ) - (Nb.card : ℝ) * ((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) *
          (8 + 4 * (delta : ℝ)) := by
      field_simp [hd_pos.ne', h8_pos.ne']; ring
    linarith
  have hlt_nat : d < Nb.card * (delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta) := by
    exact_mod_cast hlt_real
  have hg := const_ineq_g hd
  have hW_lt : cohortSize d * delta < Nb.card := by
    have hfac_pos : 0 < (delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta) := by positivity
    have hmul : cohortSize d * delta * ((delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta)) <
        Nb.card * ((delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta)) := by
      calc cohortSize d * delta * ((delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta))
          = cohortSize d * delta * (delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta) := by
            ring
        _ ≤ d := hg
        _ < Nb.card * (delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta) := hlt_nat
        _ = Nb.card * ((delta + 2 * tw delta (delta - 1) + 2) * (8 + 4 * delta)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  let fiber : ℕ → Finset (Finset X) := fun r ↦
    Nb.filter fun S ↦ thSigned (!sign) st.chi S = 2 * (d : ℝ) - (r : ℝ)
  have hcover : Nb ⊆ (Finset.range delta).biUnion fiber := fun S hS ↦ by
    obtain ⟨hS_gen, _, hsz, hth⟩ := Finset.mem_filter.mp hS
    obtain ⟨r, hr, heq⟩ := exists_r_lt_of_thSigned_gt hinv hS_gen hsz sign hth
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, Finset.mem_filter.mpr ⟨hS, heq⟩⟩
  have hcard_le : Nb.card ≤ ∑ r ∈ Finset.range delta, (fiber r).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hex_r : ∃ r ∈ Finset.range delta, cohortSize d ≤ (fiber r).card := by
    by_contra! hle
    have hsum_lt : ∑ r ∈ Finset.range delta, (fiber r).card ≤
        ∑ _r ∈ Finset.range delta, cohortSize d := Finset.sum_le_sum fun r hr ↦ (hle r hr).le
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
    rw [mul_comm delta (cohortSize d)] at hsum_lt; omega
  obtain ⟨r, hr, hr_card⟩ := hex_r
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hr_card
  refine ⟨D, r, Finset.mem_range.mp hr,
    hD_sub.trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)),
    hD_card, fun S hS ↦ ?_⟩
  have hSf := Finset.mem_filter.mp (hD_sub hS)
  exact ⟨(Finset.mem_filter.mp hSf.1).2.1, (Finset.mem_filter.mp hSf.1).2.2.1, hSf.2⟩

/-- **Main Step 9 witness theorem (`sec:newcohort`)**: assuming invariants `1`–`14`,
`12 ≤ logStar d`, `HasMaxDegreeLe F d`, that Steps 1 and 3–8 cannot execute, and `F ≠ st.benign`,
there exists a valid Step 9 witness `(b, D, r, sign)`. -/
theorem exists_newCohort_witness [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hdeg : HasMaxDegreeLe F d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h1 : ¬ CanStep1 st d (logStar d)) (h3 : ¬ CanStep3 st d (logStar d))
    (h4 : ¬ CanStep4 st d (logStar d)) (h5 : ¬ CanStep5 st)
    (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st)
    (h8 : ¬ CanStep8 st) (hne : F ≠ st.benign) :
    ∃ (b : X) (D : Finset (Finset X)) (r : ℕ) (sign : Bool),
      r < logStar d ∧ D ⊆ st.general ∧ D.card = cohortSize d ∧ ¬ isFrozenAt st.chi b ∧
      (if sign then 1 - alphaConst < st.chi b else 1 - alphaConst < -st.chi b) ∧
      ∀ S ∈ D, b ∈ S ∧ floatSize st.chi S ≤ d ∧
        (if sign then thNeg st.chi S else thPos st.chi S) = 2 * (d : ℝ) - (r : ℝ) := by
  obtain ⟨b, hb_mem, hcharge⟩ := exists_neg_charge_banner hd hdeg hinv h1 h4 h5 h6 h7 h8 hne
  rcases Finset.mem_union.mp hb_mem with hb_pos | hb_neg
  · obtain ⟨D, r, hr, hD_sub, hD_card, hD_sets⟩ :=
      exists_newCohort_witness_of_banner hd hinv h3 true hb_pos hcharge
    obtain ⟨hb_fl, hb_lt⟩ := mem_nearFrozenPos.mp hb_pos
    exact ⟨b, D, r, true, hr, hD_sub, hD_card, hb_fl, hb_lt, fun S hS ↦ by
      simpa [thSigned_false] using hD_sets S hS⟩
  · obtain ⟨D, r, hr, hD_sub, hD_card, hD_sets⟩ :=
      exists_newCohort_witness_of_banner hd hinv h3 false hb_neg hcharge
    obtain ⟨hb_fl, hb_lt⟩ := mem_nearFrozenNeg.mp hb_neg
    exact ⟨b, D, r, false, hr, hD_sub, hD_card, hb_fl, hb_lt, fun S hS ↦ by
      simpa [thSigned_true] using hD_sets S hS⟩

/-- Literal weak-inequality positive nearly-frozen set $B^+ = \{x \text{ floating} : \chi(x) \ge
1 - \alpha\}$ (`bf2.tex`, line 1028). -/
noncomputable def nearFrozenGePos [Fintype X] (χ : X → ℝ) : Finset X :=
  have := Classical.decPred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ χ x
  Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ χ x

/-- Definitional formula for `Papers.«arxiv-1306.6081».nearFrozenGePos`. -/
lemma nearFrozenGePos_def [Fintype X] (χ : X → ℝ)
    [DecidablePred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ χ x] :
    nearFrozenGePos χ = Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ χ x := by
  dsimp [nearFrozenGePos]; congr!

@[simp, grind =] lemma mem_nearFrozenGePos [Fintype X] {χ : X → ℝ} {x : X} :
    x ∈ nearFrozenGePos χ ↔ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ χ x := by
  classical
  simp [nearFrozenGePos_def]

/-- Literal weak-inequality negative nearly-frozen set $B^- = \{x \text{ floating} : -\chi(x) \ge
1 - \alpha\}$ (`bf2.tex`, line 1029). -/
noncomputable def nearFrozenGeNeg [Fintype X] (χ : X → ℝ) : Finset X :=
  have := Classical.decPred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ -χ x
  Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ -χ x

/-- Definitional formula for `Papers.«arxiv-1306.6081».nearFrozenGeNeg`. -/
lemma nearFrozenGeNeg_def [Fintype X] (χ : X → ℝ)
    [DecidablePred fun x : X ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ -χ x] :
    nearFrozenGeNeg χ = Finset.univ.filter fun x ↦ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ -χ x := by
  dsimp [nearFrozenGeNeg]; congr!

@[simp, grind =] lemma mem_nearFrozenGeNeg [Fintype X] {χ : X → ℝ} {x : X} :
    x ∈ nearFrozenGeNeg χ ↔ ¬ isFrozenAt χ x ∧ 1 - alphaConst ≤ -χ x := by
  classical
  simp [nearFrozenGeNeg_def]

private lemma disjoint_nearFrozenGePos_nearFrozenGeNeg [Fintype X] (χ : X → ℝ) :
    Disjoint (nearFrozenGePos χ) (nearFrozenGeNeg χ) := by
  rw [Finset.disjoint_left]
  intro x hpos hneg
  rw [mem_nearFrozenGePos] at hpos
  rw [mem_nearFrozenGeNeg] at hneg
  rw [alphaConst_def] at hpos hneg
  linarith

private lemma nearFrozen_subset_nearFrozenGe [Fintype X] (χ : X → ℝ) (sign : Bool) :
    (if sign then nearFrozenPos χ else nearFrozenNeg χ) ⊆
      (if sign then nearFrozenGePos χ else nearFrozenGeNeg χ) := by
  intro x hx
  cases sign with
  | true =>
    obtain ⟨hfl, hlt⟩ := mem_nearFrozenPos.mp hx
    exact mem_nearFrozenGePos.mpr ⟨hfl, hlt.le⟩
  | false =>
    obtain ⟨hfl, hlt⟩ := mem_nearFrozenNeg.mp hx
    exact mem_nearFrozenGeNeg.mpr ⟨hfl, hlt.le⟩

/-- **Lemma (`lem:manyfrozen`, literal `≥` definition of $B^\pm$)**: if `S ∈ st.general` satisfies
`floatSize st.chi S ≤ d` and `2 * d - Δ < thSigned (!sign) st.chi S`, then
`|S ∩ B^±| ≥ d / 2` for `nearFrozenGePos` / `nearFrozenGeNeg`. -/
theorem nearFrozenGe_card_ge_half_d [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    {S : Finset X} (hS : S ∈ st.general) (hsz : floatSize st.chi S ≤ d)
    (sign : Bool)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thSigned (!sign) st.chi S) :
    (d : ℝ) / 2 ≤
      ((S ∩ if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi).card : ℝ) := by
  refine (nearFrozen_card_ge_half_d hd hinv hS hsz sign hth).trans ?_
  exact_mod_cast Finset.card_le_card
    (Finset.inter_subset_inter_left (nearFrozen_subset_nearFrozenGe st.chi sign))

/-- Literal charge function $\mathrm{Ch}(x, S)$ (`bf2.tex`, line 1073) defined with the
weak-inequality sets `nearFrozenGePos` and `nearFrozenGeNeg`. -/
noncomputable def chargeGe [Fintype X] [DecidableEq X] (st : AlgoState X) (d delta : ℕ) (x : X)
    (S : Finset X) : ℝ :=
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenGePos st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S)
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenGeNeg st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S)
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenGePos st.chi ∧ d + 1 ≤ floatSize st.chi S)
  have := Classical.propDecidable (x ∈ S ∩ nearFrozenGeNeg st.chi ∧ d + 1 ≤ floatSize st.chi S)
  if x ∈ S ∩ nearFrozenGePos st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenGePos st.chi).card : ℝ)
  else if x ∈ S ∩ nearFrozenGeNeg st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenGeNeg st.chi).card : ℝ)
  else if x ∈ S ∩ nearFrozenGePos st.chi ∧ d + 1 ≤ floatSize st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGePos st.chi).card : ℝ))
  else if x ∈ S ∩ nearFrozenGeNeg st.chi ∧ d + 1 ≤ floatSize st.chi S then
    ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGeNeg st.chi).card : ℝ))
  else 0

/-- Definitional formula for `Papers.«arxiv-1306.6081».chargeGe`. -/
lemma chargeGe_def [Fintype X] [DecidableEq X] (st : AlgoState X) (d delta : ℕ) (x : X)
    (S : Finset X)
    [Decidable (x ∈ S ∩ nearFrozenGePos st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S)]
    [Decidable (x ∈ S ∩ nearFrozenGeNeg st.chi ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S)]
    [Decidable (x ∈ S ∩ nearFrozenGePos st.chi ∧ d + 1 ≤ floatSize st.chi S)]
    [Decidable (x ∈ S ∩ nearFrozenGeNeg st.chi ∧ d + 1 ≤ floatSize st.chi S)] :
    chargeGe st d delta x S =
      if x ∈ S ∩ nearFrozenGePos st.chi ∧ floatSize st.chi S ≤ d ∧
          2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenGePos st.chi).card : ℝ)
      else if x ∈ S ∩ nearFrozenGeNeg st.chi ∧ floatSize st.chi S ≤ d ∧
          2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ nearFrozenGeNeg st.chi).card : ℝ)
      else if x ∈ S ∩ nearFrozenGePos st.chi ∧ d + 1 ≤ floatSize st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGePos st.chi).card : ℝ))
      else if x ∈ S ∩ nearFrozenGeNeg st.chi ∧ d + 1 ≤ floatSize st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGeNeg st.chi).card : ℝ))
      else 0 := by
  dsimp [chargeGe]; congr!

private lemma chargeGe_eq_zero_of_not_mem [Fintype X] [DecidableEq X] {st : AlgoState X}
    {d delta : ℕ} {x : X} (hx : x ∉ nearFrozenGePos st.chi ∪ nearFrozenGeNeg st.chi)
    (S : Finset X) : chargeGe st d delta x S = 0 := by
  classical
  have hx1 : x ∉ S ∩ nearFrozenGePos st.chi := fun h ↦
    hx (Finset.mem_union_left _ (Finset.mem_inter.mp h).2)
  have hx2 : x ∉ S ∩ nearFrozenGeNeg st.chi := fun h ↦
    hx (Finset.mem_union_right _ (Finset.mem_inter.mp h).2)
  simp [chargeGe_def, hx1, hx2]

private lemma chargeGe_of_sign [Fintype X] [DecidableEq X] (st : AlgoState X) (d delta : ℕ)
    {x : X} (sign : Bool)
    (hx : x ∈ if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi) (S : Finset X)
    [Decidable (x ∈ S ∧ floatSize st.chi S ≤ d ∧
      2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S)]
    [Decidable (x ∈ S ∧ d + 1 ≤ floatSize st.chi S)] :
    chargeGe st d delta x S =
      if x ∈ S ∧ floatSize st.chi S ≤ d ∧
          2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) /
          ((S ∩ if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi).card : ℝ)
      else if x ∈ S ∧ d + 1 ≤ floatSize st.chi S then
        ((floatSize st.chi S : ℝ) - (d : ℝ)) /
          (4 * ((S ∩ if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi).card : ℝ))
      else 0 := by
  classical
  have hdisj := disjoint_nearFrozenGePos_nearFrozenGeNeg st.chi
  cases sign with
  | true =>
    have hx_not : x ∉ nearFrozenGeNeg st.chi := Finset.disjoint_left.mp hdisj hx
    have hnot : x ∉ S ∩ nearFrozenGeNeg st.chi := fun h ↦ hx_not (Finset.mem_inter.mp h).2
    have hmem : x ∈ S ∩ nearFrozenGePos st.chi ↔ x ∈ S := by
      simp only [Finset.mem_inter, and_iff_left_iff_imp]; intro _; exact hx
    simp only [chargeGe_def, hnot, hmem, false_and, ↓reduceIte, Bool.not_true, thSigned_false]
  | false =>
    have hx_not : x ∉ nearFrozenGePos st.chi := Finset.disjoint_right.mp hdisj hx
    have hnot : x ∉ S ∩ nearFrozenGePos st.chi := fun h ↦ hx_not (Finset.mem_inter.mp h).2
    have hmem : x ∈ S ∩ nearFrozenGeNeg st.chi ↔ x ∈ S := by
      simp only [Finset.mem_inter, and_iff_left_iff_imp]; intro _; exact hx
    simp only [chargeGe_def, hnot, hmem, false_and, ↓reduceIte, Bool.not_false,
      thSigned_true, Bool.false_eq_true]

/-- Undercounting inequality `\eqref{eq:changeundercount}` for literal `chargeGe`: for every
`S ∈ st.general`, `∑ x : X, chargeGe st d (logStar d) x S < floatSize st.chi S - d`. -/
theorem sum_chargeGe_lt [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h1 : ¬ CanStep1 st d (logStar d)) {S : Finset X} (hS : S ∈ st.general) :
    ∑ x : X, chargeGe st d (logStar d) x S < (floatSize st.chi S : ℝ) - (d : ℝ) := by
  classical
  set delta := logStar d
  have h16 : 16 * delta < d := sixteen_logStar_lt_of_twelve_le hd
  by_cases hsz : floatSize st.chi S ≤ d
  · have hthmax : 2 * (d : ℝ) - (delta : ℝ) < thMax st.chi S := by
      by_contra! hle
      exact h1 (canStep1_iff.mpr ⟨S, hS, hle⟩)
    have hsum_th := thPos_add_thNeg st.chi S
    have hsz_r : (floatSize st.chi S : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsz
    have hdelta2 : 2 * (delta : ℝ) < 2 * (d : ℝ) := by exact_mod_cast (by omega : 2 * delta < 2 * d)
    have hnot_both : ¬ (2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S ∧
        2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S) := by
      rintro ⟨hn, hp⟩; linarith
    have hbranch : ∀ sign : Bool,
        2 * (d : ℝ) - (delta : ℝ) < thSigned (!sign) st.chi S →
        ¬ (2 * (d : ℝ) - (delta : ℝ) < thSigned sign st.chi S) →
        ∑ x : X, chargeGe st d delta x S < (floatSize st.chi S : ℝ) - (d : ℝ) := by
      intro sign hthis hother
      set B : Finset X := if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi
      have hcard_ge := nearFrozenGe_card_ge_half_d hd hinv hS hsz sign hthis
      have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
        have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        linarith
      have hcard_pos : (0 : ℝ) < ((S ∩ B).card : ℝ) := hd_pos.trans_le hcard_ge
      have hpt : ∀ x : X, chargeGe st d delta x S =
          if x ∈ S ∩ B then ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)
          else 0 := by
        intro x
        have hnot_d : ¬ (d + 1 ≤ floatSize st.chi S) := by omega
        cases sign with
        | true =>
          simp only [Bool.not_true, thSigned_false] at hthis
          simp only [thSigned_true] at hother
          simp only [B, ↓reduceIte]
          by_cases hx : x ∈ S ∩ nearFrozenGePos st.chi
          · simp [chargeGe_def, hx, hsz, hthis]
          · simp [chargeGe_def, hx, hother, hnot_d]
        | false =>
          simp only [Bool.not_false, thSigned_true] at hthis
          simp only [thSigned_false] at hother
          simp only [B, Bool.false_eq_true, ↓reduceIte]
          have hdisj := disjoint_nearFrozenGePos_nearFrozenGeNeg st.chi
          by_cases hx : x ∈ S ∩ nearFrozenGeNeg st.chi
          · have hx_not : x ∉ S ∩ nearFrozenGePos st.chi := fun hmem ↦
              Finset.disjoint_left.mp hdisj
                (Finset.mem_inter.mp hmem).2 (Finset.mem_inter.mp hx).2
            simp [chargeGe_def, hx, hx_not, hsz, hthis]
          · simp [chargeGe_def, hx, hother, hnot_d]
      calc
        ∑ x : X, chargeGe st d delta x S
          = ∑ x : X, (if x ∈ S ∩ B then
              ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ hpt x
        _ = ∑ _x ∈ S ∩ B, ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ((S ∩ B).card : ℝ) *
              (((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (floatSize st.chi S : ℝ) - (d : ℝ) - 1 := mul_div_cancel₀ _ hcard_pos.ne'
        _ < (floatSize st.chi S : ℝ) - (d : ℝ) := by linarith
    rw [thMax_def] at hthmax
    rcases lt_max_iff.mp hthmax with hneg | hpos
    · exact hbranch true hneg fun hp ↦ hnot_both ⟨hneg, hp⟩
    · exact hbranch false hpos fun hn ↦ hnot_both ⟨hn, hpos⟩
  · have hd1 : d + 1 ≤ floatSize st.chi S := by omega
    have hnot_le : ¬ (floatSize st.chi S ≤ d) := by omega
    have hdisj := disjoint_nearFrozenGePos_nearFrozenGeNeg st.chi
    have hpt : ∀ x : X, chargeGe st d delta x S =
        (if x ∈ S ∩ nearFrozenGePos st.chi then
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGePos st.chi).card : ℝ))
        else 0) +
        (if x ∈ S ∩ nearFrozenGeNeg st.chi then
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGeNeg st.chi).card : ℝ))
        else 0) := by
      intro x
      by_cases hp : x ∈ S ∩ nearFrozenGePos st.chi
      · have hn : x ∉ S ∩ nearFrozenGeNeg st.chi := fun hmem ↦
          Finset.disjoint_left.mp hdisj
            (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hmem).2
        simp [chargeGe_def, hnot_le, hp, hn, hd1]
      · by_cases hn : x ∈ S ∩ nearFrozenGeNeg st.chi
        · simp [chargeGe_def, hnot_le, hp, hn, hd1]
        · simp [chargeGe_def, hnot_le, hp, hn]
    have hquarter : ∀ B : Finset X,
        (∑ x : X, if x ∈ S ∩ B then
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ B).card : ℝ)) else 0) ≤
          ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 := by
      intro B
      have hdiff_nonneg : 0 ≤ (floatSize st.chi S : ℝ) - (d : ℝ) := by
        have : (d : ℝ) ≤ (floatSize st.chi S : ℝ) := by
          exact_mod_cast (by omega : d ≤ floatSize st.chi S)
        linarith
      rw [← Finset.sum_filter]
      have hfil : (Finset.univ.filter fun x ↦ x ∈ S ∩ B) = S ∩ B := by ext x; simp
      rw [hfil, Finset.sum_const, nsmul_eq_mul]
      by_cases hne : (S ∩ B).card = 0
      · simp only [hne, Nat.cast_zero, zero_mul]; linarith
      · have hpos : (0 : ℝ) < ((S ∩ B).card : ℝ) := by positivity
        have heq : ((S ∩ B).card : ℝ) *
            (((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ B).card : ℝ))) =
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 := by
          field_simp [hpos.ne']
        rw [heq]
    have hdiff_pos : 0 < (floatSize st.chi S : ℝ) - (d : ℝ) := by
      have : (d : ℝ) + 1 ≤ (floatSize st.chi S : ℝ) := by exact_mod_cast hd1
      linarith
    calc
      ∑ x : X, chargeGe st d delta x S
        = (∑ x : X, if x ∈ S ∩ nearFrozenGePos st.chi then
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGePos st.chi).card : ℝ))
          else 0) +
          (∑ x : X, if x ∈ S ∩ nearFrozenGeNeg st.chi then
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ nearFrozenGeNeg st.chi).card : ℝ))
          else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ hpt x
      _ ≤ ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 +
            ((floatSize st.chi S : ℝ) - (d : ℝ)) / 4 :=
          add_le_add (hquarter _) (hquarter _)
      _ < (floatSize st.chi S : ℝ) - (d : ℝ) := by linarith

/-- Negative-charge banner existence `\eqref{eq:negcharge}` for literal `chargeGe` and
`nearFrozenGePos ∪ nearFrozenGeNeg`. -/
theorem exists_neg_chargeGe_banner [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hdeg : HasMaxDegreeLe F d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (h1 : ¬ CanStep1 st d (logStar d)) (h4 : ¬ CanStep4 st d (logStar d))
    (h5 : ¬ CanStep5 st) (h6 : ¬ CanStep6 st d) (h7 : ¬ CanStep7 st)
    (h8 : ¬ CanStep8 st) (hne : F ≠ st.benign) :
    ∃ b ∈ nearFrozenGePos st.chi ∪ nearFrozenGeNeg st.chi,
      ∑ S ∈ st.general, chargeGe st d (logStar d) b S < 0 := by
  classical
  have hG_ne : st.general.Nonempty := by
    by_contra hG_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hG_empty
    have hcohorts_nil : st.cohorts = [] := by
      by_contra hcohorts_ne
      have hlt := sum_floatSize_sub_lt_zero_of_cohorts_ne_nil hd hdeg hinv h4 h5 h6 h7 h8
        hcohorts_ne
      simp [hG_empty] at hlt
    have hF_eq : F = st.benign := by
      rw [hinv.wf.cover, hG_empty, hcohorts_nil]
      simp
    exact hne hF_eq
  have hsum_lt : ∑ x ∈ nearFrozenGePos st.chi ∪ nearFrozenGeNeg st.chi,
      ∑ S ∈ st.general, chargeGe st d (logStar d) x S < 0 := by
    have hrestrict : ∑ x ∈ nearFrozenGePos st.chi ∪ nearFrozenGeNeg st.chi,
        ∑ S ∈ st.general, chargeGe st d (logStar d) x S =
        ∑ x : X, ∑ S ∈ st.general, chargeGe st d (logStar d) x S := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      exact Finset.sum_eq_zero fun S _ ↦ chargeGe_eq_zero_of_not_mem hx S
    rw [hrestrict, Finset.sum_comm]
    have hlt_S : ∑ S ∈ st.general, ∑ x : X, chargeGe st d (logStar d) x S <
        ∑ S ∈ st.general, ((floatSize st.chi S : ℝ) - (d : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hG_ne fun S hS ↦ sum_chargeGe_lt hd hinv h1 hS
    have hle_zero := sum_floatSize_sub_le_zero hd hdeg hinv h4 h5 h6 h7 h8
    exact hlt_S.trans_le hle_zero
  by_contra! hnonneg
  have hsum_nonneg : 0 ≤ ∑ x ∈ nearFrozenGePos st.chi ∪ nearFrozenGeNeg st.chi,
      ∑ S ∈ st.general, chargeGe st d (logStar d) x S :=
    Finset.sum_nonneg fun x hx ↦ hnonneg x hx
  linarith

/-- **Proposition (`prop:neg`, literal `≥` definition of $B^\pm$ and $\mathrm{Ch}$)**: for `S ∈ N_b`
(containing `b ∈ nearFrozenGePos` or `nearFrozenGeNeg`, with `Sz(S) ≤ d` and
`2 * d - Δ < Th_{-sign}(S)`), `chargeGe st d Δ b S ≥ -(Δ + 2 * Tw_{Δ - 1} + 2) / d`. -/
theorem chargeGe_neg_ge [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (sign : Bool) {b : X}
    (hb : b ∈ if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi)
    {S : Finset X} (hS : S ∈ st.general) (hbS : b ∈ S)
    (hsz : floatSize st.chi S ≤ d)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thSigned (!sign) st.chi S) :
    -((logStar d : ℝ) + 2 * (tw (logStar d) (logStar d - 1) : ℝ) + 2) / (d : ℝ) ≤
      chargeGe st d (logStar d) b S := by
  classical
  set delta := logStar d
  set B : Finset X := if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi
  have h16 : 16 * delta < d := sixteen_logStar_lt_of_twelve_le hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcard_ge := nearFrozenGe_card_ge_half_d hd hinv hS hsz sign hth
  have hthmax : 2 * (d : ℝ) - (delta : ℝ) < thMax st.chi S := by
    rw [thMax_def]
    cases sign with
    | false => exact lt_max_of_lt_right (by simpa using hth)
    | true => exact lt_max_of_lt_left (by simpa using hth)
  have hsz_ge := floatSize_ge_of_nearFrozen hd hinv hS hsz hthmax
  have hcharge_eq : chargeGe st d delta b S =
      ((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) := by
    rw [chargeGe_of_sign st d delta sign hb S]
    simp only [hbS, hsz, hth, and_self, ↓reduceIte, B]
  rw [hcharge_eq]
  have hnum_le : 0 ≤ (delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1 := by positivity
  have hnum_neg : -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) ≤
      (delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1 := by linarith
  have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := by linarith
  have hcard_pos : (0 : ℝ) < ((S ∩ B).card : ℝ) := hd2_pos.trans_le hcard_ge
  have hdiv : -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) ≤
      ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((d : ℝ) / 2) := by
    calc
      -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)
        ≤ ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((S ∩ B).card : ℝ) :=
          div_le_div_of_nonneg_right hnum_neg hcard_pos.le
      _ ≤ ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((d : ℝ) / 2) :=
          div_le_div_of_nonneg_left hnum_le hd2_pos hcard_ge
  have hrhs_eq : ((delta : ℝ) / 2 + (tw delta (delta - 1) : ℝ) + 1) / ((d : ℝ) / 2) =
      ((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ) := by
    field_simp [hd_pos.ne']
  rw [hrhs_eq] at hdiv
  linarith [show -((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ) =
    -(((floatSize st.chi S : ℝ) - (d : ℝ) - 1) / ((S ∩ B).card : ℝ)) by ring,
    show -((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ) =
    -(((delta : ℝ) + 2 * (tw delta (delta - 1) : ℝ) + 2) / (d : ℝ)) by ring]

private lemma signed_floatSum_ge_of_nearFrozenGe [Fintype X] [DecidableEq X] {χ : X → ℝ}
    (hχ : ∀ x : X, |χ x| ≤ 1) (S : Finset X) (sign : Bool) :
    -(floatSize χ S : ℝ) +
        (2 - alphaConst) * ((S ∩ if sign then nearFrozenGePos χ else nearFrozenGeNeg χ).card : ℝ) ≤
      (if sign then floatSum χ S else -floatSum χ S) := by
  classical
  set F_S : Finset X := S.filter fun x ↦ ¬ isFrozenAt χ x
  set B : Finset X := if sign then nearFrozenGePos χ else nearFrozenGeNeg χ
  have hsub : S ∩ B ⊆ F_S := by
    intro x hx
    obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_filter.mpr ⟨hxS, ?_⟩
    cases sign with
    | true => exact (mem_nearFrozenGePos.mp hxB).1
    | false => exact (mem_nearFrozenGeNeg.mp hxB).1
  have hpt : ∀ x ∈ F_S,
      (-1 : ℝ) + (if x ∈ S ∩ B then (2 - alphaConst) else 0) ≤
        (if sign then χ x else -χ x) := by
    intro x hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hχ x)
    by_cases hxB : x ∈ S ∩ B
    · have hx_inB : x ∈ B := (Finset.mem_inter.mp hxB).2
      simp only [hxB, ↓reduceIte]
      cases sign with
      | true =>
        have hle := (mem_nearFrozenGePos.mp hx_inB).2
        simp only [↓reduceIte]; linarith
      | false =>
        have hle := (mem_nearFrozenGeNeg.mp hx_inB).2
        simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [hxB, ↓reduceIte, add_zero]
      cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  have hsum_eq : (if sign then floatSum χ S else -floatSum χ S) =
      ∑ x ∈ F_S, (if sign then χ x else -χ x) := by
    cases sign <;> simp [floatSum_def, F_S, Finset.sum_neg_distrib]
  have hsum_le := (sum_const_add_ite_subset hsub (-1 : ℝ) (2 - alphaConst)).symm.trans_le
    (Finset.sum_le_sum hpt)
  have hF_card : (F_S.card : ℝ) = (floatSize χ S : ℝ) := by rw [floatSize_def]
  rw [hF_card] at hsum_le
  rw [hsum_eq]
  linarith

/-- **Proposition (`prop:pos`, literal `≥` definition of $B^\pm$ and $\mathrm{Ch}$)**: for `S ∈ P_b`
(containing `b ∈ nearFrozenGePos` or `nearFrozenGeNeg`, with `d + 1 ≤ Sz(S)` and
`2 * d - Δ < Th_{sign}(S)`), `1 / (8 + 4 * Δ) ≤ chargeGe st d Δ b S`. -/
theorem chargeGe_pos_ge [Fintype X] [DecidableEq X]
    {st : AlgoState X} {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hinv : st.Invariants F d (logStar d) (cohortSize d)) (sign : Bool) {b : X}
    (hb : b ∈ if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi)
    {S : Finset X} (hS : S ∈ st.general) (hbS : b ∈ S)
    (hsz : d + 1 ≤ floatSize st.chi S)
    (hth : 2 * (d : ℝ) - (logStar d : ℝ) < thSigned sign st.chi S) :
    1 / (8 + 4 * (logStar d : ℝ)) ≤ chargeGe st d (logStar d) b S := by
  classical
  set delta := logStar d
  set B : Finset X := if sign then nearFrozenGePos st.chi else nearFrozenGeNeg st.chi
  have hd_ge : d ≤ floatSize st.chi S := by omega
  have hnot_le : ¬ (floatSize st.chi S ≤ d) := by omega
  have hfl_upper : (if sign then floatSum st.chi S else -floatSum st.chi S) ≤
      (floatSize st.chi S : ℝ) - 2 * (d : ℝ) + (delta : ℝ) := by
    cases sign with
    | true =>
      rw [thSigned_true] at hth
      have hchi := (hinv.gen_chi_pos S hS).1 hth hd_ge
      have hthp := thPos_eq_floatSize_sub_floatSum_add st.chi S
      simp only [↓reduceIte]; linarith
    | false =>
      rw [thSigned_false] at hth
      have hchi := (hinv.gen_chi_neg S hS).1 hth hd_ge
      have hthn := thNeg_eq_floatSize_add_floatSum_sub st.chi S
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  have hfl_lower := signed_floatSum_ge_of_nearFrozenGe hinv.wf.chi_bound S sign
  have halpha_le : (1 : ℝ) ≤ 2 - alphaConst := by rw [alphaConst_def]; norm_num
  have hcard_nonneg : (0 : ℝ) ≤ ((S ∩ B).card : ℝ) := Nat.cast_nonneg _
  have hcard_mul : ((S ∩ B).card : ℝ) ≤ (2 - alphaConst) * ((S ∩ B).card : ℝ) := by nlinarith
  have hcard_upper : ((S ∩ B).card : ℝ) ≤
      2 * ((floatSize st.chi S : ℝ) - (d : ℝ)) + (delta : ℝ) := by
    change ((S ∩ B).card : ℝ) ≤ _ at hcard_mul; linarith
  have hb_inter : b ∈ S ∩ B := Finset.mem_inter.mpr ⟨hbS, hb⟩
  have hcard_pos : (0 : ℝ) < ((S ∩ B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨b, hb_inter⟩
  have hcharge_eq : chargeGe st d delta b S =
      ((floatSize st.chi S : ℝ) - (d : ℝ)) / (4 * ((S ∩ B).card : ℝ)) := by
    rw [chargeGe_of_sign st d delta sign hb S]
    dsimp only [B]
    simp only [hbS, hnot_le, hsz, and_false, false_and, and_true, ↓reduceIte]
  rw [hcharge_eq]
  have hden_pos : 0 < 4 * ((S ∩ B).card : ℝ) := mul_pos (by norm_num) hcard_pos
  have h8_pos : 0 < 8 + 4 * (delta : ℝ) := by positivity
  rw [div_le_div_iff₀ h8_pos hden_pos]
  have hu_ge : (1 : ℝ) ≤ (floatSize st.chi S : ℝ) - (d : ℝ) := by
    have : (d : ℝ) + 1 ≤ (floatSize st.chi S : ℝ) := by exact_mod_cast hsz
    linarith
  have hdelta_nonneg : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg _
  nlinarith

end ManyFrozenAndCharge

section StepProgress

variable {X : Type*}

/-- **Master step-progress theorem**: whenever `12 ≤ logStar d`, `HasMaxDegreeLe F d`, `st`
satisfies invariants `1`–`14`, and `F ≠ st.benign`, there exists a valid successor state `st'`
via `AlgoStep`. -/
theorem exists_algoStep_of_ne_benign [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} {d : ℕ} (hd : 12 ≤ logStar d)
    (hdeg : HasMaxDegreeLe F d)
    {st : AlgoState X} (hinv : st.Invariants F d (logStar d) (cohortSize d))
    (hne : F ≠ st.benign) :
    ∃ st' : AlgoState X, AlgoStep F d (logStar d) (cohortSize d) st st' := by
  classical
  by_cases h1 : CanStep1 st d (logStar d)
  · obtain ⟨S, hS, hth⟩ := canStep1_iff.mp h1; exact ⟨_, AlgoStep.step1 S hS hth⟩
  · by_cases h2 : CanStep2 st
    · obtain ⟨C, hC, hEmpty⟩ := canStep2_iff.mp h2
      obtain ⟨pre, post, hL⟩ := List.mem_iff_append.mp hC
      exact ⟨_, AlgoStep.step2 h1 pre post C hL hEmpty⟩
    · by_cases h3 : CanStep3 st d (logStar d)
      · obtain ⟨x, hx | hx⟩ := canStep3_iff.mp h3
        · exact ⟨_, AlgoStep.step3_pos h1 h2 x hx⟩
        · exact ⟨_, AlgoStep.step3_neg h1 h2 x hx⟩
      · by_cases h4 : CanStep4 st d (logStar d)
        · obtain ⟨C, hC, S, hS, hunm, hth⟩ := canStep4_iff.mp h4
          obtain ⟨pre, post, hL⟩ := List.mem_iff_append.mp hC
          exact ⟨_, AlgoStep.step4 h1 h2 h3 pre post C hL S hS hunm hth⟩
        · by_cases h5 : CanStep5 st
          · obtain ⟨C, hC, hfr⟩ := canStep5_iff.mp h5
            obtain ⟨pre, post, hL⟩ := List.mem_iff_append.mp hC
            exact ⟨_, AlgoStep.step5 h1 h2 h3 h4 pre post C hL hfr⟩
          · by_cases h6 : CanStep6 st d
            · obtain ⟨C, hC, e, he, S₁, hS₁, S₂, hS₂, hne12, hfin⟩ := canStep6_iff.mp h6
              obtain ⟨pre, post, hL⟩ := List.mem_iff_append.mp hC
              by_cases hsz : floatSize st.chi S₂ ≤ floatSize st.chi S₁
              · have he_eq : e = s(S₁, S₂) := (Sym2.mem_and_mem_iff hne12).mp ⟨hS₁, hS₂⟩
                exact ⟨_, AlgoStep.step6 h1 h2 h3 h4 h5 pre post C hL e he S₁ S₂ he_eq hne12
                  hsz hfin⟩
              · have hsz' : floatSize st.chi S₁ ≤ floatSize st.chi S₂ := by omega
                have he_eq : e = s(S₂, S₁) := (Sym2.mem_and_mem_iff hne12.symm).mp ⟨hS₂, hS₁⟩
                have heqD : C.defeats S₂ = C.defeats S₁ :=
                  hinv.eq_matching C hC e he S₂ hS₂ S₁ hS₁
                have hfin' : floatSize st.chi S₂ + floatSize st.chi S₁ +
                    2 ^ (C.defeats S₂ + 1) - 2 ≤ d := by
                  rw [heqD, add_comm (floatSize st.chi S₂)]; exact hfin
                exact ⟨_, AlgoStep.step6 h1 h2 h3 h4 h5 pre post C hL e he S₂ S₁ he_eq hne12.symm
                  hsz' hfin'⟩
            · by_cases h7 : CanStep7 st
              · obtain ⟨C, hC, S, hS, S', hS', hneSS', hunm, hunm', heqD⟩ := canStep7_iff.mp h7
                obtain ⟨pre, post, hL⟩ := List.mem_iff_append.mp hC
                exact ⟨_, AlgoStep.step7 h1 h2 h3 h4 h5 h6 pre post C hL S S' hS hS' hneSS'
                  hunm hunm' heqD⟩
              · by_cases h8 : CanStep8 st
                · obtain ⟨τ, hτ_bound, hτ_frozen, hτ_eqs, hτ_more⟩ :=
                    exists_linearPerturb_step hinv.wf hinv.eq_matching h8
                  exact ⟨_, AlgoStep.step8 h1 h2 h3 h4 h5 h6 h7 h8 τ hτ_bound hτ_frozen
                    hτ_eqs hτ_more⟩
                · obtain ⟨b, D, r, sign, hr, hD_sub, hD_card, hb_float, hb_sign, hD_sets⟩ :=
                    exists_newCohort_witness hd hdeg hinv h1 h3 h4 h5 h6 h7 h8 hne
                  exact ⟨_, AlgoStep.step9 h1 h2 h3 h4 h5 h6 h7 h8 hne b D r sign hr hD_sub
                    hD_card hb_float hb_sign hD_sets⟩

end StepProgress

end Papers.arxiv_1306_6081
