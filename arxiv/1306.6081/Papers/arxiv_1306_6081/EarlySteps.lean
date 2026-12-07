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

public import Papers.arxiv_1306_6081.CoordinateUpdate

/-!
# Invariant Preservation for Steps 1–5 (`arXiv:1306.6081v3`)

This module establishes the shared invariant-preservation lemmas for banner counts, danger bounds,
and general-pool $\chi$ bounds across single-step updates, and proves invariant preservation for
Steps 1–5 of Boris Bukh's algorithm (`arXiv:1306.6081v3`).

## Main declarations

- `Papers.«arxiv-1306.6081».banner_cnt_drop_cohort`,
  `Papers.«arxiv-1306.6081».banner_cnt_replace_eq`,
  `Papers.«arxiv-1306.6081».int_le_of_le_mono`, `Papers.«arxiv-1306.6081».int_le_of_add_insert`,
  `Papers.«arxiv-1306.6081».int_le_of_add_insert2`: Invariant 9 banner-count preservation lemmas.
- `Papers.«arxiv-1306.6081».danger_bound_of_chi_step`,
  `Papers.«arxiv-1306.6081».gen_chi_pos_of_colorSum_le`,
  `Papers.«arxiv-1306.6081».gen_chi_neg_of_neg_colorSum_le`: Invariants 3 and 11± under
  $\chi$-steps.
- `Papers.«arxiv-1306.6081».cohort_card_le_sum_two_pow_defeats`,
  `Papers.«arxiv-1306.6081».pow_defeats_mul_bounds`: cohort cardinality and defeat-exponent bounds.
- `Papers.«arxiv-1306.6081».step1_preserves_invariants`,
  `Papers.«arxiv-1306.6081».step2_preserves_invariants`,
  `Papers.«arxiv-1306.6081».step3_pos_preserves_invariants`,
  `Papers.«arxiv-1306.6081».step3_neg_preserves_invariants`,
  `Papers.«arxiv-1306.6081».step4_preserves_invariants`,
  `Papers.«arxiv-1306.6081».step5_preserves_invariants`: preservation of all 14 invariants across
  Steps 1–5.

## Source correspondence

From `bf2.tex`:
- Section 4, invariant verification (`\label{verif:i:frozen}` .. `\label{verif:i:Dbound}`,
  lines 690–914) for Steps 1–5 (`\label{s:genbenign}` .. `\label{s:frozencohort}`).

## Formalization notes

See `README.md#formalization-notes` for inequality `(4e)` at $\Delta = 11$ (requiring
`12 ≤ logStar d`) and the `(1 - alphaConst / 2)` scaling on `rConst` in Invariants `12`–`13`.
-/

@[expose] public section

namespace Papers.arxiv_1306_6081

open Discrepancy

section StepInvariantLemmas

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

private lemma benign_filter_card_mono {B B' : Finset (Finset X)} (hsub : B ⊆ B')
    {b : X} {inst1 inst2 : ∀ S : Finset X, Decidable (b ∈ S)} :
    (@Finset.filter (Finset X) (fun S ↦ b ∈ S) inst1 B).card ≤
      (@Finset.filter (Finset X) (fun S ↦ b ∈ S) inst2 B').card := by
  have heq : inst1 = inst2 := funext fun _ ↦ Subsingleton.elim _ _
  subst heq
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

private lemma benign_filter_card_insert [DecidableEq X] (B : Finset (Finset X))
    {S : Finset X} (hSB : S ∉ B) {b : X} (hbS : b ∈ S)
    (inst1 inst2 : ∀ T : Finset X, Decidable (b ∈ T)) :
    (@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst1 (insert S B)).card =
      (@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst2 B).card + 1 := by
  have heq : inst1 = inst2 := funext fun _ ↦ Subsingleton.elim _ _
  subst heq
  have hfilt : @Finset.filter (Finset X) (fun T ↦ b ∈ T) inst1 (insert S B) =
      insert S (@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst1 B) := by
    ext T; by_cases hTS : T = S <;> simp [hTS, hbS]
  have hnot : S ∉ @Finset.filter (Finset X) (fun T ↦ b ∈ T) inst1 B :=
    fun h ↦ hSB (Finset.mem_filter.mp h).1
  rw [hfilt, Finset.card_insert_of_notMem hnot]

/-- Monotonicity transfer for Invariant 9 when adding sets to `st.benign`. -/
lemma int_le_of_le_mono {B B' : Finset (Finset X)} (hsub : B ⊆ B')
    {b : X} {inst1 inst2 : ∀ T : Finset X, Decidable (b ∈ T)}
    {a₁ a₂ : ℤ} (hle : a₁ ≤ ((@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst1 B).card : ℤ))
    (hsum : a₂ ≤ a₁) :
    a₂ ≤ ((@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst2 B').card : ℤ) := by
  have hcard := benign_filter_card_mono hsub (inst1 := inst1) (inst2 := inst2)
  omega

/-- Increment transfer for Invariant 9 when inserting one set containing `b` into `st.benign`. -/
lemma int_le_of_add_insert [DecidableEq X]
    {B : Finset (Finset X)} {S : Finset X} (hSB : S ∉ B) {b : X} (hbS : b ∈ S)
    {inst1 inst2 : ∀ T : Finset X, Decidable (b ∈ T)}
    {a₁ a₂ : ℤ} (hle : a₁ ≤ ((@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst1 B).card : ℤ))
    (hsum : a₂ ≤ a₁ + 1) :
    a₂ ≤ ((@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst2 (insert S B)).card : ℤ) := by
  have hcard := benign_filter_card_insert B hSB hbS inst2 inst1
  omega

/-- Double-increment transfer for Invariant 9 when inserting two distinct sets containing `b`. -/
lemma int_le_of_add_insert2 [DecidableEq X]
    {B : Finset (Finset X)} {S S' : Finset X} (hSB : S ∉ B) (hS'B : S' ∉ B) (hne : S ≠ S')
    {b : X} (hbS : b ∈ S) (hbS' : b ∈ S')
    {inst1 inst2 : ∀ T : Finset X, Decidable (b ∈ T)}
    {a₁ a₂ : ℤ} (hle : a₁ ≤ ((@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst1 B).card : ℤ))
    (hsum : a₂ ≤ a₁ + 2) :
    a₂ ≤ ((@Finset.filter (Finset X) (fun T ↦ b ∈ T) inst2 (insert S (insert S' B))).card : ℤ) := by
  have hS_not : S ∉ insert S' B := fun h ↦ by
    rcases Finset.mem_insert.mp h with rfl | hB
    · exact hne rfl
    · exact hSB hB
  have h1 := benign_filter_card_insert (insert S' B) hS_not hbS inst2 inst1
  have h2 := benign_filter_card_insert B hS'B hbS' inst1 inst1
  omega

/-- Banner-count preservation when dropping a cohort `C` with `C.sets.card ≤ W`. -/
lemma banner_cnt_drop_cohort [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    {pre post : List (Cohort X)} {C : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    (hcard : C.sets.card ≤ W) :
    ∀ b : X,
      have := Classical.decEq X
      (((pre ++ post).filter fun D ↦ decide (D.banner = b)).map
        fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤
        ((st.benign.filter fun S ↦ b ∈ S).card : ℤ) := by
  intro b
  have hle := hinv.banner_cnt b
  rw [hL] at hle
  let p : Cohort X → Bool := fun D ↦ @decide (D.banner = b) (Classical.decEq X D.banner b)
  let f : Cohort X → ℤ := fun D ↦ (W : ℤ) - (D.sets.card : ℤ)
  change (((pre ++ post).filter p).map f).sum ≤ _
  change (((pre ++ C :: post).filter p).map f).sum ≤ _ at hle
  by_cases hCb : C.banner = b
  · have hpC : p C = true := by simp [p, hCb]
    rw [sum_map_filter_append_cons_true p f pre post hpC] at hle
    have hfC : 0 ≤ f C := by simp [f]; omega
    linarith
  · have hpC : p C = false := by simp [p, hCb]
    rw [sum_map_filter_append_cons_false p f pre post hpC] at hle
    exact hle

/-- Banner-count preservation when replacing cohort `C` with `C'` having same banner and size. -/
lemma banner_cnt_replace_eq [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    {pre post : List (Cohort X)} {C C' : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    (hban : C'.banner = C.banner) (hcard : C'.sets.card = C.sets.card) :
    ∀ b : X,
      have := Classical.decEq X
      (((pre ++ C' :: post).filter fun D ↦ decide (D.banner = b)).map
        fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤
        ((st.benign.filter fun S ↦ b ∈ S).card : ℤ) := by
  intro b
  have hle := hinv.banner_cnt b
  rw [hL] at hle
  let p : Cohort X → Bool := fun D ↦ @decide (D.banner = b) (Classical.decEq X D.banner b)
  let f : Cohort X → ℤ := fun D ↦ (W : ℤ) - (D.sets.card : ℤ)
  change (((pre ++ C' :: post).filter p).map f).sum ≤ _
  change (((pre ++ C :: post).filter p).map f).sum ≤ _ at hle
  by_cases hCb : C.banner = b
  · have hpC' : p C' = true := by simp [p, hban, hCb]
    have hpC : p C = true := by simp [p, hCb]
    rw [sum_map_filter_append_cons_true p f pre post hpC']
    rw [sum_map_filter_append_cons_true p f pre post hpC] at hle
    have hfeq : f C' = f C := by simp [f, hcard]
    rw [hfeq]; exact hle
  · have hpC' : p C' = false := by simp [p, hban, hCb]
    have hpC : p C = false := by simp [p, hCb]
    rw [sum_map_filter_append_cons_false p f pre post hpC']
    rw [sum_map_filter_append_cons_false p f pre post hpC] at hle
    exact hle

private lemma step4_banner_cnt [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    {pre post : List (Cohort X)} {C : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    {S : Finset X} (hS : S ∈ C.sets) :
    let benign' := insert S st.benign
    let C' : Cohort X := { C with sets := C.sets.erase S }
    ∀ b : X,
      have := Classical.decEq X
      (((pre ++ C' :: post).filter fun D ↦ decide (D.banner = b)).map
        fun D ↦ (W : ℤ) - (D.sets.card : ℤ)).sum ≤
        ((benign'.filter fun T ↦ b ∈ T).card : ℤ) := by
  intro benign' C' b
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hle := hinv.banner_cnt b
  rw [hL] at hle
  let p : Cohort X → Bool := fun D ↦ @decide (D.banner = b) (Classical.decEq X D.banner b)
  let f : Cohort X → ℤ := fun D ↦ (W : ℤ) - (D.sets.card : ℤ)
  have hSB : S ∉ st.benign := Finset.disjoint_right.mp (hinv.wf.benign_cohort_disj C hC) hS
  have hcardC' : C'.sets.card + 1 = C.sets.card := by
    dsimp [C']; rw [Finset.card_erase_of_mem hS]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨S, hS⟩)
  change (((pre ++ C' :: post).filter p).map f).sum ≤ _
  change (((pre ++ C :: post).filter p).map f).sum ≤ _ at hle
  by_cases hCb : C.banner = b
  · have hbS : b ∈ S := hCb ▸ hinv.banner_mem C hC S hS
    have hpC' : p C' = true := by simp [p, C', hCb]
    have hpC : p C = true := by simp [p, hCb]
    rw [sum_map_filter_append_cons_true p f pre post hpC']
    rw [sum_map_filter_append_cons_true p f pre post hpC] at hle
    have hdiff : f C' = f C + 1 := by
      dsimp only [f, C'] at hcardC' ⊢
      omega
    dsimp only [benign']
    refine int_le_of_add_insert hSB hbS hle ?_
    omega
  · have hpC' : p C' = false := by simp [p, C', hCb]
    have hpC : p C = false := by simp [p, hCb]
    rw [sum_map_filter_append_cons_false p f pre post hpC']
    rw [sum_map_filter_append_cons_false p f pre post hpC] at hle
    dsimp only [benign']
    refine int_le_of_le_mono (Finset.subset_insert S st.benign) hle le_rfl

/-- Cardinality of a cohort is bounded by `∑ S ∈ C.sets, 2 ^ C.defeats S`. -/
lemma cohort_card_le_sum_two_pow_defeats (C : Cohort X) :
    C.sets.card ≤ ∑ S ∈ C.sets, 2 ^ C.defeats S := by
  calc
    C.sets.card = ∑ _S ∈ C.sets, 1 := by simp
    _ ≤ ∑ S ∈ C.sets, 2 ^ C.defeats S :=
      Finset.sum_le_sum fun _ _ ↦ Nat.one_le_pow _ 2 (by norm_num)

/-- Preservation of Invariant 3 (`danger_bound`) under Steps 3± and Step 8 coloring updates. -/
lemma danger_bound_of_chi_step [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    (hdelta : 1 ≤ delta) {χ' : X → ℝ} (hχ' : ∀ x : X, |χ' x| ≤ 1)
    (hfr : ∀ x : X, isFrozenAt st.chi x → χ' x = st.chi x)
    (hpos_gen : ∀ S ∈ st.general, d < floatSize st.chi S → floatSize χ' S ≤ d →
      colorSum χ' S ≤ colorSum st.chi S + alphaConst)
    (hneg_gen : ∀ S ∈ st.general, d < floatSize st.chi S → floatSize χ' S ≤ d →
      -colorSum χ' S ≤ -colorSum st.chi S + alphaConst) :
    ∀ S ∈ F, floatSize χ' S ≤ d → thMax χ' S ≤ 2 * (d : ℝ) := by
  intro S hSF hsz'
  rcases hinv.wf.mem_partition hSF with hB | hG | ⟨C, hC, hSC⟩
  · have hth := (thMax_anti_of_frozen_mono S hfr hχ').trans (hinv.benign_bound S hB)
    linarith
  · by_cases hsz : floatSize st.chi S ≤ d
    · exact (thMax_anti_of_frozen_mono S hfr hχ').trans (hinv.danger_bound S hSF hsz)
    · push Not at hsz
      have hS_sub : ∀ x ∈ S, |χ' x| ≤ 1 := fun x _ ↦ hχ' x
      have hszr' : (floatSize χ' S : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsz'
      have hszr : (d : ℝ) ≤ (floatSize st.chi S : ℝ) := by exact_mod_cast hsz.le
      have hpos : thPos χ' S ≤ 2 * (d : ℝ) := by
        by_cases hgt : thPos st.chi S ≤ 2 * (d : ℝ)
        · exact (thPos_anti_of_frozen_mono S hfr hχ').trans hgt
        · push Not at hgt
          have hdeltar : (1 : ℝ) ≤ (delta : ℝ) := by exact_mod_cast hdelta
          have hchi0 : colorSum st.chi S ≤ 0 :=
            (hinv.gen_chi_pos S hG).1 (by linarith) hsz.le
          have hchi' : colorSum χ' S ≤ alphaConst :=
            (hpos_gen S hG hsz hsz').trans (by linarith)
          have hfl : -floatSum χ' S ≤ floatSize χ' S := by
            linarith [neg_floatSize_le_floatSum hS_sub]
          have hth : thPos χ' S ≤ (2 * (d : ℤ) : ℤ) + alphaConst := by
            rw [thPos_eq_floatSize_sub_floatSum_add]
            push_cast
            linarith
          exact_mod_cast int_le_of_le_add_alphaConst (exists_int_eq_thPos χ' S) hth
      have hneg : thNeg χ' S ≤ 2 * (d : ℝ) := by
        by_cases hgt : thNeg st.chi S ≤ 2 * (d : ℝ)
        · exact (thNeg_anti_of_frozen_mono S hfr hχ').trans hgt
        · push Not at hgt
          have hdeltar : (1 : ℝ) ≤ (delta : ℝ) := by exact_mod_cast hdelta
          have hchi0 : -colorSum st.chi S ≤ 0 :=
            (hinv.gen_chi_neg S hG).1 (by linarith) hsz.le
          have hchi' : -colorSum χ' S ≤ alphaConst :=
            (hneg_gen S hG hsz hsz').trans (by linarith)
          have hfl : floatSum χ' S ≤ floatSize χ' S := floatSum_le_floatSize hS_sub
          have hth : thNeg χ' S ≤ (2 * (d : ℤ) : ℤ) + alphaConst := by
            rw [thNeg_eq_floatSize_add_floatSum_sub]
            push_cast
            linarith
          exact_mod_cast int_le_of_le_add_alphaConst (exists_int_eq_thNeg χ' S) hth
      rw [thMax_def]
      exact max_le hneg hpos
  · have hpow : 1 ≤ 2 ^ C.defeats S := Nat.one_le_pow _ 2 (by norm_num)
    have hsz : floatSize st.chi S ≤ d := by
      have := hinv.small_size C hC S hSC
      omega
    exact (thMax_anti_of_frozen_mono S hfr hχ').trans (hinv.danger_bound S hSF hsz)

/-- Preservation of `gen_chi_pos` (Invariant 11+) when `colorSum` on `st.general` does not
increase. -/
lemma gen_chi_pos_of_colorSum_le [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    {χ' : X → ℝ} (hχ' : ∀ x : X, |χ' x| ≤ 1)
    (hfr : ∀ x : X, isFrozenAt st.chi x → χ' x = st.chi x)
    (hcs : ∀ S ∈ st.general, colorSum χ' S ≤ colorSum st.chi S) :
    ∀ S ∈ st.general,
      (2 * (d : ℝ) - (delta : ℝ) < thPos χ' S → d ≤ floatSize χ' S → colorSum χ' S ≤ 0) ∧
      (∀ r : ℕ, r < delta → thPos χ' S = 2 * (d : ℝ) - (r : ℝ) → floatSize χ' S ≤ d →
        colorSum χ' S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thNeg χ' S) := by
  intro S hSG
  have hSF := hinv.wf.mem_general_sub hSG
  have hsz_le := floatSize_le_of_frozen_mono S hfr
  have hpos_le := thPos_anti_of_frozen_mono S hfr hχ'
  have hneg_le := thNeg_anti_of_frozen_mono S hfr hχ'
  have hcsS := hcs S hSG
  refine ⟨fun hth hsz ↦ ?_, fun r hr hth hsz ↦ ?_⟩
  · exact hcsS.trans ((hinv.gen_chi_pos S hSG).1 (hth.trans_le hpos_le) (hsz.trans hsz_le))
  · have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
    by_cases hsz_old : floatSize st.chi S ≤ d
    · have hdb : thPos st.chi S ≤ 2 * (d : ℝ) := by
        have hm := hinv.danger_bound S hSF hsz_old
        rw [thMax_def] at hm
        exact (le_max_right _ _).trans hm
      obtain ⟨z, hz⟩ := exists_int_eq_thPos st.chi S
      have hth_eq : 2 * (d : ℝ) - (r : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * (d : ℝ) := by
        rw [← hth, ← hz]; exact ⟨hpos_le, hdb⟩
      have hz_bounds : 2 * (d : ℤ) - (r : ℤ) ≤ z ∧ z ≤ 2 * (d : ℤ) := by
        exact_mod_cast hth_eq
      let r₀ : ℕ := (2 * (d : ℤ) - z).toNat
      have hr₀_le : r₀ ≤ r := by omega
      have hr₀_lt : r₀ < delta := hr₀_le.trans_lt hr
      have hth₀ : thPos st.chi S = 2 * (d : ℝ) - (r₀ : ℝ) := by
        rw [hz]
        have hr₀_z : (r₀ : ℤ) = 2 * (d : ℤ) - z := by omega
        have hr₀_r : (r₀ : ℝ) = 2 * (d : ℝ) - (z : ℝ) := by exact_mod_cast hr₀_z
        linarith
      have hgen := (hinv.gen_chi_pos S hSG).2 r₀ hr₀_lt hth₀ hsz_old
      have htw : (tw delta r₀ : ℝ) ≤ (tw delta r : ℝ) := by
        exact_mod_cast tw_mono delta hr₀_le
      have ha : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
      nlinarith
    · push Not at hsz_old
      have hchi0 : colorSum st.chi S ≤ 0 :=
        (hinv.gen_chi_pos S hSG).1 (by linarith) hsz_old.le
      have hneg_lt : thNeg χ' S < (delta : ℝ) :=
        thNeg_lt_of_thPos_gt hsz (by linarith)
      have htw : (delta : ℝ) ≤ (tw delta r : ℝ) := by exact_mod_cast const_ineq_a delta r
      rw [alphaConst_def] at *
      have hdelta0 : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- Preservation of `gen_chi_neg` (Invariant 11-) when `-colorSum` on `st.general` does not
increase. -/
lemma gen_chi_neg_of_neg_colorSum_le [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W)
    {χ' : X → ℝ} (hχ' : ∀ x : X, |χ' x| ≤ 1)
    (hfr : ∀ x : X, isFrozenAt st.chi x → χ' x = st.chi x)
    (hcs : ∀ S ∈ st.general, -colorSum χ' S ≤ -colorSum st.chi S) :
    ∀ S ∈ st.general,
      (2 * (d : ℝ) - (delta : ℝ) < thNeg χ' S → d ≤ floatSize χ' S → -colorSum χ' S ≤ 0) ∧
      (∀ r : ℕ, r < delta → thNeg χ' S = 2 * (d : ℝ) - (r : ℝ) → floatSize χ' S ≤ d →
        -colorSum χ' S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thPos χ' S) := by
  intro S hSG
  have hSF := hinv.wf.mem_general_sub hSG
  have hsz_le := floatSize_le_of_frozen_mono S hfr
  have hpos_le := thPos_anti_of_frozen_mono S hfr hχ'
  have hneg_le := thNeg_anti_of_frozen_mono S hfr hχ'
  have hcsS := hcs S hSG
  refine ⟨fun hth hsz ↦ ?_, fun r hr hth hsz ↦ ?_⟩
  · exact hcsS.trans ((hinv.gen_chi_neg S hSG).1 (hth.trans_le hneg_le) (hsz.trans hsz_le))
  · have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
    by_cases hsz_old : floatSize st.chi S ≤ d
    · have hdb : thNeg st.chi S ≤ 2 * (d : ℝ) := by
        have hm := hinv.danger_bound S hSF hsz_old
        rw [thMax_def] at hm
        exact (le_max_left _ _).trans hm
      obtain ⟨z, hz⟩ := exists_int_eq_thNeg st.chi S
      have hth_eq : 2 * (d : ℝ) - (r : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * (d : ℝ) := by
        rw [← hth, ← hz]; exact ⟨hneg_le, hdb⟩
      have hz_bounds : 2 * (d : ℤ) - (r : ℤ) ≤ z ∧ z ≤ 2 * (d : ℤ) := by
        exact_mod_cast hth_eq
      let r₀ : ℕ := (2 * (d : ℤ) - z).toNat
      have hr₀_le : r₀ ≤ r := by omega
      have hr₀_lt : r₀ < delta := hr₀_le.trans_lt hr
      have hth₀ : thNeg st.chi S = 2 * (d : ℝ) - (r₀ : ℝ) := by
        rw [hz]
        have hr₀_z : (r₀ : ℤ) = 2 * (d : ℤ) - z := by omega
        have hr₀_r : (r₀ : ℝ) = 2 * (d : ℝ) - (z : ℝ) := by exact_mod_cast hr₀_z
        linarith
      have hgen := (hinv.gen_chi_neg S hSG).2 r₀ hr₀_lt hth₀ hsz_old
      have htw : (tw delta r₀ : ℝ) ≤ (tw delta r : ℝ) := by
        exact_mod_cast tw_mono delta hr₀_le
      have ha : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
      nlinarith
    · push Not at hsz_old
      have hchi0 : -colorSum st.chi S ≤ 0 :=
        (hinv.gen_chi_neg S hSG).1 (by linarith) hsz_old.le
      have hpos_lt : thPos χ' S < (delta : ℝ) :=
        thPos_lt_of_thNeg_gt hsz (by linarith)
      have htw : (delta : ℝ) ≤ (tw delta r : ℝ) := by exact_mod_cast const_ineq_a delta r
      rw [alphaConst_def] at *
      have hdelta0 : (0 : ℝ) ≤ (delta : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- Monotonicity of `2^(D+1) * beta * alpha` and `2^(D+1) * Tw_r` in `D ≤ 4 * tw delta r`. -/
lemma pow_defeats_mul_bounds {delta r D : ℕ} (hD4 : D ≤ 4 * tw delta r) :
    (2 : ℝ) ^ (D + 1) * (betaConst delta r : ℝ) * alphaConst ≤
      (2 : ℝ) ^ (4 * tw delta r + 1) * (betaConst delta r : ℝ) * alphaConst ∧
    (2 : ℝ) ^ (D + 1) * (tw delta r : ℝ) ≤
      (2 : ℝ) ^ (4 * tw delta r + 1) * (tw delta r : ℝ) := by
  have hpow1 : (2 : ℝ) ^ (D + 1) ≤ (2 : ℝ) ^ (4 * tw delta r + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbeta_nonneg : 0 ≤ (betaConst delta r : ℝ) * alphaConst := by
    rw [alphaConst_def]; positivity
  have htw_nonneg : (0 : ℝ) ≤ (tw delta r : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, mul_le_mul_of_nonneg_right hpow1 htw_nonneg⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow1 hbeta_nonneg

private lemma mem_sym2_other_of_not_isDiag {α : Type*} {e : Sym2 α}
    (hnd : ¬ e.IsDiag) (a : α) : ∃ b ∈ e, a ≠ b := by
  classical
  have h1 : 1 < e.toFinset.card := by rw [Sym2.card_toFinset_of_not_isDiag e hnd]; norm_num
  obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne h1 a
  exact ⟨b, Sym2.mem_toFinset.mp hb, hne.symm⟩

private lemma step5_gen_chi_pos [DecidableEq X] {F : Finset (Finset X)} {d delta W : ℕ}
    {st : AlgoState X} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta) (hd : delta ≤ d)
    {C : Cohort X} (hC : C ∈ st.cohorts) (hfr : isFrozenAt st.chi C.banner)
    {S : Finset X} (hS : S ∈ C.sets) :
    (2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S → d ≤ floatSize st.chi S →
      colorSum st.chi S ≤ 0) ∧
    (∀ r : ℕ, r < delta → thPos st.chi S = 2 * (d : ℝ) - (r : ℝ) → floatSize st.chi S ≤ d →
      colorSum st.chi S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thNeg st.chi S) := by
  refine ⟨fun _ hsz ↦ ?_, fun r hr hth _ ↦ ?_⟩
  · have := hinv.coh_frozen_banner_size C hC hfr S hS
    omega
  · cases hsign : C.sign with
    | true =>
      have h1 := cohort_onesided_benign hinv hd hC hS
      rw [hsign, thSigned_true] at h1
      have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
      linarith
    | false =>
      have hban : st.chi C.banner < 0 := by
        have hb := cohort_banner_sign hinv hdelta hC ⟨S, hS⟩
        simpa [hsign] using hb
      have hbm1 : st.chi C.banner = -1 := by
        rcases hfr with h1 | hm1
        · linarith
        · exact hm1
      have hopp := (hinv.coh_opp_threat_neg C hC hsign S hS).2 hfr
      have hr_ge : C.r + 2 ≤ r := by
        have h1 : (C.r : ℝ) + 2 ≤ (r : ℝ) := by linarith
        exact_mod_cast h1
      have htw_le : (tw delta (C.r + 2) : ℝ) ≤ (tw delta r : ℝ) := by
        exact_mod_cast tw_mono delta hr_ge
      have hpair : ∃ S' ∈ C.sets, C.defeats S' = C.defeats S ∧
          colorSum st.chi S + colorSum st.chi S' +
            (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
              (st.chi C.banner + 1 - alphaConst) ≤
            (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
              (alphaConst / 2) * (thNeg st.chi S + thNeg st.chi S') -
              2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) := by
        by_cases hm : C.isMatched S
        · obtain ⟨e, he, hSe⟩ := (Cohort.isMatched_iff C S).mp hm
          obtain ⟨S', hS'e, hne⟩ := mem_sym2_other_of_not_isDiag
            (hinv.wf.matching_non_diag C hC e he) S
          have hS'C := hinv.wf.matching_mem_sets C hC e he S' hS'e
          have hDeq := hinv.eq_matching C hC e he S' hS'e S hSe
          exact ⟨S', hS'C, hDeq, hinv.coh_chi_matched_neg C hC hsign e he S hSe S' hS'e hne⟩
        · have hf := hinv.coh_chi_free_neg C hC hsign S hS hm
          refine ⟨S, hS, rfl, ?_⟩
          rw [pow_succ']
          linarith
      obtain ⟨S', hS'C, hDeq, hineq⟩ := hpair
      have ha0 : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
      have ha1 : alphaConst / 2 ≤ 1 := by rw [alphaConst_def]; norm_num
      have hoth := cohort_other_chi_bound hinv hC hS'C ha0 ha1
      rw [hsign, signVal_false, neg_one_mul, thSigned_false, hDeq] at hoth
      have hrconst := rConst_scaled_step_bound hdelta (hinv.d_bound C hC S hS)
      obtain ⟨hbmul, htmul⟩ := pow_defeats_mul_bounds (hinv.d_bound C hC S hS)
      have hj := const_ineq_j hdelta C.r
      rw [hbm1] at hineq
      have hsub : colorSum st.chi S -
          (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * alphaConst ≤
          (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) - (alphaConst / 2) * thNeg st.chi S +
            (2 : ℝ) ^ (4 * tw delta C.r) * (delta : ℝ) := by
        linarith
      linarith

private lemma step5_gen_chi_neg [DecidableEq X] {F : Finset (Finset X)} {d delta W : ℕ}
    {st : AlgoState X} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta) (hd : delta ≤ d)
    {C : Cohort X} (hC : C ∈ st.cohorts) (hfr : isFrozenAt st.chi C.banner)
    {S : Finset X} (hS : S ∈ C.sets) :
    (2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S → d ≤ floatSize st.chi S →
      -colorSum st.chi S ≤ 0) ∧
    (∀ r : ℕ, r < delta → thNeg st.chi S = 2 * (d : ℝ) - (r : ℝ) → floatSize st.chi S ≤ d →
      -colorSum st.chi S ≤ (tw delta r : ℝ) - (alphaConst / 2) * thPos st.chi S) := by
  refine ⟨fun _ hsz ↦ ?_, fun r hr hth _ ↦ ?_⟩
  · have := hinv.coh_frozen_banner_size C hC hfr S hS
    omega
  · cases hsign : C.sign with
    | false =>
      have h1 := cohort_onesided_benign hinv hd hC hS
      rw [hsign, thSigned_false] at h1
      have hr_r : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
      linarith
    | true =>
      have hban : 0 < st.chi C.banner := by
        have hb := cohort_banner_sign hinv hdelta hC ⟨S, hS⟩
        simpa [hsign] using hb
      have hb1 : st.chi C.banner = 1 := by
        rcases hfr with h1 | hm1
        · exact h1
        · linarith
      have hopp := (hinv.coh_opp_threat_pos C hC hsign S hS).2 hfr
      have hr_ge : C.r + 2 ≤ r := by
        have h1 : (C.r : ℝ) + 2 ≤ (r : ℝ) := by linarith
        exact_mod_cast h1
      have htw_le : (tw delta (C.r + 2) : ℝ) ≤ (tw delta r : ℝ) := by
        exact_mod_cast tw_mono delta hr_ge
      have hpair : ∃ S' ∈ C.sets, C.defeats S' = C.defeats S ∧
          -colorSum st.chi S - colorSum st.chi S' -
            (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
              (st.chi C.banner - 1 + alphaConst) ≤
            (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
              (alphaConst / 2) * (thPos st.chi S + thPos st.chi S') -
              2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ) := by
        by_cases hm : C.isMatched S
        · obtain ⟨e, he, hSe⟩ := (Cohort.isMatched_iff C S).mp hm
          obtain ⟨S', hS'e, hne⟩ := mem_sym2_other_of_not_isDiag
            (hinv.wf.matching_non_diag C hC e he) S
          have hS'C := hinv.wf.matching_mem_sets C hC e he S' hS'e
          have hDeq := hinv.eq_matching C hC e he S' hS'e S hSe
          exact ⟨S', hS'C, hDeq, hinv.coh_chi_matched_pos C hC hsign e he S hSe S' hS'e hne⟩
        · have hf := hinv.coh_chi_free_pos C hC hsign S hS hm
          refine ⟨S, hS, rfl, ?_⟩
          rw [pow_succ']
          linarith
      obtain ⟨S', hS'C, hDeq, hineq⟩ := hpair
      have ha0 : 0 ≤ alphaConst / 2 := by rw [alphaConst_def]; norm_num
      have ha1 : alphaConst / 2 ≤ 1 := by rw [alphaConst_def]; norm_num
      have hoth := cohort_other_chi_bound hinv hC hS'C ha0 ha1
      rw [hsign, signVal_true, one_mul, thSigned_true, hDeq] at hoth
      have hrconst := rConst_scaled_step_bound hdelta (hinv.d_bound C hC S hS)
      obtain ⟨hbmul, htmul⟩ := pow_defeats_mul_bounds (hinv.d_bound C hC S hS)
      have hj := const_ineq_j hdelta C.r
      rw [hb1] at hineq
      have hsub : -colorSum st.chi S -
          (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) * alphaConst ≤
          (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) - (alphaConst / 2) * thPos st.chi S +
            (2 : ℝ) ^ (4 * tw delta C.r) * (delta : ℝ) := by
        linarith
      linarith

end StepInvariantLemmas

section EarlyStepsPreservation

variable {X : Type*}

/-- Step 1 preserves all 14 invariants. -/
lemma step1_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) {S : Finset X} (hS : S ∈ st.general)
    (hben : thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)) :
    ({ st with benign := insert S st.benign, general := st.general.erase S } :
      AlgoState X).Invariants F d delta W :=
  { wf := wellFormed_step1 hinv.wf hS
    benign_bound := fun T hT ↦ by
      rcases Finset.mem_insert.mp hT with rfl | hTB
      · exact hben
      · exact hinv.benign_bound T hTB
    danger_bound := hinv.danger_bound
    banner_mem := hinv.banner_mem
    eq_matching := hinv.eq_matching
    small_size := hinv.small_size
    other_threat_pos := hinv.other_threat_pos
    other_threat_neg := hinv.other_threat_neg
    coh_opp_threat_pos := hinv.coh_opp_threat_pos
    coh_opp_threat_neg := hinv.coh_opp_threat_neg
    coh_frozen_banner_size := hinv.coh_frozen_banner_size
    banner_cnt := fun b ↦
      int_le_of_le_mono (Finset.subset_insert S _) (hinv.banner_cnt b) le_rfl
    elim_sum := hinv.elim_sum
    gen_chi_pos := fun T hT ↦ hinv.gen_chi_pos T (Finset.erase_subset _ _ hT)
    gen_chi_neg := fun T hT ↦ hinv.gen_chi_neg T (Finset.erase_subset _ _ hT)
    coh_chi_free_neg := hinv.coh_chi_free_neg
    coh_chi_free_pos := hinv.coh_chi_free_pos
    coh_chi_matched_neg := hinv.coh_chi_matched_neg
    coh_chi_matched_pos := hinv.coh_chi_matched_pos
    d_bound := hinv.d_bound }

/-- Step 2 preserves all 14 invariants. -/
lemma step2_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) {pre post : List (Cohort X)} {C : Cohort X}
    (hL : st.cohorts = pre ++ C :: post) (hEmpty : C.sets = ∅) :
    ({ st with cohorts := pre ++ post } : AlgoState X).Invariants F d delta W := by
  have hmem : ∀ D ∈ pre ++ post, D ∈ st.cohorts := by
    intro D hD; rw [hL]
    rcases List.mem_append.mp hD with hp | hq
    · exact List.mem_append.mpr (Or.inl hp)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
  refine
    { wf := wellFormed_step2 hinv.wf hL hEmpty
      benign_bound := hinv.benign_bound
      danger_bound := hinv.danger_bound
      banner_mem := fun D hD ↦ hinv.banner_mem D (hmem D hD)
      eq_matching := fun D hD ↦ hinv.eq_matching D (hmem D hD)
      small_size := fun D hD ↦ hinv.small_size D (hmem D hD)
      other_threat_pos := fun D hD ↦ hinv.other_threat_pos D (hmem D hD)
      other_threat_neg := fun D hD ↦ hinv.other_threat_neg D (hmem D hD)
      coh_opp_threat_pos := fun D hD ↦ hinv.coh_opp_threat_pos D (hmem D hD)
      coh_opp_threat_neg := fun D hD ↦ hinv.coh_opp_threat_neg D (hmem D hD)
      coh_frozen_banner_size := fun D hD ↦ hinv.coh_frozen_banner_size D (hmem D hD)
      banner_cnt := banner_cnt_drop_cohort hinv hL (by rw [hEmpty]; simp)
      elim_sum := fun D hD ↦ hinv.elim_sum D (hmem D hD)
      gen_chi_pos := hinv.gen_chi_pos
      gen_chi_neg := hinv.gen_chi_neg
      coh_chi_free_neg := fun D hD ↦ hinv.coh_chi_free_neg D (hmem D hD)
      coh_chi_free_pos := fun D hD ↦ hinv.coh_chi_free_pos D (hmem D hD)
      coh_chi_matched_neg := fun D hD ↦ hinv.coh_chi_matched_neg D (hmem D hD)
      coh_chi_matched_pos := fun D hD ↦ hinv.coh_chi_matched_pos D (hmem D hD)
      d_bound := fun D hD ↦ hinv.d_bound D (hmem D hD) }

private lemma step3_pos_coh_opp_and_frozen [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta)
    {x : X} (hx_pos : 1 - alphaConst < st.chi x) (hx_fl : ¬ isFrozenAt st.chi x) :
    let χ' := Function.update st.chi x 1
    (∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets,
      thNeg χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) ∧
        (isFrozenAt χ' C.banner → thNeg χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) - 2)) ∧
    (∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets,
      thPos χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) ∧
        (isFrozenAt χ' C.banner → thPos χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) - 2)) ∧
    (∀ C ∈ st.cohorts, isFrozenAt χ' C.banner → ∀ S ∈ C.sets, floatSize χ' S < d) := by
  intro χ'
  have hχ' := abs_update_le_one hinv.wf.chi_bound (x := x) (by norm_num : |(1 : ℝ)| ≤ 1)
  have hfr := frozen_eq_of_update hx_fl 1
  refine ⟨fun C hC hs S hS ↦ ⟨(thNeg_anti_of_frozen_mono S hfr hχ').trans
    (hinv.coh_opp_threat_pos C hC hs S hS).1, fun hfrC ↦ ?_⟩,
    fun C hC hs S hS ↦ ⟨(thPos_anti_of_frozen_mono S hfr hχ').trans
      (hinv.coh_opp_threat_neg C hC hs S hS).1, fun hfrC ↦ ?_⟩,
    fun C hC hfrC S hS ↦ ?_⟩
  · by_cases hfr_old : isFrozenAt st.chi C.banner
    · exact (thNeg_anti_of_frozen_mono S hfr hχ').trans
        ((hinv.coh_opp_threat_pos C hC hs S hS).2 hfr_old)
    · have hbx : C.banner = x := by
        by_contra hne; exact hfr_old ((isFrozenAt_update_of_ne hne).mp hfrC)
      have hxS : x ∈ S := hbx ▸ hinv.banner_mem C hC S hS
      have hneg := thNeg_update_one hx_fl S
      simp only [hxS, ↓reduceIte] at hneg
      have h1 := (hinv.coh_opp_threat_pos C hC hs S hS).1
      linarith
  · by_cases hfr_old : isFrozenAt st.chi C.banner
    · exact (thPos_anti_of_frozen_mono S hfr hχ').trans
        ((hinv.coh_opp_threat_neg C hC hs S hS).2 hfr_old)
    · have hbx : C.banner = x := by
        by_contra hne; exact hfr_old ((isFrozenAt_update_of_ne hne).mp hfrC)
      have hban := cohort_banner_sign hinv hdelta hC ⟨S, hS⟩
      rw [hs, hbx] at hban
      simp only [Bool.false_eq_true, ↓reduceIte] at hban
      rw [alphaConst_def] at hx_pos
      linarith
  · by_cases hfr_old : isFrozenAt st.chi C.banner
    · exact (floatSize_le_of_frozen_mono S hfr).trans_lt
        (hinv.coh_frozen_banner_size C hC hfr_old S hS)
    · have hbx : C.banner = x := by
        by_contra hne; exact hfr_old ((isFrozenAt_update_of_ne hne).mp hfrC)
      have hxS : x ∈ S := hbx ▸ hinv.banner_mem C hC S hS
      have h1 := one_le_floatSize_of_mem hx_fl hxS
      have hsz := floatSize_update hx_fl (Or.inl rfl) S
      simp only [hxS, ↓reduceIte] at hsz
      have hpow := Nat.one_le_pow (C.defeats S) 2 (by norm_num)
      have hsm := hinv.small_size C hC S hS
      dsimp only [χ']
      omega

private lemma step3_pos_coh_chi [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta)
    {x : X} (hx_pos : 1 - alphaConst < st.chi x) (hx_fl : ¬ isFrozenAt st.chi x) :
    let χ' := Function.update st.chi x 1
    (∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets, ¬ C.isMatched S →
      colorSum χ' S + (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
        (χ' C.banner + 1 - alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) - (alphaConst / 2) * thNeg χ' S -
        (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) ∧
    (∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets, ¬ C.isMatched S →
      -colorSum χ' S - (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
        (χ' C.banner - 1 + alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) - (alphaConst / 2) * thPos χ' S -
        (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) ∧
    (∀ C ∈ st.cohorts, C.sign = false → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      colorSum χ' S + colorSum χ' S' + (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (χ' C.banner + 1 - alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
        (alphaConst / 2) * (thNeg χ' S + thNeg χ' S') -
        2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) ∧
    (∀ C ∈ st.cohorts, C.sign = true → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      -colorSum χ' S - colorSum χ' S' - (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (χ' C.banner - 1 + alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
        (alphaConst / 2) * (thPos χ' S + thPos χ' S') -
        2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) := by
  intro χ'
  have hst_x_le : st.chi x ≤ 1 := (abs_le.mp (hinv.wf.chi_bound x)).2
  have hcs_inc : ∀ S : Finset X, -colorSum χ' S ≤ -colorSum st.chi S := fun S ↦ by
    rw [colorSum_update]; split_ifs <;> linarith
  have hban_le : ∀ C : Cohort X, st.chi C.banner ≤ χ' C.banner := fun C ↦ by
    by_cases hbx : C.banner = x
    · subst hbx; simp [χ', hst_x_le]
    · simp [χ', Function.update_of_ne hbx]
  have hban_ne : ∀ C ∈ st.cohorts, C.sign = false → C.sets.Nonempty → C.banner ≠ x := by
    intro C hC hs hne heq
    have hban := cohort_banner_sign hinv hdelta hC hne
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hban
    rw [heq] at hban
    rw [alphaConst_def] at hx_pos
    linarith
  refine ⟨fun C hC hs S hS hm ↦ ?_, fun C hC hs S hS hm ↦ ?_,
    fun C hC hs e he S hSe S' hS'e hne ↦ ?_, fun C hC hs e he S hSe S' hS'e hne ↦ ?_⟩
  · have hcb : χ' C.banner = st.chi C.banner :=
      Function.update_of_ne (hban_ne C hC hs ⟨S, hS⟩) 1 st.chi
    have hf := hinv.coh_chi_free_neg C hC hs S hS hm
    have hcs := colorSum_update st.chi x 1 S
    have hneg := thNeg_update_one hx_fl S
    dsimp only [χ'] at *; rw [hcb, hcs, hneg]
    by_cases hxS : x ∈ S <;> simp only [hxS, ↓reduceIte] <;> linarith
  · have h2p : 0 ≤ (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) := by positivity
    have hbmul := mul_le_mul_of_nonneg_left (hban_le C) h2p
    have hf := hinv.coh_chi_free_pos C hC hs S hS hm
    have hpos := thPos_update_one hx_fl S
    have hcs := hcs_inc S
    dsimp only [χ'] at *; rw [hpos]
    linarith
  · have hSC := hinv.wf.matching_mem_sets C hC e he S hSe
    have hcb : χ' C.banner = st.chi C.banner :=
      Function.update_of_ne (hban_ne C hC hs ⟨S, hSC⟩) 1 st.chi
    have hm := hinv.coh_chi_matched_neg C hC hs e he S hSe S' hS'e hne
    have hcs1 := colorSum_update st.chi x 1 S
    have hcs2 := colorSum_update st.chi x 1 S'
    have hneg1 := thNeg_update_one hx_fl S
    have hneg2 := thNeg_update_one hx_fl S'
    dsimp only [χ'] at *; rw [hcb, hcs1, hcs2, hneg1, hneg2]
    by_cases hxS : x ∈ S <;> by_cases hxS' : x ∈ S' <;>
      simp only [hxS, hxS', ↓reduceIte] <;> linarith
  · have h2p : 0 ≤ (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) := by positivity
    have hbmul := mul_le_mul_of_nonneg_left (hban_le C) h2p
    have hm := hinv.coh_chi_matched_pos C hC hs e he S hSe S' hS'e hne
    have hpos1 := thPos_update_one hx_fl S
    have hpos2 := thPos_update_one hx_fl S'
    have hcs1 := hcs_inc S
    have hcs2 := hcs_inc S'
    dsimp only [χ'] at *; rw [hpos1, hpos2]
    linarith

/-- Step 3 (`+` branch) preserves all 14 invariants. -/
lemma step3_pos_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta) {x : X}
    (hx : CanStep3Pos st x d delta) :
    ({ st with chi := Function.update st.chi x 1 } :
      AlgoState X).Invariants F d delta W := by
  obtain ⟨hx_pos, hx_fl, hx_gen⟩ := (canStep3Pos_iff).mp hx
  let χ' := Function.update st.chi x 1
  have hχ' : ∀ y : X, |χ' y| ≤ 1 := abs_update_le_one hinv.wf.chi_bound (x := x) (by norm_num)
  have hfr : ∀ y : X, isFrozenAt st.chi y → χ' y = st.chi y := frozen_eq_of_update hx_fl 1
  have hst_x_le : st.chi x ≤ 1 := (abs_le.mp (hinv.wf.chi_bound x)).2
  have hcs_inc : ∀ S : Finset X, -colorSum χ' S ≤ -colorSum st.chi S := fun S ↦ by
    rw [colorSum_update]; split_ifs <;> linarith
  have ha_nonneg : 0 ≤ alphaConst := by rw [alphaConst_def]; norm_num
  obtain ⟨hopp_p, hopp_n, hfr_sz⟩ := step3_pos_coh_opp_and_frozen hinv hdelta hx_pos hx_fl
  obtain ⟨hf_n, hf_p, hm_n, hm_p⟩ := step3_pos_coh_chi hinv hdelta hx_pos hx_fl
  exact
    { wf := { hinv.wf with chi_bound := hχ' }
      benign_bound := fun S hS ↦
        (thMax_anti_of_frozen_mono S hfr hχ').trans (hinv.benign_bound S hS)
      danger_bound := danger_bound_of_chi_step hinv hdelta hχ' hfr
        (fun S _ _ _ ↦ by rw [colorSum_update]; split_ifs <;> linarith)
        (fun S _ _ _ ↦ (hcs_inc S).trans (by linarith))
      banner_mem := hinv.banner_mem
      eq_matching := hinv.eq_matching
      small_size := fun C hC S hS ↦
        (Nat.add_le_add_right (floatSize_le_of_frozen_mono S hfr) _).trans
          (hinv.small_size C hC S hS)
      other_threat_pos := fun C hC hs S hS ↦
        (thPos_anti_of_frozen_mono S hfr hχ').trans (hinv.other_threat_pos C hC hs S hS)
      other_threat_neg := fun C hC hs S hS ↦
        (thNeg_anti_of_frozen_mono S hfr hχ').trans (hinv.other_threat_neg C hC hs S hS)
      coh_opp_threat_pos := hopp_p
      coh_opp_threat_neg := hopp_n
      coh_frozen_banner_size := hfr_sz
      banner_cnt := hinv.banner_cnt
      elim_sum := hinv.elim_sum
      gen_chi_pos := fun S hSG ↦ by
        have hpos_eq := thPos_update_one hx_fl S
        have hneg_eq := thNeg_update_one hx_fl S
        have hsz_eq := floatSize_update hx_fl (Or.inl rfl) S
        have hcs_eq := colorSum_update st.chi x 1 S
        refine ⟨fun hth hsz ↦ ?_, fun r hr hth hsz ↦ ?_⟩
        · dsimp only at hth hsz ⊢
          rw [hsz_eq] at hsz
          by_cases hxS : x ∈ S
          · simp only [hxS, ↓reduceIte] at hsz
            rw [hpos_eq] at hth
            have h1 := one_le_floatSize_of_mem hx_fl hxS
            exact absurd ⟨by omega, hth⟩ (hx_gen S hSG hxS)
          · simp only [hxS, ↓reduceIte] at hsz hcs_eq
            rw [hpos_eq] at hth; rw [hcs_eq]
            exact (hinv.gen_chi_pos S hSG).1 hth hsz
        · dsimp only at hth hsz ⊢
          rw [hsz_eq] at hsz
          by_cases hxS : x ∈ S
          · simp only [hxS, ↓reduceIte] at hsz hneg_eq hcs_eq
            rw [hpos_eq] at hth
            have hlt : 2 * (d : ℝ) - (delta : ℝ) < thPos st.chi S := by
              have : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
              linarith
            have hsz_old : floatSize st.chi S ≤ d := by
              by_contra hgt
              exact hx_gen S hSG hxS ⟨by omega, hlt⟩
            have hg := (hinv.gen_chi_pos S hSG).2 r hr hth hsz_old
            rw [hcs_eq, hneg_eq]
            linarith
          · simp only [hxS, ↓reduceIte] at hsz hneg_eq hcs_eq
            rw [hpos_eq] at hth; rw [hcs_eq, hneg_eq]
            exact (hinv.gen_chi_pos S hSG).2 r hr hth hsz
      gen_chi_neg := gen_chi_neg_of_neg_colorSum_le hinv hχ' hfr (fun S _ ↦ hcs_inc S)
      coh_chi_free_neg := hf_n
      coh_chi_free_pos := hf_p
      coh_chi_matched_neg := hm_n
      coh_chi_matched_pos := hm_p
      d_bound := hinv.d_bound }

private lemma step3_neg_coh_opp_and_frozen [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta)
    {x : X} (hx_neg : 1 - alphaConst < -st.chi x) (hx_fl : ¬ isFrozenAt st.chi x) :
    let χ' := Function.update st.chi x (-1)
    (∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets,
      thNeg χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) ∧
        (isFrozenAt χ' C.banner → thNeg χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) - 2)) ∧
    (∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets,
      thPos χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) ∧
        (isFrozenAt χ' C.banner → thPos χ' S ≤ 2 * (d : ℝ) - (C.r : ℝ) - 2)) ∧
    (∀ C ∈ st.cohorts, isFrozenAt χ' C.banner → ∀ S ∈ C.sets, floatSize χ' S < d) := by
  intro χ'
  have hχ' := abs_update_le_one hinv.wf.chi_bound (x := x) (by norm_num : |(-1 : ℝ)| ≤ 1)
  have hfr := frozen_eq_of_update hx_fl (-1)
  refine ⟨fun C hC hs S hS ↦ ⟨(thNeg_anti_of_frozen_mono S hfr hχ').trans
    (hinv.coh_opp_threat_pos C hC hs S hS).1, fun hfrC ↦ ?_⟩,
    fun C hC hs S hS ↦ ⟨(thPos_anti_of_frozen_mono S hfr hχ').trans
      (hinv.coh_opp_threat_neg C hC hs S hS).1, fun hfrC ↦ ?_⟩,
    fun C hC hfrC S hS ↦ ?_⟩
  · by_cases hfr_old : isFrozenAt st.chi C.banner
    · exact (thNeg_anti_of_frozen_mono S hfr hχ').trans
        ((hinv.coh_opp_threat_pos C hC hs S hS).2 hfr_old)
    · have hbx : C.banner = x := by
        by_contra hne; exact hfr_old ((isFrozenAt_update_of_ne hne).mp hfrC)
      have hban := cohort_banner_sign hinv hdelta hC ⟨S, hS⟩
      rw [hs, hbx] at hban
      simp only [↓reduceIte] at hban
      rw [alphaConst_def] at hx_neg
      linarith
  · by_cases hfr_old : isFrozenAt st.chi C.banner
    · exact (thPos_anti_of_frozen_mono S hfr hχ').trans
        ((hinv.coh_opp_threat_neg C hC hs S hS).2 hfr_old)
    · have hbx : C.banner = x := by
        by_contra hne; exact hfr_old ((isFrozenAt_update_of_ne hne).mp hfrC)
      have hxS : x ∈ S := hbx ▸ hinv.banner_mem C hC S hS
      have hpos := thPos_update_neg_one hx_fl S
      simp only [hxS, ↓reduceIte] at hpos
      have h1 := (hinv.coh_opp_threat_neg C hC hs S hS).1
      linarith
  · by_cases hfr_old : isFrozenAt st.chi C.banner
    · exact (floatSize_le_of_frozen_mono S hfr).trans_lt
        (hinv.coh_frozen_banner_size C hC hfr_old S hS)
    · have hbx : C.banner = x := by
        by_contra hne; exact hfr_old ((isFrozenAt_update_of_ne hne).mp hfrC)
      have hxS : x ∈ S := hbx ▸ hinv.banner_mem C hC S hS
      have h1 := one_le_floatSize_of_mem hx_fl hxS
      have hsz := floatSize_update hx_fl (Or.inr rfl) S
      simp only [hxS, ↓reduceIte] at hsz
      have hpow := Nat.one_le_pow (C.defeats S) 2 (by norm_num)
      have hsm := hinv.small_size C hC S hS
      dsimp only [χ']
      omega

private lemma step3_neg_coh_chi [DecidableEq X] {F : Finset (Finset X)}
    {d delta W : ℕ} {st : AlgoState X} (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta)
    {x : X} (hx_neg : 1 - alphaConst < -st.chi x) (hx_fl : ¬ isFrozenAt st.chi x) :
    let χ' := Function.update st.chi x (-1)
    (∀ C ∈ st.cohorts, C.sign = false → ∀ S ∈ C.sets, ¬ C.isMatched S →
      colorSum χ' S + (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
        (χ' C.banner + 1 - alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) - (alphaConst / 2) * thNeg χ' S -
        (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) ∧
    (∀ C ∈ st.cohorts, C.sign = true → ∀ S ∈ C.sets, ¬ C.isMatched S →
      -colorSum χ' S - (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) *
        (χ' C.banner - 1 + alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S) * (tw delta C.r : ℝ) - (alphaConst / 2) * thPos χ' S -
        (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) ∧
    (∀ C ∈ st.cohorts, C.sign = false → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      colorSum χ' S + colorSum χ' S' + (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (χ' C.banner + 1 - alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
        (alphaConst / 2) * (thNeg χ' S + thNeg χ' S') -
        2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) ∧
    (∀ C ∈ st.cohorts, C.sign = true → ∀ e ∈ C.matching, ∀ S ∈ e, ∀ S' ∈ e, S ≠ S' →
      -colorSum χ' S - colorSum χ' S' - (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) *
        (χ' C.banner - 1 + alphaConst) ≤
      (2 : ℝ) ^ (C.defeats S + 1) * (tw delta C.r : ℝ) -
        (alphaConst / 2) * (thPos χ' S + thPos χ' S') -
        2 * (1 - alphaConst / 2) * (rConst delta (C.defeats S) : ℝ)) := by
  intro χ'
  have hst_x_ge : -1 ≤ st.chi x := (abs_le.mp (hinv.wf.chi_bound x)).1
  have hcs_dec : ∀ S : Finset X, colorSum χ' S ≤ colorSum st.chi S := fun S ↦ by
    rw [colorSum_update]; split_ifs <;> linarith
  have hban_ge : ∀ C : Cohort X, χ' C.banner ≤ st.chi C.banner := fun C ↦ by
    by_cases hbx : C.banner = x
    · subst hbx; simp [χ', hst_x_ge]
    · simp [χ', Function.update_of_ne hbx]
  have hban_ne : ∀ C ∈ st.cohorts, C.sign = true → C.sets.Nonempty → C.banner ≠ x := by
    intro C hC hs hne heq
    have hban := cohort_banner_sign hinv hdelta hC hne
    simp only [hs, ↓reduceIte] at hban
    rw [heq] at hban
    rw [alphaConst_def] at hx_neg
    linarith
  refine ⟨fun C hC hs S hS hm ↦ ?_, fun C hC hs S hS hm ↦ ?_,
    fun C hC hs e he S hSe S' hS'e hne ↦ ?_, fun C hC hs e he S hSe S' hS'e hne ↦ ?_⟩
  · have h2p : 0 ≤ (2 : ℝ) ^ (C.defeats S) * (betaConst delta C.r : ℝ) := by positivity
    have hbmul := mul_le_mul_of_nonneg_left (hban_ge C) h2p
    have hf := hinv.coh_chi_free_neg C hC hs S hS hm
    have hneg := thNeg_update_neg_one hx_fl S
    have hcs := hcs_dec S
    dsimp only [χ'] at *; rw [hneg]
    linarith
  · have hcb : χ' C.banner = st.chi C.banner :=
      Function.update_of_ne (hban_ne C hC hs ⟨S, hS⟩) (-1) st.chi
    have hf := hinv.coh_chi_free_pos C hC hs S hS hm
    have hcs := colorSum_update st.chi x (-1) S
    have hpos := thPos_update_neg_one hx_fl S
    dsimp only [χ'] at *; rw [hcb, hcs, hpos]
    by_cases hxS : x ∈ S <;> simp only [hxS, ↓reduceIte] <;> linarith
  · have h2p : 0 ≤ (2 : ℝ) ^ (C.defeats S + 1) * (betaConst delta C.r : ℝ) := by positivity
    have hbmul := mul_le_mul_of_nonneg_left (hban_ge C) h2p
    have hm := hinv.coh_chi_matched_neg C hC hs e he S hSe S' hS'e hne
    have hneg1 := thNeg_update_neg_one hx_fl S
    have hneg2 := thNeg_update_neg_one hx_fl S'
    have hcs1 := hcs_dec S
    have hcs2 := hcs_dec S'
    dsimp only [χ'] at *; rw [hneg1, hneg2]
    linarith
  · have hSC := hinv.wf.matching_mem_sets C hC e he S hSe
    have hcb : χ' C.banner = st.chi C.banner :=
      Function.update_of_ne (hban_ne C hC hs ⟨S, hSC⟩) (-1) st.chi
    have hm := hinv.coh_chi_matched_pos C hC hs e he S hSe S' hS'e hne
    have hcs1 := colorSum_update st.chi x (-1) S
    have hcs2 := colorSum_update st.chi x (-1) S'
    have hpos1 := thPos_update_neg_one hx_fl S
    have hpos2 := thPos_update_neg_one hx_fl S'
    dsimp only [χ'] at *; rw [hcb, hcs1, hcs2, hpos1, hpos2]
    by_cases hxS : x ∈ S <;> by_cases hxS' : x ∈ S' <;>
      simp only [hxS, hxS', ↓reduceIte] <;> linarith

/-- Step 3 (`-` branch) preserves all 14 invariants. -/
lemma step3_neg_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta) {x : X}
    (hx : CanStep3Neg st x d delta) :
    ({ st with chi := Function.update st.chi x (-1) } :
      AlgoState X).Invariants F d delta W := by
  obtain ⟨hx_neg, hx_fl, hx_gen⟩ := (canStep3Neg_iff).mp hx
  let χ' := Function.update st.chi x (-1)
  have hχ' : ∀ y : X, |χ' y| ≤ 1 := abs_update_le_one hinv.wf.chi_bound (x := x) (by norm_num)
  have hfr : ∀ y : X, isFrozenAt st.chi y → χ' y = st.chi y := frozen_eq_of_update hx_fl (-1)
  have hst_x_ge : -1 ≤ st.chi x := (abs_le.mp (hinv.wf.chi_bound x)).1
  have hcs_dec : ∀ S : Finset X, colorSum χ' S ≤ colorSum st.chi S := fun S ↦ by
    rw [colorSum_update]; split_ifs <;> linarith
  have ha_nonneg : 0 ≤ alphaConst := by rw [alphaConst_def]; norm_num
  obtain ⟨hopp_p, hopp_n, hfr_sz⟩ := step3_neg_coh_opp_and_frozen hinv hdelta hx_neg hx_fl
  obtain ⟨hf_n, hf_p, hm_n, hm_p⟩ := step3_neg_coh_chi hinv hdelta hx_neg hx_fl
  exact
    { wf := { hinv.wf with chi_bound := hχ' }
      benign_bound := fun S hS ↦
        (thMax_anti_of_frozen_mono S hfr hχ').trans (hinv.benign_bound S hS)
      danger_bound := danger_bound_of_chi_step hinv hdelta hχ' hfr
        (fun S _ _ _ ↦ (hcs_dec S).trans (by linarith))
        (fun S _ _ _ ↦ by rw [colorSum_update]; split_ifs <;> linarith)
      banner_mem := hinv.banner_mem
      eq_matching := hinv.eq_matching
      small_size := fun C hC S hS ↦
        (Nat.add_le_add_right (floatSize_le_of_frozen_mono S hfr) _).trans
          (hinv.small_size C hC S hS)
      other_threat_pos := fun C hC hs S hS ↦
        (thPos_anti_of_frozen_mono S hfr hχ').trans (hinv.other_threat_pos C hC hs S hS)
      other_threat_neg := fun C hC hs S hS ↦
        (thNeg_anti_of_frozen_mono S hfr hχ').trans (hinv.other_threat_neg C hC hs S hS)
      coh_opp_threat_pos := hopp_p
      coh_opp_threat_neg := hopp_n
      coh_frozen_banner_size := hfr_sz
      banner_cnt := hinv.banner_cnt
      elim_sum := hinv.elim_sum
      gen_chi_pos := gen_chi_pos_of_colorSum_le hinv hχ' hfr (fun S _ ↦ hcs_dec S)
      gen_chi_neg := fun S hSG ↦ by
        have hneg_eq := thNeg_update_neg_one hx_fl S
        have hpos_eq := thPos_update_neg_one hx_fl S
        have hsz_eq := floatSize_update hx_fl (Or.inr rfl) S
        have hcs_eq := colorSum_update st.chi x (-1) S
        refine ⟨fun hth hsz ↦ ?_, fun r hr hth hsz ↦ ?_⟩
        · dsimp only at hth hsz ⊢
          rw [hsz_eq] at hsz
          by_cases hxS : x ∈ S
          · simp only [hxS, ↓reduceIte] at hsz
            rw [hneg_eq] at hth
            have h1 := one_le_floatSize_of_mem hx_fl hxS
            exact absurd ⟨by omega, hth⟩ (hx_gen S hSG hxS)
          · simp only [hxS, ↓reduceIte] at hsz hcs_eq
            rw [hneg_eq] at hth; rw [hcs_eq]
            exact (hinv.gen_chi_neg S hSG).1 hth hsz
        · dsimp only at hth hsz ⊢
          rw [hsz_eq] at hsz
          by_cases hxS : x ∈ S
          · simp only [hxS, ↓reduceIte] at hsz hpos_eq hcs_eq
            rw [hneg_eq] at hth
            have hlt : 2 * (d : ℝ) - (delta : ℝ) < thNeg st.chi S := by
              have : (r : ℝ) < (delta : ℝ) := by exact_mod_cast hr
              linarith
            have hsz_old : floatSize st.chi S ≤ d := by
              by_contra hgt
              exact hx_gen S hSG hxS ⟨by omega, hlt⟩
            have hg := (hinv.gen_chi_neg S hSG).2 r hr hth hsz_old
            rw [hcs_eq, hpos_eq]
            linarith
          · simp only [hxS, ↓reduceIte] at hsz hpos_eq hcs_eq
            rw [hneg_eq] at hth; rw [hcs_eq, hpos_eq]
            exact (hinv.gen_chi_neg S hSG).2 r hr hth hsz
      coh_chi_free_neg := hf_n
      coh_chi_free_pos := hf_p
      coh_chi_matched_neg := hm_n
      coh_chi_matched_pos := hm_p
      d_bound := hinv.d_bound }

/-- Step 4 preserves all 14 invariants. -/
lemma step4_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) {pre post : List (Cohort X)} {C : Cohort X}
    (hL : st.cohorts = pre ++ C :: post) {S : Finset X} (hS : S ∈ C.sets)
    (hunm : ¬ C.isMatched S) (hben : thMax st.chi S ≤ 2 * (d : ℝ) - (delta : ℝ)) :
    ({ st with
      benign := insert S st.benign
      cohorts := pre ++ { C with sets := C.sets.erase S } :: post } :
      AlgoState X).Invariants F d delta W := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  let C' : Cohort X := { C with sets := C.sets.erase S }
  have hsub : C'.sets ⊆ C.sets := Finset.erase_subset S C.sets
  have hmem_cases : ∀ D ∈ pre ++ C' :: post, D ∈ st.cohorts ∨ D = C' := by
    intro D hD
    rcases mem_append_cons_cases hD with h | rfl
    · refine Or.inl ?_
      rw [hL]
      rcases List.mem_append.mp h with hp | hq
      · exact List.mem_append.mpr (Or.inl hp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
    · exact Or.inr rfl
  refine
    { wf := wellFormed_step4 hinv.wf hL hS hunm
      benign_bound := fun T hT ↦ by
        rcases Finset.mem_insert.mp hT with rfl | hTB
        · exact hben
        · exact hinv.benign_bound T hTB
      danger_bound := hinv.danger_bound
      banner_mem := fun D hD T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.banner_mem D h T hT
        · exact hinv.banner_mem C hC T (hsub hT)
      eq_matching := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.eq_matching D h
        · exact hinv.eq_matching C hC
      small_size := fun D hD T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.small_size D h T hT
        · exact hinv.small_size C hC T (hsub hT)
      other_threat_pos := fun D hD hs T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.other_threat_pos D h hs T hT
        · exact hinv.other_threat_pos C hC hs T (hsub hT)
      other_threat_neg := fun D hD hs T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.other_threat_neg D h hs T hT
        · exact hinv.other_threat_neg C hC hs T (hsub hT)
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
      banner_cnt := step4_banner_cnt hinv hL hS
      elim_sum := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.elim_sum D h
        · exact (Finset.sum_le_sum_of_subset hsub).trans (hinv.elim_sum C hC)
      gen_chi_pos := hinv.gen_chi_pos
      gen_chi_neg := hinv.gen_chi_neg
      coh_chi_free_neg := fun D hD hs T hT hm ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_free_neg D h hs T hT hm
        · exact hinv.coh_chi_free_neg C hC hs T (hsub hT) hm
      coh_chi_free_pos := fun D hD hs T hT hm ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_free_pos D h hs T hT hm
        · exact hinv.coh_chi_free_pos C hC hs T (hsub hT) hm
      coh_chi_matched_neg := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_matched_neg D h
        · exact hinv.coh_chi_matched_neg C hC
      coh_chi_matched_pos := fun D hD ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.coh_chi_matched_pos D h
        · exact hinv.coh_chi_matched_pos C hC
      d_bound := fun D hD T hT ↦ by
        rcases hmem_cases D hD with h | rfl
        · exact hinv.d_bound D h T hT
        · exact hinv.d_bound C hC T (hsub hT) }

/-- Step 5 preserves all 14 invariants. -/
lemma step5_preserves_invariants [DecidableEq X]
    {F : Finset (Finset X)} {d delta W : ℕ} {st : AlgoState X}
    (hinv : st.Invariants F d delta W) (hdelta : 1 ≤ delta) (hd : delta ≤ d)
    {pre post : List (Cohort X)} {C : Cohort X} (hL : st.cohorts = pre ++ C :: post)
    (hfr : isFrozenAt st.chi C.banner) :
    ({ st with general := st.general ∪ C.sets, cohorts := pre ++ post } :
      AlgoState X).Invariants F d delta W := by
  have hC : C ∈ st.cohorts := by rw [hL]; simp
  have hmem : ∀ D ∈ pre ++ post, D ∈ st.cohorts := by
    intro D hD; rw [hL]
    rcases List.mem_append.mp hD with hp | hq
    · exact List.mem_append.mpr (Or.inl hp)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hq))
  refine
    { wf := wellFormed_step5 hinv.wf hL
      benign_bound := hinv.benign_bound
      danger_bound := hinv.danger_bound
      banner_mem := fun D hD ↦ hinv.banner_mem D (hmem D hD)
      eq_matching := fun D hD ↦ hinv.eq_matching D (hmem D hD)
      small_size := fun D hD ↦ hinv.small_size D (hmem D hD)
      other_threat_pos := fun D hD ↦ hinv.other_threat_pos D (hmem D hD)
      other_threat_neg := fun D hD ↦ hinv.other_threat_neg D (hmem D hD)
      coh_opp_threat_pos := fun D hD ↦ hinv.coh_opp_threat_pos D (hmem D hD)
      coh_opp_threat_neg := fun D hD ↦ hinv.coh_opp_threat_neg D (hmem D hD)
      coh_frozen_banner_size := fun D hD ↦ hinv.coh_frozen_banner_size D (hmem D hD)
      banner_cnt := banner_cnt_drop_cohort hinv hL
        ((cohort_card_le_sum_two_pow_defeats C).trans (hinv.elim_sum C hC))
      elim_sum := fun D hD ↦ hinv.elim_sum D (hmem D hD)
      gen_chi_pos := fun S hS ↦ by
        rcases Finset.mem_union.mp hS with hG | hSC
        · exact hinv.gen_chi_pos S hG
        · exact step5_gen_chi_pos hinv hdelta hd hC hfr hSC
      gen_chi_neg := fun S hS ↦ by
        rcases Finset.mem_union.mp hS with hG | hSC
        · exact hinv.gen_chi_neg S hG
        · exact step5_gen_chi_neg hinv hdelta hd hC hfr hSC
      coh_chi_free_neg := fun D hD ↦ hinv.coh_chi_free_neg D (hmem D hD)
      coh_chi_free_pos := fun D hD ↦ hinv.coh_chi_free_pos D (hmem D hD)
      coh_chi_matched_neg := fun D hD ↦ hinv.coh_chi_matched_neg D (hmem D hD)
      coh_chi_matched_pos := fun D hD ↦ hinv.coh_chi_matched_pos D (hmem D hD)
      d_bound := fun D hD ↦ hinv.d_bound D (hmem D hD) }

end EarlyStepsPreservation

end Papers.arxiv_1306_6081
