module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Wan, "Simultaneous approximation for
   scheduling problems", arXiv:1304.4073, https://arxiv.org/abs/1304.4073. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1304_4073.Defs
public import Papers.arxiv_1304_4073.Related

import Papers.arxiv_1304_4073.Schedules
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unrelated Machines (`Rm`) and Combined `Qm` / `Rm` Bounds

Formalizes all Section 4 results from Long Wan, *"Simultaneous approximation for scheduling
problems"* (`arXiv:1304.4073`, `main.tex:811-860`):

* Lemma 18 (`le:18`, `main.tex:819-822`): `lemma_18_warRm_le_sqrt` — `WAR(P) ≤ √m` for
  `P ∈ {Rm(NP), Rm(PP), Rm(FP)}`.
* Theorem (`main.tex:856-860`): `theorem_related_unrelated_war_bounds` —
  `(√m + 1) / 2 ≤ WAR(P) ≤ √m` for all six problems
  `P ∈ {Qm(NP), Qm(PP), Qm(FP), Rm(NP), Rm(PP), Rm(FP)}`.
-/

public section

namespace Papers.arxiv_1304_4073

open Finset
open scoped ENNReal

/-! ### Lemma 18 (`le:18`, `main.tex:819-851`) -/

/-- Minimum processing time `p_{[j]} = min_{1 ≤ i ≤ m} p_{ij}` of job `j` on `m > 0`
unrelated machines (`main.tex:826-827`). -/
noncomputable def minJobTime {m : ℕ} (hm : 0 < m) (I : UnrelatedInstance m) (j : Fin I.n) : ℝ :=
  (univ.image fun i : Fin m ↦ I.p i j).min' (by
    rw [Finset.image_nonempty]; exact ⟨⟨0, hm⟩, mem_univ _⟩)

/-- `minJobTime hm I j` is at most the processing time of job `j` on any machine `i`. -/
theorem minJobTime_le {m : ℕ} (hm : 0 < m) (I : UnrelatedInstance m)
    (i : Fin m) (j : Fin I.n) : minJobTime hm I j ≤ I.p i j :=
  Finset.min'_le _ _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)

/-- `minJobTime hm I j` is nonnegative. -/
theorem minJobTime_nonneg {m : ℕ} (hm : 0 < m) (I : UnrelatedInstance m) (j : Fin I.n) :
    0 ≤ minJobTime hm I j := by
  unfold minJobTime
  have hmem := Finset.min'_mem (univ.image fun i : Fin m ↦ I.p i j) (by
    rw [Finset.image_nonempty]; exact ⟨⟨0, hm⟩, mem_univ _⟩)
  rcases mem_image.mp hmem with ⟨i, _, hi⟩
  rw [← hi]
  exact I.p_nonneg i j

/-- There exists a machine attaining `minJobTime hm I j`. -/
theorem exists_minJobTime_machine {m : ℕ} (hm : 0 < m) (I : UnrelatedInstance m)
    (j : Fin I.n) : ∃ i : Fin m, I.p i j = minJobTime hm I j := by
  have hmem := Finset.min'_mem (univ.image fun i : Fin m ↦ I.p i j) (by
    rw [Finset.image_nonempty]; exact ⟨⟨0, hm⟩, mem_univ _⟩)
  rcases mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

private theorem warRm_le_sqrt_of_mode {m : ℕ} (hm : 0 < m)
    (mode : UnrelatedInstance m → Set (Fin m → ℝ))
    (hnp : ∀ I : UnrelatedInstance m, loadSetNP I ⊆ mode I)
    (hnonneg : ∀ I : UnrelatedInstance m, ∀ Y ∈ mode I, ∀ i, 0 ≤ Y i)
    (hsum_ge : ∀ I : UnrelatedInstance m, ∀ Y ∈ mode I,
      ∑ j : Fin I.n, minJobTime hm I j ≤ ∑ i : Fin m, Y i) :
    (⨆ I : UnrelatedInstance m, bestPrefixRatio (mode I)) ≤
      ENNReal.ofReal (Real.sqrt (m : ℝ)) := by
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_posR
  have hsq_m : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_posR)
  refine iSup_le fun I ↦ ?_
  let Pmin := ∑ j : Fin I.n, minJobTime hm I j
  have hPmin_nonneg : 0 ≤ Pmin := sum_nonneg fun j _ ↦ minJobTime_nonneg hm I j
  -- Greedy schedule `R` assigning each job `j` to a machine minimizing `I.p i j`
  let Rsched : NonPreemptiveSchedule m I.n := ⟨fun j ↦ (exists_minJobTime_machine hm I j).choose⟩
  have hR_mem : Rsched.load I.p ∈ mode I := hnp I (mem_loadSetNP_iff.mpr ⟨Rsched, rfl⟩)
  have hR_sum : ∑ i : Fin m, Rsched.load I.p i = Pmin := by
    rw [Rsched.sum_load I.p]
    refine sum_congr rfl fun j _ ↦ (exists_minJobTime_machine hm I j).choose_spec
  rcases hPmin_nonneg.eq_or_lt with hPz | hPpos
  · -- `Pmin = 0`: `Rsched.load I.p = 0`, so `bestPrefixRatio = 0 ≤ √m`
    have hR0 : Rsched.load I.p = 0 := by
      ext i
      simp only [Pi.zero_apply]
      have hle := single_le_sum (fun k _ ↦ Rsched.load_nonneg I.p_nonneg k) (mem_univ i)
      exact le_antisymm (by linarith) (Rsched.load_nonneg I.p_nonneg i)
    refine (bestPrefixRatio_le_of_mem hR_mem).trans ?_
    refine (prefixRatio_le_ofReal le_rfl fun Y _ ↦ ?_).trans
      (by rw [ENNReal.ofReal_zero]; exact bot_le)
    rw [hR0, zero_smul]
    exact prefixSumLe_refl 0
  · let Mset : Set ℝ := {v | ∃ Y ∈ mode I, v = sortDescVec Y ⟨0, hm⟩}
    have hM_ne : Mset.Nonempty :=
      ⟨sortDescVec (Rsched.load I.p) ⟨0, hm⟩, Rsched.load I.p, hR_mem, rfl⟩
    have hM_bdd : BddBelow Mset := ⟨0, fun v hv ↦ by
      rcases hv with ⟨Y, hY, rfl⟩
      exact sortDescVec_nonneg (hnonneg I Y hY) ⟨0, hm⟩⟩
    let Cstar := sInf Mset
    by_cases hcase : Cstar ≤ Pmin / Real.sqrt (m : ℝ)
    · -- Case 1 (`main.tex:829-836`): `C* ≤ Pmin / √m`
      by_contra hgt
      push Not at hgt
      have hne_top : bestPrefixRatio (mode I) ≠ ⊤ := by
        -- Show `bestPrefixRatio (mode I)` is finite via any `S` with makespan `< Pmin / √m + 1`
        have hlt1 : Cstar < Pmin / Real.sqrt (m : ℝ) + 1 := by linarith
        rcases exists_lt_of_csInf_lt hM_ne hlt1 with ⟨v, ⟨S, hS_mem, rfl⟩, hv_lt⟩
        have hα0 : 0 ≤ Real.sqrt (m : ℝ) + (m : ℝ) / Pmin := by positivity
        have hle_fin : bestPrefixRatio (mode I) ≤
            ENNReal.ofReal (Real.sqrt (m : ℝ) + (m : ℝ) / Pmin) := by
          refine (bestPrefixRatio_le_of_mem hS_mem).trans ?_
          refine prefixRatio_le_ofReal hα0 fun T hT ↦ ?_
          rw [prefixSumLe_smul_right_iff hα0]
          intro k
          rw [← TauCeti.prefixSum_min k (sortDescVec S),
            ← TauCeti.prefixSum_min k (sortDescVec T)]
          set k' := min k m
          have hk'm : k' ≤ m := min_le_right k m
          have hS_pref : TauCeti.prefixSum k' (sortDescVec S) ≤
              (k' : ℝ) * sortDescVec S ⟨0, hm⟩ := by
            rw [TauCeti.prefixSum_def]
            calc ∑ i : Fin m with i.val < k', sortDescVec S i
                ≤ ∑ i : Fin m with i.val < k', sortDescVec S ⟨0, hm⟩ :=
                  sum_le_sum fun i _ ↦ antitone_sortDescVec S (Fin.le_def.mpr (Nat.zero_le _))
              _ = ((univ.filter fun i : Fin m ↦ i.val < k').card : ℝ) *
                    sortDescVec S ⟨0, hm⟩ := by
                  rw [sum_const, nsmul_eq_mul]
              _ = (k' : ℝ) * sortDescVec S ⟨0, hm⟩ := by
                  congr 1
                  have hEq : (univ.filter fun i : Fin m ↦ i.val < k') =
                      (Finset.range k').attach.image
                        (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) hk'm⟩) := by
                    ext i
                    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
                    constructor
                    · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
                    · rintro ⟨⟨w, hw⟩, rfl⟩; exact Finset.mem_range.mp hw
                  rw [hEq, card_image_of_injective]
                  · simp
                  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          have hT_avg := antitone_tail_avg_le (antitone_sortDescVec T) (Nat.zero_le k') hk'm
          simp only [Nat.sub_zero, TauCeti.prefixSum_zero, sub_zero, sum_sortDescVec] at hT_avg
          have hT_sum : Pmin ≤ ∑ i : Fin m, T i := hsum_ge I T hT
          have hT_pref : (k' : ℝ) / (m : ℝ) * Pmin ≤ TauCeti.prefixSum k' (sortDescVec T) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hm_posR]
            have h1 : (k' : ℝ) * Pmin ≤ (k' : ℝ) * ∑ i : Fin m, T i :=
              mul_le_mul_of_nonneg_left hT_sum (Nat.cast_nonneg _)
            linarith
          have hmul_eq : (Real.sqrt (m : ℝ) + (m : ℝ) / Pmin) * ((k' : ℝ) / (m : ℝ) * Pmin) =
              (k' : ℝ) * (Pmin / Real.sqrt (m : ℝ) + 1) := by
            have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
            have hPne : Pmin ≠ 0 := ne_of_gt hPpos
            have hsne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
            field_simp
            calc Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Pmin + (m : ℝ)) * (k' : ℝ)
                = Real.sqrt (m : ℝ) ^ 2 * Pmin * (k' : ℝ) +
                    Real.sqrt (m : ℝ) * (m : ℝ) * (k' : ℝ) := by ring
              _ = (m : ℝ) * (k' : ℝ) * (Pmin + Real.sqrt (m : ℝ)) := by rw [hsq_m]; ring
          calc TauCeti.prefixSum k' (sortDescVec S)
              ≤ (k' : ℝ) * sortDescVec S ⟨0, hm⟩ := hS_pref
            _ ≤ (k' : ℝ) * (Pmin / Real.sqrt (m : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (le_of_lt hv_lt) (Nat.cast_nonneg _)
            _ = (Real.sqrt (m : ℝ) + (m : ℝ) / Pmin) * ((k' : ℝ) / (m : ℝ) * Pmin) := hmul_eq.symm
            _ ≤ (Real.sqrt (m : ℝ) + (m : ℝ) / Pmin) * TauCeti.prefixSum k' (sortDescVec T) :=
                mul_le_mul_of_nonneg_left hT_pref hα0
        exact ne_top_of_lt (lt_of_le_of_lt hle_fin ENNReal.ofReal_lt_top)
      have hgap : Real.sqrt (m : ℝ) < (bestPrefixRatio (mode I)).toReal := by
        have := ENNReal.toReal_strict_mono hne_top hgt
        rwa [ENNReal.toReal_ofReal (le_of_lt hsqrt_pos)] at this
      let ε := ((bestPrefixRatio (mode I)).toReal - Real.sqrt (m : ℝ)) * Pmin / (2 * (m : ℝ))
      have hε_pos : 0 < ε := by
        have : 0 < (bestPrefixRatio (mode I)).toReal - Real.sqrt (m : ℝ) := by linarith
        positivity
      rcases exists_lt_of_csInf_lt hM_ne (show Cstar < Pmin / Real.sqrt (m : ℝ) + ε by linarith)
        with ⟨v, ⟨S, hS_mem, rfl⟩, hv_lt⟩
      let α := Real.sqrt (m : ℝ) + (m : ℝ) * ε / Pmin
      have hα0 : 0 ≤ α := by positivity
      have hle_α : bestPrefixRatio (mode I) ≤ ENNReal.ofReal α := by
        refine (bestPrefixRatio_le_of_mem hS_mem).trans ?_
        refine prefixRatio_le_ofReal hα0 fun T hT ↦ ?_
        rw [prefixSumLe_smul_right_iff hα0]
        intro k
        rw [← TauCeti.prefixSum_min k (sortDescVec S),
          ← TauCeti.prefixSum_min k (sortDescVec T)]
        set k' := min k m
        have hk'm : k' ≤ m := min_le_right k m
        have hS_pref : TauCeti.prefixSum k' (sortDescVec S) ≤
            (k' : ℝ) * sortDescVec S ⟨0, hm⟩ := by
          rw [TauCeti.prefixSum_def]
          calc ∑ i : Fin m with i.val < k', sortDescVec S i
              ≤ ∑ i : Fin m with i.val < k', sortDescVec S ⟨0, hm⟩ :=
                sum_le_sum fun i _ ↦ antitone_sortDescVec S (Fin.le_def.mpr (Nat.zero_le _))
            _ = ((univ.filter fun i : Fin m ↦ i.val < k').card : ℝ) *
                  sortDescVec S ⟨0, hm⟩ := by
                rw [sum_const, nsmul_eq_mul]
            _ = (k' : ℝ) * sortDescVec S ⟨0, hm⟩ := by
                congr 1
                have hEq : (univ.filter fun i : Fin m ↦ i.val < k') =
                    (Finset.range k').attach.image
                      (fun y ↦ ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) hk'm⟩) := by
                  ext i
                  simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Fin.ext_iff]
                  constructor
                  · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
                  · rintro ⟨⟨w, hw⟩, rfl⟩; exact Finset.mem_range.mp hw
                rw [hEq, card_image_of_injective]
                · simp
                · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hT_avg := antitone_tail_avg_le (antitone_sortDescVec T) (Nat.zero_le k') hk'm
        simp only [Nat.sub_zero, TauCeti.prefixSum_zero, sub_zero, sum_sortDescVec] at hT_avg
        have hT_sum : Pmin ≤ ∑ i : Fin m, T i := hsum_ge I T hT
        have hT_pref : (k' : ℝ) / (m : ℝ) * Pmin ≤ TauCeti.prefixSum k' (sortDescVec T) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hm_posR]
          have h1 : (k' : ℝ) * Pmin ≤ (k' : ℝ) * ∑ i : Fin m, T i :=
            mul_le_mul_of_nonneg_left hT_sum (Nat.cast_nonneg _)
          linarith
        have hmul_eq : α * ((k' : ℝ) / (m : ℝ) * Pmin) =
            (k' : ℝ) * (Pmin / Real.sqrt (m : ℝ) + ε) := by
          have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
          have hPne : Pmin ≠ 0 := ne_of_gt hPpos
          have hsne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
          dsimp only [α]
          field_simp
          calc Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * Pmin + (m : ℝ) * ε) * (k' : ℝ)
              = Real.sqrt (m : ℝ) ^ 2 * Pmin * (k' : ℝ) +
                  Real.sqrt (m : ℝ) * (m : ℝ) * ε * (k' : ℝ) := by ring
            _ = (m : ℝ) * (k' : ℝ) * (Pmin + Real.sqrt (m : ℝ) * ε) := by rw [hsq_m]; ring
        calc TauCeti.prefixSum k' (sortDescVec S)
            ≤ (k' : ℝ) * sortDescVec S ⟨0, hm⟩ := hS_pref
          _ ≤ (k' : ℝ) * (Pmin / Real.sqrt (m : ℝ) + ε) :=
              mul_le_mul_of_nonneg_left (le_of_lt hv_lt) (Nat.cast_nonneg _)
          _ = α * ((k' : ℝ) / (m : ℝ) * Pmin) := hmul_eq.symm
          _ ≤ α * TauCeti.prefixSum k' (sortDescVec T) := mul_le_mul_of_nonneg_left hT_pref hα0
      have hα_lt : α < (bestPrefixRatio (mode I)).toReal := by
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
        have hPne : Pmin ≠ 0 := ne_of_gt hPpos
        have hsimp : α = (Real.sqrt (m : ℝ) + (bestPrefixRatio (mode I)).toReal) / 2 := by
          dsimp only [α, ε]; field_simp; ring
        linarith
      have hα_lt_enn : ENNReal.ofReal α < bestPrefixRatio (mode I) := by
        rw [← ENNReal.ofReal_toReal hne_top]
        have hbr_pos : 0 < (bestPrefixRatio (mode I)).toReal := by linarith
        exact (ENNReal.ofReal_lt_ofReal_iff hbr_pos).mpr hα_lt
      exact not_lt_of_ge hle_α hα_lt_enn
    · -- Case 2 (`main.tex:838-850`): `Pmin / √m < C*`
      push Not at hcase
      refine (bestPrefixRatio_le_of_mem hR_mem).trans ?_
      refine prefixRatio_le_ofReal (le_of_lt hsqrt_pos) fun O hO ↦ ?_
      rw [prefixSumLe_smul_right_iff (le_of_lt hsqrt_pos)]
      intro k
      by_cases hk0 : k = 0
      · rw [hk0, TauCeti.prefixSum_zero, TauCeti.prefixSum_zero, mul_zero]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hR_pref : TauCeti.prefixSum k (sortDescVec (Rsched.load I.p)) ≤ Pmin := by
        rw [← TauCeti.prefixSum_min k, ← hR_sum, ← sum_sortDescVec]
        rw [← TauCeti.prefixSum_of_le (le_refl m)]
        exact TauCeti.monotone_prefixSum
          (sortDescVec_nonneg (Rsched.load_nonneg I.p_nonneg)) (min_le_right k m)
      have hO0_ge : Cstar ≤ sortDescVec O ⟨0, hm⟩ := csInf_le hM_bdd ⟨O, hO, rfl⟩
      have hP_lt : Pmin < Real.sqrt (m : ℝ) * sortDescVec O ⟨0, hm⟩ := by
        have h1 : Pmin < Real.sqrt (m : ℝ) * Cstar := by
          have := (div_lt_iff₀ hsqrt_pos).mp hcase
          linarith
        have h2 : Real.sqrt (m : ℝ) * Cstar ≤ Real.sqrt (m : ℝ) * sortDescVec O ⟨0, hm⟩ :=
          mul_le_mul_of_nonneg_left hO0_ge (le_of_lt hsqrt_pos)
        linarith
      have hO1_le : sortDescVec O ⟨0, hm⟩ ≤ TauCeti.prefixSum k (sortDescVec O) := by
        have h1 : sortDescVec O ⟨0, hm⟩ = TauCeti.prefixSum 1 (sortDescVec O) := by
          rw [TauCeti.prefixSum_succ hm, TauCeti.prefixSum_zero, zero_add]
        rw [h1]
        exact TauCeti.monotone_prefixSum (sortDescVec_nonneg (hnonneg I O hO)) hk1
      calc TauCeti.prefixSum k (sortDescVec (Rsched.load I.p))
          ≤ Pmin := hR_pref
        _ ≤ Real.sqrt (m : ℝ) * sortDescVec O ⟨0, hm⟩ := le_of_lt hP_lt
        _ ≤ Real.sqrt (m : ℝ) * TauCeti.prefixSum k (sortDescVec O) :=
            mul_le_mul_of_nonneg_left hO1_le (le_of_lt hsqrt_pos)

/-- **Lemma 18** (`le:18`, `main.tex:819-822`): For `m ≥ 1`, `WAR(P) ≤ √m` for every
`P ∈ {Rm(NP), Rm(PP), Rm(FP)}`. -/
theorem lemma_18_warRm_le_sqrt {m : ℕ} (hm : 0 < m) :
    warRmNP m ≤ ENNReal.ofReal (Real.sqrt (m : ℝ)) ∧
      warRmPP m ≤ ENNReal.ofReal (Real.sqrt (m : ℝ)) ∧
      warRmFP m ≤ ENNReal.ofReal (Real.sqrt (m : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [warRmNP_eq_iSup]
    refine warRm_le_sqrt_of_mode hm loadSetNP (fun _ ↦ subset_rfl)
      (fun I Y hY i ↦ loadSetNP_nonneg I hY i) ?_
    intro I Y hY
    rcases mem_loadSetNP_iff.mp hY with ⟨S, rfl⟩
    rw [S.sum_load I.p]
    exact sum_le_sum fun j _ ↦ minJobTime_le hm I (S.assign j) j
  · rw [warRmPP_eq_iSup]
    refine warRm_le_sqrt_of_mode hm loadSetPP loadSetNP_subset_loadSetPP
      (fun I Y hY i ↦ loadSetPP_nonneg I hY i) ?_
    intro I Y hY
    rcases mem_loadSetPP_iff.mp hY with ⟨S, rfl⟩
    calc ∑ j : Fin I.n, minJobTime hm I j
        = ∑ j : Fin I.n, (∑ i : Fin m, S.frac i j) * minJobTime hm I j := by
          refine sum_congr rfl fun j _ ↦ by rw [S.frac_sum j, one_mul]
      _ = ∑ j : Fin I.n, ∑ i : Fin m, S.frac i j * minJobTime hm I j :=
          sum_congr rfl fun j _ ↦ sum_mul ..
      _ ≤ ∑ j : Fin I.n, ∑ i : Fin m, S.frac i j * I.p i j :=
          sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (minJobTime_le hm I i j) (S.frac_nonneg i j)
      _ = ∑ i : Fin m, ∑ j : Fin I.n, S.frac i j * I.p i j := sum_comm
      _ = ∑ i : Fin m, S.toFractional.load I.p i :=
          sum_congr rfl fun i _ ↦ by
            rw [FractionalSchedule.load_eq_sum]
            simp only [PreemptiveSchedule.toFractional_frac]
      _ ≤ ∑ i : Fin m, S.load i := sum_le_sum fun i _ ↦ S.load_toFractional_le i
  · rw [warRmFP_eq_iSup]
    refine warRm_le_sqrt_of_mode hm loadSetFP loadSetNP_subset_loadSetFP
      (fun I Y hY i ↦ loadSetFP_nonneg I hY i) ?_
    intro I Y hY
    rcases mem_loadSetFP_iff.mp hY with ⟨S, rfl⟩
    calc ∑ j : Fin I.n, minJobTime hm I j
        = ∑ j : Fin I.n, (∑ i : Fin m, S.frac i j) * minJobTime hm I j := by
          refine sum_congr rfl fun j _ ↦ by rw [S.frac_sum j, one_mul]
      _ = ∑ j : Fin I.n, ∑ i : Fin m, S.frac i j * minJobTime hm I j :=
          sum_congr rfl fun j _ ↦ sum_mul ..
      _ ≤ ∑ j : Fin I.n, ∑ i : Fin m, S.frac i j * I.p i j :=
          sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (minJobTime_le hm I i j) (S.frac_nonneg i j)
      _ = ∑ i : Fin m, ∑ j : Fin I.n, S.frac i j * I.p i j := sum_comm
      _ = ∑ i : Fin m, S.load I.p i :=
          sum_congr rfl fun i _ ↦ (S.load_eq_sum I.p i).symm

/-! ### Main Theorem (`main.tex:856-860`): Combined `Qm` and `Rm` bounds -/

/-- **Theorem** (`main.tex:856-860`): For `m ≥ 1` and each problem
`P ∈ {Qm(NP), Qm(PP), Qm(FP), Rm(NP), Rm(PP), Rm(FP)}`,
`(√m + 1) / 2 ≤ WAR(P) ≤ √m`. -/
theorem theorem_related_unrelated_war_bounds {m : ℕ} (hm : 0 < m) :
    let lo := ENNReal.ofReal ((Real.sqrt (m : ℝ) + 1) / 2)
    let hi := ENNReal.ofReal (Real.sqrt (m : ℝ))
    (lo ≤ warQmNP m ∧ warQmNP m ≤ hi) ∧
    (lo ≤ warQmPP m ∧ warQmPP m ≤ hi) ∧
    (lo ≤ warQmFP m ∧ warQmFP m ≤ hi) ∧
    (lo ≤ warRmNP m ∧ warRmNP m ≤ hi) ∧
    (lo ≤ warRmPP m ∧ warRmPP m ≤ hi) ∧
    (lo ≤ warRmFP m ∧ warRmFP m ≤ hi) := by
  have h14 := theorem_14_warQmFP_eq hm
  have h16 := theorem_16_warQm_ge hm
  have h18 := lemma_18_warRm_le_sqrt hm
  refine ⟨⟨h16.1, (warQmNP_le_warRmNP m).trans h18.1⟩,
    ⟨h16.2, (warQmPP_le_warRmPP m).trans h18.2.1⟩,
    ⟨le_of_eq h14.symm, (warQmFP_le_warRmFP m).trans h18.2.2⟩,
    ⟨h16.1.trans (warQmNP_le_warRmNP m), h18.1⟩,
    ⟨h16.2.trans (warQmPP_le_warRmPP m), h18.2.1⟩,
    ⟨(le_of_eq h14.symm).trans (warQmFP_le_warRmFP m), h18.2.2⟩⟩

end Papers.arxiv_1304_4073

end
