/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmadjan Muhammadhaji, Zhidong Teng,
   Mehbuba Rehim, "Global attractivity of almost periodic solutions for competitive
   Lotka-Volterra diffusion system", arXiv:1303.4807v1, https://arxiv.org/abs/1303.4807v1. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import Papers.arxiv_1303_4807.System
public import Papers.arxiv_1303_4807.Permanence
public import Papers.arxiv_1303_4807.PermanenceBox
public import Papers.arxiv_1303_4807.BarrierHelpers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Standard-Axiom Disproofs of Printed Lemma 2.2, Theorem 3.1, and Theorem 4.1

Provides explicit constant positive parameter counterexamples proved solely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) refuting the literal printed statements of:
- Lemma 2.2 (`arXiv:1303.4807v1`, lines 152–159): `counterexample_printed_lemma22`;
- Theorems 3.1 and 4.1 (`arXiv:1303.4807v1`, lines 219–228 and 430–432):
  `counterexample_printed_theorem31_theorem41`.

## Main declarations

* `lemma22CounterexampleParams`, `lemma22CounterexampleParams_H1`,
  `lemma22CounterexampleParams_printed_ineqs`, `counterexample_printed_lemma22`.
* `thm31CounterexampleParams`, `thm31CounterexampleBox`, `thm31CounterexampleZA`,
  `thm31CounterexampleZB`, `counterexample_printed_theorem31_theorem41`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1303_4807

section Counterexamples

private lemma nonneg_infNonneg_const (c : ℝ) : infNonneg (fun _ : ℝ ↦ c) = c := by
  have himg : (fun _ : ℝ ↦ c) '' Set.Ici 0 = {c} := Set.Nonempty.image_const ⟨0, le_rfl⟩ _
  rw [infNonneg_def, himg, csInf_singleton]

private lemma nonneg_supNonneg_const (c : ℝ) : supNonneg (fun _ : ℝ ↦ c) = c := by
  have himg : (fun _ : ℝ ↦ c) '' Set.Ici 0 = {c} := Set.Nonempty.image_const ⟨0, le_rfl⟩ _
  rw [supNonneg_def, himg, csSup_singleton]

private lemma const_params_H1 (r₁ r₂ s₁ s₂ a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ D₁ D₂ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (ha₁₁ : 0 ≤ a₁₁) (ha₁₂ : 0 ≤ a₁₂) (ha₂₁ : 0 ≤ a₂₁) (ha₂₂ : 0 ≤ a₂₂)
    (hb₁₁ : 0 ≤ b₁₁) (hb₁₂ : 0 ≤ b₁₂) (hb₂₁ : 0 ≤ b₂₁) (hb₂₂ : 0 ≤ b₂₂)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    CompetitivePatchParams.H1
      ⟨fun _ ↦ r₁, fun _ ↦ r₂, fun _ ↦ s₁, fun _ ↦ s₂,
       fun _ ↦ a₁₁, fun _ ↦ a₁₂, fun _ ↦ a₂₁, fun _ ↦ a₂₂,
       fun _ ↦ b₁₁, fun _ ↦ b₁₂, fun _ ↦ b₂₁, fun _ ↦ b₂₂,
       fun _ ↦ D₁, fun _ ↦ D₂⟩ :=
  ⟨fun _ ↦ hr₁, isAlmostPeriodic_const r₁, fun _ ↦ hr₂, isAlmostPeriodic_const r₂,
   fun _ ↦ hs₁, isAlmostPeriodic_const s₁, fun _ ↦ hs₂, isAlmostPeriodic_const s₂,
   fun _ ↦ ha₁₁, isAlmostPeriodic_const a₁₁, fun _ ↦ ha₁₂, isAlmostPeriodic_const a₁₂,
   fun _ ↦ ha₂₁, isAlmostPeriodic_const a₂₁, fun _ ↦ ha₂₂, isAlmostPeriodic_const a₂₂,
   fun _ ↦ hb₁₁, isAlmostPeriodic_const b₁₁, fun _ ↦ hb₁₂, isAlmostPeriodic_const b₁₂,
   fun _ ↦ hb₂₁, isAlmostPeriodic_const b₂₁, fun _ ↦ hb₂₂, isAlmostPeriodic_const b₂₂,
   fun _ ↦ hD₁, isAlmostPeriodic_const D₁, fun _ ↦ hD₂, isAlmostPeriodic_const D₂⟩

/-- Concrete constant strictly positive parameter family (`r = s = 3`, `aᵢᵢ = bᵢᵢ = 1`,
`aᵢⱼ = bᵢⱼ = 2`, `D = 1`) refuting the printed statement of Lemma 2.2. -/
@[expose] noncomputable def lemma22CounterexampleParams : CompetitivePatchParams where
  r₁ := fun _ ↦ 3
  r₂ := fun _ ↦ 3
  s₁ := fun _ ↦ 3
  s₂ := fun _ ↦ 3
  a₁₁ := fun _ ↦ 1
  a₁₂ := fun _ ↦ 2
  a₂₁ := fun _ ↦ 2
  a₂₂ := fun _ ↦ 1
  b₁₁ := fun _ ↦ 1
  b₁₂ := fun _ ↦ 2
  b₂₁ := fun _ ↦ 2
  b₂₂ := fun _ ↦ 1
  D₁ := fun _ ↦ 1
  D₂ := fun _ ↦ 1

/-- `lemma22CounterexampleParams` satisfies `(H_1)`. -/
theorem lemma22CounterexampleParams_H1 : lemma22CounterexampleParams.H1 :=
  const_params_H1 3 3 3 3 1 2 2 1 1 2 2 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- `lemma22CounterexampleParams` satisfies the four inequalities printed in Lemma 2.2. -/
theorem lemma22CounterexampleParams_printed_ineqs :
    supNonneg lemma22CounterexampleParams.D₁ < infNonneg lemma22CounterexampleParams.r₁ ∧
    supNonneg lemma22CounterexampleParams.D₂ < infNonneg lemma22CounterexampleParams.r₂ ∧
    supNonneg lemma22CounterexampleParams.D₁ < infNonneg lemma22CounterexampleParams.s₁ ∧
    supNonneg lemma22CounterexampleParams.D₂ < infNonneg lemma22CounterexampleParams.s₂ := by
  dsimp [lemma22CounterexampleParams]
  simp only [nonneg_infNonneg_const, nonneg_supNonneg_const]
  norm_num

/-- **Disproof of printed Lemma 2.2 (`arXiv:1303.4807v1`, lines 152–159)**: even when `(H_1)` and
all four printed inequalities `D₁^M < r₁^L, D₂^M < r₂^L, D₁^M < s₁^L, D₂^M < s₂^L` hold, the
forward trajectory from `(2, 1/2, 2, 1/2) ∈ posOrthant` satisfies `y₁(t) → 0`, so no compact
subset `K ⊆ posOrthant` can attract all positive-initial-value solutions. -/
theorem counterexample_printed_lemma22 :
    lemma22CounterexampleParams.H1 ∧
    (supNonneg lemma22CounterexampleParams.D₁ < infNonneg lemma22CounterexampleParams.r₁ ∧
      supNonneg lemma22CounterexampleParams.D₂ < infNonneg lemma22CounterexampleParams.r₂ ∧
      supNonneg lemma22CounterexampleParams.D₁ < infNonneg lemma22CounterexampleParams.s₁ ∧
      supNonneg lemma22CounterexampleParams.D₂ < infNonneg lemma22CounterexampleParams.s₂) ∧
    ¬ ∃ K : Set State,
      K ⊆ posOrthant ∧ IsCompact K ∧ lemma22CounterexampleParams.IsAttractingSet K := by
  refine ⟨lemma22CounterexampleParams_H1, lemma22CounterexampleParams_printed_ineqs, ?_⟩
  rintro ⟨K, hK_pos, hK_comp, hK_attr⟩
  let z₀ : State := ![2, 1 / 2, 2, 1 / 2]
  have hz₀ : z₀ ∈ posOrthant := by
    intro i; fin_cases i <;> dsimp [z₀] <;> norm_num
  obtain ⟨z, ⟨hz_init, hz_sol, hz_pos⟩, _⟩ :=
    lemma22CounterexampleParams.existsUnique_globalForwardSolution_posOrthant
      lemma22CounterexampleParams_H1 0 hz₀
  let zSwap : ℝ → State := fun t ↦ ![z t 2, z t 3, z t 0, z t 1]
  have hzSwap_init : zSwap 0 = z₀ := by
    ext i
    have hi0 : z 0 0 = 2 := by rw [hz_init]; rfl
    have hi1 : z 0 1 = 1 / 2 := by rw [hz_init]; rfl
    have hi2 : z 0 2 = 2 := by rw [hz_init]; rfl
    have hi3 : z 0 3 = 1 / 2 := by rw [hz_init]; rfl
    fin_cases i <;> simp [zSwap, z₀, hi0, hi1, hi2, hi3]
  have hzSwap_sol : IsSolutionOn lemma22CounterexampleParams (Set.Ici 0) zSwap := by
    intro t ht
    have hz_d := hz_sol t ht
    have h0 : HasDerivWithinAt (fun x ↦ z x 0)
        (patchField lemma22CounterexampleParams t (z t) 0) (Set.Ici 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
        |>.comp_hasDerivWithinAt t hz_d
    have h1 : HasDerivWithinAt (fun x ↦ z x 1)
        (patchField lemma22CounterexampleParams t (z t) 1) (Set.Ici 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
        |>.comp_hasDerivWithinAt t hz_d
    have h2 : HasDerivWithinAt (fun x ↦ z x 2)
        (patchField lemma22CounterexampleParams t (z t) 2) (Set.Ici 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).hasFDerivAt
        |>.comp_hasDerivWithinAt t hz_d
    have h3 : HasDerivWithinAt (fun x ↦ z x 3)
        (patchField lemma22CounterexampleParams t (z t) 3) (Set.Ici 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt
        |>.comp_hasDerivWithinAt t hz_d
    rw [hasDerivWithinAt_pi]
    intro i; fin_cases i
    · simpa [zSwap, patchField_zero, patchField_two, lemma22CounterexampleParams] using h2
    · simpa [zSwap, patchField_one, patchField_three, lemma22CounterexampleParams] using h3
    · simpa [zSwap, patchField_two, patchField_zero, lemma22CounterexampleParams] using h0
    · simpa [zSwap, patchField_three, patchField_one, lemma22CounterexampleParams] using h1
  have hsym : ∀ t ≥ 0, z t 2 = z t 0 ∧ z t 3 = z t 1 := fun t ht ↦ by
    have heq := lemma22CounterexampleParams.eqOn_Ici_of_isSolutionOn lemma22CounterexampleParams_H1
      (hzSwap_init.trans hz_init.symm) hzSwap_sol hz_sol ht
    exact ⟨by simpa [zSwap] using congrFun heq 0, by simpa [zSwap] using congrFun heq 1⟩
  let S : ℝ → ℝ := fun t ↦ z t 0 + z t 1
  have hS_cont : ∀ t ≥ 0, ContinuousOn S (Set.Icc 0 t) := fun t _ ↦
    (sol_coord_cont_Icc hz_sol le_rfl 0).add (sol_coord_cont_Icc hz_sol le_rfl 1)
  have hS_deriv : ∀ {t : ℝ}, 0 < t →
      HasDerivAt S (patchField lemma22CounterexampleParams t (z t) 0 +
        patchField lemma22CounterexampleParams t (z t) 1) t :=
    fun {t} ht ↦ (sol_coord_hasDerivAt hz_sol ht 0).add (sol_coord_hasDerivAt hz_sol ht 1)
  have hS_le_3 : ∀ t ≥ 0, S t ≤ 3 := by
    intro t ht
    by_contra hgt; push Not at hgt
    have ht_pos : 0 < t := lt_of_le_of_ne ht
      (by rintro rfl; dsimp [S] at hgt; rw [hz_init] at hgt; norm_num [z₀] at hgt)
    let E : Set ℝ := {s ∈ Set.Icc 0 t | S s ≤ 3}
    have hE_closed : IsClosed E :=
      ContinuousOn.preimage_isClosed_of_isClosed (hS_cont t ht) isClosed_Icc isClosed_Iic
    have hS0 : S 0 ≤ 3 := by dsimp [S]; rw [hz_init]; norm_num [z₀]
    let tStar : ℝ := sSup E
    have htStar_mem : tStar ∈ E :=
      hE_closed.csSup_mem ⟨0, ⟨le_rfl, ht_pos.le⟩, hS0⟩ ⟨t, fun _ hx ↦ hx.1.2⟩
    have htStar_lt : tStar < t := lt_of_le_of_ne htStar_mem.1.2
      (by rintro heq; rw [heq] at htStar_mem; linarith [htStar_mem.2])
    have habove : ∀ s ∈ Set.Ioc tStar t, 3 < S s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (le_csSup (⟨t, fun _ (hx : _ ∈ E) ↦ hx.1.2⟩ : BddAbove E)
        ⟨⟨htStar_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩) hs.1
    have hanti : AntitoneOn S (Set.Icc tStar t) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦
        patchField lemma22CounterexampleParams s (z s) 0 +
          patchField lemma22CounterexampleParams s (z s) 1)
        (convex_Icc tStar t) ((hS_cont t ht).mono (Set.Icc_subset_Icc_left htStar_mem.1.1))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hS_deriv (htStar_mem.1.1.trans_lt hs.1)).hasDerivWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hss := hsym s (htStar_mem.1.1.trans hs.1.le)
      have hgt3 := habove s ⟨hs.1, hs.2.le⟩
      have hx0 := (hz_pos s (htStar_mem.1.1.trans hs.1.le) 0).le
      have hy0 := (hz_pos s (htStar_mem.1.1.trans hs.1.le) 1).le
      simp only [patchField_zero, patchField_one, lemma22CounterexampleParams, hss.1, hss.2]
      dsimp [S] at hgt3
      nlinarith [mul_nonneg hx0 hy0]
    have hle := hanti ⟨le_rfl, htStar_lt.le⟩ ⟨htStar_lt.le, le_rfl⟩ htStar_lt.le
    linarith [htStar_mem.2]
  let D : ℝ → ℝ := fun t ↦ z t 0 - z t 1
  have hD_cont : ∀ t ≥ 0, ContinuousOn D (Set.Icc 0 t) := fun t _ ↦
    (sol_coord_cont_Icc hz_sol le_rfl 0).sub (sol_coord_cont_Icc hz_sol le_rfl 1)
  have hD_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt D (D t * (3 - S t)) t := fun {t} ht ↦ by
    have hss := hsym t ht.le
    have hsub := (sol_coord_hasDerivAt hz_sol ht 0).sub (sol_coord_hasDerivAt hz_sol ht 1)
    convert hsub using 1
    simp only [patchField_zero, patchField_one, lemma22CounterexampleParams, hss.1, hss.2]
    dsimp [D, S]; ring
  have hD_pos : ∀ t ≥ 0, 0 < D t := by
    by_contra hnot; push Not at hnot
    obtain ⟨T, hT_nn, hDT⟩ := hnot
    let E : Set ℝ := {s ∈ Set.Icc 0 T | D s ≤ 0}
    have hE_closed : IsClosed E :=
      ContinuousOn.preimage_isClosed_of_isClosed (hD_cont T hT_nn) isClosed_Icc isClosed_Iic
    have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf E
    have ht₁_mem : t₁ ∈ E := hE_closed.csInf_mem ⟨T, ⟨hT_nn, le_rfl⟩, hDT⟩ hE_bdd
    have hD0 : D 0 = 3 / 2 := by dsimp [D]; rw [hz_init]; norm_num [z₀]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1
      (by rintro heq; rw [← heq] at ht₁_mem; linarith [ht₁_mem.2])
    have hpos_before : ∀ s ∈ Set.Ico 0 t₁, 0 < D s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩) hs.2
    have hmono : MonotoneOn D (Set.Icc 0 t₁) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁)
        ((hD_cont T hT_nn).mono (Set.Icc_subset_Icc_right ht₁_mem.1.2))
        (fun s hs ↦ by rw [interior_Icc] at hs; exact (hD_deriv hs.1).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact mul_nonneg (hpos_before s ⟨hs.1.le, hs.2⟩).le (sub_nonneg.mpr (hS_le_3 s hs.1.le)))
    have hge := hmono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
    linarith [ht₁_mem.2]
  have hD_ge : ∀ t ≥ 0, (3 / 2 : ℝ) ≤ D t := by
    intro t ht
    have hmono : MonotoneOn D (Set.Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (hD_cont t ht)
        (fun s hs ↦ by rw [interior_Icc] at hs; exact (hD_deriv hs.1).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact mul_nonneg (hD_pos s hs.1.le).le (sub_nonneg.mpr (hS_le_3 s hs.1.le)))
    have hD0 : D 0 = 3 / 2 := by dsimp [D]; rw [hz_init]; norm_num [z₀]
    have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    linarith
  let Lfn : ℝ → ℝ := fun t ↦ Real.log (z t 0) - Real.log (z t 1) - (3 / 2 : ℝ) * t
  have hL_mono : ∀ t ≥ 0, Lfn 0 ≤ Lfn t := fun t ht ↦ by
    have hcont : ContinuousOn Lfn (Set.Icc 0 t) :=
      ((Real.continuousOn_log.comp (sol_coord_cont_Icc hz_sol le_rfl 0) fun s hs ↦
          (hz_pos s hs.1 0).ne').sub
        (Real.continuousOn_log.comp (sol_coord_cont_Icc hz_sol le_rfl 1) fun s hs ↦
          (hz_pos s hs.1 1).ne')).sub
        (continuous_const.mul continuous_id).continuousOn
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s ↦
        (z s 0)⁻¹ * patchField lemma22CounterexampleParams s (z s) 0 -
          (z s 1)⁻¹ * patchField lemma22CounterexampleParams s (z s) 1 - 3 / 2)
      (convex_Icc 0 t) hcont (fun s hs ↦ ?_) (fun s hs ↦ ?_) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    · rw [interior_Icc] at hs
      have hd0 := (Real.hasDerivAt_log (hz_pos s hs.1.le 0).ne').comp s
        (sol_coord_hasDerivAt hz_sol hs.1 0)
      have hd1 := (Real.hasDerivAt_log (hz_pos s hs.1.le 1).ne').comp s
        (sol_coord_hasDerivAt hz_sol hs.1 1)
      have hlin : HasDerivAt (fun τ : ℝ ↦ (3 / 2 : ℝ) * τ) (3 / 2 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_mul (3 / 2 : ℝ)
      exact ((hd0.sub hd1).sub hlin).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hss := hsym s hs.1.le
      have hx0 := (hz_pos s hs.1.le 0).ne'
      have hy0 := (hz_pos s hs.1.le 1).ne'
      have hge := hD_ge s hs.1.le
      dsimp [D] at hge
      simp only [patchField_zero, patchField_one, lemma22CounterexampleParams, hss.1, hss.2]
      have hfrac : (z s 0)⁻¹ * (z s 0 * (3 - 1 * z s 0 - 2 * z s 1) + 1 * (z s 0 - z s 0)) -
          (z s 1)⁻¹ * (z s 1 * (3 - 2 * z s 0 - 1 * z s 1) + 1 * (z s 1 - z s 1)) - 3 / 2 =
          (z s 0 - z s 1) - 3 / 2 := by field_simp [hx0, hy0]; ring
      linarith
  have hy_bound : ∀ t ≥ 0, z t 1 ≤ 3 * Real.exp (-(3 / 2 : ℝ) * t) := fun t ht ↦ by
    have hlog : Real.log (z 0 0) - Real.log (z 0 1) ≤
        Real.log (z t 0) - Real.log (z t 1) - 3 / 2 * t := by
      simpa [Lfn] using hL_mono t ht
    have hlog_ge : (3 / 2 : ℝ) * t ≤ Real.log (z t 0 / z t 1) := by
      have h0 : z 0 0 = 2 := by rw [hz_init]; rfl
      have h1 : z 0 1 = 1 / 2 := by rw [hz_init]; rfl
      have hpos0 : (0 : ℝ) < Real.log 2 - Real.log (1 / 2) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        exact Real.log_pos (by norm_num)
      rw [Real.log_div (hz_pos t ht 0).ne' (hz_pos t ht 1).ne']
      rw [h0, h1] at hlog
      linarith
    have hdiv : Real.exp ((3 / 2 : ℝ) * t) ≤ z t 0 / z t 1 := by
      calc Real.exp ((3 / 2 : ℝ) * t)
          ≤ Real.exp (Real.log (z t 0 / z t 1)) := Real.exp_le_exp.mpr hlog_ge
        _ = z t 0 / z t 1 := Real.exp_log (div_pos (hz_pos t ht 0) (hz_pos t ht 1))
    have hx_le : z t 0 ≤ 3 := by linarith [hS_le_3 t ht, hz_pos t ht 1]
    have hexp_pos : 0 < Real.exp ((3 / 2 : ℝ) * t) := Real.exp_pos _
    have hmul : z t 1 * Real.exp ((3 / 2 : ℝ) * t) ≤ z t 0 := by
      have hmul0 := (le_div_iff₀ (hz_pos t ht 1)).mp hdiv
      linarith
    have hneg_eq : -(3 / 2 : ℝ) * t = -((3 / 2 : ℝ) * t) := by ring
    rw [hneg_eq, Real.exp_neg]
    calc z t 1 = (z t 1 * Real.exp ((3 / 2 : ℝ) * t)) * (Real.exp ((3 / 2 : ℝ) * t))⁻¹ := by
          field_simp [hexp_pos.ne']
      _ ≤ z t 0 * (Real.exp ((3 / 2 : ℝ) * t))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hexp_pos.le)
      _ ≤ 3 * (Real.exp ((3 / 2 : ℝ) * t))⁻¹ :=
          mul_le_mul_of_nonneg_right hx_le (inv_nonneg.mpr hexp_pos.le)
  obtain ⟨T, hT_nn, hz_K⟩ := hK_attr z₀ hz₀ z hz_init hz_sol
  have hK_ne : K.Nonempty := ⟨z T, hz_K T le_rfl⟩
  obtain ⟨u, huK, hu_min⟩ := hK_comp.exists_isMinOn hK_ne (continuous_apply 1).continuousOn
  have hm_pos : 0 < u 1 := hK_pos huK 1
  have hlim_zero :
      Filter.Tendsto (fun t : ℝ ↦ 3 * Real.exp (-(3 / 2 : ℝ) * t)) Filter.atTop (𝓝 0) := by
    have hneg : Filter.Tendsto (fun t : ℝ ↦ -(3 / 2 : ℝ) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 3
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (hlim_zero.eventually (Iio_mem_nhds hm_pos))
  let t₂ := max T t₁
  have ht₂_K : z t₂ ∈ K := hz_K t₂ (le_max_left _ _)
  have h1 : u 1 ≤ z t₂ 1 := hu_min ht₂_K
  have h2 := hy_bound t₂ (hT_nn.trans (le_max_left _ _))
  have h3 := ht₁ t₂ (le_max_right _ _)
  linarith

/-- Concrete constant strictly positive parameter family refuting the printed statements of
Theorems 3.1 and 4.1 (`r₁ = r₂ = 57/4`, `s₁ = s₂ = 111/16`, `a₁₁ = a₂₂ = 13`, `a₁₂ = a₂₁ = 1`,
`b₁₁ = b₂₂ = 1`, `b₁₂ = b₂₁ = 19/16`, `D₁ = D₂ = 1`). -/
@[expose] noncomputable def thm31CounterexampleParams : CompetitivePatchParams where
  r₁ := fun _ ↦ 57 / 4
  r₂ := fun _ ↦ 57 / 4
  s₁ := fun _ ↦ 111 / 16
  s₂ := fun _ ↦ 111 / 16
  a₁₁ := fun _ ↦ 13
  a₁₂ := fun _ ↦ 1
  a₂₁ := fun _ ↦ 1
  a₂₂ := fun _ ↦ 13
  b₁₁ := fun _ ↦ 1
  b₁₂ := fun _ ↦ 19 / 16
  b₂₁ := fun _ ↦ 19 / 16
  b₂₂ := fun _ ↦ 1
  D₁ := fun _ ↦ 1
  D₂ := fun _ ↦ 1

/-- Explicit positively invariant, globally attracting compact positive box
`[1/2, 2]^2 × [1/8, 8]^2` for `thm31CounterexampleParams`. -/
@[expose] noncomputable def thm31CounterexampleBox : PositiveBox where
  x₁L := 1 / 2
  x₁M := 2
  y₁L := 1 / 2
  y₁M := 2
  x₂L := 1 / 8
  x₂M := 8
  y₂L := 1 / 8
  y₂M := 8
  x₁L_pos := by norm_num
  x₁L_le := by norm_num
  y₁L_pos := by norm_num
  y₁L_le := by norm_num
  x₂L_pos := by norm_num
  x₂L_le := by norm_num
  y₂L_pos := by norm_num
  y₂L_le := by norm_num

/-- First positive equilibrium `z_A = (1, 5/4, 1, 5)` inside `thm31CounterexampleBox.toSet`. -/
noncomputable def thm31CounterexampleZA : State := ![1, 5 / 4, 1, 5]

/-- Coordinate evaluation of `thm31CounterexampleZA`. -/
theorem thm31CounterexampleZA_def :
    thm31CounterexampleZA 0 = 1 ∧ thm31CounterexampleZA 1 = 5 / 4 ∧
    thm31CounterexampleZA 2 = 1 ∧ thm31CounterexampleZA 3 = 5 := by
  dsimp [thm31CounterexampleZA]; norm_num

/-- Second positive equilibrium `z_B = (5/4, 1, 5, 1)` inside `thm31CounterexampleBox.toSet`. -/
noncomputable def thm31CounterexampleZB : State := ![5 / 4, 1, 5, 1]

/-- Coordinate evaluation of `thm31CounterexampleZB`. -/
theorem thm31CounterexampleZB_def :
    thm31CounterexampleZB 0 = 5 / 4 ∧ thm31CounterexampleZB 1 = 1 ∧
    thm31CounterexampleZB 2 = 5 ∧ thm31CounterexampleZB 3 = 1 := by
  dsimp [thm31CounterexampleZB]; norm_num

private lemma thm31_H1 : thm31CounterexampleParams.H1 :=
  const_params_H1 (57 / 4) (57 / 4) (111 / 16) (111 / 16) 13 1 1 13 1 (19 / 16) (19 / 16) 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private lemma thm31_sum_upper {t₀ : ℝ} {z : ℝ → State}
    (hz_sol : IsSolutionOn thm31CounterexampleParams (Set.Ici t₀) z)
    (hz_nn : ∀ t ≥ t₀, z t ∈ nonnegOrthant) :
    ∃ T₁ ≥ t₀, ∀ t ≥ T₁, z t 0 + z t 2 ≤ 32 ∧ z t 1 + z t 3 ≤ 32 := by
  let Sx : ℝ → ℝ := fun t ↦ z t 0 + z t 2
  let Sy : ℝ → ℝ := fun t ↦ z t 1 + z t 3
  let Tx : ℝ := t₀ + max (Sx t₀ - 32) 0 / 32 + 1
  let Ty : ℝ := t₀ + max (Sy t₀ - 32) 0 / 32 + 1
  let T₁ : ℝ := max Tx Ty
  have hT₁_ge : t₀ ≤ T₁ := by
    have hnn : 0 ≤ max (Sx t₀ - 32) 0 / 32 := by positivity
    have htx : t₀ ≤ Tx := by dsimp [Tx]; linarith
    exact htx.trans (le_max_left _ _)
  refine ⟨T₁, hT₁_ge, fun t ht ↦ ?_⟩
  have hSx_cont : ContinuousOn Sx (Set.Icc t₀ t) :=
    (sol_coord_cont_Icc hz_sol le_rfl 0).add (sol_coord_cont_Icc hz_sol le_rfl 2)
  have hSy_cont : ContinuousOn Sy (Set.Icc t₀ t) :=
    (sol_coord_cont_Icc hz_sol le_rfl 1).add (sol_coord_cont_Icc hz_sol le_rfl 3)
  have hSx_d : ∀ s ∈ Set.Ioo t₀ t,
      HasDerivAt Sx (patchField thm31CounterexampleParams s (z s) 0 +
        patchField thm31CounterexampleParams s (z s) 2) s :=
    fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 0).add (sol_coord_hasDerivAt hz_sol hs.1 2)
  have hSy_d : ∀ s ∈ Set.Ioo t₀ t,
      HasDerivAt Sy (patchField thm31CounterexampleParams s (z s) 1 +
        patchField thm31CounterexampleParams s (z s) 3) s :=
    fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 1).add (sol_coord_hasDerivAt hz_sol hs.1 3)
  have hdecx : ∀ s ∈ Set.Ioo t₀ t, 32 ≤ Sx s →
      patchField thm31CounterexampleParams s (z s) 0 +
        patchField thm31CounterexampleParams s (z s) 2 ≤ -32 := by
    intro s hs hge
    have hnn := hz_nn s hs.1.le
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    simp only [patchField_zero, patchField_two, thm31CounterexampleParams]
    have hsq : (z s 0 + z s 2) ^ 2 ≤ 2 * (z s 0 ^ 2 + z s 2 ^ 2) :=
      by nlinarith [sq_nonneg (z s 0 - z s 2)]
    dsimp [Sx] at hge
    nlinarith [mul_nonneg h0 h1, mul_nonneg h2 h3, sq_nonneg (z s 0)]
  have hdecy : ∀ s ∈ Set.Ioo t₀ t, 32 ≤ Sy s →
      patchField thm31CounterexampleParams s (z s) 1 +
        patchField thm31CounterexampleParams s (z s) 3 ≤ -32 := by
    intro s hs hge
    have hnn := hz_nn s hs.1.le
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    simp only [patchField_one, patchField_three, thm31CounterexampleParams]
    have hsq : (z s 1 + z s 3) ^ 2 ≤ 2 * (z s 1 ^ 2 + z s 3 ^ 2) :=
      by nlinarith [sq_nonneg (z s 1 - z s 3)]
    dsimp [Sy] at hge
    nlinarith [mul_nonneg h0 h1, mul_nonneg h2 h3, sq_nonneg (z s 1)]
  exact ⟨upper_coord_entry_Icc (u := Sx) (M := 32) (by norm_num : (0 : ℝ) < 32) hSx_cont hSx_d
      hdecx ((le_max_left Tx Ty).trans ht),
    upper_coord_entry_Icc (u := Sy) (M := 32) (by norm_num : (0 : ℝ) < 32) hSy_cont hSy_d
      hdecy ((le_max_right Tx Ty).trans ht)⟩

private lemma pair_upper_invariant_Icc {u v u' v' : ℝ → ℝ} {a b M c : ℝ}
    (hc : 0 < c) (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt u (u' t) t)
    (hv_deriv : ∀ t ∈ Set.Ioc a b, HasDerivAt v (v' t) t)
    (hu_dec : ∀ t ∈ Set.Ioc a b, M < u t → v t ≤ u t → u' t ≤ -c)
    (hv_dec : ∀ t ∈ Set.Ioc a b, M < v t → u t ≤ v t → v' t ≤ -c)
    (hua : u a ≤ M) (hva : v a ≤ M) :
    ∀ t ∈ Set.Icc a b, u t ≤ M ∧ v t ≤ M := by
  let g : ℝ → ℝ := fun t ↦ max (u t) (v t)
  obtain ⟨p, hp_mem, hp_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ (hu_cont.sup hv_cont)
  have hgp_le : g p ≤ M := by
    by_contra hlt; push Not at hlt
    have ha_lt_p : a < p :=
      lt_of_le_of_ne hp_mem.1 (by rintro rfl; exact not_lt_of_ge (max_le hua hva) hlt)
    have hp_Ioc : p ∈ Set.Ioc a b := ⟨ha_lt_p, hp_mem.2⟩
    rcases le_total (v p) (u p) with hvu | huv
    · have hup_gt : M < u p := by simpa [g, max_eq_left hvu] using hlt
      have hderiv_nn : 0 ≤ u' p := by
        have hslope_lim := (hasDerivAt_iff_tendsto_slope_left_right.mp (hu_deriv p hp_Ioc)).1
        have hslope_ev : ∀ᶠ s in 𝓝[<] p, 0 ≤ slope u p s := by
          filter_upwards [Ioo_mem_nhdsLT ha_lt_p] with s hs
          have hs_mem : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le.trans hp_mem.2⟩
          have hus_le : u s ≤ u p := by
            have hle : g s ≤ g p := hp_max hs_mem
            dsimp [g] at hle; rw [max_eq_left hvu] at hle
            exact (le_max_left _ _).trans hle
          rw [slope_def_field]
          exact div_nonneg_of_nonpos (sub_nonpos.mpr hus_le) (sub_neg.mpr hs.2).le
        exact ge_of_tendsto hslope_lim hslope_ev
      linarith [hu_dec p hp_Ioc hup_gt hvu]
    · have hvp_gt : M < v p := by simpa [g, max_eq_right huv] using hlt
      have hderiv_nn : 0 ≤ v' p := by
        have hslope_lim := (hasDerivAt_iff_tendsto_slope_left_right.mp (hv_deriv p hp_Ioc)).1
        have hslope_ev : ∀ᶠ s in 𝓝[<] p, 0 ≤ slope v p s := by
          filter_upwards [Ioo_mem_nhdsLT ha_lt_p] with s hs
          have hs_mem : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le.trans hp_mem.2⟩
          have hvs_le : v s ≤ v p := by
            have hle : g s ≤ g p := hp_max hs_mem
            dsimp [g] at hle; rw [max_eq_right huv] at hle
            exact (le_max_right _ _).trans hle
          rw [slope_def_field]
          exact div_nonneg_of_nonpos (sub_nonpos.mpr hvs_le) (sub_neg.mpr hs.2).le
        exact ge_of_tendsto hslope_lim hslope_ev
      linarith [hv_dec p hp_Ioc hvp_gt huv]
  intro t ht
  have hgt : g t ≤ M := (hp_max ht).trans hgp_le
  exact ⟨(le_max_left _ _).trans hgt, (le_max_right _ _).trans hgt⟩

private lemma thm31_pos_inv :
    thm31CounterexampleParams.IsPositivelyInvariantOn thm31CounterexampleBox.toSet := by
  intro t₀ z₀ hz₀ z hz_init hz_sol T hT
  have hz_nn := thm31CounterexampleParams.nonnegOrthant_invariant thm31_H1
    (hz_init ▸ posOrthant_subset_nonnegOrthant (thm31CounterexampleBox.toSet_subset_posOrthant hz₀))
    hz_sol
  rw [PositiveBox.mem_toSet_iff] at hz₀ ⊢
  dsimp [thm31CounterexampleBox] at hz₀ ⊢
  have hi : ∀ i : Fin 4, z t₀ i = z₀ i := fun i ↦ congrFun hz_init i
  have hup_x : ∀ t ∈ Set.Icc t₀ T, 4 * z t 0 ≤ 8 ∧ z t 2 ≤ 8 :=
    pair_upper_invariant_Icc (u := fun t ↦ 4 * z t 0) (v := fun t ↦ z t 2)
      (u' := fun t ↦ 4 * patchField thm31CounterexampleParams t (z t) 0)
      (v' := fun t ↦ patchField thm31CounterexampleParams t (z t) 2)
      (M := 8) (c := 17 / 2) (by norm_num) hT
      (continuousOn_const.mul (sol_coord_cont_Icc hz_sol le_rfl 0))
      (sol_coord_cont_Icc hz_sol le_rfl 2)
      (fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 0).const_mul 4)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 2)
      (fun s hs hgt hle ↦ by
        have hnn := hz_nn s hs.1.le
        rw [patchField_zero]; simp only [thm31CounterexampleParams]
        have hx0 : 2 < z s 0 := by linarith
        nlinarith [mul_nonneg (hnn 0) (hnn 1)])
      (fun s hs hgt hle ↦ by
        have hnn := hz_nn s hs.1.le
        rw [patchField_two]; simp only [thm31CounterexampleParams]
        nlinarith [mul_nonneg (hnn 2) (hnn 3)])
      (by linarith [hi 0 ▸ hz₀.1.2]) (hi 2 ▸ hz₀.2.2.1.2)
  have hup_y : ∀ t ∈ Set.Icc t₀ T, 4 * z t 1 ≤ 8 ∧ z t 3 ≤ 8 :=
    pair_upper_invariant_Icc (u := fun t ↦ 4 * z t 1) (v := fun t ↦ z t 3)
      (u' := fun t ↦ 4 * patchField thm31CounterexampleParams t (z t) 1)
      (v' := fun t ↦ patchField thm31CounterexampleParams t (z t) 3)
      (M := 8) (c := 17 / 2) (by norm_num) hT
      (continuousOn_const.mul (sol_coord_cont_Icc hz_sol le_rfl 1))
      (sol_coord_cont_Icc hz_sol le_rfl 3)
      (fun s hs ↦ (sol_coord_hasDerivAt hz_sol hs.1 1).const_mul 4)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 3)
      (fun s hs hgt hle ↦ by
        have hnn := hz_nn s hs.1.le
        rw [patchField_one]; simp only [thm31CounterexampleParams]
        have hy0 : 2 < z s 1 := by linarith
        nlinarith [mul_nonneg (hnn 1) (hnn 0)])
      (fun s hs hgt hle ↦ by
        have hnn := hz_nn s hs.1.le
        rw [patchField_three]; simp only [thm31CounterexampleParams]
        nlinarith [mul_nonneg (hnn 3) (hnn 2)])
      (by linarith [hi 1 ▸ hz₀.2.1.2]) (hi 3 ▸ hz₀.2.2.2.2)
  have hlow_x1 : ∀ t ∈ Set.Icc t₀ T, 1 / 2 ≤ z t 0 := fun t ht ↦
    lower_coord_lv_invariant_Icc (by norm_num : (0 : ℝ) < 13)
      (by norm_num : (13 : ℝ) * (1 / 2) < 45 / 4)
      (fun s hs ↦ hz_nn s hs.1 0) (sol_coord_cont_Icc hz_sol le_rfl 0)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 0)
      (fun s hs ↦ by
        have hnn := hz_nn s hs.1.le
        have hy1_le : z s 1 ≤ 2 := by linarith [(hup_y s (Set.Ioo_subset_Icc_self hs)).1]
        rw [patchField_zero]; simp only [thm31CounterexampleParams]
        nlinarith [hnn 0, hnn 2])
      (hi 0 ▸ hz₀.1.1) ht
  have hlow_y1 : ∀ t ∈ Set.Icc t₀ T, 1 / 2 ≤ z t 1 := fun t ht ↦
    lower_coord_lv_invariant_Icc (by norm_num : (0 : ℝ) < 13)
      (by norm_num : (13 : ℝ) * (1 / 2) < 45 / 4)
      (fun s hs ↦ hz_nn s hs.1 1) (sol_coord_cont_Icc hz_sol le_rfl 1)
      (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 1)
      (fun s hs ↦ by
        have hnn := hz_nn s hs.1.le
        have hx1_le : z s 0 ≤ 2 := by linarith [(hup_x s (Set.Ioo_subset_Icc_self hs)).1]
        rw [patchField_one]; simp only [thm31CounterexampleParams]
        nlinarith [hnn 1, hnn 3])
      (hi 1 ▸ hz₀.2.1.1) ht
  have hlow_x2 : 1 / 8 ≤ z T 2 :=
    lower_coord_const_invariant_Icc (by norm_num : (0 : ℝ) < 5 / 128)
      (sol_coord_cont_Icc hz_sol le_rfl 2) (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 2)
      (fun s hs hle ↦ by
        have hnn := hz_nn s hs.1.le
        have hx1_ge := hlow_x1 s (Set.Ioo_subset_Icc_self hs)
        have hy2_le := (hup_y s (Set.Ioo_subset_Icc_self hs)).2
        rw [patchField_two]; simp only [thm31CounterexampleParams]
        nlinarith [hnn 2])
      (hi 2 ▸ hz₀.2.2.1.1) ⟨hT, le_rfl⟩
  have hlow_y2 : 1 / 8 ≤ z T 3 :=
    lower_coord_const_invariant_Icc (by norm_num : (0 : ℝ) < 5 / 128)
      (sol_coord_cont_Icc hz_sol le_rfl 3) (fun s hs ↦ sol_coord_hasDerivAt hz_sol hs.1 3)
      (fun s hs hle ↦ by
        have hnn := hz_nn s hs.1.le
        have hy1_ge := hlow_y1 s (Set.Ioo_subset_Icc_self hs)
        have hx2_le := (hup_x s (Set.Ioo_subset_Icc_self hs)).2
        rw [patchField_three]; simp only [thm31CounterexampleParams]
        nlinarith [hnn 3])
      (hi 3 ▸ hz₀.2.2.2.1) ⟨hT, le_rfl⟩
  have hT_mem : T ∈ Set.Icc t₀ T := ⟨hT, le_rfl⟩
  exact ⟨⟨hlow_x1 T hT_mem, by linarith [(hup_x T hT_mem).1]⟩,
    ⟨hlow_y1 T hT_mem, by linarith [(hup_y T hT_mem).1]⟩,
    ⟨hlow_x2, (hup_x T hT_mem).2⟩, ⟨hlow_y2, (hup_y T hT_mem).2⟩⟩

private lemma thm31_attracting :
    thm31CounterexampleParams.IsAttractingSet thm31CounterexampleBox.toSet := by
  intro z₀ hz₀ z hz_init hz_sol
  have hz_pos := thm31CounterexampleParams.posOrthant_invariant thm31_H1 (hz_init ▸ hz₀) hz_sol
  have hz_nn : ∀ t ≥ 0, z t ∈ nonnegOrthant :=
    fun t ht ↦ posOrthant_subset_nonnegOrthant (hz_pos t ht)
  obtain ⟨T₁, hT₁_nn, hsum_le⟩ := thm31_sum_upper hz_sol hz_nn
  let T₂x : ℝ := T₁ + max (z T₁ 0 - 3) 0 / (181 / 4) + 1
  let T₂y : ℝ := T₁ + max (z T₁ 1 - 3) 0 / (181 / 4) + 1
  let T₂ : ℝ := max T₂x T₂y
  have hT₁_T₂ : T₁ ≤ T₂ := by
    have hnn : 0 ≤ max (z T₁ 0 - 3) 0 / (181 / 4) := by positivity
    have htx : T₁ ≤ T₂x := by dsimp [T₂x]; linarith
    exact htx.trans (le_max_left _ _)
  have hT₂_nn : 0 ≤ T₂ := hT₁_nn.trans hT₁_T₂
  have hp1_3 : ∀ t ≥ T₂, z t 0 ≤ 3 ∧ z t 1 ≤ 3 := fun t ht ↦
    ⟨upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 181 / 4)
        (sol_coord_cont_Icc hz_sol hT₁_nn 0)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₁_nn.trans_lt hs.1) 0)
        (fun s hs hge ↦ by
          have hnn := hz_nn s (hT₁_nn.trans hs.1.le)
          have h2_le : z s 2 ≤ 32 := by linarith [(hsum_le s hs.1.le).1, hnn 0]
          rw [patchField_zero]; simp only [thm31CounterexampleParams]
          nlinarith [mul_nonneg (hnn 0) (hnn 1)])
        ((le_max_left T₂x T₂y).trans ht),
      upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 181 / 4)
        (sol_coord_cont_Icc hz_sol hT₁_nn 1)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₁_nn.trans_lt hs.1) 1)
        (fun s hs hge ↦ by
          have hnn := hz_nn s (hT₁_nn.trans hs.1.le)
          have h3_le : z s 3 ≤ 32 := by linarith [(hsum_le s hs.1.le).2, hnn 1]
          rw [patchField_one]; simp only [thm31CounterexampleParams]
          nlinarith [mul_nonneg (hnn 1) (hnn 0)])
        ((le_max_right T₂x T₂y).trans ht)⟩
  let T₃x : ℝ := T₂ + max (z T₂ 2 - 8) 0 / (27 / 2) + 1
  let T₃y : ℝ := T₂ + max (z T₂ 3 - 8) 0 / (27 / 2) + 1
  let T₃ : ℝ := max T₃x T₃y
  have hT₂_T₃ : T₂ ≤ T₃ := by
    have hnn : 0 ≤ max (z T₂ 2 - 8) 0 / (27 / 2) := by positivity
    have htx : T₂ ≤ T₃x := by dsimp [T₃x]; linarith
    exact htx.trans (le_max_left _ _)
  have hT₃_nn : 0 ≤ T₃ := hT₂_nn.trans hT₂_T₃
  have hp2_8 : ∀ t ≥ T₃, z t 2 ≤ 8 ∧ z t 3 ≤ 8 := fun t ht ↦
    ⟨upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 27 / 2)
        (sol_coord_cont_Icc hz_sol hT₂_nn 2)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₂_nn.trans_lt hs.1) 2)
        (fun s hs hge ↦ by
          have hnn := hz_nn s (hT₂_nn.trans hs.1.le)
          have h0_le := (hp1_3 s hs.1.le).1
          rw [patchField_two]; simp only [thm31CounterexampleParams]
          nlinarith [mul_nonneg (hnn 2) (hnn 3)])
        ((le_max_left T₃x T₃y).trans ht),
      upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 27 / 2)
        (sol_coord_cont_Icc hz_sol hT₂_nn 3)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₂_nn.trans_lt hs.1) 3)
        (fun s hs hge ↦ by
          have hnn := hz_nn s (hT₂_nn.trans hs.1.le)
          have h1_le := (hp1_3 s hs.1.le).2
          rw [patchField_three]; simp only [thm31CounterexampleParams]
          nlinarith [mul_nonneg (hnn 3) (hnn 2)])
        ((le_max_right T₃x T₃y).trans ht)⟩
  let T₄x : ℝ := T₃ + max (z T₃ 0 - 2) 0 / (35 / 2) + 1
  let T₄y : ℝ := T₃ + max (z T₃ 1 - 2) 0 / (35 / 2) + 1
  let T₄ : ℝ := max T₄x T₄y
  have hT₃_T₄ : T₃ ≤ T₄ := by
    have hnn : 0 ≤ max (z T₃ 0 - 2) 0 / (35 / 2) := by positivity
    have htx : T₃ ≤ T₄x := by dsimp [T₄x]; linarith
    exact htx.trans (le_max_left _ _)
  have hT₄_nn : 0 ≤ T₄ := hT₃_nn.trans hT₃_T₄
  have hp1_2 : ∀ t ≥ T₄, z t 0 ≤ 2 ∧ z t 1 ≤ 2 := fun t ht ↦
    ⟨upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 35 / 2)
        (sol_coord_cont_Icc hz_sol hT₃_nn 0)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₃_nn.trans_lt hs.1) 0)
        (fun s hs hge ↦ by
          have hnn := hz_nn s (hT₃_nn.trans hs.1.le)
          have h2_le := (hp2_8 s hs.1.le).1
          rw [patchField_zero]; simp only [thm31CounterexampleParams]
          nlinarith [mul_nonneg (hnn 0) (hnn 1)])
        ((le_max_left T₄x T₄y).trans ht),
      upper_coord_entry_Icc (by norm_num : (0 : ℝ) < 35 / 2)
        (sol_coord_cont_Icc hz_sol hT₃_nn 1)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₃_nn.trans_lt hs.1) 1)
        (fun s hs hge ↦ by
          have hnn := hz_nn s (hT₃_nn.trans hs.1.le)
          have h3_le := (hp2_8 s hs.1.le).2
          rw [patchField_one]; simp only [thm31CounterexampleParams]
          nlinarith [mul_nonneg (hnn 1) (hnn 0)])
        ((le_max_right T₄x T₄y).trans ht)⟩
  let T₅x : ℝ := T₄ + (1 / 2 : ℝ) / ((19 / 4 : ℝ) * z T₄ 0)
  let T₅y : ℝ := T₄ + (1 / 2 : ℝ) / ((19 / 4 : ℝ) * z T₄ 1)
  let T₅ : ℝ := max T₅x T₅y
  have hT₄_T₅ : T₄ ≤ T₅ := by
    have hpos : 0 < (1 / 2 : ℝ) / ((19 / 4 : ℝ) * z T₄ 0) :=
      div_pos (by norm_num) (mul_pos (by norm_num) (hz_pos T₄ hT₄_nn 0))
    exact (by dsimp [T₅x]; linarith : T₄ ≤ T₅x).trans (le_max_left _ _)
  have hT₅_nn : 0 ≤ T₅ := hT₄_nn.trans hT₄_T₅
  have hp1_low : ∀ t ≥ T₅, 1 / 2 ≤ z t 0 ∧ 1 / 2 ≤ z t 1 := fun t ht ↦
    ⟨lower_coord_lv_entry_Icc (γ := 45 / 4) (by norm_num : (0 : ℝ) < 13)
        (by norm_num) (by norm_num : (13 : ℝ) * (1 / 2) < 45 / 4)
        (fun s hs ↦ hz_nn s (hT₄_nn.trans hs.1) 0) (sol_coord_cont_Icc hz_sol hT₄_nn 0)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₄_nn.trans_lt hs.1) 0)
        (fun s hs ↦ by
          have hnn := hz_nn s (hT₄_nn.trans hs.1.le)
          have hy1_le := (hp1_2 s hs.1.le).2
          rw [patchField_zero]; simp only [thm31CounterexampleParams]
          nlinarith [hnn 0, hnn 2])
        (hz_pos T₄ hT₄_nn 0) (by
          have hle : T₅x ≤ t := (le_max_left T₅x T₅y).trans ht
          dsimp [T₅x] at hle; norm_num at hle ⊢; exact hle),
      lower_coord_lv_entry_Icc (γ := 45 / 4) (by norm_num : (0 : ℝ) < 13)
        (by norm_num) (by norm_num : (13 : ℝ) * (1 / 2) < 45 / 4)
        (fun s hs ↦ hz_nn s (hT₄_nn.trans hs.1) 1) (sol_coord_cont_Icc hz_sol hT₄_nn 1)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₄_nn.trans_lt hs.1) 1)
        (fun s hs ↦ by
          have hnn := hz_nn s (hT₄_nn.trans hs.1.le)
          have hx1_le := (hp1_2 s hs.1.le).1
          rw [patchField_one]; simp only [thm31CounterexampleParams]
          nlinarith [hnn 1, hnn 3])
        (hz_pos T₄ hT₄_nn 1) (by
          have hle : T₅y ≤ t := (le_max_right T₅x T₅y).trans ht
          dsimp [T₅y] at hle; norm_num at hle ⊢; exact hle)⟩
  let T₆x : ℝ := T₅ + max (1 / 8 : ℝ) 0 / (5 / 128) + 1
  let T₆y : ℝ := T₅ + max (1 / 8 : ℝ) 0 / (5 / 128) + 1
  let T₆ : ℝ := max T₆x T₆y
  have hT₅_T₆ : T₅ ≤ T₆ := by
    have hnn : 0 ≤ max (1 / 8 : ℝ) 0 / (5 / 128) := by positivity
    have htx : T₅ ≤ T₆x := by dsimp [T₆x]; linarith
    exact htx.trans (le_max_left _ _)
  refine ⟨T₆, hT₅_nn.trans hT₅_T₆, fun t ht ↦ ?_⟩
  have hp2_low : 1 / 8 ≤ z t 2 ∧ 1 / 8 ≤ z t 3 :=
    ⟨lower_coord_const_entry_Icc (by norm_num : (0 : ℝ) < 5 / 128)
        (sol_coord_cont_Icc hz_sol hT₅_nn 2)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₅_nn.trans_lt hs.1) 2)
        (fun s hs hle ↦ by
          have hnn := hz_nn s (hT₅_nn.trans hs.1.le)
          have hx1_ge := (hp1_low s hs.1.le).1
          have hy2_le := (hp2_8 s (hT₃_T₄.trans (hT₄_T₅.trans hs.1.le))).2
          rw [patchField_two]; simp only [thm31CounterexampleParams]
          nlinarith [hnn 2])
        (hz_nn T₅ hT₅_nn 2) ((le_max_left T₆x T₆y).trans ht),
      lower_coord_const_entry_Icc (by norm_num : (0 : ℝ) < 5 / 128)
        (sol_coord_cont_Icc hz_sol hT₅_nn 3)
        (fun s hs ↦ sol_coord_hasDerivAt hz_sol (hT₅_nn.trans_lt hs.1) 3)
        (fun s hs hle ↦ by
          have hnn := hz_nn s (hT₅_nn.trans hs.1.le)
          have hy1_ge := (hp1_low s hs.1.le).2
          have hx2_le := (hp2_8 s (hT₃_T₄.trans (hT₄_T₅.trans hs.1.le))).1
          rw [patchField_three]; simp only [thm31CounterexampleParams]
          nlinarith [hnn 3])
        (hz_nn T₅ hT₅_nn 3) ((le_max_right T₆x T₆y).trans ht)⟩
  rw [PositiveBox.mem_toSet_iff]
  dsimp [thm31CounterexampleBox]
  have ht5 := hT₅_T₆.trans ht
  have ht4 := hT₄_T₅.trans ht5
  have ht3 := hT₃_T₄.trans ht4
  exact ⟨⟨(hp1_low t ht5).1, (hp1_2 t ht4).1⟩, ⟨(hp1_low t ht5).2, (hp1_2 t ht4).2⟩,
    ⟨hp2_low.1, (hp2_8 t ht3).1⟩, ⟨hp2_low.2, (hp2_8 t ht3).2⟩⟩

/-- **Disproof of printed Theorems 3.1 and 4.1 (`arXiv:1303.4807v1`, lines 219–228, 430–432)**:
`thm31CounterexampleParams` satisfies `(H_1)`, the printed inequalities of Lemma 2.2, positive
invariance and global attraction of the compact positive box `thm31CounterexampleBox`, and the
printed sum inequalities `IsPrintedConditionOn thm31CounterexampleBox`; nevertheless, it admits two
distinct constant positive (hence global almost periodic) solutions `z_A, z_B ∈ B.toSet`,
refuting both uniqueness (Theorem 3.1) and global attractivity (Theorem 4.1). -/
theorem counterexample_printed_theorem31_theorem41 :
    thm31CounterexampleParams.H1 ∧
    (supNonneg thm31CounterexampleParams.D₁ < infNonneg thm31CounterexampleParams.r₁ ∧
      supNonneg thm31CounterexampleParams.D₂ < infNonneg thm31CounterexampleParams.r₂ ∧
      supNonneg thm31CounterexampleParams.D₁ < infNonneg thm31CounterexampleParams.s₁ ∧
      supNonneg thm31CounterexampleParams.D₂ < infNonneg thm31CounterexampleParams.s₂) ∧
    thm31CounterexampleParams.IsPositivelyInvariantOn thm31CounterexampleBox.toSet ∧
    thm31CounterexampleParams.IsAttractingSet thm31CounterexampleBox.toSet ∧
    thm31CounterexampleParams.IsPrintedConditionOn thm31CounterexampleBox ∧
    IsGlobalSolution thm31CounterexampleParams (fun _ ↦ thm31CounterexampleZA) ∧
    IsGlobalSolution thm31CounterexampleParams (fun _ ↦ thm31CounterexampleZB) ∧
    (∀ _t : ℝ, thm31CounterexampleZA ∈ thm31CounterexampleBox.toSet) ∧
    (∀ _t : ℝ, thm31CounterexampleZB ∈ thm31CounterexampleBox.toSet) ∧
    IsAlmostPeriodic (fun _ : ℝ ↦ thm31CounterexampleZA) ∧
    IsAlmostPeriodic (fun _ : ℝ ↦ thm31CounterexampleZB) ∧
    thm31CounterexampleZA ≠ thm31CounterexampleZB ∧
    ¬ Filter.Tendsto (fun _ : ℝ ↦ thm31CounterexampleZA - thm31CounterexampleZB)
        Filter.atTop (𝓝 0) := by
  refine ⟨thm31_H1, ?_, thm31_pos_inv, thm31_attracting, ?_, ?_, ?_, ?_, ?_,
    isAlmostPeriodic_const _, isAlmostPeriodic_const _, ?_, ?_⟩
  · dsimp [thm31CounterexampleParams]
    simp only [nonneg_infNonneg_const, nonneg_supNonneg_const]
    norm_num
  · rw [CompetitivePatchParams.IsPrintedConditionOn_iff]
    dsimp [thm31CounterexampleParams, thm31CounterexampleBox]
    simp only [nonneg_infNonneg_const, nonneg_supNonneg_const]
    norm_num
  · intro t
    have hzero : patchField thm31CounterexampleParams t thm31CounterexampleZA = 0 := by
      ext i; fin_cases i <;> simp [patchField_zero, patchField_one, patchField_two,
        patchField_three, thm31CounterexampleParams, thm31CounterexampleZA] <;> norm_num
    rw [hzero]; exact hasDerivAt_const t thm31CounterexampleZA
  · intro t
    have hzero : patchField thm31CounterexampleParams t thm31CounterexampleZB = 0 := by
      ext i; fin_cases i <;> simp [patchField_zero, patchField_one, patchField_two,
        patchField_three, thm31CounterexampleParams, thm31CounterexampleZB] <;> norm_num
    rw [hzero]; exact hasDerivAt_const t thm31CounterexampleZB
  · intro _; rw [PositiveBox.mem_toSet_iff]
    dsimp [thm31CounterexampleZA, thm31CounterexampleBox]; norm_num
  · intro _; rw [PositiveBox.mem_toSet_iff]
    dsimp [thm31CounterexampleZB, thm31CounterexampleBox]; norm_num
  · intro heq
    have h0 := congrFun heq 0
    dsimp [thm31CounterexampleZA, thm31CounterexampleZB] at h0
    norm_num at h0
  · intro hlim
    have h0 : (thm31CounterexampleZA - thm31CounterexampleZB) 0 = 0 := by
      have := tendsto_const_nhds_iff.mp hlim
      exact congrFun this 0
    dsimp [thm31CounterexampleZA, thm31CounterexampleZB] at h0
    norm_num at h0

end Counterexamples

end Papers.arxiv_1303_4807
